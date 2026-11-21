module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppmmmmpppmmmmmmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmmmpppmmmmmmpStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (7441424289) 250000000000)),
    .box (0, 4, 6) false ((mkRat (-40198823) 312500000)),
    .box (0, 4, 9) false ((mkRat (-5142071593) 25000000000)),
    .box (1, 5, 8) true ((mkRat (46942892433) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (17619869543) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (2762440783) 100000000000)),
    .box (3, 5, 8) false ((mkRat (5255823887) 200000000000)),
    .box (4, 5, 7) true ((mkRat (39751204983) 500000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 5, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 8) false, ((mkRat (172411461) 500000000))),
    (.floor (0, 2, 4) true, ((mkRat (339207) 1000000))),
    (.cost (0, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (27473425251) 31250000000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 2, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (23319688601) 25000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (97367) 100000))),
    (.cap (0, 1, 4) false .box, ((mkRat (3670054331) 12500000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (239503) 250000))),
    (.cap (0, 2, 7) true .box, ((mkRat (105582742023) 125000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (239503) 250000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247682331241) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (202646095921) 250000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (62802901) 125000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (235616756621) 250000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (452446967) 500000000))),
    (.cap (1, 5, 8) true .box, ((mkRat (61591796961) 100000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (189615183907) 250000000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (292847287211) 500000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (437829010859) 500000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (157193) 200000))),
    (.cap (2, 5, 7) false .box, ((mkRat (384922028601) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (35483899529) 50000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (141934747069) 200000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (696836569) 1250000000)))], #[⟨.relation (.fan (0, 2, 8) 9), [63, 43, 19], ⟨areaIndex (0, 2, 9), false, ((mkRat (193003) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [68, 43, 31], ⟨areaIndex (1, 2, 9), false, ((mkRat (359447) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [73, 35, 40], ⟨areaIndex (4, 6, 8), false, ((mkRat (119993) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [73, 43, 53], ⟨areaIndex (2, 4, 9), false, ((mkRat (119993) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 8⟩), [23, 25, 21, 27, 69], ⟨areaIndex (1, 2, 4), true, ((mkRat (7427) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 8⟩), [23, 25, 21, 27, 66], ⟨areaIndex (1, 5, 8), true, ((mkRat (5827) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 8⟩), [35, 6, 40, 5, 73], ⟨areaIndex (0, 2, 6), true, ((mkRat (24451) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 8, 9⟩), [43, 84, 41, 6, 78], ⟨areaIndex (2, 6, 8), true, ((mkRat (98329) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 5, 8⟩), [37, 21, 39, 82, 68], ⟨areaIndex (2, 4, 5), true, ((mkRat (81231) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 8⟩), [35, 23, 85, 82, 73], ⟨areaIndex (1, 2, 6), true, ((mkRat (12123) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 6, 8, 9⟩), [43, 87, 41, 23, 79], ⟨areaIndex (2, 6, 8), true, ((mkRat (4093) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 7, 8, 9⟩), [42, 24, 43, 22, 68], ⟨areaIndex (2, 7, 9), true, ((mkRat (99999) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 5, 7, 8⟩), [34, 39, 32, 42, 74], ⟨areaIndex (2, 3, 8), true, ((mkRat (117541) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 5, 6, 8⟩), [86, 88, 35, 39, 73], ⟨areaIndex (2, 5, 6), true, ((mkRat (103269) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 7, 9⟩), [36, 41, 35, 89, 81], ⟨areaIndex (2, 6, 7), true, ((mkRat (123077) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 8, 9⟩), [37, 41, 35, 43, 81], ⟨areaIndex (2, 6, 8), true, ((mkRat (15249) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 7, 8, 9⟩), [36, 43, 38, 42, 73], ⟨areaIndex (2, 7, 9), true, ((mkRat (115131) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [44, 1, 27, 7, 65], ⟨areaIndex (1, 3, 4), true, ((mkRat (33219) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 8⟩), [37, 25, 86, 27, 77], ⟨areaIndex (1, 2, 4), true, ((mkRat (142879) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [36, 27, 52, 96, 73], ⟨areaIndex (1, 4, 7), true, ((mkRat (6189) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 6, 7, 8⟩), [37, 51, 35, 52, 72], ⟨areaIndex (4, 6, 8), true, ((mkRat (230997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 4, 8⟩), [86, 13, 39, 11, 77], ⟨areaIndex (0, 2, 5), true, ((mkRat (142879) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 2, 4⟩), [37, 4, 27, 6, 68], ⟨areaIndex (0, 4, 8), true, ((mkRat (41973) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 5⟩), [37, 83, 39, 27, 68], ⟨areaIndex (4, 5, 8), true, ((mkRat (183049) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 4, 7⟩), [90, 52, 37, 48, 76], ⟨areaIndex (2, 7, 8), true, ((mkRat (106349) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [20, 11, 32, 1, 21, 7, 61], ⟨areaIndex (1, 3, 5), true, ((mkRat (17439) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 8), [21, 100, 39, 1, 23, 11, 61], ⟨areaIndex (1, 5, 8), true, ((mkRat (83669) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 6 9), [87, 18, 41, 3, 24, 15, 62], ⟨areaIndex (1, 6, 9), true, ((mkRat (7363) 62500))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 8), [35, 17, 93, 12, 37, 15, 80], ⟨areaIndex (0, 2, 7), true, ((mkRat (9123) 31250))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [35, 18, 41, 12, 38, 15, 62], ⟨areaIndex (4, 6, 9), true, ((mkRat (11737) 100000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 4 7), [36, 2, 12, 21, 106, 25, 61], ⟨areaIndex (1, 5, 7), true, ((mkRat (163081) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [8, 35, 46, 5, 9, 86, 70], ⟨areaIndex (0, 5, 6), true, ((mkRat (95723) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 5 6), [103, 92, 46, 22, 29, 34, 74], ⟨areaIndex (1, 3, 6), true, ((mkRat (1834) 15625))⟩⟩,
    ⟨.relation (.six 2 8 1 4 5 7), [25, 102, 108, 37, 97, 39, 68], ⟨areaIndex (4, 5, 7), true, ((mkRat (52987) 250000))⟩⟩,
    ⟨.relation (.six 3 6 2 4 5 7), [86, 47, 111, 33, 36, 46, 74], ⟨areaIndex (3, 4, 6), true, ((mkRat (129067) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 1 2 5 8), [21, 98, 39, 26, 104, 35, 68], ⟨areaIndex (4, 5, 6), true, ((mkRat (14033) 125000))⟩⟩,
    ⟨.relation (.six 4 8 1 2 7 9), [94, 27, 30, 37, 24, 52, 67], ⟨areaIndex (4, 8, 9), true, ((mkRat (107373) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 5 8), [21, 114, 39, 28, 104, 38, 68], ⟨areaIndex (4, 5, 9), true, ((mkRat (66977) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [96, 57, 37, 30, 27, 94, 68], ⟨areaIndex (4, 7, 9), true, ((mkRat (48921) 500000))⟩⟩,
    ⟨.relation (.six 7 9 2 4 6 8), [35, 57, 93, 116, 37, 56, 80], ⟨areaIndex (2, 7, 9), true, ((mkRat (70943) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [86, 99, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (398341) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [46, 9, 109], ⟨areaIndex (0, 3, 5), true, ((mkRat (281723) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [113, 11, 109], ⟨areaIndex (0, 4, 6), true, ((mkRat (300987) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [101, 11, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (369049) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [115, 11, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (159977) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [41, 87, 105], ⟨areaIndex (1, 2, 9), true, ((mkRat (19237) 62500))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [30, 105, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (4747) 15625))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [33, 35, 112], ⟨areaIndex (2, 3, 4), true, ((mkRat (315067) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [35, 41, 107], ⟨areaIndex (2, 4, 9), true, ((mkRat (30337) 100000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 9)), [91, 41, 54], ⟨areaIndex (2, 5, 9), true, ((mkRat (289269) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [45, 49, 116], ⟨areaIndex (3, 4, 7), true, ((mkRat (141921) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [58, 21, 99, 2, 7, 95, 125], ⟨areaIndex (3, 4, 5), true, ((mkRat (56361) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [58, 21, 99, 2, 120, 26, 35], ⟨areaIndex (4, 5, 6), true, ((mkRat (14217) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [58, 21, 99, 2, 122, 28, 126], ⟨areaIndex (4, 5, 9), true, ((mkRat (136601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 5, 8, true⟩, [78, 41, 16, 84, 13, 39, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (165399) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [64, 129, 11, 119, 64], ⟨areaIndex (0, 3, 5), false, ((mkRat (336143) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 2, 8, true⟩, [64, 129, 11, 119, 63, 90, 73], ⟨areaIndex (2, 5, 8), false, ((mkRat (808127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [133, 46, 109, 9, 7, 129], ⟨areaIndex (3, 4, 6), true, ((mkRat (76401) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 4, 8, true⟩, [67, 92, 124, 87, 27, 37, 52], ⟨areaIndex (4, 6, 8), true, ((mkRat (143367) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [67, 117, 30, 123, 27, 37, 52], ⟨areaIndex (4, 8, 9), true, ((mkRat (9519) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [71, 46, 91, 33, 96, 95, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (2159) 20000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 9, true⟩, [71, 46, 91, 33, 126, 45, 131], ⟨areaIndex (4, 6, 9), true, ((mkRat (66663) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 5, false⟩, [73, 136, 93, 35, 21, 25, 104], ⟨areaIndex (1, 5, 6), true, ((mkRat (25449) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 2, 5, true⟩, [73, 136, 93, 35, 86, 39], ⟨areaIndex (2, 5, 6), true, ((mkRat (53667) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 4, 7, false⟩, [73, 136, 93, 35, 72, 52], ⟨areaIndex (4, 6, 7), false, ((mkRat (78141) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 1, 5, false⟩, [73, 137, 43, 126, 21, 25, 104], ⟨areaIndex (1, 5, 9), true, ((mkRat (121693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 2, 4, false⟩, [73, 137, 43, 126, 73], ⟨areaIndex (2, 4, 9), false, ((mkRat (540661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [73, 137, 43, 126, 34, 128, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (115581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 7, false⟩, [144, 139, 41, 35, 36, 117], ⟨areaIndex (2, 6, 7), true, ((mkRat (71891) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 8, false⟩, [144, 139, 41, 35, 37, 43], ⟨areaIndex (2, 6, 8), true, ((mkRat (135373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 5), 9, 1, 4, true⟩, [134, 55, 43, 127, 96, 25, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (4937) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [75, 116, 145, 45, 110, 138, 124], ⟨areaIndex (1, 6, 9), true, ((mkRat (26983) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [76, 137, 50, 45, 46, 130, 132], ⟨areaIndex (5, 6, 9), true, ((mkRat (26301) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [142, 56, 116, 139, 125, 33, 34], ⟨areaIndex (2, 3, 9), true, ((mkRat (31509) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [64, 135, 9], ⟨areaIndex (0, 4, 6), false, ((mkRat (23279) 31250))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [33, 35, 135], ⟨areaIndex (2, 3, 4), true, ((mkRat (169401) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [33, 141, 46], ⟨areaIndex (2, 3, 5), true, ((mkRat (146667) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [73, 35, 147], ⟨areaIndex (4, 6, 8), false, ((mkRat (69699) 125000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [35, 41, 139], ⟨areaIndex (2, 4, 9), true, ((mkRat (159663) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [45, 50, 137], ⟨areaIndex (3, 4, 8), true, ((mkRat (5286) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 5, 8⟩), [37, 21, 39, 96, 68], ⟨areaIndex (2, 4, 5), true, ((mkRat (36181) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 8⟩), [35, 23, 147, 96, 73], ⟨areaIndex (1, 2, 6), true, ((mkRat (106727) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 5, 7, 8⟩), [34, 39, 154, 102, 74], ⟨areaIndex (2, 3, 8), true, ((mkRat (124359) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 5, 6, 8⟩), [158, 147, 35, 39, 73], ⟨areaIndex (2, 5, 6), true, ((mkRat (28319) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [157, 1, 27, 7, 65], ⟨areaIndex (1, 3, 4), true, ((mkRat (873) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 8⟩), [37, 25, 158, 27, 77], ⟨areaIndex (1, 2, 4), true, ((mkRat (36489) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 4, 8⟩), [158, 13, 39, 11, 77], ⟨areaIndex (0, 2, 5), true, ((mkRat (36489) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 5⟩), [37, 104, 39, 27, 68], ⟨areaIndex (4, 5, 8), true, ((mkRat (199663) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 4, 5⟩), [160, 165, 39, 157, 73], ⟨areaIndex (3, 5, 8), true, ((mkRat (33031) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 4, 7⟩), [160, 52, 37, 48, 76], ⟨areaIndex (2, 7, 8), true, ((mkRat (53621) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 8), [21, 121, 39, 1, 23, 11, 61], ⟨areaIndex (1, 5, 8), true, ((mkRat (170567) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [46, 1, 140, 7, 110, 11, 152], ⟨areaIndex (1, 3, 5), true, ((mkRat (146401) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [119, 35, 46, 118, 9, 158, 70], ⟨areaIndex (0, 5, 6), true, ((mkRat (105569) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 5 6), [169, 146, 46, 22, 140, 34, 74], ⟨areaIndex (1, 3, 6), true, ((mkRat (61739) 500000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [163, 50, 27, 151, 23, 45, 73], ⟨areaIndex (1, 3, 9), true, ((mkRat (114301) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 1 2 5 8), [21, 136, 39, 138, 168, 35, 68], ⟨areaIndex (4, 5, 6), true, ((mkRat (12979) 100000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 5 8), [21, 137, 39, 148, 168, 156, 68], ⟨areaIndex (4, 5, 9), true, ((mkRat (151571) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [163, 57, 37, 30, 27, 117, 68], ⟨areaIndex (4, 7, 9), true, ((mkRat (25227) 250000))⟩⟩,
    ⟨.relation (.six 7 9 2 4 6 8), [35, 57, 147, 175, 37, 56, 155], ⟨areaIndex (2, 7, 9), true, ((mkRat (155761) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [171, 9, 59], ⟨areaIndex (0, 1, 6), false, ((mkRat (94649) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [158, 164, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (419861) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [46, 9, 170], ⟨areaIndex (0, 3, 5), true, ((mkRat (291569) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [165, 11, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (385663) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [41, 159, 149], ⟨areaIndex (1, 2, 9), true, ((mkRat (167321) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [33, 161, 46], ⟨areaIndex (2, 3, 5), true, ((mkRat (74819) 250000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 9)), [161, 41, 150], ⟨areaIndex (2, 5, 9), true, ((mkRat (7787) 25000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [45, 145, 175], ⟨areaIndex (3, 4, 7), true, ((mkRat (309489) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [177, 140, 170, 2, 7, 162, 135], ⟨areaIndex (3, 4, 5), true, ((mkRat (48141) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [64, 185, 11, 179, 64], ⟨areaIndex (0, 3, 5), false, ((mkRat (26281) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 2, 8, true⟩, [64, 185, 11, 179, 63, 160, 73], ⟨areaIndex (2, 5, 8), false, ((mkRat (805777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [186, 46, 170, 9, 7, 185], ⟨areaIndex (3, 4, 6), true, ((mkRat (9907) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [71, 46, 161, 33, 163, 162, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (27609) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [71, 46, 161, 33, 181, 172, 143], ⟨areaIndex (1, 6, 9), true, ((mkRat (150461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [71, 46, 161, 33, 37, 157, 165], ⟨areaIndex (4, 6, 8), true, ((mkRat (30497) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 9, true⟩, [71, 46, 161, 33, 156, 45, 174], ⟨areaIndex (4, 6, 9), true, ((mkRat (138237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 5, 8, true⟩, [71, 46, 161, 33, 39, 166], ⟨areaIndex (5, 6, 8), true, ((mkRat (544) 3125))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 2, false⟩, [73, 191, 147, 35, 163, 23], ⟨areaIndex (1, 2, 6), true, ((mkRat (107257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 5, false⟩, [73, 191, 147, 35, 21, 25, 168], ⟨areaIndex (1, 5, 6), true, ((mkRat (51089) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 4, 7, false⟩, [73, 191, 147, 35, 72, 52], ⟨areaIndex (4, 6, 7), false, ((mkRat (30511) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 1, 5, false⟩, [73, 137, 43, 156, 21, 25, 168], ⟨areaIndex (1, 5, 9), true, ((mkRat (62257) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [73, 137, 43, 156, 34, 184, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (14827) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 7, false⟩, [144, 192, 41, 35, 36, 176], ⟨areaIndex (2, 6, 7), true, ((mkRat (18271) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 5), 9, 1, 4, true⟩, [187, 55, 43, 183, 163, 25, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (99111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [76, 137, 50, 45, 46, 173, 193], ⟨areaIndex (5, 6, 9), true, ((mkRat (54223) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [196, 56, 175, 192, 153, 33, 34], ⟨areaIndex (2, 3, 9), true, ((mkRat (130461) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [64, 188, 9], ⟨areaIndex (0, 4, 6), false, ((mkRat (369609) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [41, 194, 190], ⟨areaIndex (1, 2, 9), true, ((mkRat (175359) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [30, 190, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (336461) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [33, 35, 188], ⟨areaIndex (2, 3, 4), true, ((mkRat (5383) 15625))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [35, 41, 192], ⟨areaIndex (2, 4, 9), true, ((mkRat (324237) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 5, 8⟩), [37, 21, 39, 163, 68], ⟨areaIndex (2, 4, 5), true, ((mkRat (36653) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 5, 7, 8⟩), [34, 39, 182, 167, 74], ⟨areaIndex (2, 3, 8), true, ((mkRat (125527) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 5, 6, 8⟩), [208, 147, 35, 39, 73], ⟨areaIndex (2, 5, 6), true, ((mkRat (113683) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 8⟩), [37, 25, 208, 27, 77], ⟨areaIndex (1, 2, 4), true, ((mkRat (2927) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 4, 8⟩), [208, 13, 39, 11, 77], ⟨areaIndex (0, 2, 5), true, ((mkRat (2927) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 5⟩), [37, 168, 39, 27, 68], ⟨areaIndex (4, 5, 8), true, ((mkRat (10107) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 4, 5⟩), [209, 213, 39, 157, 73], ⟨areaIndex (3, 5, 8), true, ((mkRat (331003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 4, 7⟩), [209, 52, 37, 48, 76], ⟨areaIndex (2, 7, 8), true, ((mkRat (21479) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 8), [21, 180, 39, 1, 23, 11, 61], ⟨areaIndex (1, 5, 8), true, ((mkRat (8609) 50000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [46, 1, 195, 7, 171, 11, 203], ⟨areaIndex (1, 3, 5), true, ((mkRat (74377) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [179, 35, 46, 178, 9, 208, 70], ⟨areaIndex (0, 5, 6), true, ((mkRat (13713) 125000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 5 6), [217, 199, 46, 22, 195, 34, 74], ⟨areaIndex (1, 3, 6), true, ((mkRat (15553) 125000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [211, 50, 27, 202, 23, 45, 73], ⟨areaIndex (1, 3, 9), true, ((mkRat (14359) 125000))⟩⟩,
    ⟨.relation (.six 4 6 1 2 5 8), [21, 191, 39, 189, 216, 35, 68], ⟨areaIndex (4, 5, 6), true, ((mkRat (16717) 125000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 5 8), [21, 137, 39, 200, 216, 207, 68], ⟨areaIndex (4, 5, 9), true, ((mkRat (153359) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [211, 57, 37, 30, 27, 176, 68], ⟨areaIndex (4, 7, 9), true, ((mkRat (51187) 500000))⟩⟩,
    ⟨.relation (.six 7 9 2 4 6 8), [35, 57, 147, 223, 37, 56, 155], ⟨areaIndex (2, 7, 9), true, ((mkRat (156117) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [219, 9, 59], ⟨areaIndex (0, 1, 6), false, ((mkRat (378123) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [208, 212, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (84523) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [46, 9, 218], ⟨areaIndex (0, 3, 5), true, ((mkRat (36963) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [221, 11, 218], ⟨areaIndex (0, 4, 6), true, ((mkRat (8411) 25000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [213, 11, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (19407) 50000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [33, 210, 46], ⟨areaIndex (2, 3, 5), true, ((mkRat (299683) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 9)), [210, 41, 201], ⟨areaIndex (2, 5, 9), true, ((mkRat (315129) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [45, 198, 223], ⟨areaIndex (3, 4, 7), true, ((mkRat (31399) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [225, 195, 218, 2, 7, 162, 188], ⟨areaIndex (3, 4, 5), true, ((mkRat (241907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [64, 233, 11, 227, 64], ⟨areaIndex (0, 3, 5), false, ((mkRat (655823) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 2, 8, true⟩, [64, 233, 11, 227, 63, 209, 73], ⟨areaIndex (2, 5, 8), false, ((mkRat (804949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [64, 188, 228, 9, 59, 60], ⟨areaIndex (0, 1, 6), false, ((mkRat (15081) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [234, 46, 218, 9, 7, 233], ⟨areaIndex (3, 4, 6), true, ((mkRat (158973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 4, 8, true⟩, [67, 199, 205, 194, 27, 37, 52], ⟨areaIndex (4, 6, 8), true, ((mkRat (307557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [71, 46, 210, 33, 211, 162, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (110531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [71, 46, 210, 33, 204, 220, 197], ⟨areaIndex (1, 6, 9), true, ((mkRat (38463) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 9, true⟩, [71, 46, 210, 33, 207, 45, 222], ⟨areaIndex (4, 6, 9), true, ((mkRat (139301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 5, 8, true⟩, [71, 46, 210, 33, 39, 214], ⟨areaIndex (5, 6, 8), true, ((mkRat (43611) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 2, false⟩, [73, 238, 147, 35, 211, 23], ⟨areaIndex (1, 2, 6), true, ((mkRat (4293) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 5, false⟩, [73, 238, 147, 35, 21, 25, 216], ⟨areaIndex (1, 5, 6), true, ((mkRat (102369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 1, 5, false⟩, [73, 137, 43, 207, 21, 25, 216], ⟨areaIndex (1, 5, 9), true, ((mkRat (3927) 31250))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [73, 137, 43, 207, 34, 232, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (29787) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 7, false⟩, [144, 241, 41, 35, 36, 224], ⟨areaIndex (2, 6, 7), true, ((mkRat (14623) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 5), 9, 1, 4, true⟩, [235, 55, 43, 231, 211, 25, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (99163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [76, 137, 50, 45, 46, 221, 242], ⟨areaIndex (5, 6, 9), true, ((mkRat (109011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [196, 56, 223, 241, 206, 33, 34], ⟨areaIndex (2, 3, 9), true, ((mkRat (131331) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [64, 237, 9], ⟨areaIndex (0, 4, 6), false, ((mkRat (738757) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [41, 243, 240], ⟨areaIndex (1, 2, 9), true, ((mkRat (354177) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [30, 240, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (84963) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [33, 35, 237], ⟨areaIndex (2, 3, 4), true, ((mkRat (344973) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [35, 41, 241], ⟨areaIndex (2, 4, 9), true, ((mkRat (325301) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 5, 8⟩), [37, 21, 39, 211, 68], ⟨areaIndex (2, 4, 5), true, ((mkRat (183567) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 5, 7, 8⟩), [34, 39, 230, 215, 74], ⟨areaIndex (2, 3, 8), true, ((mkRat (31411) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 5, 6, 8⟩), [256, 147, 35, 39, 73], ⟨areaIndex (2, 5, 6), true, ((mkRat (22747) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 8⟩), [37, 25, 256, 27, 77], ⟨areaIndex (1, 2, 4), true, ((mkRat (183) 1250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [36, 27, 52, 259, 73], ⟨areaIndex (1, 4, 7), true, ((mkRat (99441) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 4, 8⟩), [256, 13, 39, 11, 77], ⟨areaIndex (0, 2, 5), true, ((mkRat (183) 1250))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 5⟩), [37, 216, 39, 27, 68], ⟨areaIndex (4, 5, 8), true, ((mkRat (203377) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 4, 5⟩), [257, 262, 39, 157, 73], ⟨areaIndex (3, 5, 8), true, ((mkRat (331231) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 4, 7⟩), [257, 52, 37, 48, 76], ⟨areaIndex (2, 7, 8), true, ((mkRat (107411) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 8), [21, 229, 39, 1, 23, 11, 61], ⟨areaIndex (1, 5, 8), true, ((mkRat (8621) 50000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [46, 1, 244, 7, 219, 11, 251], ⟨areaIndex (1, 3, 5), true, ((mkRat (149193) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [227, 35, 46, 226, 9, 256, 70], ⟨areaIndex (0, 5, 6), true, ((mkRat (55293) 500000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 5 6), [266, 247, 46, 22, 244, 34, 74], ⟨areaIndex (1, 3, 6), true, ((mkRat (124543) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [259, 50, 27, 250, 23, 45, 73], ⟨areaIndex (1, 3, 9), true, ((mkRat (5749) 50000))⟩⟩,
    ⟨.relation (.six 4 6 1 2 5 8), [21, 238, 39, 239, 265, 35, 68], ⟨areaIndex (4, 5, 6), true, ((mkRat (1341) 10000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 5 8), [21, 137, 39, 248, 265, 255, 68], ⟨areaIndex (4, 5, 9), true, ((mkRat (19211) 125000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [259, 57, 37, 30, 27, 224, 68], ⟨areaIndex (4, 7, 9), true, ((mkRat (6401) 62500))⟩⟩,
    ⟨.relation (.six 7 9 2 4 6 8), [35, 57, 147, 272, 37, 56, 155], ⟨areaIndex (2, 7, 9), true, ((mkRat (156127) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [256, 261, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (422967) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [46, 9, 267], ⟨areaIndex (0, 3, 5), true, ((mkRat (148293) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [270, 11, 267], ⟨areaIndex (0, 4, 6), true, ((mkRat (168843) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [262, 11, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (389377) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [33, 258, 46], ⟨areaIndex (2, 3, 5), true, ((mkRat (59947) 200000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 9)), [258, 41, 249], ⟨areaIndex (2, 5, 9), true, ((mkRat (157873) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [45, 246, 272], ⟨areaIndex (3, 4, 7), true, ((mkRat (78641) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [236, 244, 267, 2, 7, 162, 237], ⟨areaIndex (3, 4, 5), true, ((mkRat (242449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [64, 281, 11, 275, 64], ⟨areaIndex (0, 3, 5), false, ((mkRat (655281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 2, 8, true⟩, [64, 281, 11, 275, 63, 257, 73], ⟨areaIndex (2, 5, 8), false, ((mkRat (160957) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [64, 237, 276, 9, 59, 60], ⟨areaIndex (0, 1, 6), false, ((mkRat (753597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [282, 46, 267, 9, 7, 281], ⟨areaIndex (3, 4, 6), true, ((mkRat (159181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 4, 8, true⟩, [67, 247, 253, 243, 27, 37, 52], ⟨areaIndex (4, 6, 8), true, ((mkRat (309719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [71, 46, 258, 33, 259, 162, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (110543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [71, 46, 258, 33, 252, 269, 245], ⟨areaIndex (1, 6, 9), true, ((mkRat (154657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 9, true⟩, [71, 46, 258, 33, 255, 45, 271], ⟨areaIndex (4, 6, 9), true, ((mkRat (69761) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 5, 8, true⟩, [71, 46, 258, 33, 39, 263], ⟨areaIndex (5, 6, 8), true, ((mkRat (87259) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 0, 2, false⟩, [73, 286, 147, 35, 274, 6], ⟨areaIndex (0, 2, 6), true, ((mkRat (154969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 2, false⟩, [73, 286, 147, 35, 259, 23], ⟨areaIndex (1, 2, 6), true, ((mkRat (107333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 5, false⟩, [73, 286, 147, 35, 21, 25, 265], ⟨areaIndex (1, 5, 6), true, ((mkRat (102397) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 1, 5, false⟩, [73, 137, 43, 255, 21, 25, 265], ⟨areaIndex (1, 5, 9), true, ((mkRat (12587) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [73, 137, 43, 255, 34, 280, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (7451) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 7, false⟩, [144, 289, 41, 35, 36, 273], ⟨areaIndex (2, 6, 7), true, ((mkRat (146231) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 5), 9, 1, 4, true⟩, [283, 55, 43, 279, 259, 25, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (9917) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [76, 137, 50, 45, 46, 270, 290], ⟨areaIndex (5, 6, 9), true, ((mkRat (27267) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [196, 56, 272, 289, 254, 33, 34], ⟨areaIndex (2, 3, 9), true, ((mkRat (131401) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [64, 285, 9], ⟨areaIndex (0, 4, 6), false, ((mkRat (738549) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [41, 292, 288], ⟨areaIndex (1, 2, 9), true, ((mkRat (35499) 100000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [30, 288, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (340657) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [33, 35, 285], ⟨areaIndex (2, 3, 4), true, ((mkRat (345181) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [35, 41, 289], ⟨areaIndex (2, 4, 9), true, ((mkRat (162761) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 5, 8⟩), [37, 21, 39, 259, 68], ⟨areaIndex (2, 4, 5), true, ((mkRat (36721) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 5, 7, 8⟩), [34, 39, 278, 264, 74], ⟨areaIndex (2, 3, 8), true, ((mkRat (125657) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 5, 6, 8⟩), [305, 147, 35, 39, 73], ⟨areaIndex (2, 5, 6), true, ((mkRat (113741) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 8⟩), [37, 25, 305, 27, 77], ⟨areaIndex (1, 2, 4), true, ((mkRat (73203) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 4, 8⟩), [305, 13, 39, 11, 77], ⟨areaIndex (0, 2, 5), true, ((mkRat (73203) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 5⟩), [37, 265, 39, 27, 68], ⟨areaIndex (4, 5, 8), true, ((mkRat (203561) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 4, 7⟩), [306, 52, 37, 48, 76], ⟨areaIndex (2, 7, 8), true, ((mkRat (26853) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 8), [21, 277, 39, 1, 23, 11, 61], ⟨areaIndex (1, 5, 8), true, ((mkRat (8627) 50000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [46, 1, 293, 7, 268, 11, 300], ⟨areaIndex (1, 3, 5), true, ((mkRat (37321) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [275, 35, 46, 274, 9, 305, 70], ⟨areaIndex (0, 5, 6), true, ((mkRat (55371) 500000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 5 6), [313, 296, 46, 22, 293, 34, 74], ⟨areaIndex (1, 3, 6), true, ((mkRat (31141) 250000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [308, 50, 27, 299, 23, 45, 73], ⟨areaIndex (1, 3, 9), true, ((mkRat (114989) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 1 2 5 8), [21, 286, 39, 287, 312, 35, 68], ⟨areaIndex (4, 5, 6), true, ((mkRat (134343) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 5 8), [21, 137, 39, 297, 312, 304, 68], ⟨areaIndex (4, 5, 9), true, ((mkRat (153779) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [308, 57, 37, 30, 27, 273, 68], ⟨areaIndex (4, 7, 9), true, ((mkRat (51209) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [305, 309, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (423011) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [46, 9, 314], ⟨areaIndex (0, 3, 5), true, ((mkRat (148371) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [317, 11, 314], ⟨areaIndex (0, 4, 6), true, ((mkRat (67617) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [310, 11, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (389561) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [33, 307, 46], ⟨areaIndex (2, 3, 5), true, ((mkRat (299741) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 9)), [307, 41, 298], ⟨areaIndex (2, 5, 9), true, ((mkRat (315809) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [45, 295, 319], ⟨areaIndex (3, 4, 7), true, ((mkRat (157317) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [284, 293, 314, 2, 7, 162, 285], ⟨areaIndex (3, 4, 5), true, ((mkRat (242563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [78, 41, 16, 291, 10, 306, 50], ⟨areaIndex (3, 6, 8), true, ((mkRat (169333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [64, 327, 11, 321, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (93001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [64, 327, 11, 321, 64], ⟨areaIndex (0, 3, 5), false, ((mkRat (655167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 2, 8, true⟩, [64, 327, 11, 321, 63, 306, 73], ⟨areaIndex (2, 5, 8), false, ((mkRat (804757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [64, 285, 322, 9, 59, 60], ⟨areaIndex (0, 1, 6), false, ((mkRat (753393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [330, 46, 314, 9, 7, 327], ⟨areaIndex (3, 4, 6), true, ((mkRat (6369) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 4, 8, true⟩, [67, 296, 302, 292, 27, 37, 52], ⟨areaIndex (4, 6, 8), true, ((mkRat (38779) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [71, 46, 307, 33, 308, 162, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (22109) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [71, 46, 307, 33, 301, 316, 294], ⟨areaIndex (1, 6, 9), true, ((mkRat (6193) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 9, true⟩, [71, 46, 307, 33, 304, 45, 318], ⟨areaIndex (4, 6, 9), true, ((mkRat (34893) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 2, false⟩, [73, 334, 147, 35, 308, 23], ⟨areaIndex (1, 2, 6), true, ((mkRat (53667) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 5, false⟩, [73, 334, 147, 35, 21, 25, 312], ⟨areaIndex (1, 5, 6), true, ((mkRat (102411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 1, 5, false⟩, [73, 137, 43, 304, 21, 25, 312], ⟨areaIndex (1, 5, 9), true, ((mkRat (62971) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [73, 137, 43, 304, 34, 326, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (4769) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 5), 9, 1, 4, true⟩, [331, 55, 43, 325, 308, 25, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (99171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [196, 56, 319, 337, 303, 33, 34], ⟨areaIndex (2, 3, 9), true, ((mkRat (131433) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [64, 333, 9], ⟨areaIndex (0, 4, 6), false, ((mkRat (147701) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [41, 338, 336], ⟨areaIndex (1, 2, 9), true, ((mkRat (355159) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [30, 336, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (13633) 40000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [33, 35, 333], ⟨areaIndex (2, 3, 4), true, ((mkRat (13809) 40000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [35, 41, 337], ⟨areaIndex (2, 4, 9), true, ((mkRat (81393) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [45, 341, 319], ⟨areaIndex (3, 4, 7), true, ((mkRat (314643) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 5, 8⟩), [37, 21, 39, 308, 68], ⟨areaIndex (2, 4, 5), true, ((mkRat (18361) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 5, 7, 8⟩), [34, 39, 324, 311, 74], ⟨areaIndex (2, 3, 8), true, ((mkRat (62829) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 5, 6, 8⟩), [350, 147, 35, 39, 73], ⟨areaIndex (2, 5, 6), true, ((mkRat (56871) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 8⟩), [37, 25, 350, 27, 77], ⟨areaIndex (1, 2, 4), true, ((mkRat (146407) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 4, 8⟩), [350, 13, 39, 11, 77], ⟨areaIndex (0, 2, 5), true, ((mkRat (146407) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 5⟩), [37, 312, 39, 27, 68], ⟨areaIndex (4, 5, 8), true, ((mkRat (203653) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 4, 7⟩), [351, 52, 37, 48, 76], ⟨areaIndex (2, 7, 8), true, ((mkRat (107413) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [46, 1, 339, 7, 315, 11, 344], ⟨areaIndex (1, 3, 5), true, ((mkRat (2333) 15625))⟩⟩,
    ⟨.relation (.six 1 5 0 2 4 8), [37, 329, 323, 21, 6, 25, 61], ⟨areaIndex (1, 5, 8), true, ((mkRat (172559) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [321, 35, 46, 320, 9, 350, 70], ⟨areaIndex (0, 5, 6), true, ((mkRat (110767) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 5 6), [357, 296, 46, 22, 339, 34, 74], ⟨areaIndex (1, 3, 6), true, ((mkRat (124571) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [353, 50, 27, 343, 23, 45, 73], ⟨areaIndex (1, 3, 9), true, ((mkRat (114993) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 1 2 5 8), [21, 334, 39, 335, 358, 35, 68], ⟨areaIndex (4, 5, 6), true, ((mkRat (84) 625))⟩⟩,
    ⟨.relation (.six 4 9 1 2 5 8), [21, 137, 39, 342, 358, 348, 68], ⟨areaIndex (4, 5, 9), true, ((mkRat (38449) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [350, 354, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (423017) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [46, 9, 359], ⟨areaIndex (0, 3, 5), true, ((mkRat (296767) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [362, 11, 359], ⟨areaIndex (0, 4, 6), true, ((mkRat (338167) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [355, 11, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (389653) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [33, 352, 46], ⟨areaIndex (2, 3, 5), true, ((mkRat (149871) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [332, 339, 359, 329, 7, 162, 333], ⟨areaIndex (3, 4, 5), true, ((mkRat (242611) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [64, 369, 11, 365, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (93003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [64, 369, 11, 365, 64], ⟨areaIndex (0, 3, 5), false, ((mkRat (655119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [64, 333, 366, 9, 59, 60], ⟨areaIndex (0, 1, 6), false, ((mkRat (753349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [371, 46, 359, 9, 7, 369], ⟨areaIndex (3, 4, 6), true, ((mkRat (159243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 4, 8, true⟩, [67, 296, 346, 338, 27, 37, 52], ⟨areaIndex (4, 6, 8), true, ((mkRat (15517) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [71, 46, 352, 33, 345, 361, 340], ⟨areaIndex (1, 6, 9), true, ((mkRat (77433) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 9, true⟩, [71, 46, 352, 33, 348, 45, 363], ⟨areaIndex (4, 6, 9), true, ((mkRat (69791) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 0, 2, false⟩, [73, 374, 147, 35, 364, 6], ⟨areaIndex (0, 2, 6), true, ((mkRat (154977) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 2, false⟩, [73, 374, 147, 35, 353, 23], ⟨areaIndex (1, 2, 6), true, ((mkRat (21467) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 5, false⟩, [73, 374, 147, 35, 21, 25, 358], ⟨areaIndex (1, 5, 6), true, ((mkRat (102413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 1, 5, false⟩, [73, 137, 43, 348, 21, 25, 358], ⟨areaIndex (1, 5, 9), true, ((mkRat (25191) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [73, 137, 43, 348, 34, 349, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (59613) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [144, 376, 41, 35, 34, 349, 381], ⟨areaIndex (3, 6, 7), true, ((mkRat (33909) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [196, 56, 319, 376, 347, 33, 34], ⟨areaIndex (2, 3, 9), true, ((mkRat (1643) 12500))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [296, 377, 15], ⟨areaIndex (0, 2, 7), true, ((mkRat (12319) 31250))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [64, 373, 9], ⟨areaIndex (0, 4, 6), false, ((mkRat (738487) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [41, 378, 375], ⟨areaIndex (1, 2, 9), true, ((mkRat (355201) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [30, 375, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (170433) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [35, 41, 376], ⟨areaIndex (2, 4, 9), true, ((mkRat (162791) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 5, 7, 8⟩), [34, 39, 368, 356, 74], ⟨areaIndex (2, 3, 8), true, ((mkRat (125659) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 5⟩), [37, 358, 39, 27, 68], ⟨areaIndex (4, 5, 8), true, ((mkRat (50917) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 4, 5⟩), [389, 390, 39, 157, 73], ⟨areaIndex (3, 5, 8), true, ((mkRat (331281) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [46, 1, 379, 7, 360, 11, 385], ⟨areaIndex (1, 3, 5), true, ((mkRat (149319) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 4 8), [37, 370, 367, 21, 6, 25, 61], ⟨areaIndex (1, 5, 8), true, ((mkRat (172569) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [365, 35, 46, 364, 9, 350, 70], ⟨areaIndex (0, 5, 6), true, ((mkRat (110771) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 5 6), [392, 296, 46, 22, 379, 34, 74], ⟨areaIndex (1, 3, 6), true, ((mkRat (31143) 250000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [353, 50, 27, 383, 23, 45, 73], ⟨areaIndex (1, 3, 9), true, ((mkRat (57497) 500000))⟩⟩,
    ⟨.relation (.six 4 6 1 2 5 8), [21, 374, 39, 335, 393, 35, 68], ⟨areaIndex (4, 5, 6), true, ((mkRat (33603) 250000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 5 8), [21, 137, 39, 342, 393, 388, 68], ⟨areaIndex (4, 5, 9), true, ((mkRat (153801) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [46, 9, 394], ⟨areaIndex (0, 3, 5), true, ((mkRat (296771) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [397, 11, 394], ⟨areaIndex (0, 4, 6), true, ((mkRat (338183) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [390, 11, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (97417) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [372, 379, 394, 370, 7, 162, 373], ⟨areaIndex (3, 4, 5), true, ((mkRat (242621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [64, 402, 11, 399, 64], ⟨areaIndex (0, 3, 5), false, ((mkRat (655109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [64, 373, 400, 9, 59, 60], ⟨areaIndex (0, 1, 6), false, ((mkRat (188333) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [403, 46, 394, 9, 7, 402], ⟨areaIndex (3, 4, 6), true, ((mkRat (159247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 4, 8, true⟩, [67, 296, 387, 378, 27, 37, 52], ⟨areaIndex (4, 6, 8), true, ((mkRat (155183) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [71, 46, 352, 33, 386, 396, 380], ⟨areaIndex (1, 6, 9), true, ((mkRat (1239) 8000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 9, true⟩, [71, 46, 352, 33, 388, 45, 398], ⟨areaIndex (4, 6, 9), true, ((mkRat (27917) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 5, 8, true⟩, [71, 46, 352, 33, 39, 391], ⟨areaIndex (5, 6, 8), true, ((mkRat (43633) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 5, false⟩, [73, 406, 147, 35, 21, 25, 393], ⟨areaIndex (1, 5, 6), true, ((mkRat (20483) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 1, 5, false⟩, [73, 137, 43, 388, 21, 25, 393], ⟨areaIndex (1, 5, 9), true, ((mkRat (125961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [76, 137, 50, 45, 46, 397, 409], ⟨areaIndex (5, 6, 9), true, ((mkRat (109111) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [410, 370, 394], ⟨areaIndex (0, 1, 6), true, ((mkRat (306189) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [64, 405, 9], ⟨areaIndex (0, 4, 6), false, ((mkRat (738483) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [41, 378, 407], ⟨areaIndex (1, 2, 9), true, ((mkRat (35521) 100000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [33, 35, 405], ⟨areaIndex (2, 3, 4), true, ((mkRat (345247) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [35, 41, 408], ⟨areaIndex (2, 4, 9), true, ((mkRat (65117) 200000))⟩⟩,
    ⟨.relation (.fan (2, 5, 9) 6), [352, 41, 412], ⟨areaIndex (2, 5, 9), true, ((mkRat (315853) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [46, 1, 410, 7, 395, 11, 414], ⟨areaIndex (1, 3, 5), true, ((mkRat (74661) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 4 8), [37, 370, 401, 21, 6, 25, 61], ⟨areaIndex (1, 5, 8), true, ((mkRat (172571) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 5 6), [419, 296, 46, 22, 410, 34, 74], ⟨areaIndex (1, 3, 6), true, ((mkRat (124573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [404, 410, 394, 370, 7, 162, 405], ⟨areaIndex (3, 4, 5), true, ((mkRat (121313) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [64, 422, 11, 399, 64], ⟨areaIndex (0, 3, 5), false, ((mkRat (10236) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [423, 46, 394, 9, 7, 422], ⟨areaIndex (3, 4, 6), true, ((mkRat (159249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [71, 46, 352, 33, 415, 396, 411], ⟨areaIndex (1, 6, 9), true, ((mkRat (77439) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 1, 5, false⟩, [73, 137, 43, 417, 21, 25, 420], ⟨areaIndex (1, 5, 9), true, ((mkRat (62981) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [196, 56, 319, 408, 416, 33, 34], ⟨areaIndex (2, 3, 9), true, ((mkRat (131443) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [64, 424, 9], ⟨areaIndex (0, 4, 6), false, ((mkRat (738481) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [41, 378, 425], ⟨areaIndex (1, 2, 9), true, ((mkRat (355213) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [46, 1, 410, 7, 421, 11, 428], ⟨areaIndex (1, 3, 5), true, ((mkRat (149323) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [353, 50, 27, 427, 23, 45, 73], ⟨areaIndex (1, 3, 9), true, ((mkRat (22999) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [71, 46, 352, 33, 429, 431, 426], ⟨areaIndex (1, 6, 9), true, ((mkRat (154879) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [30, 432, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (340879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 4, 8, true⟩, [67, 296, 433, 378, 27, 37, 52], ⟨areaIndex (4, 6, 8), true, ((mkRat (155187) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 384 (0, 2, 7) true, [((mkRat (-12319) 31250), []), (1, [1, 9])]⟩,
    ⟨.endpoint 6 (0, 2, 8) true, [((mkRat (-347) 500), []), (1, [1, 11])]⟩,
    ⟨.endpoint 36 (2, 4, 7) false, [((mkRat (-347) 500), []), (-1, [1]), (1, [1, 9]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 37 (2, 4, 8) false, [((mkRat (-347) 500), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 48 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 260 (1, 4, 7) false, [((mkRat (-99441) 1000000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 27 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 21 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 368 (2, 3, 5) true, [((mkRat (-149871) 500000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 377 (0, 2, 6) true, [((mkRat (-154977) 1000000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 382 (3, 6, 7) false, [((mkRat (-33909) 250000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 434 (4, 6, 8) true, [((mkRat (-155187) 500000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 413 (0, 1, 6) false, [((mkRat (-306189) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 381 (3, 7, 9) true, [((mkRat (-59613) 500000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 137 (4, 8, 9) false, [((mkRat (-9519) 62500), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 45 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 399 (0, 3, 5) true, [((mkRat (-296771) 1000000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 11 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 30 (1, 7, 9) false, [((mkRat (-93) 1000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 35 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 147 (2, 6, 8) false, [((mkRat (-135373) 1000000), []), (-1, [1, 7]), (1, [1, 11]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 43 (2, 8, 9) true, [((mkRat (-93) 1000), []), (1, [1, 11]), (-1, [1, 13]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 433 (1, 6, 7) true, [((mkRat (-340879) 1000000), []), (-1, [0, 6]), (1, [0, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 39 (2, 5, 8) false, [((mkRat (-347) 500), []), (-1, [1, 5]), (1, [1, 11]), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 273 (2, 7, 9) true, [((mkRat (-156127) 1000000), []), (1, [1, 9]), (-1, [1, 13]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 430 (1, 3, 5) false, [((mkRat (-149323) 1000000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 328 (3, 6, 8) false, [((mkRat (-169333) 1000000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 417 (2, 4, 9) false, [((mkRat (-65117) 200000), []), (-1, [1]), (1, [1, 13]), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (2, 3, 9, 5) [6] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 12]), (-1, [4, 13]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.relation (.quad (5, 6, 7, 8) [9] false), [((mkRat (-449) 1000), []), (1, [4, 7]), (-1, [4, 11]), (-1, [5, 6]), (1, [5, 10]), (1, [6, 9]), (-1, [7, 8]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    ⟨.endpoint 10 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 34 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 52 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 25 (1, 4, 5) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 46 (3, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    ⟨.endpoint 18 (0, 7, 9) true, [((mkRat (-93) 1000), []), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 296 (2, 6, 7) false, [((mkRat (-146231) 1000000), []), (-1, [1, 7]), (1, [1, 9]), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 352 (2, 5, 6) false, [((mkRat (-56871) 500000), []), (-1, [1, 5]), (1, [1, 7]), (-1, [4, 7]), (1, [5, 6])]⟩,
    ⟨.endpoint 418 (2, 5, 9) false, [((mkRat (-315853) 1000000), []), (-1, [1, 5]), (1, [1, 13]), (-1, [4, 13]), (1, [5, 12])]⟩,
    ⟨.relation (.quad (2, 3, 9, 4) [6] false), [((mkRat (-449) 1000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 9 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 41 (2, 6, 9) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 13]), (-1, [6, 13]), (1, [7, 12])]⟩],
    [⟨0, 1, true, ((mkRat (447109) 1000000))⟩,
    ⟨0, 9, true, ((mkRat (82297) 200000))⟩,
    ⟨1, 1, true, ((mkRat (347) 500))⟩,
    ⟨2, 3, false, ((mkRat (253933) 1000000))⟩,
    ⟨2, 8, true, ((mkRat (5377) 6250))⟩,
    ⟨2, 9, true, ((mkRat (81037) 125000))⟩,
    ⟨3, 3, false, ((mkRat (187473) 1000000))⟩,
    ⟨3, 10, true, ((mkRat (197377) 250000))⟩,
    ⟨3, 11, true, ((mkRat (423169) 500000))⟩,
    ⟨4, 8, true, ((mkRat (903699) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (239691) 250000))⟩,
    ⟨6, 0, false, ((mkRat (56719) 62500))⟩,
    ⟨7, 5, false, ((mkRat (174009) 250000))⟩,
    ⟨8, 2, true, ((mkRat (151341) 1000000))⟩,
    ⟨8, 4, false, ((mkRat (477531) 1000000))⟩,
    ⟨9, 7, true, ((mkRat (161769) 1000000))⟩,
    ⟨10, 6, false, ((mkRat (162857) 200000))⟩,
    ⟨11, 7, false, ((mkRat (121021) 200000))⟩,
    ⟨12, 6, true, ((mkRat (84349) 250000))⟩,
    ⟨13, 12, false, ((mkRat (836753) 1000000))⟩,
    ⟨14, 13, false, ((mkRat (806221) 1000000))⟩,
    ⟨15, 13, true, ((mkRat (407331) 1000000))⟩,
    ⟨16, 5, true, ((mkRat (157523) 500000))⟩,
    ⟨17, 4, true, ((mkRat (123089) 1000000))⟩,
    ⟨18, 13, false, ((mkRat (100333) 125000))⟩,
    ⟨19, 6, true, ((mkRat (424849) 1000000))⟩,
    ⟨20, 6, false, ((mkRat (405129) 500000))⟩,
    ⟨21, 12, false, ((mkRat (208459) 250000))⟩,
    ⟨22, 7, false, ((mkRat (111131) 200000))⟩,
    ⟨23, 4, false, ((mkRat (239899) 1000000))⟩,
    ⟨23, 11, true, ((mkRat (172019) 200000))⟩,
    ⟨24, 12, false, ((mkRat (208009) 250000))⟩,
    ⟨25, 5, false, ((mkRat (10872) 15625))⟩,
    ⟨26, 6, false, ((mkRat (80137) 100000))⟩,
    ⟨27, 12, true, ((mkRat (539197) 1000000))⟩,
    ⟨28, 1, false, ((mkRat (56719) 62500))⟩,
    ⟨29, 13, true, ((mkRat (426319) 1000000))⟩,
    ⟨30, 7, false, ((mkRat (128179) 250000))⟩,
    ⟨31, 8, true, ((mkRat (183369) 200000))⟩,
    ⟨31, 10, false, ((mkRat (872663) 1000000))⟩,
    ⟨32, 9, false, ((mkRat (880333) 1000000))⟩,
    ⟨33, 2, false, ((mkRat (6056) 15625))⟩,
    ⟨34, 3, true, ((mkRat (51239) 500000))⟩,
    ⟨35, 1, false, ((mkRat (88969) 100000))⟩,
    ⟨2, 9, true, ((mkRat (131187) 200000))⟩,
    ⟨3, 3, false, ((mkRat (178663) 1000000))⟩,
    ⟨3, 10, true, ((mkRat (398239) 500000))⟩,
    ⟨3, 11, true, ((mkRat (174241) 200000))⟩,
    ⟨4, 8, true, ((mkRat (57693) 62500))⟩,
    ⟨4, 10, false, ((mkRat (872427) 1000000))⟩,
    ⟨36, 9, false, ((mkRat (879213) 1000000))⟩,
    ⟨6, 0, false, ((mkRat (899117) 1000000))⟩,
    ⟨7, 5, false, ((mkRat (670193) 1000000))⟩,
    ⟨8, 2, true, ((mkRat (16581) 100000))⟩,
    ⟨37, 5, false, ((mkRat (146087) 250000))⟩,
    ⟨9, 7, true, ((mkRat (10887) 62500))⟩,
    ⟨14, 13, false, ((mkRat (80219) 100000))⟩,
    ⟨38, 7, false, ((mkRat (414119) 1000000))⟩,
    ⟨16, 5, true, ((mkRat (15859) 50000))⟩,
    ⟨17, 4, true, ((mkRat (125503) 1000000))⟩,
    ⟨39, 13, true, ((mkRat (223339) 500000))⟩,
    ⟨18, 13, false, ((mkRat (159077) 200000))⟩,
    ⟨19, 6, true, ((mkRat (542039) 1000000))⟩,
    ⟨40, 6, false, ((mkRat (775327) 1000000))⟩,
    ⟨20, 6, false, ((mkRat (75131) 100000))⟩,
    ⟨21, 12, false, ((mkRat (788979) 1000000))⟩,
    ⟨23, 1, true, ((mkRat (745099) 1000000))⟩,
    ⟨23, 4, false, ((mkRat (38043) 200000))⟩,
    ⟨23, 11, true, ((mkRat (915319) 1000000))⟩,
    ⟨27, 12, true, ((mkRat (8743) 15625))⟩,
    ⟨41, 7, true, ((mkRat (44429) 250000))⟩,
    ⟨42, 13, true, ((mkRat (455119) 1000000))⟩,
    ⟨28, 0, true, ((mkRat (745099) 1000000))⟩,
    ⟨43, 13, true, ((mkRat (229741) 500000))⟩,
    ⟨29, 13, true, ((mkRat (486859) 1000000))⟩,
    ⟨31, 8, true, ((mkRat (926839) 1000000))⟩,
    ⟨31, 10, false, ((mkRat (869639) 1000000))⟩,
    ⟨32, 9, false, ((mkRat (439387) 500000))⟩,
    ⟨33, 2, false, ((mkRat (6003) 15625))⟩,
    ⟨34, 3, true, ((mkRat (51717) 500000))⟩,
    ⟨35, 1, false, ((mkRat (443287) 500000))⟩,
    ⟨2, 9, true, ((mkRat (684311) 1000000))⟩,
    ⟨3, 3, false, ((mkRat (175639) 1000000))⟩,
    ⟨3, 10, true, ((mkRat (398717) 500000))⟩,
    ⟨4, 8, true, ((mkRat (14553) 15625))⟩,
    ⟨4, 10, false, ((mkRat (869559) 1000000))⟩,
    ⟨36, 9, false, ((mkRat (87861) 100000))⟩,
    ⟨6, 0, false, ((mkRat (890043) 1000000))⟩,
    ⟨8, 2, true, ((mkRat (24337) 100000))⟩,
    ⟨37, 3, true, ((mkRat (13003) 125000))⟩,
    ⟨37, 5, false, ((mkRat (491659) 1000000))⟩,
    ⟨15, 13, true, ((mkRat (525369) 1000000))⟩,
    ⟨38, 7, false, ((mkRat (2673) 8000))⟩,
    ⟨16, 5, true, ((mkRat (163657) 500000))⟩,
    ⟨44, 7, true, ((mkRat (56229) 250000))⟩,
    ⟨17, 4, true, ((mkRat (15881) 125000))⟩,
    ⟨18, 13, false, ((mkRat (395323) 500000))⟩,
    ⟨19, 6, true, ((mkRat (623899) 1000000))⟩,
    ⟨20, 6, false, ((mkRat (5979) 8000))⟩,
    ⟨45, 6, false, ((mkRat (370593) 500000))⟩,
    ⟨21, 12, false, ((mkRat (156927) 200000))⟩,
    ⟨23, 1, true, ((mkRat (48383) 62500))⟩,
    ⟨23, 4, false, ((mkRat (37401) 200000))⟩,
    ⟨23, 11, true, ((mkRat (46053) 50000))⟩,
    ⟨27, 12, true, ((mkRat (569897) 1000000))⟩,
    ⟨28, 0, true, ((mkRat (48383) 62500))⟩,
    ⟨31, 8, true, ((mkRat (188767) 200000))⟩,
    ⟨31, 9, true, ((mkRat (702479) 1000000))⟩,
    ⟨31, 10, false, ((mkRat (853599) 1000000))⟩,
    ⟨32, 9, false, ((mkRat (87593) 100000))⟩],
    [((mkRat (48383) 62500), (mkRat (890043) 1000000)), ((mkRat (48383) 62500), (mkRat (443287) 500000)), ((mkRat (24337) 100000), (mkRat (6003) 15625)), ((mkRat (13003) 125000), (mkRat (175639) 1000000)), ((mkRat (15881) 125000), (mkRat (37401) 200000)), ((mkRat (163657) 500000), (mkRat (491659) 1000000)), ((mkRat (623899) 1000000), (mkRat (370593) 500000)), ((mkRat (56229) 250000), (mkRat (2673) 8000)), ((mkRat (188767) 200000), 1), ((mkRat (702479) 1000000), (mkRat (87593) 100000)), ((mkRat (398717) 500000), (mkRat (853599) 1000000)), ((mkRat (46053) 50000), 1), ((mkRat (569897) 1000000), (mkRat (156927) 200000)), ((mkRat (525369) 1000000), (mkRat (395323) 500000))]⟩⟩

def bittt_node_rmpppmmmmpppmmmmmmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (-10933521) 48828125)),
    .box (0, 4, 6) false ((mkRat (-4521708953) 8000000000)),
    .box (0, 4, 9) false ((mkRat (-215514363603) 500000000000)),
    .box (0, 6, 8) true ((mkRat (-57887929413) 200000000000)),
    .box (1, 2, 9) true ((mkRat (-36784469739) 200000000000)),
    .box (1, 3, 5) false ((mkRat (-18321460021) 100000000000)),
    .box (1, 3, 6) false ((mkRat (-11653150253) 250000000000)),
    .box (1, 3, 9) true ((mkRat (76391032653) 1000000000000)),
    .box (1, 5, 6) true ((mkRat (-73526736571) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-25320540737) 100000000000)),
    .box (1, 5, 8) true ((mkRat (-121958900641) 500000000000)),
    .box (1, 5, 9) true ((mkRat (-57229529449) 500000000000)),
    .box (1, 6, 7) true ((mkRat (-362184995791) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-44254408017) 100000000000)),
    .box (1, 6, 9) true ((mkRat (-23262368541) 500000000000)),
    .box (1, 8, 9) false ((mkRat (-34818178861) 500000000000)),
    .box (2, 4, 5) true ((mkRat (-32207542183) 125000000000)),
    .box (2, 4, 9) false ((mkRat (-11365242003) 200000000000)),
    .box (2, 5, 6) false ((mkRat (-28197733379) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-93597810983) 200000000000)),
    .box (2, 5, 8) false ((mkRat (-17137621577) 31250000000)),
    .box (2, 5, 9) false ((mkRat (-104022107079) 500000000000)),
    .box (2, 7, 9) true ((mkRat (-79955400373) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-196337710893) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-207350919669) 500000000000)),
    .box (3, 5, 9) false ((mkRat (-34277158007) 500000000000)),
    .box (3, 6, 8) false ((mkRat (-146278813419) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (-33951291421) 1000000000000)),
    .box (4, 5, 6) true ((mkRat (-199956531971) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-7742477983) 20000000000)),
    .box (4, 5, 9) true ((mkRat (-12188928127) 62500000000)),
    .box (4, 6, 7) true ((mkRat (-343260402513) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (5899592407) 1000000000000)),
    .box (5, 6, 7) true ((mkRat (-31674005713) 200000000000)),
    .box (5, 6, 8) true ((mkRat (-25486389319) 100000000000)),
    .box (5, 6, 9) true ((mkRat (-18761551267) 250000000000)),
    .box (5, 8, 9) false ((mkRat (5094608611) 62500000000)),
    .box (6, 7, 9) true ((mkRat (809429003) 31250000000)),
    .box (6, 8, 9) true ((mkRat (3692127823) 50000000000))],
    ⟨[(.floor (0, 2, 4) true, ((mkRat (48383) 62500))),
    (.floor (0, 3, 4) true, ((mkRat (14570639083) 15625000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (2, 4, 5) true, ((mkRat (32207542183) 125000000000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (196337710893) 500000000000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cap (0, 3, 5) true .box, ((mkRat (5759241603) 12500000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (943985539) 1953125000)))], #[⟨.relation (.fan (0, 3, 5) 6), [8, 7, 2], ⟨areaIndex (0, 5, 6), false, ((mkRat (13737) 50000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [9, 3, 5], ⟨areaIndex (3, 4, 6), false, ((mkRat (297321) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [6, 2, 7, 1, 11], ⟨areaIndex (0, 3, 5), true, ((mkRat (25907) 62500))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [10, 9, 7, 0, 2, 4, 5], ⟨areaIndex (0, 3, 5), false, ((mkRat (79207) 200000))⟩⟩]⟩, .interval 12 13⟩

def bittt_node_rmpppmmmmpppmmmmmmpStage0Input : Box := [((mkRat (347) 500), (mkRat (97367) 100000)), ((mkRat (339207) 1000000), (mkRat (239503) 250000)), ((mkRat (97067) 1000000), (mkRat (100193) 250000)), ((mkRat (23877) 250000), (mkRat (37693) 125000)), ((mkRat (120759) 1000000), (mkRat (264261) 500000)), ((mkRat (1817) 6250), (mkRat (376931) 500000)), ((mkRat (312759) 1000000), (mkRat (855571) 1000000)), ((mkRat (61679) 500000), (mkRat (3053) 5000)), ((mkRat (204583) 250000), 1), ((mkRat (405523) 1000000), (mkRat (440841) 500000)), ((mkRat (496863) 1000000), (mkRat (881473) 1000000)), ((mkRat (742227) 1000000), 1), ((mkRat (229263) 500000), (mkRat (881473) 1000000)), ((mkRat (20219) 62500), (mkRat (167699) 200000))]

def bittt_node_rmpppmmmmpppmmmmmmpStage0Facts0 : List SFact := (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))

def bittt_node_rmpppmmmmpppmmmmmmpStage0SignData1 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmpStage0.signs.drop 0).take 8
def bittt_node_rmpppmmmmpppmmmmmmpStage0Facts1 : List SFact := bittt_node_rmpppmmmmpppmmmmmmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmpStage0Facts0
theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts0 bittt_node_rmpppmmmmpppmmmmmmpStage0SignData1 = some bittt_node_rmpppmmmmpppmmmmmmpStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmpStage0SignData2 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmpStage0.signs.drop 8).take 8
def bittt_node_rmpppmmmmpppmmmmmmpStage0Facts2 : List SFact := bittt_node_rmpppmmmmpppmmmmmmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmpStage0Facts1
theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts1 bittt_node_rmpppmmmmpppmmmmmmpStage0SignData2 = some bittt_node_rmpppmmmmpppmmmmmmpStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmpStage0SignData3 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmpStage0.signs.drop 16).take 8
def bittt_node_rmpppmmmmpppmmmmmmpStage0Facts3 : List SFact := bittt_node_rmpppmmmmpppmmmmmmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmpStage0Facts2
theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts2 bittt_node_rmpppmmmmpppmmmmmmpStage0SignData3 = some bittt_node_rmpppmmmmpppmmmmmmpStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmpStage0SignData4 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmpStage0.signs.drop 24).take 8
def bittt_node_rmpppmmmmpppmmmmmmpStage0Facts4 : List SFact := bittt_node_rmpppmmmmpppmmmmmmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmpStage0Facts3
theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts3 bittt_node_rmpppmmmmpppmmmmmmpStage0SignData4 = some bittt_node_rmpppmmmmpppmmmmmmpStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmpStage0SignData5 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmpStage0.signs.drop 32).take 6
def bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 : List SFact := bittt_node_rmpppmmmmpppmmmmmmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmpStage0Facts4
theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts4 bittt_node_rmpppmmmmpppmmmmmmpStage0SignData5 = some bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts0 bittt_node_rmpppmmmmpppmmmmmmpStage0.signs = some bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 := by
  let chunks := bittt_node_rmpppmmmmpppmmmmmmpStage0SignData1 ++ (bittt_node_rmpppmmmmpppmmmmmmpStage0SignData2 ++ (bittt_node_rmpppmmmmpppmmmmmmpStage0SignData3 ++ (bittt_node_rmpppmmmmpppmmmmmmpStage0SignData4 ++ (bittt_node_rmpppmmmmpppmmmmmmpStage0SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmpppmmmmmmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts0 steps = some bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmmpStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmmpStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmmpStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmmpStage0Signs4_checked (bittt_node_rmpppmmmmpppmmmmmmpStage0Signs5_checked)))))

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Seeds6_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmpStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Seeds7_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmpStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Seeds8_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmpStage0.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Seeds9_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmpStage0.area.seeds (72,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Seeds_checked : bittt_node_rmpppmmmmpppmmmmmmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmmmpStage0Seeds0_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Seeds1_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Seeds2_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Seeds3_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Seeds4_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Seeds5_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Seeds6_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Seeds7_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Seeds8_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Seeds9_checked]

def bittt_node_rmpppmmmmpppmmmmmmpStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨18, true, ((mkRat (172411461) 500000000))⟩,
    ⟨24, true, ((mkRat (339207) 1000000))⟩,
    ⟨28, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (27473425251) 31250000000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨128, true, ((mkRat (347) 500))⟩,
    ⟨129, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨248, true, ((mkRat (347) 500))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨258, true, ((mkRat (347) 500))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (23319688601) 25000000000))⟩,
    ⟨13, false, ((mkRat (97367) 100000))⟩,
    ⟨14, false, ((mkRat (3670054331) 12500000000))⟩,
    ⟨24, false, ((mkRat (239503) 250000))⟩,
    ⟨27, false, ((mkRat (105582742023) 125000000000))⟩,
    ⟨28, false, ((mkRat (239503) 250000))⟩,
    ⟨34, false, ((mkRat (247682331241) 250000000000))⟩,
    ⟨48, false, ((mkRat (202646095921) 250000000000))⟩,
    ⟨124, false, ((mkRat (62802901) 125000000))⟩,
    ⟨127, false, ((mkRat (235616756621) 250000000000))⟩,
    ⟨128, false, ((mkRat (452446967) 500000000))⟩,
    ⟨158, false, ((mkRat (61591796961) 100000000000))⟩,
    ⟨234, false, ((mkRat (189615183907) 250000000000))⟩,
    ⟨235, false, ((mkRat (292847287211) 500000000000))⟩,
    ⟨247, false, ((mkRat (437829010859) 500000000000))⟩,
    ⟨248, false, ((mkRat (157193) 200000))⟩,
    ⟨257, false, ((mkRat (384922028601) 500000000000))⟩,
    ⟨347, false, ((mkRat (35483899529) 50000000000))⟩,
    ⟨348, false, ((mkRat (141934747069) 200000000000))⟩,
    ⟨458, false, ((mkRat (696836569) 1250000000))⟩,
    ⟨29, false, ((mkRat (193003) 250000))⟩,
    ⟨129, false, ((mkRat (359447) 500000))⟩,
    ⟨468, false, ((mkRat (119993) 200000))⟩,
    ⟨249, false, ((mkRat (119993) 200000))⟩,
    ⟨124, true, ((mkRat (7427) 62500))⟩,
    ⟨158, true, ((mkRat (5827) 40000))⟩,
    ⟨26, true, ((mkRat (24451) 200000))⟩,
    ⟨268, true, ((mkRat (98329) 1000000))⟩,
    ⟨245, true, ((mkRat (81231) 500000))⟩,
    ⟨126, true, ((mkRat (12123) 125000))⟩,
    ⟨268, true, ((mkRat (4093) 40000))⟩,
    ⟨279, true, ((mkRat (99999) 1000000))⟩,
    ⟨238, true, ((mkRat (117541) 1000000))⟩,
    ⟨256, true, ((mkRat (103269) 1000000))⟩,
    ⟨267, true, ((mkRat (123077) 1000000))⟩,
    ⟨268, true, ((mkRat (15249) 125000))⟩,
    ⟨279, true, ((mkRat (115131) 1000000))⟩,
    ⟨134, true, ((mkRat (33219) 250000))⟩,
    ⟨124, true, ((mkRat (142879) 1000000))⟩,
    ⟨147, true, ((mkRat (6189) 62500))⟩,
    ⟨468, true, ((mkRat (230997) 1000000))⟩,
    ⟨25, true, ((mkRat (142879) 1000000))⟩,
    ⟨48, true, ((mkRat (41973) 125000))⟩,
    ⟨458, true, ((mkRat (183049) 1000000))⟩,
    ⟨278, true, ((mkRat (106349) 1000000))⟩,
    ⟨135, true, ((mkRat (17439) 125000))⟩,
    ⟨158, true, ((mkRat (83669) 500000))⟩,
    ⟨169, true, ((mkRat (7363) 62500))⟩,
    ⟨27, true, ((mkRat (9123) 31250))⟩,
    ⟨469, true, ((mkRat (11737) 100000))⟩,
    ⟨157, true, ((mkRat (163081) 1000000))⟩,
    ⟨56, true, ((mkRat (95723) 1000000))⟩,
    ⟨136, true, ((mkRat (1834) 15625))⟩,
    ⟨457, true, ((mkRat (52987) 250000))⟩,
    ⟨346, true, ((mkRat (129067) 1000000))⟩,
    ⟨456, true, ((mkRat (14033) 125000))⟩,
    ⟨489, true, ((mkRat (107373) 1000000))⟩,
    ⟨459, true, ((mkRat (66977) 500000))⟩,
    ⟨479, true, ((mkRat (48921) 500000))⟩,
    ⟨279, true, ((mkRat (70943) 500000))⟩,
    ⟨24, true, ((mkRat (398341) 1000000))⟩,
    ⟨35, true, ((mkRat (281723) 1000000))⟩,
    ⟨46, true, ((mkRat (300987) 1000000))⟩,
    ⟨48, true, ((mkRat (369049) 1000000))⟩,
    ⟨49, true, ((mkRat (159977) 500000))⟩,
    ⟨129, true, ((mkRat (19237) 62500))⟩,
    ⟨167, true, ((mkRat (4747) 15625))⟩,
    ⟨234, true, ((mkRat (315067) 1000000))⟩,
    ⟨249, true, ((mkRat (30337) 100000))⟩,
    ⟨259, true, ((mkRat (289269) 1000000))⟩,
    ⟨347, true, ((mkRat (141921) 500000))⟩,
    ⟨345, true, ((mkRat (56361) 250000))⟩,
    ⟨456, true, ((mkRat (14217) 125000))⟩,
    ⟨459, true, ((mkRat (136601) 1000000))⟩,
    ⟨568, true, ((mkRat (165399) 1000000))⟩,
    ⟨35, false, ((mkRat (336143) 500000))⟩,
    ⟨258, false, ((mkRat (808127) 1000000))⟩,
    ⟨346, true, ((mkRat (76401) 500000))⟩,
    ⟨468, true, ((mkRat (143367) 500000))⟩,
    ⟨489, true, ((mkRat (9519) 62500))⟩,
    ⟨146, true, ((mkRat (2159) 20000))⟩,
    ⟨469, true, ((mkRat (66663) 500000))⟩,
    ⟨156, true, ((mkRat (25449) 250000))⟩,
    ⟨256, true, ((mkRat (53667) 500000))⟩,
    ⟨467, false, ((mkRat (78141) 125000))⟩,
    ⟨159, true, ((mkRat (121693) 1000000))⟩,
    ⟨249, false, ((mkRat (540661) 1000000))⟩,
    ⟨379, true, ((mkRat (115581) 1000000))⟩,
    ⟨267, true, ((mkRat (71891) 500000))⟩,
    ⟨268, true, ((mkRat (135373) 1000000))⟩,
    ⟨149, true, ((mkRat (4937) 50000))⟩,
    ⟨169, true, ((mkRat (26983) 200000))⟩,
    ⟨569, true, ((mkRat (26301) 250000))⟩,
    ⟨239, true, ((mkRat (31509) 250000))⟩,
    ⟨46, false, ((mkRat (23279) 31250))⟩,
    ⟨234, true, ((mkRat (169401) 500000))⟩,
    ⟨235, true, ((mkRat (146667) 500000))⟩,
    ⟨468, false, ((mkRat (69699) 125000))⟩,
    ⟨249, true, ((mkRat (159663) 500000))⟩,
    ⟨348, true, ((mkRat (5286) 15625))⟩,
    ⟨245, true, ((mkRat (36181) 200000))⟩,
    ⟨126, true, ((mkRat (106727) 1000000))⟩,
    ⟨238, true, ((mkRat (124359) 1000000))⟩,
    ⟨256, true, ((mkRat (28319) 250000))⟩,
    ⟨134, true, ((mkRat (873) 6250))⟩,
    ⟨124, true, ((mkRat (36489) 250000))⟩,
    ⟨25, true, ((mkRat (36489) 250000))⟩,
    ⟨458, true, ((mkRat (199663) 1000000))⟩,
    ⟨358, true, ((mkRat (33031) 100000))⟩,
    ⟨278, true, ((mkRat (53621) 500000))⟩,
    ⟨158, true, ((mkRat (170567) 1000000))⟩,
    ⟨135, true, ((mkRat (146401) 1000000))⟩,
    ⟨56, true, ((mkRat (105569) 1000000))⟩,
    ⟨136, true, ((mkRat (61739) 500000))⟩,
    ⟨139, true, ((mkRat (114301) 1000000))⟩,
    ⟨456, true, ((mkRat (12979) 100000))⟩,
    ⟨459, true, ((mkRat (151571) 1000000))⟩,
    ⟨479, true, ((mkRat (25227) 250000))⟩,
    ⟨279, true, ((mkRat (155761) 1000000))⟩,
    ⟨16, false, ((mkRat (94649) 125000))⟩,
    ⟨24, true, ((mkRat (419861) 1000000))⟩,
    ⟨35, true, ((mkRat (291569) 1000000))⟩,
    ⟨48, true, ((mkRat (385663) 1000000))⟩,
    ⟨129, true, ((mkRat (167321) 500000))⟩,
    ⟨235, true, ((mkRat (74819) 250000))⟩,
    ⟨259, true, ((mkRat (7787) 25000))⟩,
    ⟨347, true, ((mkRat (309489) 1000000))⟩,
    ⟨345, true, ((mkRat (48141) 200000))⟩,
    ⟨35, false, ((mkRat (26281) 40000))⟩,
    ⟨258, false, ((mkRat (805777) 1000000))⟩,
    ⟨346, true, ((mkRat (9907) 62500))⟩,
    ⟨146, true, ((mkRat (27609) 250000))⟩,
    ⟨169, true, ((mkRat (150461) 1000000))⟩,
    ⟨468, true, ((mkRat (30497) 100000))⟩,
    ⟨469, true, ((mkRat (138237) 1000000))⟩,
    ⟨568, true, ((mkRat (544) 3125))⟩,
    ⟨126, true, ((mkRat (107257) 1000000))⟩,
    ⟨156, true, ((mkRat (51089) 500000))⟩,
    ⟨467, false, ((mkRat (30511) 50000))⟩,
    ⟨159, true, ((mkRat (62257) 500000))⟩,
    ⟨379, true, ((mkRat (14827) 125000))⟩,
    ⟨267, true, ((mkRat (18271) 125000))⟩,
    ⟨149, true, ((mkRat (99111) 1000000))⟩,
    ⟨569, true, ((mkRat (54223) 500000))⟩,
    ⟨239, true, ((mkRat (130461) 1000000))⟩,
    ⟨46, false, ((mkRat (369609) 500000))⟩,
    ⟨129, true, ((mkRat (175359) 500000))⟩,
    ⟨167, true, ((mkRat (336461) 1000000))⟩,
    ⟨234, true, ((mkRat (5383) 15625))⟩,
    ⟨249, true, ((mkRat (324237) 1000000))⟩,
    ⟨245, true, ((mkRat (36653) 200000))⟩,
    ⟨238, true, ((mkRat (125527) 1000000))⟩,
    ⟨256, true, ((mkRat (113683) 1000000))⟩,
    ⟨124, true, ((mkRat (2927) 20000))⟩,
    ⟨25, true, ((mkRat (2927) 20000))⟩,
    ⟨458, true, ((mkRat (10107) 50000))⟩,
    ⟨358, true, ((mkRat (331003) 1000000))⟩,
    ⟨278, true, ((mkRat (21479) 200000))⟩,
    ⟨158, true, ((mkRat (8609) 50000))⟩,
    ⟨135, true, ((mkRat (74377) 500000))⟩,
    ⟨56, true, ((mkRat (13713) 125000))⟩,
    ⟨136, true, ((mkRat (15553) 125000))⟩,
    ⟨139, true, ((mkRat (14359) 125000))⟩,
    ⟨456, true, ((mkRat (16717) 125000))⟩,
    ⟨459, true, ((mkRat (153359) 1000000))⟩,
    ⟨479, true, ((mkRat (51187) 500000))⟩,
    ⟨279, true, ((mkRat (156117) 1000000))⟩,
    ⟨16, false, ((mkRat (378123) 500000))⟩,
    ⟨24, true, ((mkRat (84523) 200000))⟩,
    ⟨35, true, ((mkRat (36963) 125000))⟩,
    ⟨46, true, ((mkRat (8411) 25000))⟩,
    ⟨48, true, ((mkRat (19407) 50000))⟩,
    ⟨235, true, ((mkRat (299683) 1000000))⟩,
    ⟨259, true, ((mkRat (315129) 1000000))⟩,
    ⟨347, true, ((mkRat (31399) 100000))⟩,
    ⟨345, true, ((mkRat (241907) 1000000))⟩,
    ⟨35, false, ((mkRat (655823) 1000000))⟩,
    ⟨258, false, ((mkRat (804949) 1000000))⟩,
    ⟨16, false, ((mkRat (15081) 20000))⟩,
    ⟨346, true, ((mkRat (158973) 1000000))⟩,
    ⟨468, true, ((mkRat (307557) 1000000))⟩,
    ⟨146, true, ((mkRat (110531) 1000000))⟩,
    ⟨169, true, ((mkRat (38463) 250000))⟩,
    ⟨469, true, ((mkRat (139301) 1000000))⟩,
    ⟨568, true, ((mkRat (43611) 250000))⟩,
    ⟨126, true, ((mkRat (4293) 40000))⟩,
    ⟨156, true, ((mkRat (102369) 1000000))⟩,
    ⟨159, true, ((mkRat (3927) 31250))⟩,
    ⟨379, true, ((mkRat (29787) 250000))⟩,
    ⟨267, true, ((mkRat (14623) 100000))⟩,
    ⟨149, true, ((mkRat (99163) 1000000))⟩,
    ⟨569, true, ((mkRat (109011) 1000000))⟩,
    ⟨239, true, ((mkRat (131331) 1000000))⟩,
    ⟨46, false, ((mkRat (738757) 1000000))⟩,
    ⟨129, true, ((mkRat (354177) 1000000))⟩,
    ⟨167, true, ((mkRat (84963) 250000))⟩,
    ⟨234, true, ((mkRat (344973) 1000000))⟩,
    ⟨249, true, ((mkRat (325301) 1000000))⟩,
    ⟨245, true, ((mkRat (183567) 1000000))⟩,
    ⟨238, true, ((mkRat (31411) 250000))⟩,
    ⟨256, true, ((mkRat (22747) 200000))⟩,
    ⟨124, true, ((mkRat (183) 1250))⟩,
    ⟨147, true, ((mkRat (99441) 1000000))⟩,
    ⟨25, true, ((mkRat (183) 1250))⟩,
    ⟨458, true, ((mkRat (203377) 1000000))⟩,
    ⟨358, true, ((mkRat (331231) 1000000))⟩,
    ⟨278, true, ((mkRat (107411) 1000000))⟩,
    ⟨158, true, ((mkRat (8621) 50000))⟩,
    ⟨135, true, ((mkRat (149193) 1000000))⟩,
    ⟨56, true, ((mkRat (55293) 500000))⟩,
    ⟨136, true, ((mkRat (124543) 1000000))⟩,
    ⟨139, true, ((mkRat (5749) 50000))⟩,
    ⟨456, true, ((mkRat (1341) 10000))⟩,
    ⟨459, true, ((mkRat (19211) 125000))⟩,
    ⟨479, true, ((mkRat (6401) 62500))⟩,
    ⟨279, true, ((mkRat (156127) 1000000))⟩,
    ⟨24, true, ((mkRat (422967) 1000000))⟩,
    ⟨35, true, ((mkRat (148293) 500000))⟩,
    ⟨46, true, ((mkRat (168843) 500000))⟩,
    ⟨48, true, ((mkRat (389377) 1000000))⟩,
    ⟨235, true, ((mkRat (59947) 200000))⟩,
    ⟨259, true, ((mkRat (157873) 500000))⟩,
    ⟨347, true, ((mkRat (78641) 250000))⟩,
    ⟨345, true, ((mkRat (242449) 1000000))⟩,
    ⟨35, false, ((mkRat (655281) 1000000))⟩,
    ⟨258, false, ((mkRat (160957) 200000))⟩,
    ⟨16, false, ((mkRat (753597) 1000000))⟩,
    ⟨346, true, ((mkRat (159181) 1000000))⟩,
    ⟨468, true, ((mkRat (309719) 1000000))⟩,
    ⟨146, true, ((mkRat (110543) 1000000))⟩,
    ⟨169, true, ((mkRat (154657) 1000000))⟩,
    ⟨469, true, ((mkRat (69761) 500000))⟩,
    ⟨568, true, ((mkRat (87259) 500000))⟩,
    ⟨26, true, ((mkRat (154969) 1000000))⟩,
    ⟨126, true, ((mkRat (107333) 1000000))⟩,
    ⟨156, true, ((mkRat (102397) 1000000))⟩,
    ⟨159, true, ((mkRat (12587) 100000))⟩,
    ⟨379, true, ((mkRat (7451) 62500))⟩,
    ⟨267, true, ((mkRat (146231) 1000000))⟩,
    ⟨149, true, ((mkRat (9917) 100000))⟩,
    ⟨569, true, ((mkRat (27267) 250000))⟩,
    ⟨239, true, ((mkRat (131401) 1000000))⟩,
    ⟨46, false, ((mkRat (738549) 1000000))⟩,
    ⟨129, true, ((mkRat (35499) 100000))⟩,
    ⟨167, true, ((mkRat (340657) 1000000))⟩,
    ⟨234, true, ((mkRat (345181) 1000000))⟩,
    ⟨249, true, ((mkRat (162761) 500000))⟩,
    ⟨245, true, ((mkRat (36721) 200000))⟩,
    ⟨238, true, ((mkRat (125657) 1000000))⟩,
    ⟨256, true, ((mkRat (113741) 1000000))⟩,
    ⟨124, true, ((mkRat (73203) 500000))⟩,
    ⟨25, true, ((mkRat (73203) 500000))⟩,
    ⟨458, true, ((mkRat (203561) 1000000))⟩,
    ⟨278, true, ((mkRat (26853) 250000))⟩,
    ⟨158, true, ((mkRat (8627) 50000))⟩,
    ⟨135, true, ((mkRat (37321) 250000))⟩,
    ⟨56, true, ((mkRat (55371) 500000))⟩,
    ⟨136, true, ((mkRat (31141) 250000))⟩,
    ⟨139, true, ((mkRat (114989) 1000000))⟩,
    ⟨456, true, ((mkRat (134343) 1000000))⟩,
    ⟨459, true, ((mkRat (153779) 1000000))⟩,
    ⟨479, true, ((mkRat (51209) 500000))⟩,
    ⟨24, true, ((mkRat (423011) 1000000))⟩,
    ⟨35, true, ((mkRat (148371) 500000))⟩,
    ⟨46, true, ((mkRat (67617) 200000))⟩,
    ⟨48, true, ((mkRat (389561) 1000000))⟩,
    ⟨235, true, ((mkRat (299741) 1000000))⟩,
    ⟨259, true, ((mkRat (315809) 1000000))⟩,
    ⟨347, true, ((mkRat (157317) 500000))⟩,
    ⟨345, true, ((mkRat (242563) 1000000))⟩,
    ⟨368, true, ((mkRat (169333) 1000000))⟩,
    ⟨15, true, ((mkRat (93001) 1000000))⟩,
    ⟨35, false, ((mkRat (655167) 1000000))⟩,
    ⟨258, false, ((mkRat (804757) 1000000))⟩,
    ⟨16, false, ((mkRat (753393) 1000000))⟩,
    ⟨346, true, ((mkRat (6369) 40000))⟩,
    ⟨468, true, ((mkRat (38779) 125000))⟩,
    ⟨146, true, ((mkRat (22109) 200000))⟩,
    ⟨169, true, ((mkRat (6193) 40000))⟩,
    ⟨469, true, ((mkRat (34893) 250000))⟩,
    ⟨126, true, ((mkRat (53667) 500000))⟩,
    ⟨156, true, ((mkRat (102411) 1000000))⟩,
    ⟨159, true, ((mkRat (62971) 500000))⟩,
    ⟨379, true, ((mkRat (4769) 40000))⟩,
    ⟨149, true, ((mkRat (99171) 1000000))⟩,
    ⟨239, true, ((mkRat (131433) 1000000))⟩,
    ⟨46, false, ((mkRat (147701) 200000))⟩,
    ⟨129, true, ((mkRat (355159) 1000000))⟩,
    ⟨167, true, ((mkRat (13633) 40000))⟩,
    ⟨234, true, ((mkRat (13809) 40000))⟩,
    ⟨249, true, ((mkRat (81393) 250000))⟩,
    ⟨347, true, ((mkRat (314643) 1000000))⟩,
    ⟨245, true, ((mkRat (18361) 100000))⟩,
    ⟨238, true, ((mkRat (62829) 500000))⟩,
    ⟨256, true, ((mkRat (56871) 500000))⟩,
    ⟨124, true, ((mkRat (146407) 1000000))⟩,
    ⟨25, true, ((mkRat (146407) 1000000))⟩,
    ⟨458, true, ((mkRat (203653) 1000000))⟩,
    ⟨278, true, ((mkRat (107413) 1000000))⟩,
    ⟨135, true, ((mkRat (2333) 15625))⟩,
    ⟨158, true, ((mkRat (172559) 1000000))⟩,
    ⟨56, true, ((mkRat (110767) 1000000))⟩,
    ⟨136, true, ((mkRat (124571) 1000000))⟩,
    ⟨139, true, ((mkRat (114993) 1000000))⟩,
    ⟨456, true, ((mkRat (84) 625))⟩,
    ⟨459, true, ((mkRat (38449) 250000))⟩,
    ⟨24, true, ((mkRat (423017) 1000000))⟩,
    ⟨35, true, ((mkRat (296767) 1000000))⟩,
    ⟨46, true, ((mkRat (338167) 1000000))⟩,
    ⟨48, true, ((mkRat (389653) 1000000))⟩,
    ⟨235, true, ((mkRat (149871) 500000))⟩,
    ⟨345, true, ((mkRat (242611) 1000000))⟩,
    ⟨15, true, ((mkRat (93003) 1000000))⟩,
    ⟨35, false, ((mkRat (655119) 1000000))⟩,
    ⟨16, false, ((mkRat (753349) 1000000))⟩,
    ⟨346, true, ((mkRat (159243) 1000000))⟩,
    ⟨468, true, ((mkRat (15517) 50000))⟩,
    ⟨169, true, ((mkRat (77433) 500000))⟩,
    ⟨469, true, ((mkRat (69791) 500000))⟩,
    ⟨26, true, ((mkRat (154977) 1000000))⟩,
    ⟨126, true, ((mkRat (21467) 200000))⟩,
    ⟨156, true, ((mkRat (102413) 1000000))⟩,
    ⟨159, true, ((mkRat (25191) 200000))⟩,
    ⟨379, true, ((mkRat (59613) 500000))⟩,
    ⟨367, true, ((mkRat (33909) 250000))⟩,
    ⟨239, true, ((mkRat (1643) 12500))⟩,
    ⟨27, true, ((mkRat (12319) 31250))⟩,
    ⟨46, false, ((mkRat (738487) 1000000))⟩,
    ⟨129, true, ((mkRat (355201) 1000000))⟩,
    ⟨167, true, ((mkRat (170433) 500000))⟩,
    ⟨249, true, ((mkRat (162791) 500000))⟩,
    ⟨238, true, ((mkRat (125659) 1000000))⟩,
    ⟨458, true, ((mkRat (50917) 250000))⟩,
    ⟨358, true, ((mkRat (331281) 1000000))⟩,
    ⟨135, true, ((mkRat (149319) 1000000))⟩,
    ⟨158, true, ((mkRat (172569) 1000000))⟩,
    ⟨56, true, ((mkRat (110771) 1000000))⟩,
    ⟨136, true, ((mkRat (31143) 250000))⟩,
    ⟨139, true, ((mkRat (57497) 500000))⟩,
    ⟨456, true, ((mkRat (33603) 250000))⟩,
    ⟨459, true, ((mkRat (153801) 1000000))⟩,
    ⟨35, true, ((mkRat (296771) 1000000))⟩,
    ⟨46, true, ((mkRat (338183) 1000000))⟩,
    ⟨48, true, ((mkRat (97417) 250000))⟩,
    ⟨345, true, ((mkRat (242621) 1000000))⟩,
    ⟨35, false, ((mkRat (655109) 1000000))⟩,
    ⟨16, false, ((mkRat (188333) 250000))⟩,
    ⟨346, true, ((mkRat (159247) 1000000))⟩,
    ⟨468, true, ((mkRat (155183) 500000))⟩,
    ⟨169, true, ((mkRat (1239) 8000))⟩,
    ⟨469, true, ((mkRat (27917) 200000))⟩,
    ⟨568, true, ((mkRat (43633) 250000))⟩,
    ⟨156, true, ((mkRat (20483) 200000))⟩,
    ⟨159, true, ((mkRat (125961) 1000000))⟩,
    ⟨569, true, ((mkRat (109111) 1000000))⟩,
    ⟨16, true, ((mkRat (306189) 1000000))⟩,
    ⟨46, false, ((mkRat (738483) 1000000))⟩,
    ⟨129, true, ((mkRat (35521) 100000))⟩,
    ⟨234, true, ((mkRat (345247) 1000000))⟩,
    ⟨249, true, ((mkRat (65117) 200000))⟩,
    ⟨259, true, ((mkRat (315853) 1000000))⟩,
    ⟨135, true, ((mkRat (74661) 500000))⟩,
    ⟨158, true, ((mkRat (172571) 1000000))⟩,
    ⟨136, true, ((mkRat (124573) 1000000))⟩,
    ⟨345, true, ((mkRat (121313) 500000))⟩,
    ⟨35, false, ((mkRat (10236) 15625))⟩,
    ⟨346, true, ((mkRat (159249) 1000000))⟩,
    ⟨169, true, ((mkRat (77439) 500000))⟩,
    ⟨159, true, ((mkRat (62981) 500000))⟩,
    ⟨239, true, ((mkRat (131443) 1000000))⟩,
    ⟨46, false, ((mkRat (738481) 1000000))⟩,
    ⟨129, true, ((mkRat (355213) 1000000))⟩,
    ⟨135, true, ((mkRat (149323) 1000000))⟩,
    ⟨139, true, ((mkRat (22999) 200000))⟩,
    ⟨169, true, ((mkRat (154879) 1000000))⟩,
    ⟨167, true, ((mkRat (340879) 1000000))⟩,
    ⟨468, true, ((mkRat (155187) 500000))⟩]
theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Records_eq : bittt_node_rmpppmmmmpppmmmmmmpStage0Records = bittt_node_rmpppmmmmpppmmmmmmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Area0_checked :
    bittt_node_rmpppmmmmpppmmmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Area1_checked :
    bittt_node_rmpppmmmmpppmmmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Area2_checked :
    bittt_node_rmpppmmmmpppmmmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Area3_checked :
    bittt_node_rmpppmmmmpppmmmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Area4_checked :
    bittt_node_rmpppmmmmpppmmmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Area5_checked :
    bittt_node_rmpppmmmmpppmmmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Area6_checked :
    bittt_node_rmpppmmmmpppmmmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Area7_checked :
    bittt_node_rmpppmmmmpppmmmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Area8_checked :
    bittt_node_rmpppmmmmpppmmmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Area9_checked :
    bittt_node_rmpppmmmmpppmmmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Area10_checked :
    bittt_node_rmpppmmmmpppmmmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Area11_checked :
    bittt_node_rmpppmmmmpppmmmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Area12_checked :
    bittt_node_rmpppmmmmpppmmmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Area13_checked :
    bittt_node_rmpppmmmmpppmmmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Area14_checked :
    bittt_node_rmpppmmmmpppmmmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Area15_checked :
    bittt_node_rmpppmmmmpppmmmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Area16_checked :
    bittt_node_rmpppmmmmpppmmmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Area17_checked :
    bittt_node_rmpppmmmmpppmmmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Area18_checked :
    bittt_node_rmpppmmmmpppmmmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Area19_checked :
    bittt_node_rmpppmmmmpppmmmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Area20_checked :
    bittt_node_rmpppmmmmpppmmmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Area21_checked :
    bittt_node_rmpppmmmmpppmmmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Area22_checked :
    bittt_node_rmpppmmmmpppmmmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Area23_checked :
    bittt_node_rmpppmmmmpppmmmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Area24_checked :
    bittt_node_rmpppmmmmpppmmmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Area25_checked :
    bittt_node_rmpppmmmmpppmmmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Area26_checked :
    bittt_node_rmpppmmmmpppmmmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Area27_checked :
    bittt_node_rmpppmmmmpppmmmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Area28_checked :
    bittt_node_rmpppmmmmpppmmmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Area29_checked :
    bittt_node_rmpppmmmmpppmmmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records (348,9) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Area_checked :
    bittt_node_rmpppmmmmpppmmmmmmpStage0.area.check .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmpppmmmmmmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 9)] bittt_node_rmpppmmmmpppmmmmmmpStage0Records_eq (by decide +kernel) bittt_node_rmpppmmmmpppmmmmmmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmmmpStage0Area0_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Area1_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Area2_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Area3_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Area4_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Area5_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Area6_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Area7_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Area8_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Area9_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Area10_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Area11_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Area12_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Area13_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Area14_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Area15_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Area16_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Area17_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Area18_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Area19_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Area20_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Area21_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Area22_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Area23_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Area24_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Area25_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Area26_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Area27_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Area28_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Area29_checked]

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Factors0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Factors1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Factors2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Factors3_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Factors4_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.factors (32,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Factors5_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.factors (40,6)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Factors_checked : bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmmmpStage0Factors0_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Factors1_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Factors2_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Factors3_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Factors4_checked, bittt_node_rmpppmmmmpppmmmmmmpStage0Factors5_checked]

def bittt_node_rmpppmmmmpppmmmmmmpStage0CutData1 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (97367) 100000)), ((mkRat (347) 500), (mkRat (239503) 250000)), ((mkRat (97067) 1000000), (mkRat (100193) 250000)), ((mkRat (23877) 250000), (mkRat (253933) 1000000)), ((mkRat (120759) 1000000), (mkRat (264261) 500000)), ((mkRat (1817) 6250), (mkRat (376931) 500000)), ((mkRat (312759) 1000000), (mkRat (855571) 1000000)), ((mkRat (61679) 500000), (mkRat (3053) 5000)), ((mkRat (5377) 6250), 1), ((mkRat (82297) 200000), (mkRat (440841) 500000)), ((mkRat (496863) 1000000), (mkRat (881473) 1000000)), ((mkRat (742227) 1000000), 1), ((mkRat (229263) 500000), (mkRat (881473) 1000000)), ((mkRat (20219) 62500), (mkRat (167699) 200000))]
theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0CutData1 = some bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmpStage0CutData2 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (97367) 100000)), ((mkRat (347) 500), (mkRat (239503) 250000)), ((mkRat (97067) 1000000), (mkRat (100193) 250000)), ((mkRat (23877) 250000), (mkRat (187473) 1000000)), ((mkRat (120759) 1000000), (mkRat (264261) 500000)), ((mkRat (1817) 6250), (mkRat (376931) 500000)), ((mkRat (312759) 1000000), (mkRat (855571) 1000000)), ((mkRat (61679) 500000), (mkRat (3053) 5000)), ((mkRat (903699) 1000000), 1), ((mkRat (81037) 125000), (mkRat (440841) 500000)), ((mkRat (197377) 250000), (mkRat (881473) 1000000)), ((mkRat (423169) 500000), 1), ((mkRat (229263) 500000), (mkRat (881473) 1000000)), ((mkRat (20219) 62500), (mkRat (167699) 200000))]
theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox1 bittt_node_rmpppmmmmpppmmmmmmpStage0CutData2 = some bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmpStage0CutData3 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (56719) 62500)), ((mkRat (347) 500), (mkRat (239503) 250000)), ((mkRat (151341) 1000000), (mkRat (100193) 250000)), ((mkRat (23877) 250000), (mkRat (187473) 1000000)), ((mkRat (120759) 1000000), (mkRat (477531) 1000000)), ((mkRat (1817) 6250), (mkRat (174009) 250000)), ((mkRat (312759) 1000000), (mkRat (855571) 1000000)), ((mkRat (61679) 500000), (mkRat (3053) 5000)), ((mkRat (903699) 1000000), 1), ((mkRat (81037) 125000), (mkRat (440841) 500000)), ((mkRat (197377) 250000), (mkRat (881473) 1000000)), ((mkRat (423169) 500000), 1), ((mkRat (229263) 500000), (mkRat (881473) 1000000)), ((mkRat (20219) 62500), (mkRat (167699) 200000))]
theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox2 bittt_node_rmpppmmmmpppmmmmmmpStage0CutData3 = some bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmpStage0CutData4 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (56719) 62500)), ((mkRat (347) 500), (mkRat (239503) 250000)), ((mkRat (151341) 1000000), (mkRat (100193) 250000)), ((mkRat (23877) 250000), (mkRat (187473) 1000000)), ((mkRat (120759) 1000000), (mkRat (477531) 1000000)), ((mkRat (1817) 6250), (mkRat (174009) 250000)), ((mkRat (84349) 250000), (mkRat (162857) 200000)), ((mkRat (161769) 1000000), (mkRat (121021) 200000)), ((mkRat (903699) 1000000), 1), ((mkRat (81037) 125000), (mkRat (440841) 500000)), ((mkRat (197377) 250000), (mkRat (881473) 1000000)), ((mkRat (423169) 500000), 1), ((mkRat (229263) 500000), (mkRat (836753) 1000000)), ((mkRat (20219) 62500), (mkRat (167699) 200000))]
theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox3 bittt_node_rmpppmmmmpppmmmmmmpStage0CutData4 = some bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmpStage0CutData5 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (56719) 62500)), ((mkRat (347) 500), (mkRat (239503) 250000)), ((mkRat (151341) 1000000), (mkRat (100193) 250000)), ((mkRat (23877) 250000), (mkRat (187473) 1000000)), ((mkRat (123089) 1000000), (mkRat (477531) 1000000)), ((mkRat (157523) 500000), (mkRat (174009) 250000)), ((mkRat (84349) 250000), (mkRat (162857) 200000)), ((mkRat (161769) 1000000), (mkRat (121021) 200000)), ((mkRat (903699) 1000000), 1), ((mkRat (81037) 125000), (mkRat (440841) 500000)), ((mkRat (197377) 250000), (mkRat (881473) 1000000)), ((mkRat (423169) 500000), 1), ((mkRat (229263) 500000), (mkRat (836753) 1000000)), ((mkRat (407331) 1000000), (mkRat (100333) 125000))]
theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox4 bittt_node_rmpppmmmmpppmmmmmmpStage0CutData5 = some bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmpStage0CutData6 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (56719) 62500)), ((mkRat (347) 500), (mkRat (239503) 250000)), ((mkRat (151341) 1000000), (mkRat (100193) 250000)), ((mkRat (23877) 250000), (mkRat (187473) 1000000)), ((mkRat (123089) 1000000), (mkRat (239899) 1000000)), ((mkRat (157523) 500000), (mkRat (174009) 250000)), ((mkRat (424849) 1000000), (mkRat (405129) 500000)), ((mkRat (161769) 1000000), (mkRat (111131) 200000)), ((mkRat (903699) 1000000), 1), ((mkRat (81037) 125000), (mkRat (440841) 500000)), ((mkRat (197377) 250000), (mkRat (881473) 1000000)), ((mkRat (423169) 500000), 1), ((mkRat (229263) 500000), (mkRat (208459) 250000)), ((mkRat (407331) 1000000), (mkRat (100333) 125000))]
theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox5 bittt_node_rmpppmmmmpppmmmmmmpStage0CutData6 = some bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmpStage0CutData7 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (56719) 62500)), ((mkRat (347) 500), (mkRat (239503) 250000)), ((mkRat (151341) 1000000), (mkRat (100193) 250000)), ((mkRat (23877) 250000), (mkRat (187473) 1000000)), ((mkRat (123089) 1000000), (mkRat (239899) 1000000)), ((mkRat (157523) 500000), (mkRat (10872) 15625)), ((mkRat (424849) 1000000), (mkRat (80137) 100000)), ((mkRat (161769) 1000000), (mkRat (111131) 200000)), ((mkRat (903699) 1000000), 1), ((mkRat (81037) 125000), (mkRat (440841) 500000)), ((mkRat (197377) 250000), (mkRat (881473) 1000000)), ((mkRat (172019) 200000), 1), ((mkRat (539197) 1000000), (mkRat (208009) 250000)), ((mkRat (407331) 1000000), (mkRat (100333) 125000))]
theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox6 bittt_node_rmpppmmmmpppmmmmmmpStage0CutData7 = some bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmpStage0CutData8 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (56719) 62500)), ((mkRat (347) 500), (mkRat (56719) 62500)), ((mkRat (151341) 1000000), (mkRat (100193) 250000)), ((mkRat (23877) 250000), (mkRat (187473) 1000000)), ((mkRat (123089) 1000000), (mkRat (239899) 1000000)), ((mkRat (157523) 500000), (mkRat (10872) 15625)), ((mkRat (424849) 1000000), (mkRat (80137) 100000)), ((mkRat (161769) 1000000), (mkRat (128179) 250000)), ((mkRat (183369) 200000), 1), ((mkRat (81037) 125000), (mkRat (440841) 500000)), ((mkRat (197377) 250000), (mkRat (872663) 1000000)), ((mkRat (172019) 200000), 1), ((mkRat (539197) 1000000), (mkRat (208009) 250000)), ((mkRat (426319) 1000000), (mkRat (100333) 125000))]
theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox7 bittt_node_rmpppmmmmpppmmmmmmpStage0CutData8 = some bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmpStage0CutData9 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (56719) 62500)), ((mkRat (347) 500), (mkRat (88969) 100000)), ((mkRat (151341) 1000000), (mkRat (6056) 15625)), ((mkRat (51239) 500000), (mkRat (187473) 1000000)), ((mkRat (123089) 1000000), (mkRat (239899) 1000000)), ((mkRat (157523) 500000), (mkRat (10872) 15625)), ((mkRat (424849) 1000000), (mkRat (80137) 100000)), ((mkRat (161769) 1000000), (mkRat (128179) 250000)), ((mkRat (183369) 200000), 1), ((mkRat (131187) 200000), (mkRat (880333) 1000000)), ((mkRat (197377) 250000), (mkRat (872663) 1000000)), ((mkRat (172019) 200000), 1), ((mkRat (539197) 1000000), (mkRat (208009) 250000)), ((mkRat (426319) 1000000), (mkRat (100333) 125000))]
theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Cut9_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox8 bittt_node_rmpppmmmmpppmmmmmmpStage0CutData9 = some bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmpStage0CutData10 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (56719) 62500)), ((mkRat (347) 500), (mkRat (88969) 100000)), ((mkRat (151341) 1000000), (mkRat (6056) 15625)), ((mkRat (51239) 500000), (mkRat (178663) 1000000)), ((mkRat (123089) 1000000), (mkRat (239899) 1000000)), ((mkRat (157523) 500000), (mkRat (10872) 15625)), ((mkRat (424849) 1000000), (mkRat (80137) 100000)), ((mkRat (161769) 1000000), (mkRat (128179) 250000)), ((mkRat (57693) 62500), 1), ((mkRat (131187) 200000), (mkRat (880333) 1000000)), ((mkRat (398239) 500000), (mkRat (872427) 1000000)), ((mkRat (174241) 200000), 1), ((mkRat (539197) 1000000), (mkRat (208009) 250000)), ((mkRat (426319) 1000000), (mkRat (100333) 125000))]
theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Cut10_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox9 bittt_node_rmpppmmmmpppmmmmmmpStage0CutData10 = some bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox10 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmpStage0CutData11 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox11 : Box := [((mkRat (347) 500), (mkRat (899117) 1000000)), ((mkRat (347) 500), (mkRat (88969) 100000)), ((mkRat (16581) 100000), (mkRat (6056) 15625)), ((mkRat (51239) 500000), (mkRat (178663) 1000000)), ((mkRat (123089) 1000000), (mkRat (239899) 1000000)), ((mkRat (157523) 500000), (mkRat (146087) 250000)), ((mkRat (424849) 1000000), (mkRat (80137) 100000)), ((mkRat (161769) 1000000), (mkRat (128179) 250000)), ((mkRat (57693) 62500), 1), ((mkRat (131187) 200000), (mkRat (879213) 1000000)), ((mkRat (398239) 500000), (mkRat (872427) 1000000)), ((mkRat (174241) 200000), 1), ((mkRat (539197) 1000000), (mkRat (208009) 250000)), ((mkRat (426319) 1000000), (mkRat (100333) 125000))]
theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Cut11_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox10 bittt_node_rmpppmmmmpppmmmmmmpStage0CutData11 = some bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox11 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmpStage0CutData12 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox12 : Box := [((mkRat (347) 500), (mkRat (899117) 1000000)), ((mkRat (347) 500), (mkRat (88969) 100000)), ((mkRat (16581) 100000), (mkRat (6056) 15625)), ((mkRat (51239) 500000), (mkRat (178663) 1000000)), ((mkRat (125503) 1000000), (mkRat (239899) 1000000)), ((mkRat (15859) 50000), (mkRat (146087) 250000)), ((mkRat (424849) 1000000), (mkRat (80137) 100000)), ((mkRat (10887) 62500), (mkRat (414119) 1000000)), ((mkRat (57693) 62500), 1), ((mkRat (131187) 200000), (mkRat (879213) 1000000)), ((mkRat (398239) 500000), (mkRat (872427) 1000000)), ((mkRat (174241) 200000), 1), ((mkRat (539197) 1000000), (mkRat (208009) 250000)), ((mkRat (426319) 1000000), (mkRat (80219) 100000))]
theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Cut12_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox11 bittt_node_rmpppmmmmpppmmmmmmpStage0CutData12 = some bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox12 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmpStage0CutData13 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox13 : Box := [((mkRat (347) 500), (mkRat (899117) 1000000)), ((mkRat (347) 500), (mkRat (88969) 100000)), ((mkRat (16581) 100000), (mkRat (6056) 15625)), ((mkRat (51239) 500000), (mkRat (178663) 1000000)), ((mkRat (125503) 1000000), (mkRat (239899) 1000000)), ((mkRat (15859) 50000), (mkRat (146087) 250000)), ((mkRat (542039) 1000000), (mkRat (75131) 100000)), ((mkRat (10887) 62500), (mkRat (414119) 1000000)), ((mkRat (57693) 62500), 1), ((mkRat (131187) 200000), (mkRat (879213) 1000000)), ((mkRat (398239) 500000), (mkRat (872427) 1000000)), ((mkRat (174241) 200000), 1), ((mkRat (539197) 1000000), (mkRat (208009) 250000)), ((mkRat (223339) 500000), (mkRat (159077) 200000))]
theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Cut13_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox12 bittt_node_rmpppmmmmpppmmmmmmpStage0CutData13 = some bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox13 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmpStage0CutData14 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox14 : Box := [((mkRat (347) 500), (mkRat (899117) 1000000)), ((mkRat (745099) 1000000), (mkRat (88969) 100000)), ((mkRat (16581) 100000), (mkRat (6056) 15625)), ((mkRat (51239) 500000), (mkRat (178663) 1000000)), ((mkRat (125503) 1000000), (mkRat (38043) 200000)), ((mkRat (15859) 50000), (mkRat (146087) 250000)), ((mkRat (542039) 1000000), (mkRat (75131) 100000)), ((mkRat (10887) 62500), (mkRat (414119) 1000000)), ((mkRat (57693) 62500), 1), ((mkRat (131187) 200000), (mkRat (879213) 1000000)), ((mkRat (398239) 500000), (mkRat (872427) 1000000)), ((mkRat (915319) 1000000), 1), ((mkRat (8743) 15625), (mkRat (788979) 1000000)), ((mkRat (223339) 500000), (mkRat (159077) 200000))]
theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Cut14_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox13 bittt_node_rmpppmmmmpppmmmmmmpStage0CutData14 = some bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox14 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmpStage0CutData15 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.updates.drop 70).take 5
def bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox15 : Box := [((mkRat (745099) 1000000), (mkRat (899117) 1000000)), ((mkRat (745099) 1000000), (mkRat (88969) 100000)), ((mkRat (16581) 100000), (mkRat (6056) 15625)), ((mkRat (51239) 500000), (mkRat (178663) 1000000)), ((mkRat (125503) 1000000), (mkRat (38043) 200000)), ((mkRat (15859) 50000), (mkRat (146087) 250000)), ((mkRat (542039) 1000000), (mkRat (75131) 100000)), ((mkRat (44429) 250000), (mkRat (414119) 1000000)), ((mkRat (57693) 62500), 1), ((mkRat (131187) 200000), (mkRat (879213) 1000000)), ((mkRat (398239) 500000), (mkRat (872427) 1000000)), ((mkRat (915319) 1000000), 1), ((mkRat (8743) 15625), (mkRat (788979) 1000000)), ((mkRat (486859) 1000000), (mkRat (159077) 200000))]
theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Cut15_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox14 bittt_node_rmpppmmmmpppmmmmmmpStage0CutData15 = some bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox15 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmpStage0CutData16 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.updates.drop 75).take 5
def bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox16 : Box := [((mkRat (745099) 1000000), (mkRat (899117) 1000000)), ((mkRat (745099) 1000000), (mkRat (88969) 100000)), ((mkRat (16581) 100000), (mkRat (6003) 15625)), ((mkRat (51717) 500000), (mkRat (178663) 1000000)), ((mkRat (125503) 1000000), (mkRat (38043) 200000)), ((mkRat (15859) 50000), (mkRat (146087) 250000)), ((mkRat (542039) 1000000), (mkRat (75131) 100000)), ((mkRat (44429) 250000), (mkRat (414119) 1000000)), ((mkRat (926839) 1000000), 1), ((mkRat (131187) 200000), (mkRat (439387) 500000)), ((mkRat (398239) 500000), (mkRat (869639) 1000000)), ((mkRat (915319) 1000000), 1), ((mkRat (8743) 15625), (mkRat (788979) 1000000)), ((mkRat (486859) 1000000), (mkRat (159077) 200000))]
theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Cut16_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox15 bittt_node_rmpppmmmmpppmmmmmmpStage0CutData16 = some bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox16 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmpStage0CutData17 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.updates.drop 80).take 5
def bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox17 : Box := [((mkRat (745099) 1000000), (mkRat (899117) 1000000)), ((mkRat (745099) 1000000), (mkRat (443287) 500000)), ((mkRat (16581) 100000), (mkRat (6003) 15625)), ((mkRat (51717) 500000), (mkRat (175639) 1000000)), ((mkRat (125503) 1000000), (mkRat (38043) 200000)), ((mkRat (15859) 50000), (mkRat (146087) 250000)), ((mkRat (542039) 1000000), (mkRat (75131) 100000)), ((mkRat (44429) 250000), (mkRat (414119) 1000000)), ((mkRat (14553) 15625), 1), ((mkRat (684311) 1000000), (mkRat (439387) 500000)), ((mkRat (398717) 500000), (mkRat (869639) 1000000)), ((mkRat (915319) 1000000), 1), ((mkRat (8743) 15625), (mkRat (788979) 1000000)), ((mkRat (486859) 1000000), (mkRat (159077) 200000))]
theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Cut17_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox16 bittt_node_rmpppmmmmpppmmmmmmpStage0CutData17 = some bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox17 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmpStage0CutData18 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.updates.drop 85).take 5
def bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox18 : Box := [((mkRat (745099) 1000000), (mkRat (890043) 1000000)), ((mkRat (745099) 1000000), (mkRat (443287) 500000)), ((mkRat (24337) 100000), (mkRat (6003) 15625)), ((mkRat (13003) 125000), (mkRat (175639) 1000000)), ((mkRat (125503) 1000000), (mkRat (38043) 200000)), ((mkRat (15859) 50000), (mkRat (146087) 250000)), ((mkRat (542039) 1000000), (mkRat (75131) 100000)), ((mkRat (44429) 250000), (mkRat (414119) 1000000)), ((mkRat (14553) 15625), 1), ((mkRat (684311) 1000000), (mkRat (87861) 100000)), ((mkRat (398717) 500000), (mkRat (869559) 1000000)), ((mkRat (915319) 1000000), 1), ((mkRat (8743) 15625), (mkRat (788979) 1000000)), ((mkRat (486859) 1000000), (mkRat (159077) 200000))]
theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Cut18_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox17 bittt_node_rmpppmmmmpppmmmmmmpStage0CutData18 = some bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox18 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmpStage0CutData19 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.updates.drop 90).take 5
def bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox19 : Box := [((mkRat (745099) 1000000), (mkRat (890043) 1000000)), ((mkRat (745099) 1000000), (mkRat (443287) 500000)), ((mkRat (24337) 100000), (mkRat (6003) 15625)), ((mkRat (13003) 125000), (mkRat (175639) 1000000)), ((mkRat (125503) 1000000), (mkRat (38043) 200000)), ((mkRat (163657) 500000), (mkRat (491659) 1000000)), ((mkRat (542039) 1000000), (mkRat (75131) 100000)), ((mkRat (56229) 250000), (mkRat (2673) 8000)), ((mkRat (14553) 15625), 1), ((mkRat (684311) 1000000), (mkRat (87861) 100000)), ((mkRat (398717) 500000), (mkRat (869559) 1000000)), ((mkRat (915319) 1000000), 1), ((mkRat (8743) 15625), (mkRat (788979) 1000000)), ((mkRat (525369) 1000000), (mkRat (159077) 200000))]
theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Cut19_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox18 bittt_node_rmpppmmmmpppmmmmmmpStage0CutData19 = some bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox19 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmpStage0CutData20 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.updates.drop 95).take 5
def bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox20 : Box := [((mkRat (745099) 1000000), (mkRat (890043) 1000000)), ((mkRat (745099) 1000000), (mkRat (443287) 500000)), ((mkRat (24337) 100000), (mkRat (6003) 15625)), ((mkRat (13003) 125000), (mkRat (175639) 1000000)), ((mkRat (15881) 125000), (mkRat (38043) 200000)), ((mkRat (163657) 500000), (mkRat (491659) 1000000)), ((mkRat (623899) 1000000), (mkRat (370593) 500000)), ((mkRat (56229) 250000), (mkRat (2673) 8000)), ((mkRat (14553) 15625), 1), ((mkRat (684311) 1000000), (mkRat (87861) 100000)), ((mkRat (398717) 500000), (mkRat (869559) 1000000)), ((mkRat (915319) 1000000), 1), ((mkRat (8743) 15625), (mkRat (788979) 1000000)), ((mkRat (525369) 1000000), (mkRat (395323) 500000))]
theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Cut20_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox19 bittt_node_rmpppmmmmpppmmmmmmpStage0CutData20 = some bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox20 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmpStage0CutData21 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.updates.drop 100).take 5
def bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox21 : Box := [((mkRat (745099) 1000000), (mkRat (890043) 1000000)), ((mkRat (48383) 62500), (mkRat (443287) 500000)), ((mkRat (24337) 100000), (mkRat (6003) 15625)), ((mkRat (13003) 125000), (mkRat (175639) 1000000)), ((mkRat (15881) 125000), (mkRat (37401) 200000)), ((mkRat (163657) 500000), (mkRat (491659) 1000000)), ((mkRat (623899) 1000000), (mkRat (370593) 500000)), ((mkRat (56229) 250000), (mkRat (2673) 8000)), ((mkRat (14553) 15625), 1), ((mkRat (684311) 1000000), (mkRat (87861) 100000)), ((mkRat (398717) 500000), (mkRat (869559) 1000000)), ((mkRat (46053) 50000), 1), ((mkRat (569897) 1000000), (mkRat (156927) 200000)), ((mkRat (525369) 1000000), (mkRat (395323) 500000))]
theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Cut21_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox20 bittt_node_rmpppmmmmpppmmmmmmpStage0CutData21 = some bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox21 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmpStage0CutData22 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.updates.drop 105).take 5
def bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox22 : Box := [((mkRat (48383) 62500), (mkRat (890043) 1000000)), ((mkRat (48383) 62500), (mkRat (443287) 500000)), ((mkRat (24337) 100000), (mkRat (6003) 15625)), ((mkRat (13003) 125000), (mkRat (175639) 1000000)), ((mkRat (15881) 125000), (mkRat (37401) 200000)), ((mkRat (163657) 500000), (mkRat (491659) 1000000)), ((mkRat (623899) 1000000), (mkRat (370593) 500000)), ((mkRat (56229) 250000), (mkRat (2673) 8000)), ((mkRat (188767) 200000), 1), ((mkRat (702479) 1000000), (mkRat (87593) 100000)), ((mkRat (398717) 500000), (mkRat (853599) 1000000)), ((mkRat (46053) 50000), 1), ((mkRat (569897) 1000000), (mkRat (156927) 200000)), ((mkRat (525369) 1000000), (mkRat (395323) 500000))]
theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Cut22_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox21 bittt_node_rmpppmmmmpppmmmmmmpStage0CutData22 = some bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox22 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.updates = some bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmpppmmmmmmpStage0CutData1 ++ (bittt_node_rmpppmmmmpppmmmmmmpStage0CutData2 ++ (bittt_node_rmpppmmmmpppmmmmmmpStage0CutData3 ++ (bittt_node_rmpppmmmmpppmmmmmmpStage0CutData4 ++ (bittt_node_rmpppmmmmpppmmmmmmpStage0CutData5 ++ (bittt_node_rmpppmmmmpppmmmmmmpStage0CutData6 ++ (bittt_node_rmpppmmmmpppmmmmmmpStage0CutData7 ++ (bittt_node_rmpppmmmmpppmmmmmmpStage0CutData8 ++ (bittt_node_rmpppmmmmpppmmmmmmpStage0CutData9 ++ (bittt_node_rmpppmmmmpppmmmmmmpStage0CutData10 ++ (bittt_node_rmpppmmmmpppmmmmmmpStage0CutData11 ++ (bittt_node_rmpppmmmmpppmmmmmmpStage0CutData12 ++ (bittt_node_rmpppmmmmpppmmmmmmpStage0CutData13 ++ (bittt_node_rmpppmmmmpppmmmmmmpStage0CutData14 ++ (bittt_node_rmpppmmmmpppmmmmmmpStage0CutData15 ++ (bittt_node_rmpppmmmmpppmmmmmmpStage0CutData16 ++ (bittt_node_rmpppmmmmpppmmmmmmpStage0CutData17 ++ (bittt_node_rmpppmmmmpppmmmmmmpStage0CutData18 ++ (bittt_node_rmpppmmmmpppmmmmmmpStage0CutData19 ++ (bittt_node_rmpppmmmmpppmmmmmmpStage0CutData20 ++ (bittt_node_rmpppmmmmpppmmmmmmpStage0CutData21 ++ (bittt_node_rmpppmmmmpppmmmmmmpStage0CutData22)))))))))))))))))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmpppmmmmmmpStage0CutBox22 = bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmpStage0Input updates = some bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmpStage0Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmpStage0Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmpStage0Cut9_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmpStage0Cut10_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmpStage0Cut11_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmpStage0Cut12_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmpStage0Cut13_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmpStage0Cut14_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmpStage0Cut15_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmpStage0Cut16_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmpStage0Cut17_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmpStage0Cut18_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmpStage0Cut19_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmpStage0Cut20_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmpStage0Cut21_checked (bittt_node_rmpppmmmmpppmmmmmmpStage0Cut22_checked)))))))))))))))))))))))

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0Coordinate_checked :
    bittt_node_rmpppmmmmpppmmmmmmpStage0.coordinate.check .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmpppmmmmmmpStage0Factors_checked bittt_node_rmpppmmmmpppmmmmmmpStage0Cuts_checked

theorem bittt_node_rmpppmmmmpppmmmmmmpStage0_checked : bittt_node_rmpppmmmmpppmmmmmmpStage0.check .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmpppmmmmmmpStage0Signs_checked bittt_node_rmpppmmmmpppmmmmmmpStage0Area_checked (bittt_node_rmpppmmmmpppmmmmmmpStage0Records_eq ▸ bittt_node_rmpppmmmmpppmmmmmmpStage0Coordinate_checked)

def bittt_node_rmpppmmmmpppmmmmmmpEndInput : Box := [((mkRat (48383) 62500), (mkRat (890043) 1000000)), ((mkRat (48383) 62500), (mkRat (443287) 500000)), ((mkRat (24337) 100000), (mkRat (6003) 15625)), ((mkRat (13003) 125000), (mkRat (175639) 1000000)), ((mkRat (15881) 125000), (mkRat (37401) 200000)), ((mkRat (163657) 500000), (mkRat (491659) 1000000)), ((mkRat (623899) 1000000), (mkRat (370593) 500000)), ((mkRat (56229) 250000), (mkRat (2673) 8000)), ((mkRat (188767) 200000), 1), ((mkRat (702479) 1000000), (mkRat (87593) 100000)), ((mkRat (398717) 500000), (mkRat (853599) 1000000)), ((mkRat (46053) 50000), 1), ((mkRat (569897) 1000000), (mkRat (156927) 200000)), ((mkRat (525369) 1000000), (mkRat (395323) 500000))]

def bittt_node_rmpppmmmmpppmmmmmmpEndFacts0 : List SFact := (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))

def bittt_node_rmpppmmmmpppmmmmmmpEndSignData1 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmpEnd.signs.drop 0).take 8
def bittt_node_rmpppmmmmpppmmmmmmpEndFacts1 : List SFact := bittt_node_rmpppmmmmpppmmmmmmpEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmpEndFacts0
theorem bittt_node_rmpppmmmmpppmmmmmmpEndSigns1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmpEndInput bittt_node_rmpppmmmmpppmmmmmmpEndFacts0 bittt_node_rmpppmmmmpppmmmmmmpEndSignData1 = some bittt_node_rmpppmmmmpppmmmmmmpEndFacts1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmpEndSignData2 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmpEnd.signs.drop 8).take 8
def bittt_node_rmpppmmmmpppmmmmmmpEndFacts2 : List SFact := bittt_node_rmpppmmmmpppmmmmmmpEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmpEndFacts1
theorem bittt_node_rmpppmmmmpppmmmmmmpEndSigns2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmpEndInput bittt_node_rmpppmmmmpppmmmmmmpEndFacts1 bittt_node_rmpppmmmmpppmmmmmmpEndSignData2 = some bittt_node_rmpppmmmmpppmmmmmmpEndFacts2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmpEndSignData3 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmpEnd.signs.drop 16).take 8
def bittt_node_rmpppmmmmpppmmmmmmpEndFacts3 : List SFact := bittt_node_rmpppmmmmpppmmmmmmpEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmpEndFacts2
theorem bittt_node_rmpppmmmmpppmmmmmmpEndSigns3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmpEndInput bittt_node_rmpppmmmmpppmmmmmmpEndFacts2 bittt_node_rmpppmmmmpppmmmmmmpEndSignData3 = some bittt_node_rmpppmmmmpppmmmmmmpEndFacts3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmpEndSignData4 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmpEnd.signs.drop 24).take 8
def bittt_node_rmpppmmmmpppmmmmmmpEndFacts4 : List SFact := bittt_node_rmpppmmmmpppmmmmmmpEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmpEndFacts3
theorem bittt_node_rmpppmmmmpppmmmmmmpEndSigns4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmpEndInput bittt_node_rmpppmmmmpppmmmmmmpEndFacts3 bittt_node_rmpppmmmmpppmmmmmmpEndSignData4 = some bittt_node_rmpppmmmmpppmmmmmmpEndFacts4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmpEndSignData5 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmpEnd.signs.drop 32).take 7
def bittt_node_rmpppmmmmpppmmmmmmpEndFacts5 : List SFact := bittt_node_rmpppmmmmpppmmmmmmpEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmpEndFacts4
theorem bittt_node_rmpppmmmmpppmmmmmmpEndSigns5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmpEndInput bittt_node_rmpppmmmmpppmmmmmmpEndFacts4 bittt_node_rmpppmmmmpppmmmmmmpEndSignData5 = some bittt_node_rmpppmmmmpppmmmmmmpEndFacts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpEndSigns_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmpEndInput bittt_node_rmpppmmmmpppmmmmmmpEndFacts0 bittt_node_rmpppmmmmpppmmmmmmpEnd.signs = some bittt_node_rmpppmmmmpppmmmmmmpEndFacts5 := by
  let chunks := bittt_node_rmpppmmmmpppmmmmmmpEndSignData1 ++ (bittt_node_rmpppmmmmpppmmmmmmpEndSignData2 ++ (bittt_node_rmpppmmmmpppmmmmmmpEndSignData3 ++ (bittt_node_rmpppmmmmpppmmmmmmpEndSignData4 ++ (bittt_node_rmpppmmmmpppmmmmmmpEndSignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmpppmmmmmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmpEndInput bittt_node_rmpppmmmmpppmmmmmmpEndFacts0 steps = some bittt_node_rmpppmmmmpppmmmmmmpEndFacts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmmpEndSigns1_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmmpEndSigns2_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmmpEndSigns3_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmmpEndSigns4_checked (bittt_node_rmpppmmmmpppmmmmmmpEndSigns5_checked)))))

theorem bittt_node_rmpppmmmmpppmmmmmmpEndSeeds0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmpEndInput bittt_node_rmpppmmmmpppmmmmmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpEndSeeds1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmpEnd.area.seeds (8,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmpEndInput bittt_node_rmpppmmmmpppmmmmmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpEndSeeds_checked : bittt_node_rmpppmmmmpppmmmmmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmpEndInput bittt_node_rmpppmmmmpppmmmmmmpEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmmmpEndSeeds0_checked, bittt_node_rmpppmmmmpppmmmmmmpEndSeeds1_checked]

def bittt_node_rmpppmmmmpppmmmmmmpEndRecords : Array Endpoint := #[⟨24, true, ((mkRat (48383) 62500))⟩,
    ⟨34, true, ((mkRat (14570639083) 15625000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨245, true, ((mkRat (32207542183) 125000000000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (196337710893) 500000000000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨35, false, ((mkRat (5759241603) 12500000000))⟩,
    ⟨234, false, ((mkRat (943985539) 1953125000))⟩,
    ⟨56, false, ((mkRat (13737) 50000))⟩,
    ⟨346, false, ((mkRat (297321) 1000000))⟩,
    ⟨35, true, ((mkRat (25907) 62500))⟩,
    ⟨35, false, ((mkRat (79207) 200000))⟩]
theorem bittt_node_rmpppmmmmpppmmmmmmpEndRecords_eq : bittt_node_rmpppmmmmpppmmmmmmpEndRecords = bittt_node_rmpppmmmmpppmmmmmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmpppmmmmmmpEndArea0_checked :
    bittt_node_rmpppmmmmpppmmmmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmpEndInput bittt_node_rmpppmmmmpppmmmmmmpEndFacts5 bittt_node_rmpppmmmmpppmmmmmmpEndRecords (0,4) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmpEndArea_checked :
    bittt_node_rmpppmmmmpppmmmmmmpEnd.area.check .bittt bittt_node_rmpppmmmmpppmmmmmmpEndInput bittt_node_rmpppmmmmpppmmmmmmpEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmpppmmmmmmpEndRecords [(0, 4)] bittt_node_rmpppmmmmpppmmmmmmpEndRecords_eq (by decide +kernel) bittt_node_rmpppmmmmpppmmmmmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmmmpEndArea0_checked]

theorem bittt_node_rmpppmmmmpppmmmmmmpEnd_checked : bittt_node_rmpppmmmmpppmmmmmmpEnd.check .bittt bittt_node_rmpppmmmmpppmmmmmmpEndInput (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmpppmmmmpppmmmmmmpEndSigns_checked bittt_node_rmpppmmmmpppmmmmmmpEndArea_checked
  rw [← bittt_node_rmpppmmmmpppmmmmmmpEndRecords_eq]
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmp : Branch :=
  .refine bittt_node_rmpppmmmmpppmmmmmmpStage0 (.area bittt_node_rmpppmmmmpppmmmmmmpEnd)

theorem bittt_node_rmpppmmmmpppmmmmmmp_checked : bittt_node_rmpppmmmmpppmmmmmmp.check .bittt [((mkRat (347) 500), (mkRat (97367) 100000)), ((mkRat (339207) 1000000), (mkRat (239503) 250000)), ((mkRat (97067) 1000000), (mkRat (100193) 250000)), ((mkRat (23877) 250000), (mkRat (37693) 125000)), ((mkRat (120759) 1000000), (mkRat (264261) 500000)), ((mkRat (1817) 6250), (mkRat (376931) 500000)), ((mkRat (312759) 1000000), (mkRat (855571) 1000000)), ((mkRat (61679) 500000), (mkRat (3053) 5000)), ((mkRat (204583) 250000), 1), ((mkRat (405523) 1000000), (mkRat (440841) 500000)), ((mkRat (496863) 1000000), (mkRat (881473) 1000000)), ((mkRat (742227) 1000000), 1), ((mkRat (229263) 500000), (mkRat (881473) 1000000)), ((mkRat (20219) 62500), (mkRat (167699) 200000))] (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))) = true := by
  change bittt_node_rmpppmmmmpppmmmmmmpStage0.check .bittt bittt_node_rmpppmmmmpppmmmmmmpStage0Input (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))) && (bittt_node_rmpppmmmmpppmmmmmmpEnd.check .bittt bittt_node_rmpppmmmmpppmmmmmmpEndInput (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))) = true
  rw [bittt_node_rmpppmmmmpppmmmmmmpStage0_checked, bittt_node_rmpppmmmmpppmmmmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
