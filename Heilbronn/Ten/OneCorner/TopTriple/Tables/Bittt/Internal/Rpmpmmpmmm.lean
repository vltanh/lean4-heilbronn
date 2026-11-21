module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmpmmpmmm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpmmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-54138185861) 226750000000)),
    .box (0, 3, 9) true ((mkRat (2068947043) 56687500000)),
    .box (0, 4, 5) false ((mkRat (92748933) 3125000000)),
    .box (0, 4, 6) false ((mkRat (138675949) 3125000000)),
    .box (0, 4, 9) false ((mkRat (-2941207361) 6250000000)),
    .box (1, 2, 9) true ((mkRat (-24106033457) 250000000000)),
    .box (2, 4, 9) false ((mkRat (517879103) 250000000000)),
    .box (2, 6, 7) false ((mkRat (-3821757881) 100000000000)),
    .box (2, 6, 8) false ((mkRat (1104186809) 25000000000)),
    .box (2, 6, 9) false ((mkRat (7482643011) 125000000000)),
    .box (3, 5, 8) false ((mkRat (-377939947161) 18140000000000)),
    .box (3, 6, 8) false ((mkRat (5293230346973) 181400000000000)),
    .box (4, 5, 7) true ((mkRat (-3651266519) 500000000000)),
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 1, ((1, 8, 9), false)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (77125112247) 125000000000)),
    .plucker ⟨0, 1, 5, 6, 7⟩ ((0, 6, 7), false),
    .plucker ⟨0, 1, 5, 6, 8⟩ ((0, 6, 8), false),
    .plucker ⟨0, 1, 5, 7, 9⟩ ((0, 5, 9), false),
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), false),
    .plucker ⟨5, 0, 1, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨7, 0, 1, 5, 9⟩ ((5, 7, 9), false),
    .plucker ⟨7, 0, 3, 6, 9⟩ ((6, 7, 9), false),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (67251) 200000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (2480602627) 2834375000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [9], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 6, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (11890407607) 100000000000))),
    (.cost (1, 2, 4) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 8) false .box, ((mkRat (440903) 500000))),
    (.cap (0, 2, 3) true .box, ((mkRat (83851169823) 226750000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (918927) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (30973139) 31250000))),
    (.cap (0, 3, 7) true .box, ((mkRat (2498877097) 3125000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (5803262449) 6250000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (956500831) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (165095831) 200000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (212573637) 250000000))),
    (.cap (0, 6, 8) false .box, ((mkRat (313624587609) 500000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (5251569243) 7812500000))),
    (.cap (3, 4, 7) false .box, ((mkRat (713664787) 1000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (11150956019) 15625000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (329062414087) 500000000000)))], #[⟨.relation (.fan (0, 3, 4) 6), [48, 27, 9], ⟨areaIndex (0, 3, 6), false, ((mkRat (805141) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [49, 34, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (613641) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [57, 30, 35], ⟨areaIndex (4, 8, 9), false, ((mkRat (263831) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 13, 6, 9, 59], ⟨areaIndex (0, 4, 5), true, ((mkRat (13979) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [5, 14, 8, 62, 52], ⟨areaIndex (0, 3, 5), true, ((mkRat (136397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [5, 15, 8, 9, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (5113) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [5, 17, 7, 11, 51], ⟨areaIndex (0, 3, 8), true, ((mkRat (11501) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 8⟩), [11, 13, 9, 14, 54], ⟨areaIndex (0, 4, 5), true, ((mkRat (23337) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 7, 8, 9⟩), [11, 18, 12, 17, 51], ⟨areaIndex (0, 8, 9), true, ((mkRat (67477) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [25, 5, 30, 2, 60], ⟨areaIndex (2, 3, 4), true, ((mkRat (36683) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [30, 65, 35, 5, 57], ⟨areaIndex (0, 3, 9), true, ((mkRat (151517) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [29, 0, 23, 5, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (8127) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 66, 36, 5, 55], ⟨areaIndex (0, 4, 6), true, ((mkRat (68613) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [29, 71, 27, 11, 48], ⟨areaIndex (4, 6, 8), true, ((mkRat (103747) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [28, 11, 39, 5, 51], ⟨areaIndex (3, 4, 8), true, ((mkRat (11501) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [39, 12, 40, 11, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (67477) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [39, 67, 11, 44, 61], ⟨areaIndex (0, 7, 8), true, ((mkRat (73051) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [75, 30, 44, 5, 18, 73, 56], ⟨areaIndex (0, 8, 9), true, ((mkRat (34111) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 44, 73, 18, 11, 34, 50], ⟨areaIndex (4, 7, 9), true, ((mkRat (92983) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 48, 71], ⟨areaIndex (0, 3, 6), false, ((mkRat (152183) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [35, 69, 76], ⟨areaIndex (0, 3, 8), true, ((mkRat (12971) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 34, 77], ⟨areaIndex (3, 4, 7), true, ((mkRat (185983) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 74], ⟨areaIndex (3, 4, 8), true, ((mkRat (160477) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [36, 72, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (289747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [48, 27, 71, 64, 10, 80], ⟨areaIndex (4, 6, 7), true, ((mkRat (58309) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [48, 27, 71, 64, 11, 81], ⟨areaIndex (4, 6, 8), true, ((mkRat (21911) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [78, 31, 13, 63, 5, 71], ⟨areaIndex (0, 4, 5), true, ((mkRat (32891) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [78, 31, 13, 63, 0, 70, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (48763) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [49, 34, 18, 69, 11, 81, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (189409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [52, 82, 14, 85, 5, 79], ⟨areaIndex (0, 3, 5), true, ((mkRat (164753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [52, 82, 14, 85, 48, 81], ⟨areaIndex (3, 4, 5), false, ((mkRat (670357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [52, 82, 14, 85, 51, 39], ⟨areaIndex (4, 5, 7), false, ((mkRat (10648) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 4, false⟩, [52, 84, 15, 71, 52], ⟨areaIndex (0, 4, 6), false, ((mkRat (17477) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 8, true⟩, [53, 38, 16, 71, 52, 76], ⟨areaIndex (0, 6, 8), false, ((mkRat (574447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 4, true⟩, [92, 42, 14, 13, 71, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (134571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [89, 36, 31, 27, 5, 93], ⟨areaIndex (0, 4, 6), true, ((mkRat (28017) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [57, 87, 35, 30, 5, 79], ⟨areaIndex (0, 3, 9), true, ((mkRat (84069) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [57, 87, 35, 30, 48, 52], ⟨areaIndex (0, 4, 9), false, ((mkRat (420197) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 7, true⟩, [90, 41, 83, 36, 56, 58], ⟨areaIndex (3, 6, 7), false, ((mkRat (37923) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [48, 27, 94], ⟨areaIndex (0, 3, 6), false, ((mkRat (94757) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [35, 95, 76], ⟨areaIndex (0, 3, 8), true, ((mkRat (431693) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 35, 87], ⟨areaIndex (3, 4, 8), true, ((mkRat (375409) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [2, 11, 3, 99, 48], ⟨areaIndex (0, 2, 8), true, ((mkRat (8463) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 13, 88, 94, 98], ⟨areaIndex (0, 4, 5), true, ((mkRat (27563) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [5, 14, 99, 102, 52], ⟨areaIndex (0, 3, 5), true, ((mkRat (170671) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [5, 15, 99, 94, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (184529) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 7, 8, 9⟩), [11, 18, 12, 75, 51], ⟨areaIndex (0, 8, 9), true, ((mkRat (173483) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [30, 99, 35, 5, 57], ⟨areaIndex (0, 3, 9), true, ((mkRat (2661) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [100, 0, 23, 5, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (70447) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 102, 36, 5, 89], ⟨areaIndex (0, 4, 6), true, ((mkRat (28107) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [100, 108, 27, 11, 48], ⟨areaIndex (4, 6, 8), true, ((mkRat (29587) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [39, 12, 77, 11, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (101203) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [27, 13, 36, 104, 91], ⟨areaIndex (3, 5, 6), true, ((mkRat (98349) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [39, 105, 11, 44, 61], ⟨areaIndex (0, 7, 8), true, ((mkRat (152893) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [20, 14, 86, 101, 21, 11, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (106401) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [112, 30, 44, 5, 18, 100, 56], ⟨areaIndex (0, 8, 9), true, ((mkRat (182893) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 44, 100, 18, 11, 34, 50], ⟨areaIndex (4, 7, 9), true, ((mkRat (12173) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 48, 108], ⟨areaIndex (0, 3, 6), false, ((mkRat (378803) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [35, 106, 114], ⟨areaIndex (0, 3, 8), true, ((mkRat (446197) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 110], ⟨areaIndex (3, 4, 8), true, ((mkRat (194203) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [36, 109, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (76087) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [48, 27, 108, 104, 11, 118], ⟨areaIndex (4, 6, 8), true, ((mkRat (120191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [116, 111, 13, 103, 5, 108], ⟨areaIndex (0, 4, 5), true, ((mkRat (34773) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [116, 111, 13, 103, 0, 107, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (98879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 3, 7, true⟩, [116, 111, 13, 103, 49, 97], ⟨areaIndex (3, 5, 7), false, ((mkRat (658031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [52, 119, 14, 121, 5, 117], ⟨areaIndex (0, 3, 5), true, ((mkRat (173783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [52, 119, 14, 121, 48, 118], ⟨areaIndex (3, 4, 5), false, ((mkRat (323513) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 4, false⟩, [52, 120, 15, 108, 52], ⟨areaIndex (0, 4, 6), false, ((mkRat (426289) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [125, 36, 111, 27, 5, 121], ⟨areaIndex (0, 4, 6), true, ((mkRat (72893) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [125, 36, 111, 27, 56, 123], ⟨areaIndex (3, 6, 7), false, ((mkRat (60309) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [57, 110, 35, 30, 5, 117], ⟨areaIndex (0, 3, 9), true, ((mkRat (86097) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [113, 4, 121], ⟨areaIndex (0, 2, 4), true, ((mkRat (338493) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [48, 27, 127], ⟨areaIndex (0, 3, 6), false, ((mkRat (150471) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [35, 129, 114], ⟨areaIndex (0, 3, 8), true, ((mkRat (448087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [2, 11, 130, 132, 48], ⟨areaIndex (0, 2, 8), true, ((mkRat (218149) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 13, 124, 127, 131], ⟨areaIndex (0, 4, 5), true, ((mkRat (141857) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [5, 14, 132, 134, 52], ⟨areaIndex (0, 3, 5), true, ((mkRat (87801) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [5, 15, 132, 127, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (74987) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [30, 132, 35, 5, 57], ⟨areaIndex (0, 3, 9), true, ((mkRat (4311) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [118, 0, 23, 5, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (71179) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 134, 36, 5, 125], ⟨areaIndex (0, 4, 6), true, ((mkRat (18273) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [118, 139, 27, 11, 48], ⟨areaIndex (4, 6, 8), true, ((mkRat (24481) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [39, 12, 115, 11, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (208793) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [27, 13, 36, 136, 126], ⟨areaIndex (3, 5, 6), true, ((mkRat (20417) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [39, 114, 11, 44, 61], ⟨areaIndex (0, 7, 8), true, ((mkRat (154551) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [20, 14, 122, 133, 21, 11, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (53731) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [143, 30, 44, 5, 18, 118, 56], ⟨areaIndex (0, 8, 9), true, ((mkRat (92401) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 44, 118, 18, 11, 34, 50], ⟨areaIndex (4, 7, 9), true, ((mkRat (19607) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 48, 139], ⟨areaIndex (0, 3, 6), false, ((mkRat (751957) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [35, 137, 145], ⟨areaIndex (0, 3, 8), true, ((mkRat (225121) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 141], ⟨areaIndex (3, 4, 8), true, ((mkRat (394793) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [36, 140, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (61681) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [48, 27, 139, 136, 11, 149], ⟨areaIndex (4, 6, 8), true, ((mkRat (123347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [147, 142, 13, 135, 5, 139], ⟨areaIndex (0, 4, 5), true, ((mkRat (71189) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [147, 142, 13, 135, 0, 138, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (3097) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 3, 7, true⟩, [147, 142, 13, 135, 49, 128], ⟨areaIndex (3, 5, 7), false, ((mkRat (163711) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [52, 150, 14, 152, 5, 148], ⟨areaIndex (0, 3, 5), true, ((mkRat (176257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [52, 150, 14, 152, 48, 149], ⟨areaIndex (3, 4, 5), false, ((mkRat (640433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 4, false⟩, [52, 151, 15, 139, 52], ⟨areaIndex (0, 4, 6), false, ((mkRat (423133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [156, 36, 142, 27, 5, 152], ⟨areaIndex (0, 4, 6), true, ((mkRat (36941) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [156, 36, 142, 27, 56, 154], ⟨areaIndex (3, 6, 7), false, ((mkRat (601489) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [57, 141, 35, 30, 5, 148], ⟨areaIndex (0, 3, 9), true, ((mkRat (172721) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [144, 4, 152], ⟨areaIndex (0, 2, 4), true, ((mkRat (8571) 25000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [48, 27, 158], ⟨areaIndex (0, 3, 6), false, ((mkRat (750377) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [35, 160, 145], ⟨areaIndex (0, 3, 8), true, ((mkRat (450523) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [2, 11, 161, 163, 48], ⟨areaIndex (0, 2, 8), true, ((mkRat (55239) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 13, 155, 158, 162], ⟨areaIndex (0, 4, 5), true, ((mkRat (17897) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [5, 14, 163, 165, 52], ⟨areaIndex (0, 3, 5), true, ((mkRat (176741) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [5, 15, 163, 158, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (75289) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [30, 163, 35, 5, 57], ⟨areaIndex (0, 3, 9), true, ((mkRat (86379) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [149, 0, 23, 5, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (71539) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 165, 36, 5, 156], ⟨areaIndex (0, 4, 6), true, ((mkRat (3697) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [149, 170, 27, 11, 48], ⟨areaIndex (4, 6, 8), true, ((mkRat (62011) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [39, 12, 146, 11, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (104869) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [27, 13, 36, 167, 157], ⟨areaIndex (3, 5, 6), true, ((mkRat (51589) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [39, 145, 11, 44, 61], ⟨areaIndex (0, 7, 8), true, ((mkRat (19361) 125000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [20, 14, 153, 164, 21, 11, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (107833) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [174, 30, 44, 5, 18, 149, 56], ⟨areaIndex (0, 8, 9), true, ((mkRat (92839) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 44, 149, 18, 11, 34, 50], ⟨areaIndex (4, 7, 9), true, ((mkRat (19671) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 48, 170], ⟨areaIndex (0, 3, 6), false, ((mkRat (750261) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [35, 168, 176], ⟨areaIndex (0, 3, 8), true, ((mkRat (112859) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 172], ⟨areaIndex (3, 4, 8), true, ((mkRat (197869) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [36, 171, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (155011) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [48, 27, 170, 167, 11, 180], ⟨areaIndex (4, 6, 8), true, ((mkRat (124163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [178, 173, 13, 166, 5, 170], ⟨areaIndex (0, 4, 5), true, ((mkRat (143321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [178, 173, 13, 166, 0, 169, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (99207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 3, 7, true⟩, [178, 173, 13, 166, 49, 159], ⟨areaIndex (3, 5, 7), false, ((mkRat (653841) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [52, 181, 14, 183, 5, 179], ⟨areaIndex (0, 3, 5), true, ((mkRat (88489) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [52, 181, 14, 183, 48, 180], ⟨areaIndex (3, 4, 5), false, ((mkRat (127737) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 4, false⟩, [52, 182, 15, 170, 52], ⟨areaIndex (0, 4, 6), false, ((mkRat (422317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [187, 36, 173, 27, 5, 183], ⟨areaIndex (0, 4, 6), true, ((mkRat (74153) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [187, 36, 173, 27, 56, 185], ⟨areaIndex (3, 6, 7), false, ((mkRat (150259) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [57, 172, 35, 30, 5, 179], ⟨areaIndex (0, 3, 9), true, ((mkRat (172877) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [175, 4, 183], ⟨areaIndex (0, 2, 4), true, ((mkRat (172077) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [48, 27, 189], ⟨areaIndex (0, 3, 6), false, ((mkRat (149967) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [35, 191, 176], ⟨areaIndex (0, 3, 8), true, ((mkRat (90311) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [2, 11, 192, 194, 48], ⟨areaIndex (0, 2, 8), true, ((mkRat (27739) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 13, 186, 189, 193], ⟨areaIndex (0, 4, 5), true, ((mkRat (2871) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [5, 14, 194, 196, 52], ⟨areaIndex (0, 3, 5), true, ((mkRat (44281) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [5, 15, 194, 189, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (188463) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [30, 194, 35, 5, 57], ⟨areaIndex (0, 3, 9), true, ((mkRat (43223) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [180, 0, 23, 5, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (8949) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 196, 36, 5, 187], ⟨areaIndex (0, 4, 6), true, ((mkRat (148339) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [180, 201, 27, 11, 48], ⟨areaIndex (4, 6, 8), true, ((mkRat (124347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [39, 12, 177, 11, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (105101) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [27, 13, 36, 198, 188], ⟨areaIndex (3, 5, 6), true, ((mkRat (25871) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [39, 176, 11, 44, 61], ⟨areaIndex (0, 7, 8), true, ((mkRat (77521) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [20, 14, 184, 195, 21, 11, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (107967) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [205, 30, 44, 5, 18, 180, 56], ⟨areaIndex (0, 8, 9), true, ((mkRat (92911) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 44, 180, 18, 11, 34, 50], ⟨areaIndex (4, 7, 9), true, ((mkRat (39361) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 48, 201], ⟨areaIndex (0, 3, 6), false, ((mkRat (374901) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [35, 199, 207], ⟨areaIndex (0, 3, 8), true, ((mkRat (225857) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 203], ⟨areaIndex (3, 4, 8), true, ((mkRat (198101) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [36, 202, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (310347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [48, 27, 201, 198, 11, 211], ⟨areaIndex (4, 6, 8), true, ((mkRat (1944) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [209, 204, 13, 197, 5, 201], ⟨areaIndex (0, 4, 5), true, ((mkRat (143593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [209, 204, 13, 197, 0, 200, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (12403) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 3, 7, true⟩, [209, 204, 13, 197, 49, 190], ⟨areaIndex (3, 5, 7), false, ((mkRat (81693) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [52, 212, 14, 214, 5, 210], ⟨areaIndex (0, 3, 5), true, ((mkRat (22147) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [52, 212, 14, 214, 48, 211], ⟨areaIndex (3, 4, 5), false, ((mkRat (159537) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 4, false⟩, [52, 213, 15, 201, 52], ⟨areaIndex (0, 4, 6), false, ((mkRat (26379) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [218, 36, 204, 27, 5, 214], ⟨areaIndex (0, 4, 6), true, ((mkRat (14847) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [218, 36, 204, 27, 56, 216], ⟨areaIndex (3, 6, 7), false, ((mkRat (300449) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [57, 203, 35, 30, 5, 210], ⟨areaIndex (0, 3, 9), true, ((mkRat (172913) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [206, 4, 214], ⟨areaIndex (0, 2, 4), true, ((mkRat (4307) 12500))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [48, 27, 220], ⟨areaIndex (0, 3, 6), false, ((mkRat (749671) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [35, 222, 207], ⟨areaIndex (0, 3, 8), true, ((mkRat (90347) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [2, 11, 223, 225, 48], ⟨areaIndex (0, 2, 8), true, ((mkRat (2777) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 13, 217, 220, 224], ⟨areaIndex (0, 4, 5), true, ((mkRat (143659) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [5, 14, 225, 227, 52], ⟨areaIndex (0, 3, 5), true, ((mkRat (35443) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [5, 15, 225, 220, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (47131) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [30, 225, 35, 5, 57], ⟨areaIndex (0, 3, 9), true, ((mkRat (43229) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [211, 0, 23, 5, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (35809) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 227, 36, 5, 218], ⟨areaIndex (0, 4, 6), true, ((mkRat (464) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [211, 232, 27, 11, 48], ⟨areaIndex (4, 6, 8), true, ((mkRat (15559) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [39, 12, 208, 11, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (210271) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [27, 13, 36, 229, 219], ⟨areaIndex (3, 5, 6), true, ((mkRat (103573) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [39, 207, 11, 44, 61], ⟨areaIndex (0, 7, 8), true, ((mkRat (155067) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [20, 14, 215, 226, 21, 11, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (107999) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [236, 30, 44, 5, 18, 211, 56], ⟨areaIndex (0, 8, 9), true, ((mkRat (37177) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 44, 211, 18, 11, 34, 50], ⟨areaIndex (4, 7, 9), true, ((mkRat (196851) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 48, 232], ⟨areaIndex (0, 3, 6), false, ((mkRat (749661) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [35, 230, 238], ⟨areaIndex (0, 3, 8), true, ((mkRat (451801) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 234], ⟨areaIndex (3, 4, 8), true, ((mkRat (396271) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [36, 233, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (38809) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [48, 27, 232, 229, 11, 242], ⟨areaIndex (4, 6, 8), true, ((mkRat (124483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [240, 235, 13, 228, 5, 232], ⟨areaIndex (0, 4, 5), true, ((mkRat (143671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [240, 235, 13, 228, 0, 231, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (3101) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 3, 7, true⟩, [240, 235, 13, 228, 49, 221], ⟨areaIndex (3, 5, 7), false, ((mkRat (653459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [52, 243, 14, 245, 5, 241], ⟨areaIndex (0, 3, 5), true, ((mkRat (177233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 9, false⟩, [52, 243, 14, 245, 12, 238], ⟨areaIndex (0, 5, 9), true, ((mkRat (110539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [52, 243, 14, 245, 48, 242], ⟨areaIndex (3, 4, 5), false, ((mkRat (159501) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 4, false⟩, [52, 244, 15, 232, 52], ⟨areaIndex (0, 4, 6), false, ((mkRat (421997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [96, 37, 249, 245, 2, 68, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (100067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [250, 36, 235, 27, 5, 245], ⟨areaIndex (0, 4, 6), true, ((mkRat (29703) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [250, 36, 235, 27, 56, 247], ⟨areaIndex (3, 6, 7), false, ((mkRat (30043) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [57, 234, 35, 30, 5, 241], ⟨areaIndex (0, 3, 9), true, ((mkRat (43231) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [237, 4, 245], ⟨areaIndex (0, 2, 4), true, ((mkRat (34467) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [48, 27, 253], ⟨areaIndex (0, 3, 6), false, ((mkRat (374813) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [35, 255, 238], ⟨areaIndex (0, 3, 8), true, ((mkRat (451809) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [2, 11, 256, 258, 48], ⟨areaIndex (0, 2, 8), true, ((mkRat (44447) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 13, 248, 253, 257], ⟨areaIndex (0, 4, 5), true, ((mkRat (14369) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [5, 14, 258, 260, 52], ⟨areaIndex (0, 3, 5), true, ((mkRat (35449) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [5, 15, 258, 253, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (188543) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [30, 258, 35, 5, 57], ⟨areaIndex (0, 3, 9), true, ((mkRat (6917) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [242, 0, 23, 5, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (35811) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 260, 36, 5, 250], ⟨areaIndex (0, 4, 6), true, ((mkRat (74259) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [242, 265, 27, 11, 48], ⟨areaIndex (4, 6, 8), true, ((mkRat (62249) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [39, 12, 239, 11, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (3286) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [27, 13, 36, 262, 251], ⟨areaIndex (3, 5, 6), true, ((mkRat (103597) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [39, 238, 11, 44, 61], ⟨areaIndex (0, 7, 8), true, ((mkRat (155079) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [20, 14, 246, 259, 21, 11, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (108009) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [269, 30, 44, 5, 18, 242, 56], ⟨areaIndex (0, 8, 9), true, ((mkRat (23237) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 44, 242, 18, 11, 34, 50], ⟨areaIndex (4, 7, 9), true, ((mkRat (98429) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 48, 265], ⟨areaIndex (0, 3, 6), false, ((mkRat (749623) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [35, 263, 271], ⟨areaIndex (0, 3, 8), true, ((mkRat (451821) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 267], ⟨areaIndex (3, 4, 8), true, ((mkRat (24769) 62500))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [36, 266, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (155249) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [48, 27, 265, 262, 46, 47], ⟨areaIndex (0, 2, 6), false, ((mkRat (375209) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [48, 27, 265, 262, 11, 275], ⟨areaIndex (4, 6, 8), true, ((mkRat (124503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [273, 268, 13, 261, 5, 265], ⟨areaIndex (0, 4, 5), true, ((mkRat (143693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [273, 268, 13, 261, 0, 264, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (99233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 3, 7, true⟩, [273, 268, 13, 261, 49, 254], ⟨areaIndex (3, 5, 7), false, ((mkRat (130687) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [52, 276, 14, 279, 5, 274], ⟨areaIndex (0, 3, 5), true, ((mkRat (177249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [52, 276, 14, 279, 48, 275], ⟨areaIndex (3, 4, 5), false, ((mkRat (318981) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 4, false⟩, [52, 278, 15, 265, 52], ⟨areaIndex (0, 4, 6), false, ((mkRat (421977) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [283, 36, 268, 27, 5, 279], ⟨areaIndex (0, 4, 6), true, ((mkRat (9283) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [283, 36, 268, 27, 56, 281], ⟨areaIndex (3, 6, 7), false, ((mkRat (600849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [57, 267, 35, 30, 5, 274], ⟨areaIndex (0, 3, 9), true, ((mkRat (172927) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [270, 4, 279], ⟨areaIndex (0, 2, 4), true, ((mkRat (172351) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [48, 27, 285], ⟨areaIndex (0, 3, 6), false, ((mkRat (749613) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [35, 287, 271], ⟨areaIndex (0, 3, 8), true, ((mkRat (451823) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [2, 11, 288, 290, 48], ⟨areaIndex (0, 2, 8), true, ((mkRat (44451) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 13, 282, 285, 289], ⟨areaIndex (0, 4, 5), true, ((mkRat (143699) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [5, 14, 290, 292, 52], ⟨areaIndex (0, 3, 5), true, ((mkRat (177253) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [5, 15, 290, 285, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (47137) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [275, 0, 23, 5, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (8953) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 292, 36, 5, 283], ⟨areaIndex (0, 4, 6), true, ((mkRat (148529) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [275, 296, 27, 11, 48], ⟨areaIndex (4, 6, 8), true, ((mkRat (124507) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [39, 12, 272, 11, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (210309) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [27, 13, 36, 294, 284], ⟨areaIndex (3, 5, 6), true, ((mkRat (20721) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [39, 271, 11, 44, 61], ⟨areaIndex (0, 7, 8), true, ((mkRat (3877) 25000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [19, 292, 252, 0, 21, 5, 47], ⟨areaIndex (1, 3, 5), true, ((mkRat (58647) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [20, 14, 280, 291, 21, 11, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (27003) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [300, 30, 44, 5, 18, 275, 56], ⟨areaIndex (0, 8, 9), true, ((mkRat (1859) 10000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 44, 275, 18, 11, 34, 50], ⟨areaIndex (4, 7, 9), true, ((mkRat (196861) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 48, 296], ⟨areaIndex (0, 3, 6), false, ((mkRat (187403) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [35, 287, 303], ⟨areaIndex (0, 3, 8), true, ((mkRat (451827) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 298], ⟨areaIndex (3, 4, 8), true, ((mkRat (396309) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [36, 297, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (310507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [277, 26, 13, 4, 287, 25, 32], ⟨areaIndex (3, 5, 9), true, ((mkRat (20581) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [48, 27, 296, 294, 11, 307], ⟨areaIndex (4, 6, 8), true, ((mkRat (31127) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [305, 299, 13, 293, 5, 296], ⟨areaIndex (0, 4, 5), true, ((mkRat (1437) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 3, 7, true⟩, [305, 299, 13, 293, 49, 286], ⟨areaIndex (3, 5, 7), false, ((mkRat (163357) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [52, 308, 14, 311, 5, 306], ⟨areaIndex (0, 3, 5), true, ((mkRat (88627) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [52, 308, 14, 311, 48, 307], ⟨areaIndex (3, 4, 5), false, ((mkRat (637949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 7, 9, true⟩, [52, 308, 14, 311, 18, 304, 44], ⟨areaIndex (5, 7, 9), true, ((mkRat (104701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 4, false⟩, [52, 310, 15, 296, 52], ⟨areaIndex (0, 4, 6), false, ((mkRat (105493) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [314, 36, 299, 27, 5, 311], ⟨areaIndex (0, 4, 6), true, ((mkRat (37133) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [314, 36, 299, 27, 56, 312], ⟨areaIndex (3, 6, 7), false, ((mkRat (300423) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [57, 298, 35, 30, 5, 306], ⟨areaIndex (0, 3, 9), true, ((mkRat (2702) 15625))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [302, 4, 311], ⟨areaIndex (0, 2, 4), true, ((mkRat (43089) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [48, 27, 317], ⟨areaIndex (0, 3, 6), false, ((mkRat (749609) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [34, 319, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (22433) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [35, 319, 303], ⟨areaIndex (0, 3, 8), true, ((mkRat (112957) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [34, 309, 315], ⟨areaIndex (3, 5, 7), true, ((mkRat (150303) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [2, 11, 320, 323, 48], ⟨areaIndex (0, 2, 8), true, ((mkRat (222261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 13, 313, 317, 321], ⟨areaIndex (0, 4, 5), true, ((mkRat (143701) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [5, 14, 323, 326, 52], ⟨areaIndex (0, 3, 5), true, ((mkRat (35451) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [5, 15, 323, 317, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (377099) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [12, 14, 326, 303, 52], ⟨areaIndex (0, 5, 9), true, ((mkRat (110549) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [307, 317, 27, 11, 48], ⟨areaIndex (4, 6, 8), true, ((mkRat (124509) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [39, 12, 304, 11, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (210311) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [27, 13, 36, 328, 316], ⟨areaIndex (3, 5, 6), true, ((mkRat (51803) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [39, 303, 11, 44, 61], ⟨areaIndex (0, 7, 8), true, ((mkRat (155081) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [20, 14, 280, 325, 21, 11, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (108013) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [333, 30, 44, 5, 18, 307, 56], ⟨areaIndex (0, 8, 9), true, ((mkRat (185901) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 44, 307, 18, 11, 34, 50], ⟨areaIndex (4, 7, 9), true, ((mkRat (98431) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [301, 327, 1], ⟨areaIndex (0, 1, 3), true, ((mkRat (387549) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [35, 319, 335], ⟨areaIndex (0, 3, 8), true, ((mkRat (451829) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [330, 52, 15], ⟨areaIndex (0, 4, 6), false, ((mkRat (421971) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [329, 13, 43], ⟨areaIndex (0, 6, 9), true, ((mkRat (296549) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 34, 336], ⟨areaIndex (3, 4, 7), true, ((mkRat (191431) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 331], ⟨areaIndex (3, 4, 8), true, ((mkRat (396311) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [36, 330, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (310509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [321, 332, 13, 327, 0, 295, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (49617) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 3, 7, true⟩, [321, 332, 13, 327, 49, 318], ⟨areaIndex (3, 5, 7), false, ((mkRat (326713) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [52, 343, 14, 326, 48, 342], ⟨areaIndex (3, 4, 5), false, ((mkRat (637947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [96, 38, 340, 317, 333, 39, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (9987) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [346, 36, 332, 27, 5, 326], ⟨areaIndex (0, 4, 6), true, ((mkRat (148533) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [48, 27, 348], ⟨areaIndex (0, 3, 6), false, ((mkRat (93701) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 13, 327, 348, 349], ⟨areaIndex (0, 4, 5), true, ((mkRat (71851) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [342, 348, 27, 11, 48], ⟨areaIndex (4, 6, 8), true, ((mkRat (12451) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [39, 12, 336, 11, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (26289) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [27, 13, 36, 328, 339], ⟨areaIndex (3, 5, 6), true, ((mkRat (103607) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [342, 1, 11, 301, 338, 344, 48], ⟨areaIndex (1, 5, 8), true, ((mkRat (164553) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [354, 1, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (350553) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [334, 4, 350], ⟨areaIndex (0, 2, 4), true, ((mkRat (68943) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 352], ⟨areaIndex (3, 4, 8), true, ((mkRat (49539) 125000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [36, 351, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (31051) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 4, false⟩, [52, 358, 14, 350, 52], ⟨areaIndex (0, 4, 5), false, ((mkRat (42197) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [52, 358, 14, 350, 48, 357], ⟨areaIndex (3, 4, 5), false, ((mkRat (127589) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 7, true⟩, [96, 38, 340, 348, 51, 18], ⟨areaIndex (0, 6, 7), false, ((mkRat (332581) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [360, 36, 353, 27, 56, 345], ⟨areaIndex (3, 6, 7), false, ((mkRat (120169) 200000))⟩⟩]⟩,
   ⟨[⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 356 (0, 2, 4) true, [((mkRat (-68943) 200000), []), (1, [1])]⟩,
    ⟨.endpoint 337 (0, 1, 3) false, [((mkRat (-387549) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 11 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 355 (0, 1, 8) false, [((mkRat (-350553) 1000000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 24 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 33 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 341 (3, 4, 7) false, [((mkRat (-691431) 500000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 357 (3, 4, 8) false, [((mkRat (-174539) 125000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 39 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 21 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 324 (3, 5, 7) false, [((mkRat (-150303) 500000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 358 (4, 5, 8) true, [((mkRat (-31051) 100000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 351 (4, 6, 8) true, [((mkRat (-12451) 100000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 44 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 352 (4, 8, 9) false, [((mkRat (-26289) 125000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 30 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 336 (4, 7, 9) false, [((mkRat (-98431) 500000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 35 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 13 (0, 5, 6) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.endpoint 36 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 14 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 359 (0, 4, 5) false, [((mkRat (42197) 100000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 12 (0, 4, 9) false, [((mkRat (-347) 500), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 15 (0, 6, 8) false, [((mkRat (-279) 1000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 6, 0), true, ((mkRat (3049) 10000), (mkRat (79) 250), (mkRat (2641) 5000)), ⟨.record 33, (mkRat (93) 1000)⟩, ⟨.record 347, (mkRat (9987) 100000)⟩, ⟨.record 15, (mkRat (279) 1000)⟩, ⟨.record 322, (mkRat (22433) 62500)⟩, ⟨.record 362, (mkRat (120169) 200000)⟩, ⟨.record 328, (mkRat (377099) 1000000)⟩, ⟨.record 361, (mkRat (332581) 500000)⟩⟩, false, ⟨.record 349, (mkRat (93701) 125000)⟩⟩, [((mkRat (132043081) 100000000), [2, 6]), ((mkRat (-93701) 125000), [2, 8]), ((mkRat (-132043081) 100000000), [6, 9]), ((mkRat (-132043081) 100000000), [7]), ((mkRat (132043081) 100000000), [7, 8]), ((mkRat (93701) 125000), [9])]⟩],
    [⟨0, 2, true, ((mkRat (25301) 250000))⟩,
    ⟨1, 1, true, ((mkRat (68943) 200000))⟩,
    ⟨2, 0, true, ((mkRat (387549) 1000000))⟩,
    ⟨3, 3, false, ((mkRat (310083) 1000000))⟩,
    ⟨3, 10, true, ((mkRat (375163) 500000))⟩,
    ⟨4, 0, true, ((mkRat (397539) 1000000))⟩,
    ⟨5, 1, false, ((mkRat (918841) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (473689) 1000000))⟩,
    ⟨6, 10, false, ((mkRat (880907) 1000000))⟩,
    ⟨7, 9, true, ((mkRat (523323) 1000000))⟩,
    ⟨8, 11, true, ((mkRat (656167) 1000000))⟩,
    ⟨9, 9, false, ((mkRat (440983) 500000))⟩,
    ⟨10, 4, false, ((mkRat (312857) 500000))⟩,
    ⟨11, 4, false, ((mkRat (76873) 125000))⟩,
    ⟨12, 5, false, ((mkRat (302953) 500000))⟩,
    ⟨13, 7, false, ((mkRat (420987) 500000))⟩,
    ⟨14, 8, true, ((mkRat (867887) 1000000))⟩,
    ⟨15, 13, false, ((mkRat (183269) 250000))⟩,
    ⟨16, 13, true, ((mkRat (40353) 125000))⟩,
    ⟨17, 13, false, ((mkRat (350449) 500000))⟩,
    ⟨18, 12, false, ((mkRat (877629) 1000000))⟩,
    ⟨19, 4, true, ((mkRat (42097) 250000))⟩,
    ⟨20, 6, true, ((mkRat (113563) 500000))⟩,
    ⟨21, 5, true, ((mkRat (231001) 1000000))⟩,
    ⟨22, 4, false, ((mkRat (152463) 250000))⟩,
    ⟨23, 12, true, ((mkRat (362011) 500000))⟩,
    ⟨24, 7, true, ((mkRat (485899) 1000000))⟩,
    ⟨25, 6, false, ((mkRat (5677) 10000))⟩,
    ⟨0, 2, true, ((mkRat (50607) 500000))⟩,
    ⟨3, 3, false, ((mkRat (284847) 1000000))⟩,
    ⟨3, 10, true, ((mkRat (755023) 1000000))⟩,
    ⟨4, 0, true, ((mkRat (79589) 200000))⟩,
    ⟨5, 1, false, ((mkRat (229233) 250000))⟩,
    ⟨6, 10, false, ((mkRat (176177) 200000))⟩,
    ⟨7, 9, true, ((mkRat (523333) 1000000))⟩,
    ⟨8, 11, true, ((mkRat (328099) 500000))⟩,
    ⟨10, 0, true, ((mkRat (203603) 500000))⟩,
    ⟨12, 5, false, ((mkRat (121179) 200000))⟩,
    ⟨14, 8, true, ((mkRat (108817) 125000))⟩,
    ⟨16, 13, true, ((mkRat (81253) 250000))⟩,
    ⟨17, 13, false, ((mkRat (350417) 500000))⟩,
    ⟨18, 12, false, ((mkRat (438053) 500000))⟩,
    ⟨19, 4, true, ((mkRat (5399) 31250))⟩,
    ⟨20, 6, true, ((mkRat (28791) 125000))⟩,
    ⟨21, 5, true, ((mkRat (9371) 40000))⟩,
    ⟨22, 4, false, ((mkRat (297279) 500000))⟩,
    ⟨23, 12, true, ((mkRat (362113) 500000))⟩,
    ⟨24, 7, true, ((mkRat (97661) 200000))⟩,
    ⟨0, 2, true, ((mkRat (4057) 40000))⟩,
    ⟨3, 3, false, ((mkRat (178) 625))⟩,
    ⟨5, 1, false, ((mkRat (914709) 1000000))⟩,
    ⟨6, 10, false, ((mkRat (220213) 250000))⟩,
    ⟨7, 9, true, ((mkRat (65443) 125000))⟩,
    ⟨8, 11, true, ((mkRat (328207) 500000))⟩,
    ⟨10, 0, true, ((mkRat (16567) 40000))⟩,
    ⟨10, 1, true, ((mkRat (8677) 25000))⟩,
    ⟨12, 5, false, ((mkRat (302939) 500000))⟩,
    ⟨13, 7, false, ((mkRat (841963) 1000000))⟩,
    ⟨14, 8, true, ((mkRat (108883) 125000))⟩,
    ⟨16, 13, true, ((mkRat (326703) 1000000))⟩,
    ⟨17, 13, false, ((mkRat (700807) 1000000))⟩,
    ⟨18, 12, false, ((mkRat (875413) 1000000))⟩,
    ⟨19, 4, true, ((mkRat (10909) 62500))⟩,
    ⟨20, 6, true, ((mkRat (231283) 1000000))⟩,
    ⟨21, 5, true, ((mkRat (4713) 20000))⟩,
    ⟨22, 4, false, ((mkRat (23781) 40000))⟩,
    ⟨23, 12, true, ((mkRat (724383) 1000000))⟩,
    ⟨24, 7, true, ((mkRat (489091) 1000000))⟩],
    [((mkRat (16567) 40000), 1), ((mkRat (8677) 25000), (mkRat (914709) 1000000)), ((mkRat (4057) 40000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (178) 625)), ((mkRat (10909) 62500), (mkRat (23781) 40000)), ((mkRat (4713) 20000), (mkRat (302939) 500000)), ((mkRat (231283) 1000000), (mkRat (5677) 10000)), ((mkRat (489091) 1000000), (mkRat (841963) 1000000)), ((mkRat (108883) 125000), 1), ((mkRat (65443) 125000), (mkRat (440983) 500000)), ((mkRat (755023) 1000000), (mkRat (220213) 250000)), ((mkRat (328207) 500000), 1), ((mkRat (724383) 1000000), (mkRat (875413) 1000000)), ((mkRat (326703) 1000000), (mkRat (700807) 1000000))]⟩⟩

def bittt_node_rpmpmmpmmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-1181986539) 4535000000)),
    .box (0, 3, 9) true ((mkRat (5800655587) 226750000000)),
    .box (0, 4, 5) false ((mkRat (-310929) 156250000)),
    .box (0, 4, 6) false ((mkRat (5317539) 625000000)),
    .box (0, 4, 9) false ((mkRat (-327995729) 625000000)),
    .box (0, 6, 7) false ((mkRat (4666408461) 62500000000)),
    .box (0, 6, 9) false ((mkRat (43558928047) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-108512174427) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (77006556927) 1000000000000)),
    .box (2, 4, 9) false ((mkRat (-15467160027) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (16899947233) 200000000000)),
    .box (2, 6, 7) false ((mkRat (-7712064953) 125000000000)),
    .box (2, 6, 8) false ((mkRat (21098750187) 1000000000000)),
    .box (2, 6, 9) false ((mkRat (46878568611) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-12050741923627) 226750000000000)),
    .box (3, 6, 8) false ((mkRat (-1925979822543) 907000000000000)),
    .box (4, 5, 7) true ((mkRat (-8462193051) 125000000000)),
    .box (4, 5, 9) true ((mkRat (88833347199) 1000000000000)),
    .box (6, 8, 9) false ((mkRat (1719286847) 31250000000)),
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (3010973381) 5000000000)),
    .plucker ⟨0, 1, 5, 6, 8⟩ ((0, 6, 8), false),
    .plucker ⟨0, 1, 5, 7, 9⟩ ((0, 5, 9), false),
    .plucker ⟨5, 0, 1, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨7, 0, 1, 5, 9⟩ ((5, 7, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 8) true, ((mkRat (2847852139) 12500000000))),
    (.floor (0, 3, 4) true, ((mkRat (62738214) 70859375))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (4279063147) 14171875000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 6, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 8) false .box, ((mkRat (220213) 250000))),
    (.cap (0, 3, 4) true .box, ((mkRat (39622699) 40000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (3968091669) 5000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (36936871689) 40000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (118913801) 125000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (409902749) 500000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (845029621) 1000000000))),
    (.cap (0, 6, 8) false .box, ((mkRat (294913696657) 500000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (1614341013) 2500000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (707950687) 1000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (7079441109) 10000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (40268890731) 62500000000)))], #[⟨.relation (.fan (0, 3, 4) 6), [37, 21, 7], ⟨areaIndex (0, 3, 6), false, ((mkRat (100571) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [46, 24, 28], ⟨areaIndex (4, 8, 9), false, ((mkRat (104389) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 5, 7, 48], ⟨areaIndex (0, 4, 5), true, ((mkRat (28273) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 6, 50, 41], ⟨areaIndex (0, 3, 5), true, ((mkRat (35523) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [4, 12, 6, 7, 41], ⟨areaIndex (0, 3, 6), true, ((mkRat (83893) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 8⟩), [8, 10, 7, 11, 43], ⟨areaIndex (0, 4, 5), true, ((mkRat (15511) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 7, 8, 9⟩), [8, 15, 9, 14, 40], ⟨areaIndex (0, 8, 9), true, ((mkRat (13569) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [24, 6, 28, 4, 46], ⟨areaIndex (0, 3, 9), true, ((mkRat (6239) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [21, 53, 29, 4, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (72693) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [23, 56, 21, 8, 37], ⟨areaIndex (4, 6, 8), true, ((mkRat (21221) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [22, 8, 31, 4, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (290091) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [31, 9, 32, 8, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (13569) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [31, 54, 8, 35, 49], ⟨areaIndex (0, 7, 8), true, ((mkRat (147833) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [60, 24, 35, 4, 15, 58, 45], ⟨areaIndex (0, 8, 9), true, ((mkRat (173837) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 35, 58, 15, 8, 27, 39], ⟨areaIndex (4, 7, 9), true, ((mkRat (188279) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [21, 37, 56], ⟨areaIndex (0, 3, 6), false, ((mkRat (376091) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [28, 55, 61], ⟨areaIndex (0, 3, 8), true, ((mkRat (105703) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 28, 59], ⟨areaIndex (3, 4, 8), true, ((mkRat (32169) 100000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [29, 57, 33], ⟨areaIndex (4, 5, 8), true, ((mkRat (58421) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [37, 21, 56, 52, 8, 65], ⟨areaIndex (4, 6, 8), true, ((mkRat (112371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [63, 25, 10, 51, 4, 56], ⟨areaIndex (0, 4, 5), true, ((mkRat (68467) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [38, 27, 15, 55, 8, 65, 31], ⟨areaIndex (4, 8, 9), true, ((mkRat (190227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [41, 66, 11, 68, 4, 64], ⟨areaIndex (0, 3, 5), true, ((mkRat (171063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 4, false⟩, [41, 67, 12, 56, 41], ⟨areaIndex (0, 4, 6), false, ((mkRat (85687) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 8, true⟩, [42, 30, 13, 56, 41, 61], ⟨areaIndex (0, 6, 8), false, ((mkRat (558627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 4, true⟩, [72, 33, 11, 10, 56, 8], ⟨areaIndex (0, 4, 5), true, ((mkRat (6987) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [44, 29, 25, 21, 4, 73], ⟨areaIndex (0, 4, 6), true, ((mkRat (3691) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [46, 69, 28, 24, 4, 64], ⟨areaIndex (0, 3, 9), true, ((mkRat (171853) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [46, 69, 28, 24, 37, 41], ⟨areaIndex (0, 4, 9), false, ((mkRat (104751) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [37, 21, 74], ⟨areaIndex (0, 3, 6), false, ((mkRat (93741) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [28, 75, 61], ⟨areaIndex (0, 3, 8), true, ((mkRat (43869) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 28, 69], ⟨areaIndex (3, 4, 8), true, ((mkRat (376227) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 70, 74, 77], ⟨areaIndex (0, 4, 5), true, ((mkRat (35869) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 78, 80, 41], ⟨areaIndex (0, 3, 5), true, ((mkRat (2769) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [4, 12, 78, 74, 41], ⟨areaIndex (0, 3, 6), true, ((mkRat (95081) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 7, 8, 9⟩), [8, 15, 9, 60, 40], ⟨areaIndex (0, 8, 9), true, ((mkRat (43923) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [24, 78, 28, 4, 46], ⟨areaIndex (0, 3, 9), true, ((mkRat (173939) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [21, 80, 29, 4, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (148179) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [79, 85, 21, 8, 37], ⟨areaIndex (4, 6, 8), true, ((mkRat (30359) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [31, 9, 62, 8, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (102599) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [21, 10, 29, 82, 71], ⟨areaIndex (3, 5, 6), true, ((mkRat (12843) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [31, 83, 8, 35, 49], ⟨areaIndex (0, 7, 8), true, ((mkRat (154961) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [89, 24, 35, 4, 15, 79, 45], ⟨areaIndex (0, 8, 9), true, ((mkRat (23261) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 35, 79, 15, 8, 27, 39], ⟨areaIndex (4, 7, 9), true, ((mkRat (98477) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [21, 37, 85], ⟨areaIndex (0, 3, 6), false, ((mkRat (749389) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [28, 84, 90], ⟨areaIndex (0, 3, 8), true, ((mkRat (453027) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 28, 87], ⟨areaIndex (3, 4, 8), true, ((mkRat (195599) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [29, 86, 33], ⟨areaIndex (4, 5, 8), true, ((mkRat (76859) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [37, 21, 85, 82, 8, 94], ⟨areaIndex (4, 6, 8), true, ((mkRat (4947) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [92, 88, 10, 81, 4, 85], ⟨areaIndex (0, 4, 5), true, ((mkRat (144919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [41, 95, 11, 97, 4, 93], ⟨areaIndex (0, 3, 5), true, ((mkRat (90261) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [41, 95, 11, 97, 37, 94], ⟨areaIndex (3, 4, 5), false, ((mkRat (316969) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 4, false⟩, [41, 96, 12, 85, 41], ⟨areaIndex (0, 4, 6), false, ((mkRat (417131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [99, 29, 88, 21, 4, 97], ⟨areaIndex (0, 4, 6), true, ((mkRat (37787) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [46, 87, 28, 24, 4, 93], ⟨areaIndex (0, 3, 9), true, ((mkRat (87911) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [37, 21, 101], ⟨areaIndex (0, 3, 6), false, ((mkRat (37321) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [28, 102, 90], ⟨areaIndex (0, 3, 8), true, ((mkRat (45491) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 98, 101, 103], ⟨areaIndex (0, 4, 5), true, ((mkRat (14687) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 104, 105, 41], ⟨areaIndex (0, 3, 5), true, ((mkRat (90969) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [4, 12, 104, 101, 41], ⟨areaIndex (0, 3, 6), true, ((mkRat (48149) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [24, 104, 28, 4, 46], ⟨areaIndex (0, 3, 9), true, ((mkRat (17607) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [94, 0, 19, 4, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (72409) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [21, 105, 29, 4, 99], ⟨areaIndex (0, 4, 6), true, ((mkRat (75717) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [94, 110, 21, 8, 37], ⟨areaIndex (4, 6, 8), true, ((mkRat (124961) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [31, 9, 91, 8, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (211527) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [21, 10, 29, 107, 100], ⟨areaIndex (3, 5, 6), true, ((mkRat (106613) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [31, 90, 8, 35, 49], ⟨areaIndex (0, 7, 8), true, ((mkRat (156813) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [114, 24, 35, 4, 15, 94, 45], ⟨areaIndex (0, 8, 9), true, ((mkRat (94149) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 35, 94, 15, 8, 27, 39], ⟨areaIndex (4, 7, 9), true, ((mkRat (99231) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [21, 37, 110], ⟨areaIndex (0, 3, 6), false, ((mkRat (373067) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [28, 108, 115], ⟨areaIndex (0, 3, 8), true, ((mkRat (57171) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 28, 112], ⟨areaIndex (3, 4, 8), true, ((mkRat (397527) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [29, 111, 33], ⟨areaIndex (4, 5, 8), true, ((mkRat (310961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [37, 21, 110, 107, 8, 119], ⟨areaIndex (4, 6, 8), true, ((mkRat (15741) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [117, 113, 10, 106, 4, 110], ⟨areaIndex (0, 4, 5), true, ((mkRat (147283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [117, 113, 10, 106, 0, 109, 18], ⟨areaIndex (1, 4, 5), true, ((mkRat (49729) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [41, 120, 11, 122, 4, 118], ⟨areaIndex (0, 3, 5), true, ((mkRat (11413) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [41, 120, 11, 122, 37, 119], ⟨areaIndex (3, 4, 5), false, ((mkRat (628817) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 4, false⟩, [41, 121, 12, 110, 41], ⟨areaIndex (0, 4, 6), false, ((mkRat (207439) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [125, 29, 113, 21, 4, 122], ⟨areaIndex (0, 4, 6), true, ((mkRat (152729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [46, 112, 28, 24, 4, 118], ⟨areaIndex (0, 3, 9), true, ((mkRat (176393) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [37, 21, 127], ⟨areaIndex (0, 3, 6), false, ((mkRat (744839) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [28, 128, 115], ⟨areaIndex (0, 3, 8), true, ((mkRat (457691) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 124, 127, 129], ⟨areaIndex (0, 4, 5), true, ((mkRat (18499) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 130, 131, 41], ⟨areaIndex (0, 3, 5), true, ((mkRat (91531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [4, 12, 130, 127, 41], ⟨areaIndex (0, 3, 6), true, ((mkRat (386587) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [119, 0, 19, 4, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (2274) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [21, 131, 29, 4, 125], ⟨areaIndex (0, 4, 6), true, ((mkRat (152833) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [119, 135, 21, 8, 37], ⟨areaIndex (4, 6, 8), true, ((mkRat (12649) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [31, 9, 116, 8, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (212627) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [21, 10, 29, 133, 126], ⟨areaIndex (3, 5, 6), true, ((mkRat (21501) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [31, 115, 8, 35, 49], ⟨areaIndex (0, 7, 8), true, ((mkRat (157207) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [16, 11, 123, 3, 17, 8, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (21763) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [139, 24, 35, 4, 15, 119, 45], ⟨areaIndex (0, 8, 9), true, ((mkRat (94591) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 35, 119, 15, 8, 27, 39], ⟨areaIndex (4, 7, 9), true, ((mkRat (1991) 10000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [21, 37, 135], ⟨areaIndex (0, 3, 6), false, ((mkRat (148947) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [119, 4, 41], ⟨areaIndex (0, 3, 8), true, ((mkRat (463111) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 28, 137], ⟨areaIndex (3, 4, 8), true, ((mkRat (398627) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [29, 136, 33], ⟨areaIndex (4, 5, 8), true, ((mkRat (31249) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [37, 21, 135, 133, 8, 145], ⟨areaIndex (4, 6, 8), true, ((mkRat (6333) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [143, 138, 10, 132, 4, 135], ⟨areaIndex (0, 4, 5), true, ((mkRat (37033) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [143, 138, 10, 132, 0, 134, 18], ⟨areaIndex (1, 4, 5), true, ((mkRat (2489) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [41, 146, 11, 148, 4, 144], ⟨areaIndex (0, 3, 5), true, ((mkRat (4603) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [41, 146, 11, 148, 37, 145], ⟨areaIndex (3, 4, 5), false, ((mkRat (627181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 4, false⟩, [41, 147, 12, 135, 41], ⟨areaIndex (0, 4, 6), false, ((mkRat (207073) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [151, 29, 138, 21, 4, 148], ⟨areaIndex (0, 4, 6), true, ((mkRat (153253) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [140, 2, 148], ⟨areaIndex (0, 2, 4), true, ((mkRat (349947) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [37, 21, 153], ⟨areaIndex (0, 3, 6), false, ((mkRat (148863) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [1, 8, 154, 144, 37], ⟨areaIndex (0, 2, 8), true, ((mkRat (57191) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 150, 153, 155], ⟨areaIndex (0, 4, 5), true, ((mkRat (18567) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 144, 157, 41], ⟨areaIndex (0, 3, 5), true, ((mkRat (46087) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [4, 12, 144, 153, 41], ⟨areaIndex (0, 3, 6), true, ((mkRat (387893) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [145, 0, 19, 4, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (7283) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [21, 157, 29, 4, 151], ⟨areaIndex (0, 4, 6), true, ((mkRat (153313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [145, 161, 21, 8, 37], ⟨areaIndex (4, 6, 8), true, ((mkRat (126853) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [31, 9, 142, 8, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (53273) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [21, 10, 29, 159, 152], ⟨areaIndex (3, 5, 6), true, ((mkRat (26997) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [31, 141, 8, 35, 49], ⟨areaIndex (0, 7, 8), true, ((mkRat (31473) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [16, 11, 149, 156, 17, 8, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (108947) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [165, 24, 35, 4, 15, 145, 45], ⟨areaIndex (0, 8, 9), true, ((mkRat (189347) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 35, 145, 15, 8, 27, 39], ⟨areaIndex (4, 7, 9), true, ((mkRat (19921) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [21, 37, 161], ⟨areaIndex (0, 3, 6), false, ((mkRat (148851) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [145, 4, 41], ⟨areaIndex (0, 3, 8), true, ((mkRat (464211) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 28, 163], ⟨areaIndex (3, 4, 8), true, ((mkRat (99773) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [29, 162, 33], ⟨areaIndex (4, 5, 8), true, ((mkRat (312853) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [37, 21, 161, 159, 8, 171], ⟨areaIndex (4, 6, 8), true, ((mkRat (5077) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [169, 164, 10, 158, 4, 161], ⟨areaIndex (0, 4, 5), true, ((mkRat (14861) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [169, 164, 10, 158, 0, 160, 18], ⟨areaIndex (1, 4, 5), true, ((mkRat (4979) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [41, 172, 11, 174, 4, 170], ⟨areaIndex (0, 3, 5), true, ((mkRat (184589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [41, 172, 11, 174, 37, 171], ⟨areaIndex (3, 4, 5), false, ((mkRat (313143) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 4, false⟩, [41, 173, 12, 161, 41], ⟨areaIndex (0, 4, 6), false, ((mkRat (413881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [177, 29, 164, 21, 4, 174], ⟨areaIndex (0, 4, 6), true, ((mkRat (153543) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [166, 2, 174], ⟨areaIndex (0, 2, 4), true, ((mkRat (350557) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [37, 21, 179], ⟨areaIndex (0, 3, 6), false, ((mkRat (29761) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [1, 8, 180, 170, 37], ⟨areaIndex (0, 2, 8), true, ((mkRat (114719) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 176, 179, 181], ⟨areaIndex (0, 4, 5), true, ((mkRat (148763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 170, 183, 41], ⟨areaIndex (0, 3, 5), true, ((mkRat (46169) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [4, 12, 170, 179, 41], ⟨areaIndex (0, 3, 6), true, ((mkRat (388263) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [171, 0, 19, 4, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (145713) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [21, 183, 29, 4, 177], ⟨areaIndex (0, 4, 6), true, ((mkRat (76783) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [171, 187, 21, 8, 37], ⟨areaIndex (4, 6, 8), true, ((mkRat (127027) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [31, 9, 168, 8, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (213173) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [21, 10, 29, 185, 178], ⟨areaIndex (3, 5, 6), true, ((mkRat (5407) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [31, 167, 8, 35, 49], ⟨areaIndex (0, 7, 8), true, ((mkRat (78697) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [16, 11, 175, 182, 17, 8, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (109029) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [191, 24, 35, 4, 15, 171, 45], ⟨areaIndex (0, 8, 9), true, ((mkRat (47353) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 35, 171, 15, 8, 27, 39], ⟨areaIndex (4, 7, 9), true, ((mkRat (199257) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [21, 37, 187], ⟨areaIndex (0, 3, 6), false, ((mkRat (372001) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [171, 4, 41], ⟨areaIndex (0, 3, 8), true, ((mkRat (116169) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 28, 189], ⟨areaIndex (3, 4, 8), true, ((mkRat (399173) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [29, 188, 33], ⟨areaIndex (4, 5, 8), true, ((mkRat (313027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [37, 21, 187, 185, 8, 197], ⟨areaIndex (4, 6, 8), true, ((mkRat (127039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [195, 190, 10, 184, 4, 187], ⟨areaIndex (0, 4, 5), true, ((mkRat (148791) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [195, 190, 10, 184, 0, 186, 18], ⟨areaIndex (1, 4, 5), true, ((mkRat (99589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [41, 198, 11, 200, 4, 196], ⟨areaIndex (0, 3, 5), true, ((mkRat (23097) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [41, 198, 11, 200, 37, 197], ⟨areaIndex (3, 4, 5), false, ((mkRat (125193) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 4, false⟩, [41, 199, 12, 187, 41], ⟨areaIndex (0, 4, 6), false, ((mkRat (413767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [203, 29, 190, 21, 4, 200], ⟨areaIndex (0, 4, 6), true, ((mkRat (9603) 62500))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [192, 2, 200], ⟨areaIndex (0, 2, 4), true, ((mkRat (17541) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [37, 21, 205], ⟨areaIndex (0, 3, 6), false, ((mkRat (9299) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [1, 8, 206, 196, 37], ⟨areaIndex (0, 2, 8), true, ((mkRat (114863) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 202, 205, 207], ⟨areaIndex (0, 4, 5), true, ((mkRat (148849) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 196, 209, 41], ⟨areaIndex (0, 3, 5), true, ((mkRat (184809) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [4, 12, 196, 205, 41], ⟨areaIndex (0, 3, 6), true, ((mkRat (388409) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [9, 11, 209, 193, 41], ⟨areaIndex (0, 5, 9), true, ((mkRat (113119) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [197, 0, 19, 4, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (72861) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [21, 209, 29, 4, 203], ⟨areaIndex (0, 4, 6), true, ((mkRat (153657) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [197, 214, 21, 8, 37], ⟨areaIndex (4, 6, 8), true, ((mkRat (31769) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [31, 9, 194, 8, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (213207) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [21, 10, 29, 211, 204], ⟨areaIndex (3, 5, 6), true, ((mkRat (108203) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [31, 193, 8, 35, 49], ⟨areaIndex (0, 7, 8), true, ((mkRat (78703) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [16, 11, 201, 208, 17, 8, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (109063) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [218, 24, 35, 4, 15, 197, 45], ⟨areaIndex (0, 8, 9), true, ((mkRat (11839) 62500))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 35, 197, 15, 8, 27, 39], ⟨areaIndex (4, 7, 9), true, ((mkRat (39853) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [21, 37, 214], ⟨areaIndex (0, 3, 6), false, ((mkRat (743911) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [197, 4, 41], ⟨areaIndex (0, 3, 8), true, ((mkRat (464757) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [212, 10, 34], ⟨areaIndex (0, 6, 9), true, ((mkRat (299119) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 28, 216], ⟨areaIndex (3, 4, 8), true, ((mkRat (399207) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [29, 215, 33], ⟨areaIndex (4, 5, 8), true, ((mkRat (78269) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [37, 21, 214, 211, 8, 225], ⟨areaIndex (4, 6, 8), true, ((mkRat (127081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [222, 217, 10, 210, 4, 214], ⟨areaIndex (0, 4, 5), true, ((mkRat (148859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [222, 217, 10, 210, 0, 213, 18], ⟨areaIndex (1, 4, 5), true, ((mkRat (99591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [41, 226, 11, 228, 4, 223], ⟨areaIndex (0, 3, 5), true, ((mkRat (184829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [41, 226, 11, 228, 37, 225], ⟨areaIndex (3, 4, 5), false, ((mkRat (625843) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 4, false⟩, [41, 227, 12, 214, 41], ⟨areaIndex (0, 4, 6), false, ((mkRat (16549) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [76, 30, 224, 214, 218, 31, 35], ⟨areaIndex (6, 7, 8), true, ((mkRat (100147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [231, 29, 217, 21, 4, 228], ⟨areaIndex (0, 4, 6), true, ((mkRat (153689) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [219, 2, 228], ⟨areaIndex (0, 2, 4), true, ((mkRat (175461) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [37, 21, 234], ⟨areaIndex (0, 3, 6), false, ((mkRat (743879) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [1, 8, 235, 223, 37], ⟨areaIndex (0, 2, 8), true, ((mkRat (229803) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 230, 234, 236], ⟨areaIndex (0, 4, 5), true, ((mkRat (74439) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 223, 238, 41], ⟨areaIndex (0, 3, 5), true, ((mkRat (4621) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [4, 12, 223, 234, 41], ⟨areaIndex (0, 3, 6), true, ((mkRat (12139) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [21, 238, 29, 4, 231], ⟨areaIndex (0, 4, 6), true, ((mkRat (153691) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [225, 241, 21, 8, 37], ⟨areaIndex (4, 6, 8), true, ((mkRat (25419) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [31, 9, 221, 8, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (213213) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [21, 10, 29, 240, 232], ⟨areaIndex (3, 5, 6), true, ((mkRat (108223) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [31, 220, 8, 35, 49], ⟨areaIndex (0, 7, 8), true, ((mkRat (4919) 31250))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [16, 11, 229, 237, 17, 8, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (109073) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [245, 24, 35, 4, 15, 225, 45], ⟨areaIndex (0, 8, 9), true, ((mkRat (189429) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 35, 225, 15, 8, 27, 39], ⟨areaIndex (4, 7, 9), true, ((mkRat (199269) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [21, 37, 241], ⟨areaIndex (0, 3, 6), false, ((mkRat (743877) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [225, 4, 41], ⟨areaIndex (0, 3, 8), true, ((mkRat (464791) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 28, 243], ⟨areaIndex (3, 4, 8), true, ((mkRat (399213) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [29, 242, 33], ⟨areaIndex (4, 5, 8), true, ((mkRat (62619) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [37, 21, 241, 240, 8, 251], ⟨areaIndex (4, 6, 8), true, ((mkRat (15887) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [249, 244, 10, 239, 4, 241], ⟨areaIndex (0, 4, 5), true, ((mkRat (148881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [41, 252, 11, 254, 4, 250], ⟨areaIndex (0, 3, 5), true, ((mkRat (11553) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [41, 252, 11, 254, 37, 251], ⟨areaIndex (3, 4, 5), false, ((mkRat (125161) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 4, false⟩, [41, 253, 12, 241, 41], ⟨areaIndex (0, 4, 6), false, ((mkRat (41371) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [256, 29, 244, 21, 4, 254], ⟨areaIndex (0, 4, 6), true, ((mkRat (153701) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [246, 2, 254], ⟨areaIndex (0, 2, 4), true, ((mkRat (175477) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [37, 21, 258], ⟨areaIndex (0, 3, 6), false, ((mkRat (743867) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [1, 8, 259, 250, 37], ⟨areaIndex (0, 2, 8), true, ((mkRat (22983) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 255, 258, 260], ⟨areaIndex (0, 4, 5), true, ((mkRat (148887) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 250, 262, 41], ⟨areaIndex (0, 3, 5), true, ((mkRat (184851) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [4, 12, 250, 258, 41], ⟨areaIndex (0, 3, 6), true, ((mkRat (388461) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [9, 11, 262, 247, 41], ⟨areaIndex (0, 5, 9), true, ((mkRat (113131) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [251, 0, 19, 4, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (145727) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [21, 262, 29, 4, 256], ⟨areaIndex (0, 4, 6), true, ((mkRat (76851) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [251, 267, 21, 8, 37], ⟨areaIndex (4, 6, 8), true, ((mkRat (1271) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [31, 9, 248, 8, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (6663) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [21, 10, 29, 264, 257], ⟨areaIndex (3, 5, 6), true, ((mkRat (10823) 100000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [16, 11, 229, 261, 17, 8, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (27269) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [21, 37, 267], ⟨areaIndex (0, 3, 6), false, ((mkRat (371933) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [251, 4, 41], ⟨areaIndex (0, 3, 8), true, ((mkRat (464797) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [265, 10, 34], ⟨areaIndex (0, 6, 9), true, ((mkRat (299131) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 28, 269], ⟨areaIndex (3, 4, 8), true, ((mkRat (24951) 62500))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [29, 268, 33], ⟨areaIndex (4, 5, 8), true, ((mkRat (3131) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [37, 21, 267, 264, 8, 275], ⟨areaIndex (4, 6, 8), true, ((mkRat (127101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [272, 270, 10, 263, 4, 267], ⟨areaIndex (0, 4, 5), true, ((mkRat (18611) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [272, 270, 10, 263, 0, 266, 18], ⟨areaIndex (1, 4, 5), true, ((mkRat (12449) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [41, 276, 11, 278, 4, 273], ⟨areaIndex (0, 3, 5), true, ((mkRat (184853) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [41, 276, 11, 278, 37, 275], ⟨areaIndex (3, 4, 5), false, ((mkRat (625793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 4, false⟩, [41, 277, 12, 267, 41], ⟨areaIndex (0, 4, 6), false, ((mkRat (82741) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [281, 29, 270, 21, 4, 278], ⟨areaIndex (0, 4, 6), true, ((mkRat (30741) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [46, 269, 28, 24, 4, 273], ⟨areaIndex (0, 3, 9), true, ((mkRat (177369) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [271, 2, 278], ⟨areaIndex (0, 2, 4), true, ((mkRat (87741) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [37, 21, 283], ⟨areaIndex (0, 3, 6), false, ((mkRat (743863) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [27, 284, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (363369) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [1, 8, 285, 273, 37], ⟨areaIndex (0, 2, 8), true, ((mkRat (57459) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 280, 283, 286], ⟨areaIndex (0, 4, 5), true, ((mkRat (14889) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [4, 12, 273, 283, 41], ⟨areaIndex (0, 3, 6), true, ((mkRat (24279) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [275, 283, 21, 8, 37], ⟨areaIndex (4, 6, 8), true, ((mkRat (63551) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [21, 10, 29, 290, 282], ⟨areaIndex (3, 5, 6), true, ((mkRat (13529) 125000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [16, 11, 279, 288, 17, 8, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (109077) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 35, 275, 15, 8, 27, 39], ⟨areaIndex (4, 7, 9), true, ((mkRat (19927) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [293, 2, 289], ⟨areaIndex (0, 2, 4), true, ((mkRat (350967) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [275, 4, 41], ⟨areaIndex (0, 3, 8), true, ((mkRat (581) 1250))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 27, 294], ⟨areaIndex (3, 4, 7), true, ((mkRat (38527) 100000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [29, 291, 33], ⟨areaIndex (4, 5, 8), true, ((mkRat (156551) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 4, false⟩, [41, 298, 11, 289, 41], ⟨areaIndex (0, 4, 5), false, ((mkRat (51713) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [41, 298, 11, 289, 37, 275], ⟨areaIndex (3, 4, 5), false, ((mkRat (625789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 3, false⟩, [41, 291, 12, 283, 4, 296], ⟨areaIndex (0, 3, 6), true, ((mkRat (77693) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 7, true⟩, [76, 30, 274, 283, 40, 15], ⟨areaIndex (0, 6, 7), false, ((mkRat (654193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [300, 29, 292, 21, 45, 47], ⟨areaIndex (3, 6, 7), false, ((mkRat (296641) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 1 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 295 (0, 2, 4) true, [((mkRat (-350967) 1000000), []), (1, [1])]⟩,
    ⟨.endpoint 8 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 20 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 26 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 297 (3, 4, 7) false, [((mkRat (-138527) 100000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 275 (3, 4, 8) false, [((mkRat (-87451) 62500), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 31 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 17 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 298 (4, 5, 8) true, [((mkRat (-156551) 500000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 291 (4, 6, 8) true, [((mkRat (-63551) 500000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 35 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 24 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 294 (4, 7, 9) false, [((mkRat (-19927) 100000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 28 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 10 (0, 5, 6) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.endpoint 29 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 11 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 299 (0, 4, 5) false, [((mkRat (51713) 125000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 9 (0, 4, 9) false, [((mkRat (-347) 500), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 12 (0, 6, 8) false, [((mkRat (-279) 1000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 6, 0), true, ((mkRat (3049) 10000), (mkRat (791) 2500), (mkRat (2641) 5000)), ⟨.record 26, (mkRat (93) 1000)⟩, ⟨.record 233, (mkRat (100147) 1000000)⟩, ⟨.record 12, (mkRat (279) 1000)⟩, ⟨.record 287, (mkRat (363369) 1000000)⟩, ⟨.record 303, (mkRat (296641) 500000)⟩, ⟨.record 301, (mkRat (77693) 200000)⟩, ⟨.record 302, (mkRat (654193) 1000000)⟩⟩, false, ⟨.record 286, (mkRat (743863) 1000000)⟩⟩, [((mkRat (5285401) 4000000), [2, 6]), ((mkRat (-743863) 1000000), [2, 8]), ((mkRat (-5285401) 4000000), [6, 9]), ((mkRat (-5285401) 4000000), [7]), ((mkRat (5285401) 4000000), [7, 8]), ((mkRat (743863) 1000000), [9])]⟩],
    [⟨0, 2, true, ((mkRat (101671) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (350967) 1000000))⟩,
    ⟨2, 3, false, ((mkRat (17791) 62500))⟩,
    ⟨2, 10, true, ((mkRat (377523) 500000))⟩,
    ⟨3, 1, false, ((mkRat (457133) 500000))⟩,
    ⟨4, 10, false, ((mkRat (176163) 200000))⟩,
    ⟨5, 9, true, ((mkRat (131611) 250000))⟩,
    ⟨6, 11, true, ((mkRat (329933) 500000))⟩,
    ⟨7, 9, false, ((mkRat (27561) 31250))⟩,
    ⟨8, 0, true, ((mkRat (26061) 62500))⟩,
    ⟨9, 5, false, ((mkRat (60257) 100000))⟩,
    ⟨10, 7, false, ((mkRat (419333) 500000))⟩,
    ⟨11, 8, true, ((mkRat (174321) 200000))⟩,
    ⟨12, 13, true, ((mkRat (163801) 500000))⟩,
    ⟨13, 13, false, ((mkRat (349061) 500000))⟩,
    ⟨14, 12, false, ((mkRat (437521) 500000))⟩,
    ⟨15, 4, true, ((mkRat (43969) 250000))⟩,
    ⟨16, 6, true, ((mkRat (58041) 250000))⟩,
    ⟨17, 5, true, ((mkRat (118671) 500000))⟩,
    ⟨18, 4, false, ((mkRat (58523) 100000))⟩,
    ⟨19, 12, true, ((mkRat (362233) 500000))⟩,
    ⟨20, 7, true, ((mkRat (245339) 500000))⟩,
    ⟨21, 6, false, ((mkRat (562957) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (2543) 25000))⟩,
    ⟨2, 3, false, ((mkRat (283111) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (755367) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (91381) 100000))⟩,
    ⟨4, 10, false, ((mkRat (176161) 200000))⟩,
    ⟨5, 9, true, ((mkRat (526493) 1000000))⟩,
    ⟨6, 11, true, ((mkRat (329959) 500000))⟩,
    ⟨8, 0, true, ((mkRat (13123) 31250))⟩,
    ⟨8, 1, true, ((mkRat (352551) 1000000))⟩,
    ⟨11, 8, true, ((mkRat (871917) 1000000))⟩,
    ⟨12, 13, true, ((mkRat (82003) 250000))⟩,
    ⟨13, 13, false, ((mkRat (10908) 15625))⟩,
    ⟨14, 12, false, ((mkRat (437417) 500000))⟩,
    ⟨15, 4, true, ((mkRat (11037) 62500))⟩,
    ⟨16, 6, true, ((mkRat (1861) 8000))⟩,
    ⟨17, 5, true, ((mkRat (237891) 1000000))⟩,
    ⟨18, 4, false, ((mkRat (584299) 1000000))⟩,
    ⟨19, 12, true, ((mkRat (144901) 200000))⟩,
    ⟨20, 7, true, ((mkRat (491043) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (101771) 1000000))⟩,
    ⟨2, 3, false, ((mkRat (141537) 500000))⟩,
    ⟨3, 1, false, ((mkRat (228387) 250000))⟩,
    ⟨5, 9, true, ((mkRat (32909) 62500))⟩,
    ⟨6, 11, true, ((mkRat (659963) 1000000))⟩,
    ⟨8, 0, true, ((mkRat (42109) 100000))⟩,
    ⟨8, 1, true, ((mkRat (22109) 62500))⟩,
    ⟨11, 8, true, ((mkRat (436009) 500000))⟩,
    ⟨12, 13, true, ((mkRat (164131) 500000))⟩,
    ⟨14, 12, false, ((mkRat (874731) 1000000))⟩,
    ⟨15, 4, true, ((mkRat (283) 1600))⟩,
    ⟨16, 6, true, ((mkRat (46557) 200000))⟩,
    ⟨17, 5, true, ((mkRat (7441) 31250))⟩,
    ⟨18, 4, false, ((mkRat (146069) 250000))⟩,
    ⟨19, 12, true, ((mkRat (45283) 62500))⟩,
    ⟨20, 7, true, ((mkRat (19647) 40000))⟩],
    [((mkRat (42109) 100000), 1), ((mkRat (22109) 62500), (mkRat (228387) 250000)), ((mkRat (101771) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (141537) 500000)), ((mkRat (283) 1600), (mkRat (146069) 250000)), ((mkRat (7441) 31250), (mkRat (60257) 100000)), ((mkRat (46557) 200000), (mkRat (562957) 1000000)), ((mkRat (19647) 40000), (mkRat (419333) 500000)), ((mkRat (436009) 500000), 1), ((mkRat (32909) 62500), (mkRat (27561) 31250)), ((mkRat (755367) 1000000), (mkRat (176161) 200000)), ((mkRat (659963) 1000000), 1), ((mkRat (45283) 62500), (mkRat (874731) 1000000)), ((mkRat (164131) 500000), (mkRat (10908) 15625))]⟩⟩

def bittt_node_rpmpmmpmmmStage0Input : Box := [((mkRat (193427) 500000), 1), ((mkRat (67251) 200000), (mkRat (918927) 1000000)), ((mkRat (2977) 31250), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (3877) 12500)), ((mkRat (81793) 500000), (mkRat (313183) 500000)), ((mkRat (54451) 250000), (mkRat (155779) 250000)), ((mkRat (111979) 500000), (mkRat (575111) 1000000)), ((mkRat (235097) 500000), (mkRat (216287) 250000)), ((mkRat (21641) 25000), 1), ((mkRat (467733) 1000000), (mkRat (176421) 200000)), ((mkRat (150063) 200000), (mkRat (440903) 500000)), ((mkRat (121133) 200000), 1), ((mkRat (723533) 1000000), (mkRat (219957) 250000)), ((mkRat (79391) 250000), (mkRat (407757) 500000))]

def bittt_node_rpmpmmpmmmStage0Facts0 : List SFact := (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))

def bittt_node_rpmpmmpmmmStage0SignData1 : List SignStep := (bittt_node_rpmpmmpmmmStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpmmmStage0Facts1 : List SFact := bittt_node_rpmpmmpmmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmStage0Facts0
theorem bittt_node_rpmpmmpmmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts0 bittt_node_rpmpmmpmmmStage0SignData1 = some bittt_node_rpmpmmpmmmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpmmmStage0SignData2 : List SignStep := (bittt_node_rpmpmmpmmmStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpmmmStage0Facts2 : List SFact := bittt_node_rpmpmmpmmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmStage0Facts1
theorem bittt_node_rpmpmmpmmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts1 bittt_node_rpmpmmpmmmStage0SignData2 = some bittt_node_rpmpmmpmmmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpmmmStage0SignData3 : List SignStep := (bittt_node_rpmpmmpmmmStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpmmmStage0Facts3 : List SFact := bittt_node_rpmpmmpmmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmStage0Facts2
theorem bittt_node_rpmpmmpmmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts2 bittt_node_rpmpmmpmmmStage0SignData3 = some bittt_node_rpmpmmpmmmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpmmmStage0SignData4 : List SignStep := (bittt_node_rpmpmmpmmmStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpmmmStage0Facts4 : List SFact := bittt_node_rpmpmmpmmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmStage0Facts3
theorem bittt_node_rpmpmmpmmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts3 bittt_node_rpmpmmpmmmStage0SignData4 = some bittt_node_rpmpmmpmmmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpmmmStage0SignData5 : List SignStep := (bittt_node_rpmpmmpmmmStage0.signs.drop 32).take 8
def bittt_node_rpmpmmpmmmStage0Facts5 : List SFact := bittt_node_rpmpmmpmmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmStage0Facts4
theorem bittt_node_rpmpmmpmmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts4 bittt_node_rpmpmmpmmmStage0SignData5 = some bittt_node_rpmpmmpmmmStage0Facts5 := by
  decide +kernel

def bittt_node_rpmpmmpmmmStage0SignData6 : List SignStep := (bittt_node_rpmpmmpmmmStage0.signs.drop 40).take 2
def bittt_node_rpmpmmpmmmStage0Facts6 : List SFact := bittt_node_rpmpmmpmmmStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmStage0Facts5
theorem bittt_node_rpmpmmpmmmStage0Signs6_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts5 bittt_node_rpmpmmpmmmStage0SignData6 = some bittt_node_rpmpmmpmmmStage0Facts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts0 bittt_node_rpmpmmpmmmStage0.signs = some bittt_node_rpmpmmpmmmStage0Facts6 := by
  let chunks := bittt_node_rpmpmmpmmmStage0SignData1 ++ (bittt_node_rpmpmmpmmmStage0SignData2 ++ (bittt_node_rpmpmmpmmmStage0SignData3 ++ (bittt_node_rpmpmmpmmmStage0SignData4 ++ (bittt_node_rpmpmmpmmmStage0SignData5 ++ (bittt_node_rpmpmmpmmmStage0SignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts0 steps = some bittt_node_rpmpmmpmmmStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmmmStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpmmmStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpmmmStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmpmmmStage0Signs4_checked (replaySigns_compose bittt_node_rpmpmmpmmmStage0Signs5_checked (bittt_node_rpmpmmpmmmStage0Signs6_checked))))))

theorem bittt_node_rpmpmmpmmmStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmpmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Seeds6_checked :
    (listSlice bittt_node_rpmpmmpmmmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Seeds7_checked :
    (listSlice bittt_node_rpmpmmpmmmStage0.area.seeds (56,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Seeds_checked : bittt_node_rpmpmmpmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmmmStage0Seeds0_checked, bittt_node_rpmpmmpmmmStage0Seeds1_checked, bittt_node_rpmpmmpmmmStage0Seeds2_checked, bittt_node_rpmpmmpmmmStage0Seeds3_checked, bittt_node_rpmpmmpmmmStage0Seeds4_checked, bittt_node_rpmpmmpmmmStage0Seeds5_checked, bittt_node_rpmpmmpmmmStage0Seeds6_checked, bittt_node_rpmpmmpmmmStage0Seeds7_checked]

def bittt_node_rpmpmmpmmmStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (67251) 200000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (2480602627) 2834375000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (279) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (279) 1000))⟩,
    ⟨69, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (11890407607) 100000000000))⟩,
    ⟨124, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨18, false, ((mkRat (440903) 500000))⟩,
    ⟨23, false, ((mkRat (83851169823) 226750000000))⟩,
    ⟨24, false, ((mkRat (918927) 1000000))⟩,
    ⟨34, false, ((mkRat (30973139) 31250000))⟩,
    ⟨37, false, ((mkRat (2498877097) 3125000000))⟩,
    ⟨38, false, ((mkRat (5803262449) 6250000000))⟩,
    ⟨47, false, ((mkRat (956500831) 1000000000))⟩,
    ⟨48, false, ((mkRat (165095831) 200000000))⟩,
    ⟨49, false, ((mkRat (212573637) 250000000))⟩,
    ⟨68, false, ((mkRat (313624587609) 500000000000))⟩,
    ⟨345, false, ((mkRat (5251569243) 7812500000))⟩,
    ⟨347, false, ((mkRat (713664787) 1000000000))⟩,
    ⟨348, false, ((mkRat (11150956019) 15625000000))⟩,
    ⟨357, false, ((mkRat (329062414087) 500000000000))⟩,
    ⟨36, false, ((mkRat (805141) 1000000))⟩,
    ⟨39, false, ((mkRat (613641) 1000000))⟩,
    ⟨489, false, ((mkRat (263831) 500000))⟩,
    ⟨45, true, ((mkRat (13979) 125000))⟩,
    ⟨35, true, ((mkRat (136397) 1000000))⟩,
    ⟨36, true, ((mkRat (5113) 15625))⟩,
    ⟨38, true, ((mkRat (11501) 40000))⟩,
    ⟨45, true, ((mkRat (23337) 200000))⟩,
    ⟨89, true, ((mkRat (67477) 500000))⟩,
    ⟨234, true, ((mkRat (36683) 250000))⟩,
    ⟨39, true, ((mkRat (151517) 1000000))⟩,
    ⟨134, true, ((mkRat (8127) 62500))⟩,
    ⟨46, true, ((mkRat (68613) 500000))⟩,
    ⟨468, true, ((mkRat (103747) 1000000))⟩,
    ⟨348, true, ((mkRat (11501) 40000))⟩,
    ⟨489, true, ((mkRat (67477) 500000))⟩,
    ⟨78, true, ((mkRat (73051) 500000))⟩,
    ⟨89, true, ((mkRat (34111) 200000))⟩,
    ⟨479, true, ((mkRat (92983) 500000))⟩,
    ⟨36, false, ((mkRat (152183) 200000))⟩,
    ⟨38, true, ((mkRat (12971) 31250))⟩,
    ⟨347, true, ((mkRat (185983) 500000))⟩,
    ⟨348, true, ((mkRat (160477) 500000))⟩,
    ⟨458, true, ((mkRat (289747) 1000000))⟩,
    ⟨467, true, ((mkRat (58309) 500000))⟩,
    ⟨468, true, ((mkRat (21911) 200000))⟩,
    ⟨45, true, ((mkRat (32891) 250000))⟩,
    ⟨145, true, ((mkRat (48763) 500000))⟩,
    ⟨489, true, ((mkRat (189409) 1000000))⟩,
    ⟨35, true, ((mkRat (164753) 1000000))⟩,
    ⟨345, false, ((mkRat (670357) 1000000))⟩,
    ⟨457, false, ((mkRat (10648) 15625))⟩,
    ⟨46, false, ((mkRat (17477) 40000))⟩,
    ⟨68, false, ((mkRat (574447) 1000000))⟩,
    ⟨45, true, ((mkRat (134571) 1000000))⟩,
    ⟨46, true, ((mkRat (28017) 200000))⟩,
    ⟨39, true, ((mkRat (84069) 500000))⟩,
    ⟨49, false, ((mkRat (420197) 500000))⟩,
    ⟨367, false, ((mkRat (37923) 62500))⟩,
    ⟨36, false, ((mkRat (94757) 125000))⟩,
    ⟨38, true, ((mkRat (431693) 1000000))⟩,
    ⟨348, true, ((mkRat (375409) 1000000))⟩,
    ⟨28, true, ((mkRat (8463) 40000))⟩,
    ⟨45, true, ((mkRat (27563) 200000))⟩,
    ⟨35, true, ((mkRat (170671) 1000000))⟩,
    ⟨36, true, ((mkRat (184529) 500000))⟩,
    ⟨89, true, ((mkRat (173483) 1000000))⟩,
    ⟨39, true, ((mkRat (2661) 15625))⟩,
    ⟨134, true, ((mkRat (70447) 500000))⟩,
    ⟨46, true, ((mkRat (28107) 200000))⟩,
    ⟨468, true, ((mkRat (29587) 250000))⟩,
    ⟨489, true, ((mkRat (101203) 500000))⟩,
    ⟨356, true, ((mkRat (98349) 1000000))⟩,
    ⟨78, true, ((mkRat (152893) 1000000))⟩,
    ⟨245, true, ((mkRat (106401) 1000000))⟩,
    ⟨89, true, ((mkRat (182893) 1000000))⟩,
    ⟨479, true, ((mkRat (12173) 62500))⟩,
    ⟨36, false, ((mkRat (378803) 500000))⟩,
    ⟨38, true, ((mkRat (446197) 1000000))⟩,
    ⟨348, true, ((mkRat (194203) 500000))⟩,
    ⟨458, true, ((mkRat (76087) 250000))⟩,
    ⟨468, true, ((mkRat (120191) 1000000))⟩,
    ⟨45, true, ((mkRat (34773) 250000))⟩,
    ⟨145, true, ((mkRat (98879) 1000000))⟩,
    ⟨357, false, ((mkRat (658031) 1000000))⟩,
    ⟨35, true, ((mkRat (173783) 1000000))⟩,
    ⟨345, false, ((mkRat (323513) 500000))⟩,
    ⟨46, false, ((mkRat (426289) 1000000))⟩,
    ⟨46, true, ((mkRat (72893) 500000))⟩,
    ⟨367, false, ((mkRat (60309) 100000))⟩,
    ⟨39, true, ((mkRat (86097) 500000))⟩,
    ⟨24, true, ((mkRat (338493) 1000000))⟩,
    ⟨36, false, ((mkRat (150471) 200000))⟩,
    ⟨38, true, ((mkRat (448087) 1000000))⟩,
    ⟨28, true, ((mkRat (218149) 1000000))⟩,
    ⟨45, true, ((mkRat (141857) 1000000))⟩,
    ⟨35, true, ((mkRat (87801) 500000))⟩,
    ⟨36, true, ((mkRat (74987) 200000))⟩,
    ⟨39, true, ((mkRat (4311) 25000))⟩,
    ⟨134, true, ((mkRat (71179) 500000))⟩,
    ⟨46, true, ((mkRat (18273) 125000))⟩,
    ⟨468, true, ((mkRat (24481) 200000))⟩,
    ⟨489, true, ((mkRat (208793) 1000000))⟩,
    ⟨356, true, ((mkRat (20417) 200000))⟩,
    ⟨78, true, ((mkRat (154551) 1000000))⟩,
    ⟨245, true, ((mkRat (53731) 500000))⟩,
    ⟨89, true, ((mkRat (92401) 500000))⟩,
    ⟨479, true, ((mkRat (19607) 100000))⟩,
    ⟨36, false, ((mkRat (751957) 1000000))⟩,
    ⟨38, true, ((mkRat (225121) 500000))⟩,
    ⟨348, true, ((mkRat (394793) 1000000))⟩,
    ⟨458, true, ((mkRat (61681) 200000))⟩,
    ⟨468, true, ((mkRat (123347) 1000000))⟩,
    ⟨45, true, ((mkRat (71189) 500000))⟩,
    ⟨145, true, ((mkRat (3097) 31250))⟩,
    ⟨357, false, ((mkRat (163711) 250000))⟩,
    ⟨35, true, ((mkRat (176257) 1000000))⟩,
    ⟨345, false, ((mkRat (640433) 1000000))⟩,
    ⟨46, false, ((mkRat (423133) 1000000))⟩,
    ⟨46, true, ((mkRat (36941) 250000))⟩,
    ⟨367, false, ((mkRat (601489) 1000000))⟩,
    ⟨39, true, ((mkRat (172721) 1000000))⟩,
    ⟨24, true, ((mkRat (8571) 25000))⟩,
    ⟨36, false, ((mkRat (750377) 1000000))⟩,
    ⟨38, true, ((mkRat (450523) 1000000))⟩,
    ⟨28, true, ((mkRat (55239) 250000))⟩,
    ⟨45, true, ((mkRat (17897) 125000))⟩,
    ⟨35, true, ((mkRat (176741) 1000000))⟩,
    ⟨36, true, ((mkRat (75289) 200000))⟩,
    ⟨39, true, ((mkRat (86379) 500000))⟩,
    ⟨134, true, ((mkRat (71539) 500000))⟩,
    ⟨46, true, ((mkRat (3697) 25000))⟩,
    ⟨468, true, ((mkRat (62011) 500000))⟩,
    ⟨489, true, ((mkRat (104869) 500000))⟩,
    ⟨356, true, ((mkRat (51589) 500000))⟩,
    ⟨78, true, ((mkRat (19361) 125000))⟩,
    ⟨245, true, ((mkRat (107833) 1000000))⟩,
    ⟨89, true, ((mkRat (92839) 500000))⟩,
    ⟨479, true, ((mkRat (19671) 100000))⟩,
    ⟨36, false, ((mkRat (750261) 1000000))⟩,
    ⟨38, true, ((mkRat (112859) 250000))⟩,
    ⟨348, true, ((mkRat (197869) 500000))⟩,
    ⟨458, true, ((mkRat (155011) 500000))⟩,
    ⟨468, true, ((mkRat (124163) 1000000))⟩,
    ⟨45, true, ((mkRat (143321) 1000000))⟩,
    ⟨145, true, ((mkRat (99207) 1000000))⟩,
    ⟨357, false, ((mkRat (653841) 1000000))⟩,
    ⟨35, true, ((mkRat (88489) 500000))⟩,
    ⟨345, false, ((mkRat (127737) 200000))⟩,
    ⟨46, false, ((mkRat (422317) 1000000))⟩,
    ⟨46, true, ((mkRat (74153) 500000))⟩,
    ⟨367, false, ((mkRat (150259) 250000))⟩,
    ⟨39, true, ((mkRat (172877) 1000000))⟩,
    ⟨24, true, ((mkRat (172077) 500000))⟩,
    ⟨36, false, ((mkRat (149967) 200000))⟩,
    ⟨38, true, ((mkRat (90311) 200000))⟩,
    ⟨28, true, ((mkRat (27739) 125000))⟩,
    ⟨45, true, ((mkRat (2871) 20000))⟩,
    ⟨35, true, ((mkRat (44281) 250000))⟩,
    ⟨36, true, ((mkRat (188463) 500000))⟩,
    ⟨39, true, ((mkRat (43223) 250000))⟩,
    ⟨134, true, ((mkRat (8949) 62500))⟩,
    ⟨46, true, ((mkRat (148339) 1000000))⟩,
    ⟨468, true, ((mkRat (124347) 1000000))⟩,
    ⟨489, true, ((mkRat (105101) 500000))⟩,
    ⟨356, true, ((mkRat (25871) 250000))⟩,
    ⟨78, true, ((mkRat (77521) 500000))⟩,
    ⟨245, true, ((mkRat (107967) 1000000))⟩,
    ⟨89, true, ((mkRat (92911) 500000))⟩,
    ⟨479, true, ((mkRat (39361) 200000))⟩,
    ⟨36, false, ((mkRat (374901) 500000))⟩,
    ⟨38, true, ((mkRat (225857) 500000))⟩,
    ⟨348, true, ((mkRat (198101) 500000))⟩,
    ⟨458, true, ((mkRat (310347) 1000000))⟩,
    ⟨468, true, ((mkRat (1944) 15625))⟩,
    ⟨45, true, ((mkRat (143593) 1000000))⟩,
    ⟨145, true, ((mkRat (12403) 125000))⟩,
    ⟨357, false, ((mkRat (81693) 125000))⟩,
    ⟨35, true, ((mkRat (22147) 125000))⟩,
    ⟨345, false, ((mkRat (159537) 250000))⟩,
    ⟨46, false, ((mkRat (26379) 62500))⟩,
    ⟨46, true, ((mkRat (14847) 100000))⟩,
    ⟨367, false, ((mkRat (300449) 500000))⟩,
    ⟨39, true, ((mkRat (172913) 1000000))⟩,
    ⟨24, true, ((mkRat (4307) 12500))⟩,
    ⟨36, false, ((mkRat (749671) 1000000))⟩,
    ⟨38, true, ((mkRat (90347) 200000))⟩,
    ⟨28, true, ((mkRat (2777) 12500))⟩,
    ⟨45, true, ((mkRat (143659) 1000000))⟩,
    ⟨35, true, ((mkRat (35443) 200000))⟩,
    ⟨36, true, ((mkRat (47131) 125000))⟩,
    ⟨39, true, ((mkRat (43229) 250000))⟩,
    ⟨134, true, ((mkRat (35809) 250000))⟩,
    ⟨46, true, ((mkRat (464) 3125))⟩,
    ⟨468, true, ((mkRat (15559) 125000))⟩,
    ⟨489, true, ((mkRat (210271) 1000000))⟩,
    ⟨356, true, ((mkRat (103573) 1000000))⟩,
    ⟨78, true, ((mkRat (155067) 1000000))⟩,
    ⟨245, true, ((mkRat (107999) 1000000))⟩,
    ⟨89, true, ((mkRat (37177) 200000))⟩,
    ⟨479, true, ((mkRat (196851) 1000000))⟩,
    ⟨36, false, ((mkRat (749661) 1000000))⟩,
    ⟨38, true, ((mkRat (451801) 1000000))⟩,
    ⟨348, true, ((mkRat (396271) 1000000))⟩,
    ⟨458, true, ((mkRat (38809) 125000))⟩,
    ⟨468, true, ((mkRat (124483) 1000000))⟩,
    ⟨45, true, ((mkRat (143671) 1000000))⟩,
    ⟨145, true, ((mkRat (3101) 31250))⟩,
    ⟨357, false, ((mkRat (653459) 1000000))⟩,
    ⟨35, true, ((mkRat (177233) 1000000))⟩,
    ⟨59, true, ((mkRat (110539) 1000000))⟩,
    ⟨345, false, ((mkRat (159501) 250000))⟩,
    ⟨46, false, ((mkRat (421997) 1000000))⟩,
    ⟨235, true, ((mkRat (100067) 1000000))⟩,
    ⟨46, true, ((mkRat (29703) 200000))⟩,
    ⟨367, false, ((mkRat (30043) 50000))⟩,
    ⟨39, true, ((mkRat (43231) 250000))⟩,
    ⟨24, true, ((mkRat (34467) 100000))⟩,
    ⟨36, false, ((mkRat (374813) 500000))⟩,
    ⟨38, true, ((mkRat (451809) 1000000))⟩,
    ⟨28, true, ((mkRat (44447) 200000))⟩,
    ⟨45, true, ((mkRat (14369) 100000))⟩,
    ⟨35, true, ((mkRat (35449) 200000))⟩,
    ⟨36, true, ((mkRat (188543) 500000))⟩,
    ⟨39, true, ((mkRat (6917) 40000))⟩,
    ⟨134, true, ((mkRat (35811) 250000))⟩,
    ⟨46, true, ((mkRat (74259) 500000))⟩,
    ⟨468, true, ((mkRat (62249) 500000))⟩,
    ⟨489, true, ((mkRat (3286) 15625))⟩,
    ⟨356, true, ((mkRat (103597) 1000000))⟩,
    ⟨78, true, ((mkRat (155079) 1000000))⟩,
    ⟨245, true, ((mkRat (108009) 1000000))⟩,
    ⟨89, true, ((mkRat (23237) 125000))⟩,
    ⟨479, true, ((mkRat (98429) 500000))⟩,
    ⟨36, false, ((mkRat (749623) 1000000))⟩,
    ⟨38, true, ((mkRat (451821) 1000000))⟩,
    ⟨348, true, ((mkRat (24769) 62500))⟩,
    ⟨458, true, ((mkRat (155249) 500000))⟩,
    ⟨26, false, ((mkRat (375209) 500000))⟩,
    ⟨468, true, ((mkRat (124503) 1000000))⟩,
    ⟨45, true, ((mkRat (143693) 1000000))⟩,
    ⟨145, true, ((mkRat (99233) 1000000))⟩,
    ⟨357, false, ((mkRat (130687) 200000))⟩,
    ⟨35, true, ((mkRat (177249) 1000000))⟩,
    ⟨345, false, ((mkRat (318981) 500000))⟩,
    ⟨46, false, ((mkRat (421977) 1000000))⟩,
    ⟨46, true, ((mkRat (9283) 62500))⟩,
    ⟨367, false, ((mkRat (600849) 1000000))⟩,
    ⟨39, true, ((mkRat (172927) 1000000))⟩,
    ⟨24, true, ((mkRat (172351) 500000))⟩,
    ⟨36, false, ((mkRat (749613) 1000000))⟩,
    ⟨38, true, ((mkRat (451823) 1000000))⟩,
    ⟨28, true, ((mkRat (44451) 200000))⟩,
    ⟨45, true, ((mkRat (143699) 1000000))⟩,
    ⟨35, true, ((mkRat (177253) 1000000))⟩,
    ⟨36, true, ((mkRat (47137) 125000))⟩,
    ⟨134, true, ((mkRat (8953) 62500))⟩,
    ⟨46, true, ((mkRat (148529) 1000000))⟩,
    ⟨468, true, ((mkRat (124507) 1000000))⟩,
    ⟨489, true, ((mkRat (210309) 1000000))⟩,
    ⟨356, true, ((mkRat (20721) 200000))⟩,
    ⟨78, true, ((mkRat (3877) 25000))⟩,
    ⟨135, true, ((mkRat (58647) 500000))⟩,
    ⟨245, true, ((mkRat (27003) 250000))⟩,
    ⟨89, true, ((mkRat (1859) 10000))⟩,
    ⟨479, true, ((mkRat (196861) 1000000))⟩,
    ⟨36, false, ((mkRat (187403) 250000))⟩,
    ⟨38, true, ((mkRat (451827) 1000000))⟩,
    ⟨348, true, ((mkRat (396309) 1000000))⟩,
    ⟨458, true, ((mkRat (310507) 1000000))⟩,
    ⟨359, true, ((mkRat (20581) 200000))⟩,
    ⟨468, true, ((mkRat (31127) 250000))⟩,
    ⟨45, true, ((mkRat (1437) 10000))⟩,
    ⟨357, false, ((mkRat (163357) 250000))⟩,
    ⟨35, true, ((mkRat (88627) 500000))⟩,
    ⟨345, false, ((mkRat (637949) 1000000))⟩,
    ⟨579, true, ((mkRat (104701) 1000000))⟩,
    ⟨46, false, ((mkRat (105493) 250000))⟩,
    ⟨46, true, ((mkRat (37133) 250000))⟩,
    ⟨367, false, ((mkRat (300423) 500000))⟩,
    ⟨39, true, ((mkRat (2702) 15625))⟩,
    ⟨24, true, ((mkRat (43089) 125000))⟩,
    ⟨36, false, ((mkRat (749609) 1000000))⟩,
    ⟨37, true, ((mkRat (22433) 62500))⟩,
    ⟨38, true, ((mkRat (112957) 250000))⟩,
    ⟨357, true, ((mkRat (150303) 500000))⟩,
    ⟨28, true, ((mkRat (222261) 1000000))⟩,
    ⟨45, true, ((mkRat (143701) 1000000))⟩,
    ⟨35, true, ((mkRat (35451) 200000))⟩,
    ⟨36, true, ((mkRat (377099) 1000000))⟩,
    ⟨59, true, ((mkRat (110549) 1000000))⟩,
    ⟨468, true, ((mkRat (124509) 1000000))⟩,
    ⟨489, true, ((mkRat (210311) 1000000))⟩,
    ⟨356, true, ((mkRat (51803) 500000))⟩,
    ⟨78, true, ((mkRat (155081) 1000000))⟩,
    ⟨245, true, ((mkRat (108013) 1000000))⟩,
    ⟨89, true, ((mkRat (185901) 1000000))⟩,
    ⟨479, true, ((mkRat (98431) 500000))⟩,
    ⟨13, true, ((mkRat (387549) 1000000))⟩,
    ⟨38, true, ((mkRat (451829) 1000000))⟩,
    ⟨46, false, ((mkRat (421971) 1000000))⟩,
    ⟨69, true, ((mkRat (296549) 1000000))⟩,
    ⟨347, true, ((mkRat (191431) 500000))⟩,
    ⟨348, true, ((mkRat (396311) 1000000))⟩,
    ⟨458, true, ((mkRat (310509) 1000000))⟩,
    ⟨145, true, ((mkRat (49617) 500000))⟩,
    ⟨357, false, ((mkRat (326713) 500000))⟩,
    ⟨345, false, ((mkRat (637947) 1000000))⟩,
    ⟨678, true, ((mkRat (9987) 100000))⟩,
    ⟨46, true, ((mkRat (148533) 1000000))⟩,
    ⟨36, false, ((mkRat (93701) 125000))⟩,
    ⟨45, true, ((mkRat (71851) 500000))⟩,
    ⟨468, true, ((mkRat (12451) 100000))⟩,
    ⟨489, true, ((mkRat (26289) 125000))⟩,
    ⟨356, true, ((mkRat (103607) 1000000))⟩,
    ⟨158, true, ((mkRat (164553) 1000000))⟩,
    ⟨18, true, ((mkRat (350553) 1000000))⟩,
    ⟨24, true, ((mkRat (68943) 200000))⟩,
    ⟨348, true, ((mkRat (49539) 125000))⟩,
    ⟨458, true, ((mkRat (31051) 100000))⟩,
    ⟨45, false, ((mkRat (42197) 100000))⟩,
    ⟨345, false, ((mkRat (127589) 200000))⟩,
    ⟨67, false, ((mkRat (332581) 500000))⟩,
    ⟨367, false, ((mkRat (120169) 200000))⟩]
theorem bittt_node_rpmpmmpmmmStage0Records_eq : bittt_node_rpmpmmpmmmStage0Records = bittt_node_rpmpmmpmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpmmmStage0Area0_checked :
    bittt_node_rpmpmmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 bittt_node_rpmpmmpmmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Area1_checked :
    bittt_node_rpmpmmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 bittt_node_rpmpmmpmmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Area2_checked :
    bittt_node_rpmpmmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 bittt_node_rpmpmmpmmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Area3_checked :
    bittt_node_rpmpmmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 bittt_node_rpmpmmpmmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Area4_checked :
    bittt_node_rpmpmmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 bittt_node_rpmpmmpmmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Area5_checked :
    bittt_node_rpmpmmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 bittt_node_rpmpmmpmmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Area6_checked :
    bittt_node_rpmpmmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 bittt_node_rpmpmmpmmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Area7_checked :
    bittt_node_rpmpmmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 bittt_node_rpmpmmpmmmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Area8_checked :
    bittt_node_rpmpmmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 bittt_node_rpmpmmpmmmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Area9_checked :
    bittt_node_rpmpmmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 bittt_node_rpmpmmpmmmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Area10_checked :
    bittt_node_rpmpmmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 bittt_node_rpmpmmpmmmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Area11_checked :
    bittt_node_rpmpmmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 bittt_node_rpmpmmpmmmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Area12_checked :
    bittt_node_rpmpmmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 bittt_node_rpmpmmpmmmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Area13_checked :
    bittt_node_rpmpmmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 bittt_node_rpmpmmpmmmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Area14_checked :
    bittt_node_rpmpmmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 bittt_node_rpmpmmpmmmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Area15_checked :
    bittt_node_rpmpmmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 bittt_node_rpmpmmpmmmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Area16_checked :
    bittt_node_rpmpmmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 bittt_node_rpmpmmpmmmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Area17_checked :
    bittt_node_rpmpmmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 bittt_node_rpmpmmpmmmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Area18_checked :
    bittt_node_rpmpmmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 bittt_node_rpmpmmpmmmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Area19_checked :
    bittt_node_rpmpmmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 bittt_node_rpmpmmpmmmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Area20_checked :
    bittt_node_rpmpmmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 bittt_node_rpmpmmpmmmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Area21_checked :
    bittt_node_rpmpmmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 bittt_node_rpmpmmpmmmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Area22_checked :
    bittt_node_rpmpmmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 bittt_node_rpmpmmpmmmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Area23_checked :
    bittt_node_rpmpmmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 bittt_node_rpmpmmpmmmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Area24_checked :
    bittt_node_rpmpmmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 bittt_node_rpmpmmpmmmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Area25_checked :
    bittt_node_rpmpmmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 bittt_node_rpmpmmpmmmStage0Records (300,4) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Area_checked :
    bittt_node_rpmpmmpmmmStage0.area.check .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 4)] bittt_node_rpmpmmpmmmStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmmmStage0Area0_checked, bittt_node_rpmpmmpmmmStage0Area1_checked, bittt_node_rpmpmmpmmmStage0Area2_checked, bittt_node_rpmpmmpmmmStage0Area3_checked, bittt_node_rpmpmmpmmmStage0Area4_checked, bittt_node_rpmpmmpmmmStage0Area5_checked, bittt_node_rpmpmmpmmmStage0Area6_checked, bittt_node_rpmpmmpmmmStage0Area7_checked, bittt_node_rpmpmmpmmmStage0Area8_checked, bittt_node_rpmpmmpmmmStage0Area9_checked, bittt_node_rpmpmmpmmmStage0Area10_checked, bittt_node_rpmpmmpmmmStage0Area11_checked, bittt_node_rpmpmmpmmmStage0Area12_checked, bittt_node_rpmpmmpmmmStage0Area13_checked, bittt_node_rpmpmmpmmmStage0Area14_checked, bittt_node_rpmpmmpmmmStage0Area15_checked, bittt_node_rpmpmmpmmmStage0Area16_checked, bittt_node_rpmpmmpmmmStage0Area17_checked, bittt_node_rpmpmmpmmmStage0Area18_checked, bittt_node_rpmpmmpmmmStage0Area19_checked, bittt_node_rpmpmmpmmmStage0Area20_checked, bittt_node_rpmpmmpmmmStage0Area21_checked, bittt_node_rpmpmmpmmmStage0Area22_checked, bittt_node_rpmpmmpmmmStage0Area23_checked, bittt_node_rpmpmmpmmmStage0Area24_checked, bittt_node_rpmpmmpmmmStage0Area25_checked]

theorem bittt_node_rpmpmmpmmmStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 bittt_node_rpmpmmpmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmpmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 bittt_node_rpmpmmpmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmpmmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 bittt_node_rpmpmmpmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Factors3_checked :
    (listSlice bittt_node_rpmpmmpmmmStage0.coordinate.factors (24,2)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 bittt_node_rpmpmmpmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Factors_checked : bittt_node_rpmpmmpmmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 bittt_node_rpmpmmpmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmmmStage0Factors0_checked, bittt_node_rpmpmmpmmmStage0Factors1_checked, bittt_node_rpmpmmpmmmStage0Factors2_checked, bittt_node_rpmpmmpmmmStage0Factors3_checked]

def bittt_node_rpmpmmpmmmStage0CutData1 : List Cut := (bittt_node_rpmpmmpmmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpmmmStage0CutBox1 : Box := [((mkRat (387549) 1000000), 1), ((mkRat (68943) 200000), (mkRat (918927) 1000000)), ((mkRat (25301) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (310083) 1000000)), ((mkRat (81793) 500000), (mkRat (313183) 500000)), ((mkRat (54451) 250000), (mkRat (155779) 250000)), ((mkRat (111979) 500000), (mkRat (575111) 1000000)), ((mkRat (235097) 500000), (mkRat (216287) 250000)), ((mkRat (21641) 25000), 1), ((mkRat (467733) 1000000), (mkRat (176421) 200000)), ((mkRat (375163) 500000), (mkRat (440903) 500000)), ((mkRat (121133) 200000), 1), ((mkRat (723533) 1000000), (mkRat (219957) 250000)), ((mkRat (79391) 250000), (mkRat (407757) 500000))]
theorem bittt_node_rpmpmmpmmmStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0CutData1 = some bittt_node_rpmpmmpmmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpmmmStage0CutData2 : List Cut := (bittt_node_rpmpmmpmmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpmmmStage0CutBox2 : Box := [((mkRat (397539) 1000000), 1), ((mkRat (68943) 200000), (mkRat (918841) 1000000)), ((mkRat (25301) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (310083) 1000000)), ((mkRat (81793) 500000), (mkRat (313183) 500000)), ((mkRat (54451) 250000), (mkRat (155779) 250000)), ((mkRat (111979) 500000), (mkRat (575111) 1000000)), ((mkRat (235097) 500000), (mkRat (216287) 250000)), ((mkRat (21641) 25000), 1), ((mkRat (523323) 1000000), (mkRat (176421) 200000)), ((mkRat (375163) 500000), (mkRat (880907) 1000000)), ((mkRat (121133) 200000), 1), ((mkRat (723533) 1000000), (mkRat (219957) 250000)), ((mkRat (79391) 250000), (mkRat (407757) 500000))]
theorem bittt_node_rpmpmmpmmmStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmStage0CutBox1 bittt_node_rpmpmmpmmmStage0CutData2 = some bittt_node_rpmpmmpmmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpmmmStage0CutData3 : List Cut := (bittt_node_rpmpmmpmmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpmmmStage0CutBox3 : Box := [((mkRat (397539) 1000000), 1), ((mkRat (68943) 200000), (mkRat (918841) 1000000)), ((mkRat (25301) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (310083) 1000000)), ((mkRat (81793) 500000), (mkRat (76873) 125000)), ((mkRat (54451) 250000), (mkRat (302953) 500000)), ((mkRat (111979) 500000), (mkRat (575111) 1000000)), ((mkRat (235097) 500000), (mkRat (216287) 250000)), ((mkRat (21641) 25000), 1), ((mkRat (523323) 1000000), (mkRat (440983) 500000)), ((mkRat (375163) 500000), (mkRat (880907) 1000000)), ((mkRat (656167) 1000000), 1), ((mkRat (723533) 1000000), (mkRat (219957) 250000)), ((mkRat (79391) 250000), (mkRat (407757) 500000))]
theorem bittt_node_rpmpmmpmmmStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmStage0CutBox2 bittt_node_rpmpmmpmmmStage0CutData3 = some bittt_node_rpmpmmpmmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpmmmStage0CutData4 : List Cut := (bittt_node_rpmpmmpmmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpmmmStage0CutBox4 : Box := [((mkRat (397539) 1000000), 1), ((mkRat (68943) 200000), (mkRat (918841) 1000000)), ((mkRat (25301) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (310083) 1000000)), ((mkRat (81793) 500000), (mkRat (76873) 125000)), ((mkRat (54451) 250000), (mkRat (302953) 500000)), ((mkRat (111979) 500000), (mkRat (575111) 1000000)), ((mkRat (235097) 500000), (mkRat (420987) 500000)), ((mkRat (867887) 1000000), 1), ((mkRat (523323) 1000000), (mkRat (440983) 500000)), ((mkRat (375163) 500000), (mkRat (880907) 1000000)), ((mkRat (656167) 1000000), 1), ((mkRat (723533) 1000000), (mkRat (219957) 250000)), ((mkRat (40353) 125000), (mkRat (350449) 500000))]
theorem bittt_node_rpmpmmpmmmStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmStage0CutBox3 bittt_node_rpmpmmpmmmStage0CutData4 = some bittt_node_rpmpmmpmmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpmmmStage0CutData5 : List Cut := (bittt_node_rpmpmmpmmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpmmmStage0CutBox5 : Box := [((mkRat (397539) 1000000), 1), ((mkRat (68943) 200000), (mkRat (918841) 1000000)), ((mkRat (25301) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (310083) 1000000)), ((mkRat (42097) 250000), (mkRat (152463) 250000)), ((mkRat (231001) 1000000), (mkRat (302953) 500000)), ((mkRat (113563) 500000), (mkRat (575111) 1000000)), ((mkRat (235097) 500000), (mkRat (420987) 500000)), ((mkRat (867887) 1000000), 1), ((mkRat (523323) 1000000), (mkRat (440983) 500000)), ((mkRat (375163) 500000), (mkRat (880907) 1000000)), ((mkRat (656167) 1000000), 1), ((mkRat (723533) 1000000), (mkRat (877629) 1000000)), ((mkRat (40353) 125000), (mkRat (350449) 500000))]
theorem bittt_node_rpmpmmpmmmStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmStage0CutBox4 bittt_node_rpmpmmpmmmStage0CutData5 = some bittt_node_rpmpmmpmmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpmmmStage0CutData6 : List Cut := (bittt_node_rpmpmmpmmmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpmmmStage0CutBox6 : Box := [((mkRat (397539) 1000000), 1), ((mkRat (68943) 200000), (mkRat (918841) 1000000)), ((mkRat (50607) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (284847) 1000000)), ((mkRat (42097) 250000), (mkRat (152463) 250000)), ((mkRat (231001) 1000000), (mkRat (302953) 500000)), ((mkRat (113563) 500000), (mkRat (5677) 10000)), ((mkRat (485899) 1000000), (mkRat (420987) 500000)), ((mkRat (867887) 1000000), 1), ((mkRat (523323) 1000000), (mkRat (440983) 500000)), ((mkRat (375163) 500000), (mkRat (880907) 1000000)), ((mkRat (656167) 1000000), 1), ((mkRat (362011) 500000), (mkRat (877629) 1000000)), ((mkRat (40353) 125000), (mkRat (350449) 500000))]
theorem bittt_node_rpmpmmpmmmStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmStage0CutBox5 bittt_node_rpmpmmpmmmStage0CutData6 = some bittt_node_rpmpmmpmmmStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpmmmStage0CutData7 : List Cut := (bittt_node_rpmpmmpmmmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpmmmStage0CutBox7 : Box := [((mkRat (79589) 200000), 1), ((mkRat (68943) 200000), (mkRat (229233) 250000)), ((mkRat (50607) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (284847) 1000000)), ((mkRat (42097) 250000), (mkRat (152463) 250000)), ((mkRat (231001) 1000000), (mkRat (302953) 500000)), ((mkRat (113563) 500000), (mkRat (5677) 10000)), ((mkRat (485899) 1000000), (mkRat (420987) 500000)), ((mkRat (867887) 1000000), 1), ((mkRat (523333) 1000000), (mkRat (440983) 500000)), ((mkRat (755023) 1000000), (mkRat (176177) 200000)), ((mkRat (656167) 1000000), 1), ((mkRat (362011) 500000), (mkRat (877629) 1000000)), ((mkRat (40353) 125000), (mkRat (350449) 500000))]
theorem bittt_node_rpmpmmpmmmStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmStage0CutBox6 bittt_node_rpmpmmpmmmStage0CutData7 = some bittt_node_rpmpmmpmmmStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpmmmStage0CutData8 : List Cut := (bittt_node_rpmpmmpmmmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpmmmStage0CutBox8 : Box := [((mkRat (203603) 500000), 1), ((mkRat (68943) 200000), (mkRat (229233) 250000)), ((mkRat (50607) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (284847) 1000000)), ((mkRat (42097) 250000), (mkRat (152463) 250000)), ((mkRat (231001) 1000000), (mkRat (121179) 200000)), ((mkRat (113563) 500000), (mkRat (5677) 10000)), ((mkRat (485899) 1000000), (mkRat (420987) 500000)), ((mkRat (108817) 125000), 1), ((mkRat (523333) 1000000), (mkRat (440983) 500000)), ((mkRat (755023) 1000000), (mkRat (176177) 200000)), ((mkRat (328099) 500000), 1), ((mkRat (362011) 500000), (mkRat (877629) 1000000)), ((mkRat (81253) 250000), (mkRat (350449) 500000))]
theorem bittt_node_rpmpmmpmmmStage0Cut8_checked : fastRefineBox (bittt_node_rpmpmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmStage0CutBox7 bittt_node_rpmpmmpmmmStage0CutData8 = some bittt_node_rpmpmmpmmmStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpmmmStage0CutData9 : List Cut := (bittt_node_rpmpmmpmmmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpmmmStage0CutBox9 : Box := [((mkRat (203603) 500000), 1), ((mkRat (68943) 200000), (mkRat (229233) 250000)), ((mkRat (50607) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (284847) 1000000)), ((mkRat (5399) 31250), (mkRat (152463) 250000)), ((mkRat (9371) 40000), (mkRat (121179) 200000)), ((mkRat (28791) 125000), (mkRat (5677) 10000)), ((mkRat (485899) 1000000), (mkRat (420987) 500000)), ((mkRat (108817) 125000), 1), ((mkRat (523333) 1000000), (mkRat (440983) 500000)), ((mkRat (755023) 1000000), (mkRat (176177) 200000)), ((mkRat (328099) 500000), 1), ((mkRat (362011) 500000), (mkRat (438053) 500000)), ((mkRat (81253) 250000), (mkRat (350417) 500000))]
theorem bittt_node_rpmpmmpmmmStage0Cut9_checked : fastRefineBox (bittt_node_rpmpmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmStage0CutBox8 bittt_node_rpmpmmpmmmStage0CutData9 = some bittt_node_rpmpmmpmmmStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpmmmStage0CutData10 : List Cut := (bittt_node_rpmpmmpmmmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpmmmStage0CutBox10 : Box := [((mkRat (203603) 500000), 1), ((mkRat (68943) 200000), (mkRat (229233) 250000)), ((mkRat (4057) 40000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (178) 625)), ((mkRat (5399) 31250), (mkRat (297279) 500000)), ((mkRat (9371) 40000), (mkRat (121179) 200000)), ((mkRat (28791) 125000), (mkRat (5677) 10000)), ((mkRat (97661) 200000), (mkRat (420987) 500000)), ((mkRat (108817) 125000), 1), ((mkRat (523333) 1000000), (mkRat (440983) 500000)), ((mkRat (755023) 1000000), (mkRat (176177) 200000)), ((mkRat (328099) 500000), 1), ((mkRat (362113) 500000), (mkRat (438053) 500000)), ((mkRat (81253) 250000), (mkRat (350417) 500000))]
theorem bittt_node_rpmpmmpmmmStage0Cut10_checked : fastRefineBox (bittt_node_rpmpmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmStage0CutBox9 bittt_node_rpmpmmpmmmStage0CutData10 = some bittt_node_rpmpmmpmmmStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpmmmStage0CutData11 : List Cut := (bittt_node_rpmpmmpmmmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmpmmmStage0CutBox11 : Box := [((mkRat (16567) 40000), 1), ((mkRat (68943) 200000), (mkRat (914709) 1000000)), ((mkRat (4057) 40000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (178) 625)), ((mkRat (5399) 31250), (mkRat (297279) 500000)), ((mkRat (9371) 40000), (mkRat (121179) 200000)), ((mkRat (28791) 125000), (mkRat (5677) 10000)), ((mkRat (97661) 200000), (mkRat (420987) 500000)), ((mkRat (108817) 125000), 1), ((mkRat (65443) 125000), (mkRat (440983) 500000)), ((mkRat (755023) 1000000), (mkRat (220213) 250000)), ((mkRat (328207) 500000), 1), ((mkRat (362113) 500000), (mkRat (438053) 500000)), ((mkRat (81253) 250000), (mkRat (350417) 500000))]
theorem bittt_node_rpmpmmpmmmStage0Cut11_checked : fastRefineBox (bittt_node_rpmpmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmStage0CutBox10 bittt_node_rpmpmmpmmmStage0CutData11 = some bittt_node_rpmpmmpmmmStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmpmmmStage0CutData12 : List Cut := (bittt_node_rpmpmmpmmmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmpmmmStage0CutBox12 : Box := [((mkRat (16567) 40000), 1), ((mkRat (8677) 25000), (mkRat (914709) 1000000)), ((mkRat (4057) 40000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (178) 625)), ((mkRat (5399) 31250), (mkRat (297279) 500000)), ((mkRat (9371) 40000), (mkRat (302939) 500000)), ((mkRat (28791) 125000), (mkRat (5677) 10000)), ((mkRat (97661) 200000), (mkRat (841963) 1000000)), ((mkRat (108883) 125000), 1), ((mkRat (65443) 125000), (mkRat (440983) 500000)), ((mkRat (755023) 1000000), (mkRat (220213) 250000)), ((mkRat (328207) 500000), 1), ((mkRat (362113) 500000), (mkRat (438053) 500000)), ((mkRat (326703) 1000000), (mkRat (350417) 500000))]
theorem bittt_node_rpmpmmpmmmStage0Cut12_checked : fastRefineBox (bittt_node_rpmpmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmStage0CutBox11 bittt_node_rpmpmmpmmmStage0CutData12 = some bittt_node_rpmpmmpmmmStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmpmmmStage0CutData13 : List Cut := (bittt_node_rpmpmmpmmmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmpmmmStage0CutBox13 : Box := [((mkRat (16567) 40000), 1), ((mkRat (8677) 25000), (mkRat (914709) 1000000)), ((mkRat (4057) 40000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (178) 625)), ((mkRat (10909) 62500), (mkRat (297279) 500000)), ((mkRat (4713) 20000), (mkRat (302939) 500000)), ((mkRat (231283) 1000000), (mkRat (5677) 10000)), ((mkRat (97661) 200000), (mkRat (841963) 1000000)), ((mkRat (108883) 125000), 1), ((mkRat (65443) 125000), (mkRat (440983) 500000)), ((mkRat (755023) 1000000), (mkRat (220213) 250000)), ((mkRat (328207) 500000), 1), ((mkRat (362113) 500000), (mkRat (875413) 1000000)), ((mkRat (326703) 1000000), (mkRat (700807) 1000000))]
theorem bittt_node_rpmpmmpmmmStage0Cut13_checked : fastRefineBox (bittt_node_rpmpmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmStage0CutBox12 bittt_node_rpmpmmpmmmStage0CutData13 = some bittt_node_rpmpmmpmmmStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmpmmmStage0CutData14 : List Cut := (bittt_node_rpmpmmpmmmStage0.coordinate.updates.drop 65).take 3
def bittt_node_rpmpmmpmmmStage0CutBox14 : Box := [((mkRat (16567) 40000), 1), ((mkRat (8677) 25000), (mkRat (914709) 1000000)), ((mkRat (4057) 40000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (178) 625)), ((mkRat (10909) 62500), (mkRat (23781) 40000)), ((mkRat (4713) 20000), (mkRat (302939) 500000)), ((mkRat (231283) 1000000), (mkRat (5677) 10000)), ((mkRat (489091) 1000000), (mkRat (841963) 1000000)), ((mkRat (108883) 125000), 1), ((mkRat (65443) 125000), (mkRat (440983) 500000)), ((mkRat (755023) 1000000), (mkRat (220213) 250000)), ((mkRat (328207) 500000), 1), ((mkRat (724383) 1000000), (mkRat (875413) 1000000)), ((mkRat (326703) 1000000), (mkRat (700807) 1000000))]
theorem bittt_node_rpmpmmpmmmStage0Cut14_checked : fastRefineBox (bittt_node_rpmpmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmStage0CutBox13 bittt_node_rpmpmmpmmmStage0CutData14 = some bittt_node_rpmpmmpmmmStage0CutBox14 := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0.coordinate.updates = some bittt_node_rpmpmmpmmmStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmpmmmStage0CutData1 ++ (bittt_node_rpmpmmpmmmStage0CutData2 ++ (bittt_node_rpmpmmpmmmStage0CutData3 ++ (bittt_node_rpmpmmpmmmStage0CutData4 ++ (bittt_node_rpmpmmpmmmStage0CutData5 ++ (bittt_node_rpmpmmpmmmStage0CutData6 ++ (bittt_node_rpmpmmpmmmStage0CutData7 ++ (bittt_node_rpmpmmpmmmStage0CutData8 ++ (bittt_node_rpmpmmpmmmStage0CutData9 ++ (bittt_node_rpmpmmpmmmStage0CutData10 ++ (bittt_node_rpmpmmpmmmStage0CutData11 ++ (bittt_node_rpmpmmpmmmStage0CutData12 ++ (bittt_node_rpmpmmpmmmStage0CutData13 ++ (bittt_node_rpmpmmpmmmStage0CutData14)))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpmmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpmmmStage0CutBox14 = bittt_node_rpmpmmpmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmStage0Input updates = some bittt_node_rpmpmmpmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpmmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmStage0Cut13_checked (bittt_node_rpmpmmpmmmStage0Cut14_checked)))))))))))))))

theorem bittt_node_rpmpmmpmmmStage0Coordinate_checked :
    bittt_node_rpmpmmpmmmStage0.coordinate.check .bittt bittt_node_rpmpmmpmmmStage0Input bittt_node_rpmpmmpmmmStage0Facts6 bittt_node_rpmpmmpmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpmmmStage0Factors_checked bittt_node_rpmpmmpmmmStage0Cuts_checked

theorem bittt_node_rpmpmmpmmmStage0_checked : bittt_node_rpmpmmpmmmStage0.check .bittt bittt_node_rpmpmmpmmmStage0Input (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpmmmStage0Signs_checked bittt_node_rpmpmmpmmmStage0Area_checked (bittt_node_rpmpmmpmmmStage0Records_eq ▸ bittt_node_rpmpmmpmmmStage0Coordinate_checked)

def bittt_node_rpmpmmpmmmStage1Input : Box := [((mkRat (16567) 40000), 1), ((mkRat (8677) 25000), (mkRat (914709) 1000000)), ((mkRat (4057) 40000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (178) 625)), ((mkRat (10909) 62500), (mkRat (23781) 40000)), ((mkRat (4713) 20000), (mkRat (302939) 500000)), ((mkRat (231283) 1000000), (mkRat (5677) 10000)), ((mkRat (489091) 1000000), (mkRat (841963) 1000000)), ((mkRat (108883) 125000), 1), ((mkRat (65443) 125000), (mkRat (440983) 500000)), ((mkRat (755023) 1000000), (mkRat (220213) 250000)), ((mkRat (328207) 500000), 1), ((mkRat (724383) 1000000), (mkRat (875413) 1000000)), ((mkRat (326703) 1000000), (mkRat (700807) 1000000))]

def bittt_node_rpmpmmpmmmStage1Facts0 : List SFact := (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))

def bittt_node_rpmpmmpmmmStage1SignData1 : List SignStep := (bittt_node_rpmpmmpmmmStage1.signs.drop 0).take 8
def bittt_node_rpmpmmpmmmStage1Facts1 : List SFact := bittt_node_rpmpmmpmmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmStage1Facts0
theorem bittt_node_rpmpmmpmmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts0 bittt_node_rpmpmmpmmmStage1SignData1 = some bittt_node_rpmpmmpmmmStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpmmmStage1SignData2 : List SignStep := (bittt_node_rpmpmmpmmmStage1.signs.drop 8).take 8
def bittt_node_rpmpmmpmmmStage1Facts2 : List SFact := bittt_node_rpmpmmpmmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmStage1Facts1
theorem bittt_node_rpmpmmpmmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts1 bittt_node_rpmpmmpmmmStage1SignData2 = some bittt_node_rpmpmmpmmmStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpmmmStage1SignData3 : List SignStep := (bittt_node_rpmpmmpmmmStage1.signs.drop 16).take 8
def bittt_node_rpmpmmpmmmStage1Facts3 : List SFact := bittt_node_rpmpmmpmmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmStage1Facts2
theorem bittt_node_rpmpmmpmmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts2 bittt_node_rpmpmmpmmmStage1SignData3 = some bittt_node_rpmpmmpmmmStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpmmmStage1SignData4 : List SignStep := (bittt_node_rpmpmmpmmmStage1.signs.drop 24).take 8
def bittt_node_rpmpmmpmmmStage1Facts4 : List SFact := bittt_node_rpmpmmpmmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmStage1Facts3
theorem bittt_node_rpmpmmpmmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts3 bittt_node_rpmpmmpmmmStage1SignData4 = some bittt_node_rpmpmmpmmmStage1Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpmmmStage1SignData5 : List SignStep := (bittt_node_rpmpmmpmmmStage1.signs.drop 32).take 8
def bittt_node_rpmpmmpmmmStage1Facts5 : List SFact := bittt_node_rpmpmmpmmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmStage1Facts4
theorem bittt_node_rpmpmmpmmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts4 bittt_node_rpmpmmpmmmStage1SignData5 = some bittt_node_rpmpmmpmmmStage1Facts5 := by
  decide +kernel

def bittt_node_rpmpmmpmmmStage1SignData6 : List SignStep := (bittt_node_rpmpmmpmmmStage1.signs.drop 40).take 2
def bittt_node_rpmpmmpmmmStage1Facts6 : List SFact := bittt_node_rpmpmmpmmmStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmStage1Facts5
theorem bittt_node_rpmpmmpmmmStage1Signs6_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts5 bittt_node_rpmpmmpmmmStage1SignData6 = some bittt_node_rpmpmmpmmmStage1Facts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts0 bittt_node_rpmpmmpmmmStage1.signs = some bittt_node_rpmpmmpmmmStage1Facts6 := by
  let chunks := bittt_node_rpmpmmpmmmStage1SignData1 ++ (bittt_node_rpmpmmpmmmStage1SignData2 ++ (bittt_node_rpmpmmpmmmStage1SignData3 ++ (bittt_node_rpmpmmpmmmStage1SignData4 ++ (bittt_node_rpmpmmpmmmStage1SignData5 ++ (bittt_node_rpmpmmpmmmStage1SignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts0 steps = some bittt_node_rpmpmmpmmmStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmmmStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmpmmmStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmpmmmStage1Signs3_checked (replaySigns_compose bittt_node_rpmpmmpmmmStage1Signs4_checked (replaySigns_compose bittt_node_rpmpmmpmmmStage1Signs5_checked (bittt_node_rpmpmmpmmmStage1Signs6_checked))))))

theorem bittt_node_rpmpmmpmmmStage1Seeds0_checked :
    (listSlice bittt_node_rpmpmmpmmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage1Seeds1_checked :
    (listSlice bittt_node_rpmpmmpmmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage1Seeds2_checked :
    (listSlice bittt_node_rpmpmmpmmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage1Seeds3_checked :
    (listSlice bittt_node_rpmpmmpmmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage1Seeds4_checked :
    (listSlice bittt_node_rpmpmmpmmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage1Seeds5_checked :
    (listSlice bittt_node_rpmpmmpmmmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage1Seeds_checked : bittt_node_rpmpmmpmmmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmmmStage1Seeds0_checked, bittt_node_rpmpmmpmmmStage1Seeds1_checked, bittt_node_rpmpmmpmmmStage1Seeds2_checked, bittt_node_rpmpmmpmmmStage1Seeds3_checked, bittt_node_rpmpmmpmmmStage1Seeds4_checked, bittt_node_rpmpmmpmmmStage1Seeds5_checked]

def bittt_node_rpmpmmpmmmStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨28, true, ((mkRat (2847852139) 12500000000))⟩,
    ⟨34, true, ((mkRat (62738214) 70859375))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (4279063147) 14171875000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (279) 1000))⟩,
    ⟨69, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨18, false, ((mkRat (220213) 250000))⟩,
    ⟨34, false, ((mkRat (39622699) 40000000))⟩,
    ⟨37, false, ((mkRat (3968091669) 5000000000))⟩,
    ⟨38, false, ((mkRat (36936871689) 40000000000))⟩,
    ⟨47, false, ((mkRat (118913801) 125000000))⟩,
    ⟨48, false, ((mkRat (409902749) 500000000))⟩,
    ⟨49, false, ((mkRat (845029621) 1000000000))⟩,
    ⟨68, false, ((mkRat (294913696657) 500000000000))⟩,
    ⟨345, false, ((mkRat (1614341013) 2500000000))⟩,
    ⟨347, false, ((mkRat (707950687) 1000000000))⟩,
    ⟨348, false, ((mkRat (7079441109) 10000000000))⟩,
    ⟨357, false, ((mkRat (40268890731) 62500000000))⟩,
    ⟨36, false, ((mkRat (100571) 125000))⟩,
    ⟨489, false, ((mkRat (104389) 200000))⟩,
    ⟨45, true, ((mkRat (28273) 250000))⟩,
    ⟨35, true, ((mkRat (35523) 250000))⟩,
    ⟨36, true, ((mkRat (83893) 250000))⟩,
    ⟨45, true, ((mkRat (15511) 125000))⟩,
    ⟨89, true, ((mkRat (13569) 100000))⟩,
    ⟨39, true, ((mkRat (6239) 40000))⟩,
    ⟨46, true, ((mkRat (72693) 500000))⟩,
    ⟨468, true, ((mkRat (21221) 200000))⟩,
    ⟨348, true, ((mkRat (290091) 1000000))⟩,
    ⟨489, true, ((mkRat (13569) 100000))⟩,
    ⟨78, true, ((mkRat (147833) 1000000))⟩,
    ⟨89, true, ((mkRat (173837) 1000000))⟩,
    ⟨479, true, ((mkRat (188279) 1000000))⟩,
    ⟨36, false, ((mkRat (376091) 500000))⟩,
    ⟨38, true, ((mkRat (105703) 250000))⟩,
    ⟨348, true, ((mkRat (32169) 100000))⟩,
    ⟨458, true, ((mkRat (58421) 200000))⟩,
    ⟨468, true, ((mkRat (112371) 1000000))⟩,
    ⟨45, true, ((mkRat (68467) 500000))⟩,
    ⟨489, true, ((mkRat (190227) 1000000))⟩,
    ⟨35, true, ((mkRat (171063) 1000000))⟩,
    ⟨46, false, ((mkRat (85687) 200000))⟩,
    ⟨68, false, ((mkRat (558627) 1000000))⟩,
    ⟨45, true, ((mkRat (6987) 50000))⟩,
    ⟨46, true, ((mkRat (3691) 25000))⟩,
    ⟨39, true, ((mkRat (171853) 1000000))⟩,
    ⟨49, false, ((mkRat (104751) 125000))⟩,
    ⟨36, false, ((mkRat (93741) 125000))⟩,
    ⟨38, true, ((mkRat (43869) 100000))⟩,
    ⟨348, true, ((mkRat (376227) 1000000))⟩,
    ⟨45, true, ((mkRat (35869) 250000))⟩,
    ⟨35, true, ((mkRat (2769) 15625))⟩,
    ⟨36, true, ((mkRat (95081) 250000))⟩,
    ⟨89, true, ((mkRat (43923) 250000))⟩,
    ⟨39, true, ((mkRat (173939) 1000000))⟩,
    ⟨46, true, ((mkRat (148179) 1000000))⟩,
    ⟨468, true, ((mkRat (30359) 250000))⟩,
    ⟨489, true, ((mkRat (102599) 500000))⟩,
    ⟨356, true, ((mkRat (12843) 125000))⟩,
    ⟨78, true, ((mkRat (154961) 1000000))⟩,
    ⟨89, true, ((mkRat (23261) 125000))⟩,
    ⟨479, true, ((mkRat (98477) 500000))⟩,
    ⟨36, false, ((mkRat (749389) 1000000))⟩,
    ⟨38, true, ((mkRat (453027) 1000000))⟩,
    ⟨348, true, ((mkRat (195599) 500000))⟩,
    ⟨458, true, ((mkRat (76859) 250000))⟩,
    ⟨468, true, ((mkRat (4947) 40000))⟩,
    ⟨45, true, ((mkRat (144919) 1000000))⟩,
    ⟨35, true, ((mkRat (90261) 500000))⟩,
    ⟨345, false, ((mkRat (316969) 500000))⟩,
    ⟨46, false, ((mkRat (417131) 1000000))⟩,
    ⟨46, true, ((mkRat (37787) 250000))⟩,
    ⟨39, true, ((mkRat (87911) 500000))⟩,
    ⟨36, false, ((mkRat (37321) 50000))⟩,
    ⟨38, true, ((mkRat (45491) 100000))⟩,
    ⟨45, true, ((mkRat (14687) 100000))⟩,
    ⟨35, true, ((mkRat (90969) 500000))⟩,
    ⟨36, true, ((mkRat (48149) 125000))⟩,
    ⟨39, true, ((mkRat (17607) 100000))⟩,
    ⟨134, true, ((mkRat (72409) 500000))⟩,
    ⟨46, true, ((mkRat (75717) 500000))⟩,
    ⟨468, true, ((mkRat (124961) 1000000))⟩,
    ⟨489, true, ((mkRat (211527) 1000000))⟩,
    ⟨356, true, ((mkRat (106613) 1000000))⟩,
    ⟨78, true, ((mkRat (156813) 1000000))⟩,
    ⟨89, true, ((mkRat (94149) 500000))⟩,
    ⟨479, true, ((mkRat (99231) 500000))⟩,
    ⟨36, false, ((mkRat (373067) 500000))⟩,
    ⟨38, true, ((mkRat (57171) 125000))⟩,
    ⟨348, true, ((mkRat (397527) 1000000))⟩,
    ⟨458, true, ((mkRat (310961) 1000000))⟩,
    ⟨468, true, ((mkRat (15741) 125000))⟩,
    ⟨45, true, ((mkRat (147283) 1000000))⟩,
    ⟨145, true, ((mkRat (49729) 500000))⟩,
    ⟨35, true, ((mkRat (11413) 62500))⟩,
    ⟨345, false, ((mkRat (628817) 1000000))⟩,
    ⟨46, false, ((mkRat (207439) 500000))⟩,
    ⟨46, true, ((mkRat (152729) 1000000))⟩,
    ⟨39, true, ((mkRat (176393) 1000000))⟩,
    ⟨36, false, ((mkRat (744839) 1000000))⟩,
    ⟨38, true, ((mkRat (457691) 1000000))⟩,
    ⟨45, true, ((mkRat (18499) 125000))⟩,
    ⟨35, true, ((mkRat (91531) 500000))⟩,
    ⟨36, true, ((mkRat (386587) 1000000))⟩,
    ⟨134, true, ((mkRat (2274) 15625))⟩,
    ⟨46, true, ((mkRat (152833) 1000000))⟩,
    ⟨468, true, ((mkRat (12649) 100000))⟩,
    ⟨489, true, ((mkRat (212627) 1000000))⟩,
    ⟨356, true, ((mkRat (21501) 200000))⟩,
    ⟨78, true, ((mkRat (157207) 1000000))⟩,
    ⟨245, true, ((mkRat (21763) 200000))⟩,
    ⟨89, true, ((mkRat (94591) 500000))⟩,
    ⟨479, true, ((mkRat (1991) 10000))⟩,
    ⟨36, false, ((mkRat (148947) 200000))⟩,
    ⟨38, true, ((mkRat (463111) 1000000))⟩,
    ⟨348, true, ((mkRat (398627) 1000000))⟩,
    ⟨458, true, ((mkRat (31249) 100000))⟩,
    ⟨468, true, ((mkRat (6333) 50000))⟩,
    ⟨45, true, ((mkRat (37033) 250000))⟩,
    ⟨145, true, ((mkRat (2489) 25000))⟩,
    ⟨35, true, ((mkRat (4603) 25000))⟩,
    ⟨345, false, ((mkRat (627181) 1000000))⟩,
    ⟨46, false, ((mkRat (207073) 500000))⟩,
    ⟨46, true, ((mkRat (153253) 1000000))⟩,
    ⟨24, true, ((mkRat (349947) 1000000))⟩,
    ⟨36, false, ((mkRat (148863) 200000))⟩,
    ⟨28, true, ((mkRat (57191) 250000))⟩,
    ⟨45, true, ((mkRat (18567) 125000))⟩,
    ⟨35, true, ((mkRat (46087) 250000))⟩,
    ⟨36, true, ((mkRat (387893) 1000000))⟩,
    ⟨134, true, ((mkRat (7283) 50000))⟩,
    ⟨46, true, ((mkRat (153313) 1000000))⟩,
    ⟨468, true, ((mkRat (126853) 1000000))⟩,
    ⟨489, true, ((mkRat (53273) 250000))⟩,
    ⟨356, true, ((mkRat (26997) 250000))⟩,
    ⟨78, true, ((mkRat (31473) 200000))⟩,
    ⟨245, true, ((mkRat (108947) 1000000))⟩,
    ⟨89, true, ((mkRat (189347) 1000000))⟩,
    ⟨479, true, ((mkRat (19921) 100000))⟩,
    ⟨36, false, ((mkRat (148851) 200000))⟩,
    ⟨38, true, ((mkRat (464211) 1000000))⟩,
    ⟨348, true, ((mkRat (99773) 250000))⟩,
    ⟨458, true, ((mkRat (312853) 1000000))⟩,
    ⟨468, true, ((mkRat (5077) 40000))⟩,
    ⟨45, true, ((mkRat (14861) 100000))⟩,
    ⟨145, true, ((mkRat (4979) 50000))⟩,
    ⟨35, true, ((mkRat (184589) 1000000))⟩,
    ⟨345, false, ((mkRat (313143) 500000))⟩,
    ⟨46, false, ((mkRat (413881) 1000000))⟩,
    ⟨46, true, ((mkRat (153543) 1000000))⟩,
    ⟨24, true, ((mkRat (350557) 1000000))⟩,
    ⟨36, false, ((mkRat (29761) 40000))⟩,
    ⟨28, true, ((mkRat (114719) 500000))⟩,
    ⟨45, true, ((mkRat (148763) 1000000))⟩,
    ⟨35, true, ((mkRat (46169) 250000))⟩,
    ⟨36, true, ((mkRat (388263) 1000000))⟩,
    ⟨134, true, ((mkRat (145713) 1000000))⟩,
    ⟨46, true, ((mkRat (76783) 500000))⟩,
    ⟨468, true, ((mkRat (127027) 1000000))⟩,
    ⟨489, true, ((mkRat (213173) 1000000))⟩,
    ⟨356, true, ((mkRat (5407) 50000))⟩,
    ⟨78, true, ((mkRat (78697) 500000))⟩,
    ⟨245, true, ((mkRat (109029) 1000000))⟩,
    ⟨89, true, ((mkRat (47353) 250000))⟩,
    ⟨479, true, ((mkRat (199257) 1000000))⟩,
    ⟨36, false, ((mkRat (372001) 500000))⟩,
    ⟨38, true, ((mkRat (116169) 250000))⟩,
    ⟨348, true, ((mkRat (399173) 1000000))⟩,
    ⟨458, true, ((mkRat (313027) 1000000))⟩,
    ⟨468, true, ((mkRat (127039) 1000000))⟩,
    ⟨45, true, ((mkRat (148791) 1000000))⟩,
    ⟨145, true, ((mkRat (99589) 1000000))⟩,
    ⟨35, true, ((mkRat (23097) 125000))⟩,
    ⟨345, false, ((mkRat (125193) 200000))⟩,
    ⟨46, false, ((mkRat (413767) 1000000))⟩,
    ⟨46, true, ((mkRat (9603) 62500))⟩,
    ⟨24, true, ((mkRat (17541) 50000))⟩,
    ⟨36, false, ((mkRat (9299) 12500))⟩,
    ⟨28, true, ((mkRat (114863) 500000))⟩,
    ⟨45, true, ((mkRat (148849) 1000000))⟩,
    ⟨35, true, ((mkRat (184809) 1000000))⟩,
    ⟨36, true, ((mkRat (388409) 1000000))⟩,
    ⟨59, true, ((mkRat (113119) 1000000))⟩,
    ⟨134, true, ((mkRat (72861) 500000))⟩,
    ⟨46, true, ((mkRat (153657) 1000000))⟩,
    ⟨468, true, ((mkRat (31769) 250000))⟩,
    ⟨489, true, ((mkRat (213207) 1000000))⟩,
    ⟨356, true, ((mkRat (108203) 1000000))⟩,
    ⟨78, true, ((mkRat (78703) 500000))⟩,
    ⟨245, true, ((mkRat (109063) 1000000))⟩,
    ⟨89, true, ((mkRat (11839) 62500))⟩,
    ⟨479, true, ((mkRat (39853) 200000))⟩,
    ⟨36, false, ((mkRat (743911) 1000000))⟩,
    ⟨38, true, ((mkRat (464757) 1000000))⟩,
    ⟨69, true, ((mkRat (299119) 1000000))⟩,
    ⟨348, true, ((mkRat (399207) 1000000))⟩,
    ⟨458, true, ((mkRat (78269) 250000))⟩,
    ⟨468, true, ((mkRat (127081) 1000000))⟩,
    ⟨45, true, ((mkRat (148859) 1000000))⟩,
    ⟨145, true, ((mkRat (99591) 1000000))⟩,
    ⟨35, true, ((mkRat (184829) 1000000))⟩,
    ⟨345, false, ((mkRat (625843) 1000000))⟩,
    ⟨46, false, ((mkRat (16549) 40000))⟩,
    ⟨678, true, ((mkRat (100147) 1000000))⟩,
    ⟨46, true, ((mkRat (153689) 1000000))⟩,
    ⟨24, true, ((mkRat (175461) 500000))⟩,
    ⟨36, false, ((mkRat (743879) 1000000))⟩,
    ⟨28, true, ((mkRat (229803) 1000000))⟩,
    ⟨45, true, ((mkRat (74439) 500000))⟩,
    ⟨35, true, ((mkRat (4621) 25000))⟩,
    ⟨36, true, ((mkRat (12139) 31250))⟩,
    ⟨46, true, ((mkRat (153691) 1000000))⟩,
    ⟨468, true, ((mkRat (25419) 200000))⟩,
    ⟨489, true, ((mkRat (213213) 1000000))⟩,
    ⟨356, true, ((mkRat (108223) 1000000))⟩,
    ⟨78, true, ((mkRat (4919) 31250))⟩,
    ⟨245, true, ((mkRat (109073) 1000000))⟩,
    ⟨89, true, ((mkRat (189429) 1000000))⟩,
    ⟨479, true, ((mkRat (199269) 1000000))⟩,
    ⟨36, false, ((mkRat (743877) 1000000))⟩,
    ⟨38, true, ((mkRat (464791) 1000000))⟩,
    ⟨348, true, ((mkRat (399213) 1000000))⟩,
    ⟨458, true, ((mkRat (62619) 200000))⟩,
    ⟨468, true, ((mkRat (15887) 125000))⟩,
    ⟨45, true, ((mkRat (148881) 1000000))⟩,
    ⟨35, true, ((mkRat (11553) 62500))⟩,
    ⟨345, false, ((mkRat (125161) 200000))⟩,
    ⟨46, false, ((mkRat (41371) 100000))⟩,
    ⟨46, true, ((mkRat (153701) 1000000))⟩,
    ⟨24, true, ((mkRat (175477) 500000))⟩,
    ⟨36, false, ((mkRat (743867) 1000000))⟩,
    ⟨28, true, ((mkRat (22983) 100000))⟩,
    ⟨45, true, ((mkRat (148887) 1000000))⟩,
    ⟨35, true, ((mkRat (184851) 1000000))⟩,
    ⟨36, true, ((mkRat (388461) 1000000))⟩,
    ⟨59, true, ((mkRat (113131) 1000000))⟩,
    ⟨134, true, ((mkRat (145727) 1000000))⟩,
    ⟨46, true, ((mkRat (76851) 500000))⟩,
    ⟨468, true, ((mkRat (1271) 10000))⟩,
    ⟨489, true, ((mkRat (6663) 31250))⟩,
    ⟨356, true, ((mkRat (10823) 100000))⟩,
    ⟨245, true, ((mkRat (27269) 250000))⟩,
    ⟨36, false, ((mkRat (371933) 500000))⟩,
    ⟨38, true, ((mkRat (464797) 1000000))⟩,
    ⟨69, true, ((mkRat (299131) 1000000))⟩,
    ⟨348, true, ((mkRat (24951) 62500))⟩,
    ⟨458, true, ((mkRat (3131) 10000))⟩,
    ⟨468, true, ((mkRat (127101) 1000000))⟩,
    ⟨45, true, ((mkRat (18611) 125000))⟩,
    ⟨145, true, ((mkRat (12449) 125000))⟩,
    ⟨35, true, ((mkRat (184853) 1000000))⟩,
    ⟨345, false, ((mkRat (625793) 1000000))⟩,
    ⟨46, false, ((mkRat (82741) 200000))⟩,
    ⟨46, true, ((mkRat (30741) 200000))⟩,
    ⟨39, true, ((mkRat (177369) 1000000))⟩,
    ⟨24, true, ((mkRat (87741) 250000))⟩,
    ⟨36, false, ((mkRat (743863) 1000000))⟩,
    ⟨37, true, ((mkRat (363369) 1000000))⟩,
    ⟨28, true, ((mkRat (57459) 250000))⟩,
    ⟨45, true, ((mkRat (14889) 100000))⟩,
    ⟨36, true, ((mkRat (24279) 62500))⟩,
    ⟨468, true, ((mkRat (63551) 500000))⟩,
    ⟨356, true, ((mkRat (13529) 125000))⟩,
    ⟨245, true, ((mkRat (109077) 1000000))⟩,
    ⟨479, true, ((mkRat (19927) 100000))⟩,
    ⟨24, true, ((mkRat (350967) 1000000))⟩,
    ⟨38, true, ((mkRat (581) 1250))⟩,
    ⟨347, true, ((mkRat (38527) 100000))⟩,
    ⟨458, true, ((mkRat (156551) 500000))⟩,
    ⟨45, false, ((mkRat (51713) 125000))⟩,
    ⟨345, false, ((mkRat (625789) 1000000))⟩,
    ⟨36, true, ((mkRat (77693) 200000))⟩,
    ⟨67, false, ((mkRat (654193) 1000000))⟩,
    ⟨367, false, ((mkRat (296641) 500000))⟩]
theorem bittt_node_rpmpmmpmmmStage1Records_eq : bittt_node_rpmpmmpmmmStage1Records = bittt_node_rpmpmmpmmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpmmmStage1Area0_checked :
    bittt_node_rpmpmmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 bittt_node_rpmpmmpmmmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage1Area1_checked :
    bittt_node_rpmpmmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 bittt_node_rpmpmmpmmmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage1Area2_checked :
    bittt_node_rpmpmmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 bittt_node_rpmpmmpmmmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage1Area3_checked :
    bittt_node_rpmpmmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 bittt_node_rpmpmmpmmmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage1Area4_checked :
    bittt_node_rpmpmmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 bittt_node_rpmpmmpmmmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage1Area5_checked :
    bittt_node_rpmpmmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 bittt_node_rpmpmmpmmmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage1Area6_checked :
    bittt_node_rpmpmmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 bittt_node_rpmpmmpmmmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage1Area7_checked :
    bittt_node_rpmpmmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 bittt_node_rpmpmmpmmmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage1Area8_checked :
    bittt_node_rpmpmmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 bittt_node_rpmpmmpmmmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage1Area9_checked :
    bittt_node_rpmpmmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 bittt_node_rpmpmmpmmmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage1Area10_checked :
    bittt_node_rpmpmmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 bittt_node_rpmpmmpmmmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage1Area11_checked :
    bittt_node_rpmpmmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 bittt_node_rpmpmmpmmmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage1Area12_checked :
    bittt_node_rpmpmmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 bittt_node_rpmpmmpmmmStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage1Area13_checked :
    bittt_node_rpmpmmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 bittt_node_rpmpmmpmmmStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage1Area14_checked :
    bittt_node_rpmpmmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 bittt_node_rpmpmmpmmmStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage1Area15_checked :
    bittt_node_rpmpmmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 bittt_node_rpmpmmpmmmStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage1Area16_checked :
    bittt_node_rpmpmmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 bittt_node_rpmpmmpmmmStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage1Area17_checked :
    bittt_node_rpmpmmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 bittt_node_rpmpmmpmmmStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage1Area18_checked :
    bittt_node_rpmpmmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 bittt_node_rpmpmmpmmmStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage1Area19_checked :
    bittt_node_rpmpmmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 bittt_node_rpmpmmpmmmStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage1Area20_checked :
    bittt_node_rpmpmmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 bittt_node_rpmpmmpmmmStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage1Area21_checked :
    bittt_node_rpmpmmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 bittt_node_rpmpmmpmmmStage1Records (252,4) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage1Area_checked :
    bittt_node_rpmpmmpmmmStage1.area.check .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpmmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 4)] bittt_node_rpmpmmpmmmStage1Records_eq (by decide +kernel) bittt_node_rpmpmmpmmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmmmStage1Area0_checked, bittt_node_rpmpmmpmmmStage1Area1_checked, bittt_node_rpmpmmpmmmStage1Area2_checked, bittt_node_rpmpmmpmmmStage1Area3_checked, bittt_node_rpmpmmpmmmStage1Area4_checked, bittt_node_rpmpmmpmmmStage1Area5_checked, bittt_node_rpmpmmpmmmStage1Area6_checked, bittt_node_rpmpmmpmmmStage1Area7_checked, bittt_node_rpmpmmpmmmStage1Area8_checked, bittt_node_rpmpmmpmmmStage1Area9_checked, bittt_node_rpmpmmpmmmStage1Area10_checked, bittt_node_rpmpmmpmmmStage1Area11_checked, bittt_node_rpmpmmpmmmStage1Area12_checked, bittt_node_rpmpmmpmmmStage1Area13_checked, bittt_node_rpmpmmpmmmStage1Area14_checked, bittt_node_rpmpmmpmmmStage1Area15_checked, bittt_node_rpmpmmpmmmStage1Area16_checked, bittt_node_rpmpmmpmmmStage1Area17_checked, bittt_node_rpmpmmpmmmStage1Area18_checked, bittt_node_rpmpmmpmmmStage1Area19_checked, bittt_node_rpmpmmpmmmStage1Area20_checked, bittt_node_rpmpmmpmmmStage1Area21_checked]

theorem bittt_node_rpmpmmpmmmStage1Factors0_checked :
    (listSlice bittt_node_rpmpmmpmmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 bittt_node_rpmpmmpmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage1Factors1_checked :
    (listSlice bittt_node_rpmpmmpmmmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 bittt_node_rpmpmmpmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage1Factors2_checked :
    (listSlice bittt_node_rpmpmmpmmmStage1.coordinate.factors (16,6)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 bittt_node_rpmpmmpmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage1Factors_checked : bittt_node_rpmpmmpmmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 bittt_node_rpmpmmpmmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmmmStage1Factors0_checked, bittt_node_rpmpmmpmmmStage1Factors1_checked, bittt_node_rpmpmmpmmmStage1Factors2_checked]

def bittt_node_rpmpmmpmmmStage1CutData1 : List Cut := (bittt_node_rpmpmmpmmmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpmmmStage1CutBox1 : Box := [((mkRat (16567) 40000), 1), ((mkRat (350967) 1000000), (mkRat (457133) 500000)), ((mkRat (101671) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (17791) 62500)), ((mkRat (10909) 62500), (mkRat (23781) 40000)), ((mkRat (4713) 20000), (mkRat (302939) 500000)), ((mkRat (231283) 1000000), (mkRat (5677) 10000)), ((mkRat (489091) 1000000), (mkRat (841963) 1000000)), ((mkRat (108883) 125000), 1), ((mkRat (65443) 125000), (mkRat (440983) 500000)), ((mkRat (377523) 500000), (mkRat (220213) 250000)), ((mkRat (328207) 500000), 1), ((mkRat (724383) 1000000), (mkRat (875413) 1000000)), ((mkRat (326703) 1000000), (mkRat (700807) 1000000))]
theorem bittt_node_rpmpmmpmmmStage1Cut1_checked : fastRefineBox (bittt_node_rpmpmmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1CutData1 = some bittt_node_rpmpmmpmmmStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpmmmStage1CutData2 : List Cut := (bittt_node_rpmpmmpmmmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpmmmStage1CutBox2 : Box := [((mkRat (26061) 62500), 1), ((mkRat (350967) 1000000), (mkRat (457133) 500000)), ((mkRat (101671) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (17791) 62500)), ((mkRat (10909) 62500), (mkRat (23781) 40000)), ((mkRat (4713) 20000), (mkRat (302939) 500000)), ((mkRat (231283) 1000000), (mkRat (5677) 10000)), ((mkRat (489091) 1000000), (mkRat (841963) 1000000)), ((mkRat (108883) 125000), 1), ((mkRat (131611) 250000), (mkRat (27561) 31250)), ((mkRat (377523) 500000), (mkRat (176163) 200000)), ((mkRat (329933) 500000), 1), ((mkRat (724383) 1000000), (mkRat (875413) 1000000)), ((mkRat (326703) 1000000), (mkRat (700807) 1000000))]
theorem bittt_node_rpmpmmpmmmStage1Cut2_checked : fastRefineBox (bittt_node_rpmpmmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmStage1CutBox1 bittt_node_rpmpmmpmmmStage1CutData2 = some bittt_node_rpmpmmpmmmStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpmmmStage1CutData3 : List Cut := (bittt_node_rpmpmmpmmmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpmmmStage1CutBox3 : Box := [((mkRat (26061) 62500), 1), ((mkRat (350967) 1000000), (mkRat (457133) 500000)), ((mkRat (101671) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (17791) 62500)), ((mkRat (10909) 62500), (mkRat (23781) 40000)), ((mkRat (4713) 20000), (mkRat (60257) 100000)), ((mkRat (231283) 1000000), (mkRat (5677) 10000)), ((mkRat (489091) 1000000), (mkRat (419333) 500000)), ((mkRat (174321) 200000), 1), ((mkRat (131611) 250000), (mkRat (27561) 31250)), ((mkRat (377523) 500000), (mkRat (176163) 200000)), ((mkRat (329933) 500000), 1), ((mkRat (724383) 1000000), (mkRat (875413) 1000000)), ((mkRat (163801) 500000), (mkRat (349061) 500000))]
theorem bittt_node_rpmpmmpmmmStage1Cut3_checked : fastRefineBox (bittt_node_rpmpmmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmStage1CutBox2 bittt_node_rpmpmmpmmmStage1CutData3 = some bittt_node_rpmpmmpmmmStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpmmmStage1CutData4 : List Cut := (bittt_node_rpmpmmpmmmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpmmmStage1CutBox4 : Box := [((mkRat (26061) 62500), 1), ((mkRat (350967) 1000000), (mkRat (457133) 500000)), ((mkRat (101671) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (17791) 62500)), ((mkRat (43969) 250000), (mkRat (58523) 100000)), ((mkRat (118671) 500000), (mkRat (60257) 100000)), ((mkRat (58041) 250000), (mkRat (5677) 10000)), ((mkRat (489091) 1000000), (mkRat (419333) 500000)), ((mkRat (174321) 200000), 1), ((mkRat (131611) 250000), (mkRat (27561) 31250)), ((mkRat (377523) 500000), (mkRat (176163) 200000)), ((mkRat (329933) 500000), 1), ((mkRat (724383) 1000000), (mkRat (437521) 500000)), ((mkRat (163801) 500000), (mkRat (349061) 500000))]
theorem bittt_node_rpmpmmpmmmStage1Cut4_checked : fastRefineBox (bittt_node_rpmpmmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmStage1CutBox3 bittt_node_rpmpmmpmmmStage1CutData4 = some bittt_node_rpmpmmpmmmStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpmmmStage1CutData5 : List Cut := (bittt_node_rpmpmmpmmmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpmmmStage1CutBox5 : Box := [((mkRat (26061) 62500), 1), ((mkRat (350967) 1000000), (mkRat (457133) 500000)), ((mkRat (2543) 25000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (283111) 1000000)), ((mkRat (43969) 250000), (mkRat (58523) 100000)), ((mkRat (118671) 500000), (mkRat (60257) 100000)), ((mkRat (58041) 250000), (mkRat (562957) 1000000)), ((mkRat (245339) 500000), (mkRat (419333) 500000)), ((mkRat (174321) 200000), 1), ((mkRat (131611) 250000), (mkRat (27561) 31250)), ((mkRat (377523) 500000), (mkRat (176163) 200000)), ((mkRat (329933) 500000), 1), ((mkRat (362233) 500000), (mkRat (437521) 500000)), ((mkRat (163801) 500000), (mkRat (349061) 500000))]
theorem bittt_node_rpmpmmpmmmStage1Cut5_checked : fastRefineBox (bittt_node_rpmpmmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmStage1CutBox4 bittt_node_rpmpmmpmmmStage1CutData5 = some bittt_node_rpmpmmpmmmStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpmmmStage1CutData6 : List Cut := (bittt_node_rpmpmmpmmmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpmmmStage1CutBox6 : Box := [((mkRat (26061) 62500), 1), ((mkRat (350967) 1000000), (mkRat (91381) 100000)), ((mkRat (2543) 25000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (283111) 1000000)), ((mkRat (43969) 250000), (mkRat (58523) 100000)), ((mkRat (118671) 500000), (mkRat (60257) 100000)), ((mkRat (58041) 250000), (mkRat (562957) 1000000)), ((mkRat (245339) 500000), (mkRat (419333) 500000)), ((mkRat (174321) 200000), 1), ((mkRat (526493) 1000000), (mkRat (27561) 31250)), ((mkRat (755367) 1000000), (mkRat (176161) 200000)), ((mkRat (329959) 500000), 1), ((mkRat (362233) 500000), (mkRat (437521) 500000)), ((mkRat (163801) 500000), (mkRat (349061) 500000))]
theorem bittt_node_rpmpmmpmmmStage1Cut6_checked : fastRefineBox (bittt_node_rpmpmmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmStage1CutBox5 bittt_node_rpmpmmpmmmStage1CutData6 = some bittt_node_rpmpmmpmmmStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpmmmStage1CutData7 : List Cut := (bittt_node_rpmpmmpmmmStage1.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpmmmStage1CutBox7 : Box := [((mkRat (13123) 31250), 1), ((mkRat (352551) 1000000), (mkRat (91381) 100000)), ((mkRat (2543) 25000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (283111) 1000000)), ((mkRat (43969) 250000), (mkRat (58523) 100000)), ((mkRat (118671) 500000), (mkRat (60257) 100000)), ((mkRat (58041) 250000), (mkRat (562957) 1000000)), ((mkRat (245339) 500000), (mkRat (419333) 500000)), ((mkRat (871917) 1000000), 1), ((mkRat (526493) 1000000), (mkRat (27561) 31250)), ((mkRat (755367) 1000000), (mkRat (176161) 200000)), ((mkRat (329959) 500000), 1), ((mkRat (362233) 500000), (mkRat (437521) 500000)), ((mkRat (82003) 250000), (mkRat (10908) 15625))]
theorem bittt_node_rpmpmmpmmmStage1Cut7_checked : fastRefineBox (bittt_node_rpmpmmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmStage1CutBox6 bittt_node_rpmpmmpmmmStage1CutData7 = some bittt_node_rpmpmmpmmmStage1CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpmmmStage1CutData8 : List Cut := (bittt_node_rpmpmmpmmmStage1.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpmmmStage1CutBox8 : Box := [((mkRat (13123) 31250), 1), ((mkRat (352551) 1000000), (mkRat (91381) 100000)), ((mkRat (2543) 25000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (283111) 1000000)), ((mkRat (11037) 62500), (mkRat (584299) 1000000)), ((mkRat (237891) 1000000), (mkRat (60257) 100000)), ((mkRat (1861) 8000), (mkRat (562957) 1000000)), ((mkRat (245339) 500000), (mkRat (419333) 500000)), ((mkRat (871917) 1000000), 1), ((mkRat (526493) 1000000), (mkRat (27561) 31250)), ((mkRat (755367) 1000000), (mkRat (176161) 200000)), ((mkRat (329959) 500000), 1), ((mkRat (362233) 500000), (mkRat (437417) 500000)), ((mkRat (82003) 250000), (mkRat (10908) 15625))]
theorem bittt_node_rpmpmmpmmmStage1Cut8_checked : fastRefineBox (bittt_node_rpmpmmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmStage1CutBox7 bittt_node_rpmpmmpmmmStage1CutData8 = some bittt_node_rpmpmmpmmmStage1CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpmmmStage1CutData9 : List Cut := (bittt_node_rpmpmmpmmmStage1.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpmmmStage1CutBox9 : Box := [((mkRat (13123) 31250), 1), ((mkRat (352551) 1000000), (mkRat (228387) 250000)), ((mkRat (101771) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (141537) 500000)), ((mkRat (11037) 62500), (mkRat (584299) 1000000)), ((mkRat (237891) 1000000), (mkRat (60257) 100000)), ((mkRat (1861) 8000), (mkRat (562957) 1000000)), ((mkRat (491043) 1000000), (mkRat (419333) 500000)), ((mkRat (871917) 1000000), 1), ((mkRat (526493) 1000000), (mkRat (27561) 31250)), ((mkRat (755367) 1000000), (mkRat (176161) 200000)), ((mkRat (329959) 500000), 1), ((mkRat (144901) 200000), (mkRat (437417) 500000)), ((mkRat (82003) 250000), (mkRat (10908) 15625))]
theorem bittt_node_rpmpmmpmmmStage1Cut9_checked : fastRefineBox (bittt_node_rpmpmmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmStage1CutBox8 bittt_node_rpmpmmpmmmStage1CutData9 = some bittt_node_rpmpmmpmmmStage1CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpmmmStage1CutData10 : List Cut := (bittt_node_rpmpmmpmmmStage1.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpmmmStage1CutBox10 : Box := [((mkRat (42109) 100000), 1), ((mkRat (22109) 62500), (mkRat (228387) 250000)), ((mkRat (101771) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (141537) 500000)), ((mkRat (11037) 62500), (mkRat (584299) 1000000)), ((mkRat (237891) 1000000), (mkRat (60257) 100000)), ((mkRat (1861) 8000), (mkRat (562957) 1000000)), ((mkRat (491043) 1000000), (mkRat (419333) 500000)), ((mkRat (436009) 500000), 1), ((mkRat (32909) 62500), (mkRat (27561) 31250)), ((mkRat (755367) 1000000), (mkRat (176161) 200000)), ((mkRat (659963) 1000000), 1), ((mkRat (144901) 200000), (mkRat (437417) 500000)), ((mkRat (82003) 250000), (mkRat (10908) 15625))]
theorem bittt_node_rpmpmmpmmmStage1Cut10_checked : fastRefineBox (bittt_node_rpmpmmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmStage1CutBox9 bittt_node_rpmpmmpmmmStage1CutData10 = some bittt_node_rpmpmmpmmmStage1CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpmmmStage1CutData11 : List Cut := (bittt_node_rpmpmmpmmmStage1.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmpmmmStage1CutBox11 : Box := [((mkRat (42109) 100000), 1), ((mkRat (22109) 62500), (mkRat (228387) 250000)), ((mkRat (101771) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (141537) 500000)), ((mkRat (283) 1600), (mkRat (584299) 1000000)), ((mkRat (7441) 31250), (mkRat (60257) 100000)), ((mkRat (46557) 200000), (mkRat (562957) 1000000)), ((mkRat (491043) 1000000), (mkRat (419333) 500000)), ((mkRat (436009) 500000), 1), ((mkRat (32909) 62500), (mkRat (27561) 31250)), ((mkRat (755367) 1000000), (mkRat (176161) 200000)), ((mkRat (659963) 1000000), 1), ((mkRat (144901) 200000), (mkRat (874731) 1000000)), ((mkRat (164131) 500000), (mkRat (10908) 15625))]
theorem bittt_node_rpmpmmpmmmStage1Cut11_checked : fastRefineBox (bittt_node_rpmpmmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmStage1CutBox10 bittt_node_rpmpmmpmmmStage1CutData11 = some bittt_node_rpmpmmpmmmStage1CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmpmmmStage1CutData12 : List Cut := (bittt_node_rpmpmmpmmmStage1.coordinate.updates.drop 55).take 3
def bittt_node_rpmpmmpmmmStage1CutBox12 : Box := [((mkRat (42109) 100000), 1), ((mkRat (22109) 62500), (mkRat (228387) 250000)), ((mkRat (101771) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (141537) 500000)), ((mkRat (283) 1600), (mkRat (146069) 250000)), ((mkRat (7441) 31250), (mkRat (60257) 100000)), ((mkRat (46557) 200000), (mkRat (562957) 1000000)), ((mkRat (19647) 40000), (mkRat (419333) 500000)), ((mkRat (436009) 500000), 1), ((mkRat (32909) 62500), (mkRat (27561) 31250)), ((mkRat (755367) 1000000), (mkRat (176161) 200000)), ((mkRat (659963) 1000000), 1), ((mkRat (45283) 62500), (mkRat (874731) 1000000)), ((mkRat (164131) 500000), (mkRat (10908) 15625))]
theorem bittt_node_rpmpmmpmmmStage1Cut12_checked : fastRefineBox (bittt_node_rpmpmmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmStage1CutBox11 bittt_node_rpmpmmpmmmStage1CutData12 = some bittt_node_rpmpmmpmmmStage1CutBox12 := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1.coordinate.updates = some bittt_node_rpmpmmpmmmStage1.coordinate.final := by
  let chunks := bittt_node_rpmpmmpmmmStage1CutData1 ++ (bittt_node_rpmpmmpmmmStage1CutData2 ++ (bittt_node_rpmpmmpmmmStage1CutData3 ++ (bittt_node_rpmpmmpmmmStage1CutData4 ++ (bittt_node_rpmpmmpmmmStage1CutData5 ++ (bittt_node_rpmpmmpmmmStage1CutData6 ++ (bittt_node_rpmpmmpmmmStage1CutData7 ++ (bittt_node_rpmpmmpmmmStage1CutData8 ++ (bittt_node_rpmpmmpmmmStage1CutData9 ++ (bittt_node_rpmpmmpmmmStage1CutData10 ++ (bittt_node_rpmpmmpmmmStage1CutData11 ++ (bittt_node_rpmpmmpmmmStage1CutData12)))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpmmmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpmmmStage1CutBox12 = bittt_node_rpmpmmpmmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmStage1Input updates = some bittt_node_rpmpmmpmmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpmmmStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmStage1Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmStage1Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmStage1Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmStage1Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmStage1Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmStage1Cut11_checked (bittt_node_rpmpmmpmmmStage1Cut12_checked)))))))))))))

theorem bittt_node_rpmpmmpmmmStage1Coordinate_checked :
    bittt_node_rpmpmmpmmmStage1.coordinate.check .bittt bittt_node_rpmpmmpmmmStage1Input bittt_node_rpmpmmpmmmStage1Facts6 bittt_node_rpmpmmpmmmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpmmmStage1Factors_checked bittt_node_rpmpmmpmmmStage1Cuts_checked

theorem bittt_node_rpmpmmpmmmStage1_checked : bittt_node_rpmpmmpmmmStage1.check .bittt bittt_node_rpmpmmpmmmStage1Input (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpmmmStage1Signs_checked bittt_node_rpmpmmpmmmStage1Area_checked (bittt_node_rpmpmmpmmmStage1Records_eq ▸ bittt_node_rpmpmmpmmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
