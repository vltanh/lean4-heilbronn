module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppmmmmp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppmmmmpStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-45263480831) 250000000000)),
    .box (0, 3, 6) true ((mkRat (-61647614213) 250000000000)),
    .box (0, 3, 9) true ((mkRat (-39977823193) 250000000000)),
    .box (0, 4, 6) false ((mkRat (-10561402623) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-433930739377) 1000000000000)),
    .box (0, 5, 7) false ((mkRat (1544127007) 100000000000)),
    .box (0, 5, 9) false ((mkRat (-3993400439) 500000000000)),
    .box (0, 8, 9) false ((mkRat (-1965965173) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-16142765407) 100000000000)),
    .box (1, 3, 9) true ((mkRat (1054597961) 20000000000)),
    .box (1, 5, 8) true ((mkRat (10338331097) 125000000000)),
    .box (1, 8, 9) false ((mkRat (-13765078929) 200000000000)),
    .box (2, 4, 5) true ((mkRat (-2823006821) 100000000000)),
    .box (2, 4, 9) false ((mkRat (-408147373) 50000000000)),
    .box (2, 5, 6) false ((mkRat (16480549609) 200000000000)),
    .box (2, 5, 7) false ((mkRat (-187044654889) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-213229919047) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-68655830779) 500000000000)),
    .box (2, 6, 7) false ((mkRat (3016294067) 50000000000)),
    .box (2, 6, 9) false ((mkRat (1261930843) 31250000000)),
    .box (3, 4, 5) true ((mkRat (-66150386009) 250000000000)),
    .box (3, 5, 8) false ((mkRat (-21391325547) 62500000000)),
    .box (3, 5, 9) false ((mkRat (93347679) 100000000000)),
    .box (3, 6, 8) false ((mkRat (577319279) 10000000000)),
    .box (4, 5, 7) true ((mkRat (-16336505949) 100000000000)),
    .box (4, 5, 9) true ((mkRat (-90336622997) 500000000000)),
    .box (5, 8, 9) false ((mkRat (-3048163) 1000000000)),
    .box (6, 8, 9) false ((mkRat (1434646529) 25000000000)),
    .support ⟨(0, 1, 6), [], 8, ((1, 6, 8), true)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 7, ((0, 6, 7), false)⟩ 3 7 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 7), [6], 9, ((5, 7, 9), false)⟩ true ((mkRat (86540095121) 125000000000)),
    .plucker ⟨6, 0, 2, 5, 9⟩ ((0, 6, 9), false),
    .plucker ⟨7, 1, 3, 5, 9⟩ ((1, 7, 9), false),
    .plucker ⟨7, 3, 5, 6, 9⟩ ((6, 7, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (228988089349) 250000000000))),
    (.floor (0, 3, 5) true, ((mkRat (45263480831) 250000000000))),
    (.floor (0, 3, 8) true, ((mkRat (179702788071) 250000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 6, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6], ((mkRat (279) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989152569199) 1000000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (293789974817) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (951324925999) 1000000000000))),
    (.cap (0, 4, 6) false .box, ((mkRat (4804753487) 8000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (392892993601) 500000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (207081284003) 250000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (379961363001) 500000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (347592099547) 500000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (77696506891) 100000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (86540095121) 125000000000))),
    (.cap (4, 5, 9) true .box, ((mkRat (4683854107) 8000000000))),
    (.cap (5, 7, 8) true .box, ((mkRat (583149823863) 1000000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [40, 4, 6], ⟨areaIndex (3, 4, 5), false, ((mkRat (715099) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [42, 24, 13], ⟨areaIndex (0, 3, 6), false, ((mkRat (23173) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [42, 28, 14], ⟨areaIndex (0, 3, 9), false, ((mkRat (23173) 40000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 6), [48, 24, 35], ⟨areaIndex (3, 5, 6), false, ((mkRat (202483) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [3, 11, 5, 6, 44], ⟨areaIndex (0, 3, 5), true, ((mkRat (96739) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 7⟩), [8, 10, 6, 12, 43], ⟨areaIndex (0, 5, 7), true, ((mkRat (15233) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [20, 5, 28, 3, 47], ⟨areaIndex (0, 3, 9), true, ((mkRat (109347) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [20, 22, 16, 28, 47], ⟨areaIndex (3, 5, 9), true, ((mkRat (26033) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [16, 11, 22, 6, 41], ⟨areaIndex (4, 5, 8), true, ((mkRat (77001) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [17, 12, 23, 7, 53], ⟨areaIndex (4, 6, 7), true, ((mkRat (74647) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [23, 35, 24, 34, 55], ⟨areaIndex (6, 7, 8), true, ((mkRat (8009) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 5, 6⟩), [22, 13, 24, 11, 42], ⟨areaIndex (5, 6, 8), true, ((mkRat (47559) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [20, 14, 28, 9, 54], ⟨areaIndex (4, 8, 9), true, ((mkRat (156197) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [34, 5, 23, 11, 21, 13, 46], ⟨areaIndex (3, 5, 6), true, ((mkRat (156257) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [10, 18, 34, 3, 57, 17, 52], ⟨areaIndex (0, 6, 7), true, ((mkRat (85627) 500000))⟩⟩,
    ⟨.relation (.six 3 8 4 5 7 9), [30, 28, 37, 19, 31, 26, 48], ⟨areaIndex (4, 7, 9), true, ((mkRat (20037) 200000))⟩⟩,
    ⟨.relation (.six 5 7 0 4 6 9), [7, 37, 32, 57, 9, 34, 49], ⟨areaIndex (0, 6, 9), true, ((mkRat (147073) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [40, 56, 6], ⟨areaIndex (3, 4, 5), false, ((mkRat (28107) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [28, 42, 58], ⟨areaIndex (0, 8, 9), false, ((mkRat (639631) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [60, 6, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (170001) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [32, 45, 68], ⟨areaIndex (0, 4, 6), false, ((mkRat (588253) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [13, 68, 38], ⟨areaIndex (0, 8, 9), true, ((mkRat (333073) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [17, 65, 29], ⟨areaIndex (3, 4, 5), true, ((mkRat (342257) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [20, 27, 67], ⟨areaIndex (3, 4, 7), true, ((mkRat (57237) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [20, 28, 64], ⟨areaIndex (3, 4, 8), true, ((mkRat (342197) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [48, 65, 63], ⟨areaIndex (3, 6, 8), false, ((mkRat (525591) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [27, 59, 37], ⟨areaIndex (3, 5, 7), true, ((mkRat (63233) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [29, 61, 34], ⟨areaIndex (4, 5, 7), true, ((mkRat (167647) 500000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [34, 63, 62], ⟨areaIndex (5, 7, 8), true, ((mkRat (158131) 500000))⟩⟩,
    ⟨.relation (.affine (5, 6, 8, 9)), [63, 36, 38], ⟨areaIndex (5, 8, 9), true, ((mkRat (140559) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [40, 74, 6, 56, 40], ⟨areaIndex (0, 3, 5), false, ((mkRat (69237) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [42, 28, 73, 58, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (131313) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [72, 29, 10, 6, 53, 17], ⟨areaIndex (3, 5, 6), false, ((mkRat (190723) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [77, 38, 28, 25, 65, 22], ⟨areaIndex (3, 5, 9), true, ((mkRat (150447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [50, 36, 32, 29, 3, 56, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (312243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [50, 36, 32, 29, 33, 80, 39], ⟨areaIndex (6, 7, 8), true, ((mkRat (128463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [51, 87, 63, 34, 78, 22], ⟨areaIndex (3, 5, 6), true, ((mkRat (20281) 125000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [51, 87, 63, 34, 48, 26], ⟨areaIndex (3, 6, 8), false, ((mkRat (127789) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [40, 17, 86], ⟨areaIndex (0, 4, 6), false, ((mkRat (58391) 100000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [66, 13, 87], ⟨areaIndex (0, 7, 8), true, ((mkRat (392717) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [17, 88, 29], ⟨areaIndex (3, 4, 5), true, ((mkRat (43531) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [27, 85, 37], ⟨areaIndex (3, 5, 7), true, ((mkRat (336447) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 10, 86, 6, 90], ⟨areaIndex (0, 3, 5), true, ((mkRat (6113) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 7⟩), [8, 10, 6, 66, 90], ⟨areaIndex (0, 5, 7), true, ((mkRat (137809) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [9, 10, 6, 68, 90], ⟨areaIndex (0, 5, 9), true, ((mkRat (66979) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [28, 88, 22, 25, 89], ⟨areaIndex (3, 5, 9), true, ((mkRat (77893) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [92, 11, 22, 6, 82], ⟨areaIndex (4, 5, 8), true, ((mkRat (34999) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [93, 63, 22, 34, 51], ⟨areaIndex (3, 5, 6), true, ((mkRat (41389) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [23, 63, 24, 34, 84], ⟨areaIndex (6, 7, 8), true, ((mkRat (68797) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [20, 73, 28, 9, 83], ⟨areaIndex (4, 8, 9), true, ((mkRat (181851) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [17, 91, 23, 71, 75, 13, 42], ⟨areaIndex (4, 6, 7), true, ((mkRat (83041) 500000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 9), [36, 71, 32, 11, 31, 13, 70], ⟨areaIndex (4, 5, 6), true, ((mkRat (51761) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [10, 75, 34, 3, 95, 17, 69], ⟨areaIndex (0, 6, 7), true, ((mkRat (177343) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 9), [10, 20, 36, 3, 96, 17, 69], ⟨areaIndex (0, 6, 9), true, ((mkRat (30253) 200000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [63, 20, 81, 17, 36, 76, 69], ⟨areaIndex (6, 8, 9), true, ((mkRat (19017) 200000))⟩⟩,
    ⟨.relation (.six 3 8 4 5 7 9), [79, 28, 37, 76, 31, 26, 48], ⟨areaIndex (4, 7, 9), true, ((mkRat (14311) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [40, 94, 6], ⟨areaIndex (3, 4, 5), false, ((mkRat (700537) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [98, 6, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (72199) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [104, 13, 100], ⟨areaIndex (0, 7, 8), true, ((mkRat (407937) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [13, 105, 106], ⟨areaIndex (0, 8, 9), true, ((mkRat (6787) 20000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [17, 99, 103], ⟨areaIndex (3, 4, 5), true, ((mkRat (181039) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [20, 27, 107], ⟨areaIndex (3, 4, 7), true, ((mkRat (37561) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [20, 28, 101], ⟨areaIndex (3, 4, 8), true, ((mkRat (367851) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [27, 97, 37], ⟨areaIndex (3, 5, 7), true, ((mkRat (170893) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [28, 25, 106], ⟨areaIndex (3, 6, 8), true, ((mkRat (56217) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [103, 102, 34], ⟨areaIndex (4, 5, 7), true, ((mkRat (90651) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [103, 32, 36], ⟨areaIndex (4, 5, 9), true, ((mkRat (144761) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [40, 112, 6, 94, 40], ⟨areaIndex (0, 3, 5), false, ((mkRat (21363) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [42, 116, 13, 86, 42], ⟨areaIndex (0, 3, 6), false, ((mkRat (14431) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [42, 116, 13, 86, 11, 22], ⟨areaIndex (5, 6, 8), true, ((mkRat (47661) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [42, 28, 111, 58, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (20759) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [90, 103, 10, 6, 120, 17], ⟨areaIndex (3, 5, 6), false, ((mkRat (378553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [89, 106, 28, 25, 99, 22], ⟨areaIndex (3, 5, 9), true, ((mkRat (39097) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [50, 36, 32, 103, 3, 94, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (314117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [51, 100, 121, 34, 115, 22], ⟨areaIndex (3, 5, 6), true, ((mkRat (83273) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [51, 100, 121, 34, 48, 26], ⟨areaIndex (3, 6, 8), false, ((mkRat (510851) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [40, 17, 125], ⟨areaIndex (0, 4, 6), false, ((mkRat (145509) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [17, 126, 103], ⟨areaIndex (3, 4, 5), true, ((mkRat (90767) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [27, 124, 37], ⟨areaIndex (3, 5, 7), true, ((mkRat (85597) 250000))⟩⟩,
    ⟨.relation (.fan (5, 8, 9) 6), [121, 36, 106], ⟨areaIndex (5, 8, 9), true, ((mkRat (283407) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 10, 125, 6, 128], ⟨areaIndex (0, 3, 5), true, ((mkRat (39309) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 7⟩), [8, 10, 6, 104, 128], ⟨areaIndex (0, 5, 7), true, ((mkRat (69613) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [9, 10, 6, 105, 128], ⟨areaIndex (0, 5, 9), true, ((mkRat (135059) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [28, 126, 22, 25, 127], ⟨areaIndex (3, 5, 9), true, ((mkRat (156661) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [129, 11, 22, 6, 119], ⟨areaIndex (4, 5, 8), true, ((mkRat (18407) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [130, 121, 22, 34, 51], ⟨areaIndex (3, 5, 6), true, ((mkRat (33329) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [23, 121, 116, 34, 123], ⟨areaIndex (6, 7, 8), true, ((mkRat (34827) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [20, 111, 28, 9, 122], ⟨areaIndex (4, 8, 9), true, ((mkRat (7407) 40000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [17, 110, 23, 109, 113, 13, 42], ⟨areaIndex (4, 6, 7), true, ((mkRat (1401) 8000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [34, 109, 140, 11, 117, 13, 46], ⟨areaIndex (4, 5, 6), true, ((mkRat (54993) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [10, 113, 34, 3, 133, 17, 108], ⟨areaIndex (0, 6, 7), true, ((mkRat (179971) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 9), [10, 20, 36, 3, 134, 17, 108], ⟨areaIndex (0, 6, 9), true, ((mkRat (151873) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [121, 20, 131, 17, 36, 114, 108], ⟨areaIndex (6, 8, 9), true, ((mkRat (12389) 125000))⟩⟩,
    ⟨.relation (.six 3 8 4 5 7 9), [117, 28, 37, 114, 118, 26, 48], ⟨areaIndex (4, 7, 9), true, ((mkRat (122087) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [40, 132, 6], ⟨areaIndex (3, 4, 5), false, ((mkRat (87451) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [141, 6, 10], ⟨areaIndex (0, 4, 6), true, ((mkRat (147993) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [136, 6, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (37007) 100000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [142, 13, 138], ⟨areaIndex (0, 7, 8), true, ((mkRat (412279) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [13, 143, 144], ⟨areaIndex (0, 8, 9), true, ((mkRat (68797) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [17, 137, 141], ⟨areaIndex (3, 4, 5), true, ((mkRat (369631) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [20, 27, 145], ⟨areaIndex (3, 4, 7), true, ((mkRat (308087) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [20, 28, 139], ⟨areaIndex (3, 4, 8), true, ((mkRat (14847) 40000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [27, 135, 37], ⟨areaIndex (3, 5, 7), true, ((mkRat (342661) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [28, 25, 144], ⟨areaIndex (3, 6, 8), true, ((mkRat (35639) 125000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [141, 140, 34], ⟨areaIndex (4, 5, 7), true, ((mkRat (378111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [40, 151, 6, 132, 40], ⟨areaIndex (0, 3, 5), false, ((mkRat (263261) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [40, 17, 147, 125, 9, 20], ⟨areaIndex (4, 6, 9), true, ((mkRat (46539) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [42, 155, 13, 125, 42], ⟨areaIndex (0, 3, 6), false, ((mkRat (573213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [42, 155, 13, 125, 11, 22], ⟨areaIndex (5, 6, 8), true, ((mkRat (23929) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [42, 28, 150, 58, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (25717) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [128, 141, 10, 6, 159, 17], ⟨areaIndex (3, 5, 6), false, ((mkRat (375173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [127, 144, 28, 25, 137, 22], ⟨areaIndex (3, 5, 9), true, ((mkRat (156679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [50, 36, 158, 141, 3, 132, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (314979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [51, 138, 160, 34, 154, 22], ⟨areaIndex (3, 5, 6), true, ((mkRat (166921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [51, 138, 160, 34, 48, 26], ⟨areaIndex (3, 6, 8), false, ((mkRat (510263) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [40, 17, 164], ⟨areaIndex (0, 4, 6), false, ((mkRat (290587) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [17, 165, 141], ⟨areaIndex (3, 4, 5), true, ((mkRat (369907) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [27, 163, 37], ⟨areaIndex (3, 5, 7), true, ((mkRat (342679) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [141, 158, 36], ⟨areaIndex (4, 5, 9), true, ((mkRat (4626) 15625))⟩⟩,
    ⟨.relation (.fan (5, 8, 9) 6), [160, 36, 144], ⟨areaIndex (5, 8, 9), true, ((mkRat (71957) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 10, 164, 6, 167], ⟨areaIndex (0, 3, 5), true, ((mkRat (98487) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 7⟩), [8, 10, 6, 142, 167], ⟨areaIndex (0, 5, 7), true, ((mkRat (139853) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [9, 10, 6, 143, 167], ⟨areaIndex (0, 5, 9), true, ((mkRat (135357) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [28, 165, 22, 25, 166], ⟨areaIndex (3, 5, 9), true, ((mkRat (15691) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [168, 11, 22, 6, 157], ⟨areaIndex (4, 5, 8), true, ((mkRat (93959) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [169, 160, 22, 34, 51], ⟨areaIndex (3, 5, 6), true, ((mkRat (41731) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [23, 160, 155, 34, 162], ⟨areaIndex (6, 7, 8), true, ((mkRat (28371) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [20, 150, 28, 9, 161], ⟨areaIndex (4, 8, 9), true, ((mkRat (93841) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [17, 149, 23, 148, 152, 13, 42], ⟨areaIndex (4, 6, 7), true, ((mkRat (89477) 500000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [34, 148, 180, 11, 156, 13, 46], ⟨areaIndex (4, 5, 6), true, ((mkRat (113463) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [10, 152, 34, 3, 173, 17, 146], ⟨areaIndex (0, 6, 7), true, ((mkRat (22663) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 9), [10, 20, 36, 3, 174, 17, 146], ⟨areaIndex (0, 6, 9), true, ((mkRat (76057) 500000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [160, 20, 171, 17, 36, 153, 146], ⟨areaIndex (6, 8, 9), true, ((mkRat (4013) 40000))⟩⟩,
    ⟨.relation (.six 3 8 4 5 7 9), [156, 28, 37, 153, 170, 26, 48], ⟨areaIndex (4, 7, 9), true, ((mkRat (31281) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [40, 172, 6], ⟨areaIndex (3, 4, 5), false, ((mkRat (699179) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [181, 6, 10], ⟨areaIndex (0, 4, 6), true, ((mkRat (299463) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [176, 6, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (186959) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [182, 13, 178], ⟨areaIndex (0, 7, 8), true, ((mkRat (416159) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [13, 183, 184], ⟨areaIndex (0, 8, 9), true, ((mkRat (345439) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [17, 177, 181], ⟨areaIndex (3, 4, 5), true, ((mkRat (373387) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [20, 27, 185], ⟨areaIndex (3, 4, 7), true, ((mkRat (77781) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [20, 28, 179], ⟨areaIndex (3, 4, 8), true, ((mkRat (186841) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [27, 175, 37], ⟨areaIndex (3, 5, 7), true, ((mkRat (34291) 100000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [28, 25, 184], ⟨areaIndex (3, 6, 8), true, ((mkRat (11453) 40000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [181, 180, 34], ⟨areaIndex (4, 5, 7), true, ((mkRat (385417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [40, 191, 6, 172, 40], ⟨areaIndex (0, 3, 5), false, ((mkRat (261383) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [40, 17, 187, 164, 9, 20], ⟨areaIndex (4, 6, 9), true, ((mkRat (18681) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [42, 195, 13, 164, 42], ⟨areaIndex (0, 3, 6), false, ((mkRat (143) 250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [42, 195, 13, 164, 11, 22], ⟨areaIndex (5, 6, 8), true, ((mkRat (19167) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [42, 28, 190, 58, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (256443) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [167, 181, 10, 6, 199, 17], ⟨areaIndex (3, 5, 6), false, ((mkRat (74811) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [50, 36, 198, 181, 3, 172, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (78847) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [51, 178, 200, 34, 194, 22], ⟨areaIndex (3, 5, 6), true, ((mkRat (20879) 125000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [51, 178, 200, 34, 48, 26], ⟨areaIndex (3, 6, 8), false, ((mkRat (255043) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [40, 17, 203], ⟨areaIndex (0, 4, 6), false, ((mkRat (116153) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [17, 204, 181], ⟨areaIndex (3, 4, 5), true, ((mkRat (74699) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [181, 198, 36], ⟨areaIndex (4, 5, 9), true, ((mkRat (74967) 250000))⟩⟩,
    ⟨.relation (.fan (5, 8, 9) 6), [200, 36, 184], ⟨areaIndex (5, 8, 9), true, ((mkRat (7229) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 10, 203, 6, 206], ⟨areaIndex (0, 3, 5), true, ((mkRat (98589) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 7⟩), [8, 10, 6, 182, 206], ⟨areaIndex (0, 5, 7), true, ((mkRat (28033) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [28, 204, 22, 25, 205], ⟨areaIndex (3, 5, 9), true, ((mkRat (31397) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [207, 11, 22, 6, 197], ⟨areaIndex (4, 5, 8), true, ((mkRat (189907) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [23, 200, 195, 34, 202], ⟨areaIndex (6, 7, 8), true, ((mkRat (142669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [20, 190, 28, 9, 201], ⟨areaIndex (4, 8, 9), true, ((mkRat (94239) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [17, 189, 23, 188, 192, 13, 42], ⟨areaIndex (4, 6, 7), true, ((mkRat (90379) 500000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [34, 188, 216, 11, 196, 13, 46], ⟨areaIndex (4, 5, 6), true, ((mkRat (115049) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [10, 192, 34, 3, 211, 17, 186], ⟨areaIndex (0, 6, 7), true, ((mkRat (181861) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [200, 20, 209, 17, 36, 193, 186], ⟨areaIndex (6, 8, 9), true, ((mkRat (50457) 500000))⟩⟩,
    ⟨.relation (.six 3 8 4 5 7 9), [196, 28, 37, 193, 208, 26, 48], ⟨areaIndex (4, 7, 9), true, ((mkRat (63377) 500000))⟩⟩,
    ⟨.relation (.six 5 7 0 4 6 9), [187, 37, 198, 211, 9, 34, 49], ⟨areaIndex (0, 6, 9), true, ((mkRat (152363) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [40, 210, 6], ⟨areaIndex (3, 4, 5), false, ((mkRat (27959) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [217, 6, 10], ⟨areaIndex (0, 4, 6), true, ((mkRat (301049) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [213, 6, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (375907) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [218, 13, 214], ⟨areaIndex (0, 7, 8), true, ((mkRat (41753) 100000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [13, 221, 219], ⟨areaIndex (0, 8, 9), true, ((mkRat (346277) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [17, 204, 217], ⟨areaIndex (3, 4, 5), true, ((mkRat (375081) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [20, 27, 220], ⟨areaIndex (3, 4, 7), true, ((mkRat (156377) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [20, 28, 215], ⟨areaIndex (3, 4, 8), true, ((mkRat (187239) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [27, 212, 37], ⟨areaIndex (3, 5, 7), true, ((mkRat (68597) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [28, 25, 219], ⟨areaIndex (3, 6, 8), true, ((mkRat (143457) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [217, 216, 34], ⟨areaIndex (4, 5, 7), true, ((mkRat (388807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [40, 227, 6, 210, 40], ⟨areaIndex (0, 3, 5), false, ((mkRat (32567) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [40, 17, 223, 203, 9, 20], ⟨areaIndex (4, 6, 9), true, ((mkRat (46777) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [42, 231, 13, 203, 42], ⟨areaIndex (0, 3, 6), false, ((mkRat (571411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [42, 231, 13, 203, 11, 22], ⟨areaIndex (5, 6, 8), true, ((mkRat (23973) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [42, 28, 226, 58, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (32003) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [206, 217, 10, 6, 235, 17], ⟨areaIndex (3, 5, 6), false, ((mkRat (74703) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [50, 36, 234, 217, 3, 210, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (157789) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [51, 214, 236, 34, 230, 22], ⟨areaIndex (3, 5, 6), true, ((mkRat (83539) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [51, 214, 236, 34, 48, 26], ⟨areaIndex (3, 6, 8), false, ((mkRat (510001) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [40, 17, 239], ⟨areaIndex (0, 4, 6), false, ((mkRat (23223) 40000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [17, 240, 217], ⟨areaIndex (3, 4, 5), true, ((mkRat (375127) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [217, 234, 36], ⟨areaIndex (4, 5, 9), true, ((mkRat (301603) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 8, 9) 6), [236, 36, 219], ⟨areaIndex (5, 8, 9), true, ((mkRat (144903) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 10, 239, 6, 242], ⟨areaIndex (0, 3, 5), true, ((mkRat (197273) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 7⟩), [8, 10, 6, 218, 242], ⟨areaIndex (0, 5, 7), true, ((mkRat (1403) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [28, 240, 22, 25, 241], ⟨areaIndex (3, 5, 9), true, ((mkRat (157019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [243, 11, 22, 6, 233], ⟨areaIndex (4, 5, 8), true, ((mkRat (38163) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [23, 236, 231, 34, 238], ⟨areaIndex (6, 7, 8), true, ((mkRat (17883) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [20, 226, 28, 9, 237], ⟨areaIndex (4, 8, 9), true, ((mkRat (94469) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [17, 225, 23, 224, 228, 13, 42], ⟨areaIndex (4, 6, 7), true, ((mkRat (36327) 200000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [34, 224, 252, 11, 232, 13, 46], ⟨areaIndex (4, 5, 6), true, ((mkRat (23163) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [10, 228, 34, 3, 247, 17, 222], ⟨areaIndex (0, 6, 7), true, ((mkRat (45537) 250000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [236, 20, 245, 17, 36, 229, 222], ⟨areaIndex (6, 8, 9), true, ((mkRat (50571) 500000))⟩⟩,
    ⟨.relation (.six 3 8 4 5 7 9), [232, 28, 37, 229, 244, 26, 48], ⟨areaIndex (4, 7, 9), true, ((mkRat (127463) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 4 6 9), [223, 37, 234, 247, 9, 34, 49], ⟨areaIndex (0, 6, 9), true, ((mkRat (9539) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [40, 246, 6], ⟨areaIndex (3, 4, 5), false, ((mkRat (2184) 3125))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [253, 6, 10], ⟨areaIndex (0, 4, 6), true, ((mkRat (60363) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [249, 6, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (75363) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [254, 13, 250], ⟨areaIndex (0, 7, 8), true, ((mkRat (104553) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [13, 257, 255], ⟨areaIndex (0, 8, 9), true, ((mkRat (173383) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [17, 240, 253], ⟨areaIndex (3, 4, 5), true, ((mkRat (375893) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [20, 27, 256], ⟨areaIndex (3, 4, 7), true, ((mkRat (313463) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [20, 28, 251], ⟨areaIndex (3, 4, 8), true, ((mkRat (187469) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [27, 248, 37], ⟨areaIndex (3, 5, 7), true, ((mkRat (343019) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [28, 25, 255], ⟨areaIndex (3, 6, 8), true, ((mkRat (143571) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [253, 252, 34], ⟨areaIndex (4, 5, 7), true, ((mkRat (7809) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [40, 263, 6, 246, 40], ⟨areaIndex (0, 3, 5), false, ((mkRat (26013) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [40, 17, 259, 239, 9, 20], ⟨areaIndex (4, 6, 9), true, ((mkRat (46813) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [42, 267, 13, 239, 42], ⟨areaIndex (0, 3, 6), false, ((mkRat (571183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [42, 267, 13, 239, 11, 22], ⟨areaIndex (5, 6, 8), true, ((mkRat (47957) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [42, 28, 262, 58, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (511559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [242, 253, 10, 6, 271, 17], ⟨areaIndex (3, 5, 6), false, ((mkRat (74659) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [50, 36, 270, 253, 3, 246, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (315667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [51, 250, 272, 34, 266, 22], ⟨areaIndex (3, 5, 6), true, ((mkRat (20887) 125000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [51, 250, 272, 34, 48, 26], ⟨areaIndex (3, 6, 8), false, ((mkRat (31873) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [40, 17, 275], ⟨areaIndex (0, 4, 6), false, ((mkRat (290243) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [17, 276, 253], ⟨areaIndex (3, 4, 5), true, ((mkRat (375911) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [253, 270, 36], ⟨areaIndex (4, 5, 9), true, ((mkRat (302441) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 8, 9) 6), [272, 36, 255], ⟨areaIndex (5, 8, 9), true, ((mkRat (36257) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 10, 275, 6, 278], ⟨areaIndex (0, 3, 5), true, ((mkRat (98659) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 7⟩), [8, 10, 6, 254, 278], ⟨areaIndex (0, 5, 7), true, ((mkRat (8773) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [28, 276, 22, 25, 277], ⟨areaIndex (3, 5, 9), true, ((mkRat (157033) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [279, 11, 22, 6, 269], ⟨areaIndex (4, 5, 8), true, ((mkRat (191253) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [23, 272, 267, 34, 274], ⟨areaIndex (6, 7, 8), true, ((mkRat (71611) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [20, 262, 28, 9, 273], ⟨areaIndex (4, 8, 9), true, ((mkRat (23651) 125000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [17, 261, 23, 260, 264, 13, 42], ⟨areaIndex (4, 6, 7), true, ((mkRat (182037) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [34, 260, 288, 11, 268, 13, 46], ⟨areaIndex (4, 5, 6), true, ((mkRat (7261) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [10, 264, 34, 3, 283, 17, 258], ⟨areaIndex (0, 6, 7), true, ((mkRat (182277) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [272, 20, 281, 17, 36, 265, 258], ⟨areaIndex (6, 8, 9), true, ((mkRat (50627) 500000))⟩⟩,
    ⟨.relation (.six 3 8 4 5 7 9), [268, 28, 37, 265, 280, 26, 48], ⟨areaIndex (4, 7, 9), true, ((mkRat (25563) 200000))⟩⟩,
    ⟨.relation (.six 5 7 0 4 6 9), [259, 37, 270, 283, 9, 34, 49], ⟨areaIndex (0, 6, 9), true, ((mkRat (152751) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [40, 282, 6], ⟨areaIndex (3, 4, 5), false, ((mkRat (139767) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [289, 6, 10], ⟨areaIndex (0, 4, 6), true, ((mkRat (9443) 31250))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [285, 6, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (377253) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [290, 13, 286], ⟨areaIndex (0, 7, 8), true, ((mkRat (418499) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [13, 293, 291], ⟨areaIndex (0, 8, 9), true, ((mkRat (69401) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [17, 276, 289], ⟨areaIndex (3, 4, 5), true, ((mkRat (23517) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [20, 27, 292], ⟨areaIndex (3, 4, 7), true, ((mkRat (62763) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [20, 28, 287], ⟨areaIndex (3, 4, 8), true, ((mkRat (46901) 125000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [27, 284, 37], ⟨areaIndex (3, 5, 7), true, ((mkRat (343033) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [28, 25, 291], ⟨areaIndex (3, 6, 8), true, ((mkRat (143627) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [289, 288, 34], ⟨areaIndex (4, 5, 7), true, ((mkRat (391213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [40, 299, 6, 282, 40], ⟨areaIndex (0, 3, 5), false, ((mkRat (519881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [40, 17, 295, 275, 9, 20], ⟨areaIndex (4, 6, 9), true, ((mkRat (4683) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [42, 303, 13, 275, 42], ⟨areaIndex (0, 3, 6), false, ((mkRat (571071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [42, 303, 13, 275, 11, 22], ⟨areaIndex (5, 6, 8), true, ((mkRat (3837) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [42, 28, 298, 58, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (12783) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [278, 289, 10, 6, 307, 17], ⟨areaIndex (3, 5, 6), false, ((mkRat (373189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [50, 36, 306, 289, 3, 282, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (31571) 100000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [51, 286, 308, 34, 302, 22], ⟨areaIndex (3, 5, 6), true, ((mkRat (33421) 200000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [51, 286, 308, 34, 48, 26], ⟨areaIndex (3, 6, 8), false, ((mkRat (7968) 15625))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [40, 17, 311], ⟨areaIndex (0, 4, 6), false, ((mkRat (580443) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [17, 312, 289], ⟨areaIndex (3, 4, 5), true, ((mkRat (376281) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [289, 306, 36], ⟨areaIndex (4, 5, 9), true, ((mkRat (75709) 250000))⟩⟩,
    ⟨.relation (.fan (5, 8, 9) 6), [308, 36, 291], ⟨areaIndex (5, 8, 9), true, ((mkRat (290179) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 10, 311, 6, 314], ⟨areaIndex (0, 3, 5), true, ((mkRat (197339) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 7⟩), [8, 10, 6, 290, 314], ⟨areaIndex (0, 5, 7), true, ((mkRat (140399) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [28, 312, 22, 25, 313], ⟨areaIndex (3, 5, 9), true, ((mkRat (157039) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [315, 11, 22, 6, 305], ⟨areaIndex (4, 5, 8), true, ((mkRat (191459) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [23, 308, 303, 34, 310], ⟨areaIndex (6, 7, 8), true, ((mkRat (143299) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [20, 298, 28, 9, 309], ⟨areaIndex (4, 8, 9), true, ((mkRat (9467) 50000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [17, 297, 23, 296, 300, 13, 42], ⟨areaIndex (4, 6, 7), true, ((mkRat (45557) 250000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [34, 296, 324, 11, 304, 13, 46], ⟨areaIndex (4, 5, 6), true, ((mkRat (58173) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [10, 300, 34, 3, 319, 17, 294], ⟨areaIndex (0, 6, 7), true, ((mkRat (182339) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [308, 20, 317, 17, 36, 301, 294], ⟨areaIndex (6, 8, 9), true, ((mkRat (50657) 500000))⟩⟩,
    ⟨.relation (.six 3 8 4 5 7 9), [304, 28, 37, 301, 316, 26, 48], ⟨areaIndex (4, 7, 9), true, ((mkRat (63993) 500000))⟩⟩,
    ⟨.relation (.six 5 7 0 4 6 9), [295, 37, 306, 319, 9, 34, 49], ⟨areaIndex (0, 6, 9), true, ((mkRat (15281) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [40, 318, 6], ⟨areaIndex (3, 4, 5), false, ((mkRat (349407) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [325, 6, 10], ⟨areaIndex (0, 4, 6), true, ((mkRat (151173) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [321, 6, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (377459) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [326, 13, 322], ⟨areaIndex (0, 7, 8), true, ((mkRat (209319) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [13, 329, 327], ⟨areaIndex (0, 8, 9), true, ((mkRat (86781) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [17, 312, 325], ⟨areaIndex (3, 4, 5), true, ((mkRat (376451) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [20, 27, 328], ⟨areaIndex (3, 4, 7), true, ((mkRat (156993) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [20, 28, 323], ⟨areaIndex (3, 4, 8), true, ((mkRat (18767) 50000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [27, 320, 37], ⟨areaIndex (3, 5, 7), true, ((mkRat (343039) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [28, 25, 327], ⟨areaIndex (3, 6, 8), true, ((mkRat (143657) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [325, 324, 34], ⟨areaIndex (4, 5, 7), true, ((mkRat (195787) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [40, 335, 6, 318, 40], ⟨areaIndex (0, 3, 5), false, ((mkRat (259851) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [40, 17, 331, 311, 9, 20], ⟨areaIndex (4, 6, 9), true, ((mkRat (23419) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [42, 339, 13, 311, 42], ⟨areaIndex (0, 3, 6), false, ((mkRat (571011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [42, 339, 13, 311, 11, 22], ⟨areaIndex (5, 6, 8), true, ((mkRat (95931) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [42, 28, 334, 58, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (511201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [314, 325, 10, 6, 343, 17], ⟨areaIndex (3, 5, 6), false, ((mkRat (373133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [50, 36, 342, 325, 3, 318, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (315729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [51, 322, 344, 34, 338, 22], ⟨areaIndex (3, 5, 6), true, ((mkRat (167109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [51, 322, 344, 34, 48, 26], ⟨areaIndex (3, 6, 8), false, ((mkRat (509943) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [40, 17, 347], ⟨areaIndex (0, 4, 6), false, ((mkRat (72553) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [17, 348, 325], ⟨areaIndex (3, 4, 5), true, ((mkRat (75291) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [325, 342, 36], ⟨areaIndex (4, 5, 9), true, ((mkRat (151511) 500000))⟩⟩,
    ⟨.relation (.fan (5, 8, 9) 6), [344, 36, 327], ⟨areaIndex (5, 8, 9), true, ((mkRat (58049) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 10, 347, 6, 350], ⟨areaIndex (0, 3, 5), true, ((mkRat (197349) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 7⟩), [8, 10, 6, 326, 350], ⟨areaIndex (0, 5, 7), true, ((mkRat (140413) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [28, 348, 22, 25, 349], ⟨areaIndex (3, 5, 9), true, ((mkRat (157043) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [351, 11, 22, 6, 341], ⟨areaIndex (4, 5, 8), true, ((mkRat (47889) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [23, 344, 339, 34, 346], ⟨areaIndex (6, 7, 8), true, ((mkRat (7167) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [20, 334, 28, 9, 345], ⟨areaIndex (4, 8, 9), true, ((mkRat (37881) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [17, 333, 23, 332, 336, 13, 42], ⟨areaIndex (4, 6, 7), true, ((mkRat (182319) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [34, 332, 360, 11, 340, 13, 46], ⟨areaIndex (4, 5, 6), true, ((mkRat (116427) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [10, 336, 34, 3, 355, 17, 330], ⟨areaIndex (0, 6, 7), true, ((mkRat (182369) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [344, 20, 353, 17, 36, 337, 330], ⟨areaIndex (6, 8, 9), true, ((mkRat (3167) 31250))⟩⟩,
    ⟨.relation (.six 3 8 4 5 7 9), [340, 28, 37, 337, 352, 26, 48], ⟨areaIndex (4, 7, 9), true, ((mkRat (128067) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 4 6 9), [331, 37, 342, 355, 9, 34, 49], ⟨areaIndex (0, 6, 9), true, ((mkRat (76419) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [40, 354, 6], ⟨areaIndex (3, 4, 5), false, ((mkRat (174701) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [361, 6, 10], ⟨areaIndex (0, 4, 6), true, ((mkRat (302427) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [357, 6, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (94389) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [362, 13, 358], ⟨areaIndex (0, 7, 8), true, ((mkRat (418709) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [13, 365, 363], ⟨areaIndex (0, 8, 9), true, ((mkRat (173591) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [17, 348, 361], ⟨areaIndex (3, 4, 5), true, ((mkRat (47067) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [20, 27, 364], ⟨areaIndex (3, 4, 7), true, ((mkRat (314067) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [20, 28, 359], ⟨areaIndex (3, 4, 8), true, ((mkRat (75081) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [27, 356, 37], ⟨areaIndex (3, 5, 7), true, ((mkRat (343043) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [28, 25, 363], ⟨areaIndex (3, 6, 8), true, ((mkRat (17959) 62500))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [361, 360, 34], ⟨areaIndex (4, 5, 7), true, ((mkRat (195873) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [40, 371, 6, 354, 40], ⟨areaIndex (0, 3, 5), false, ((mkRat (519617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [40, 17, 367, 347, 9, 20], ⟨areaIndex (4, 6, 9), true, ((mkRat (93683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [42, 375, 13, 347, 11, 22], ⟨areaIndex (5, 6, 8), true, ((mkRat (47967) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [42, 28, 370, 58, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (511143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [50, 36, 378, 361, 3, 354, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (315739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [51, 358, 379, 34, 374, 22], ⟨areaIndex (3, 5, 6), true, ((mkRat (20889) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [40, 17, 381], ⟨areaIndex (0, 4, 6), false, ((mkRat (290207) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [17, 382, 361], ⟨areaIndex (3, 4, 5), true, ((mkRat (376539) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 8, 9) 6), [379, 36, 363], ⟨areaIndex (5, 8, 9), true, ((mkRat (145139) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 10, 381, 6, 383], ⟨areaIndex (0, 3, 5), true, ((mkRat (98677) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 7⟩), [8, 10, 6, 362, 383], ⟨areaIndex (0, 5, 7), true, ((mkRat (140421) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [384, 11, 22, 6, 377], ⟨areaIndex (4, 5, 8), true, ((mkRat (95801) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [20, 370, 28, 9, 380], ⟨areaIndex (4, 8, 9), true, ((mkRat (94719) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [17, 369, 23, 368, 372, 13, 42], ⟨areaIndex (4, 6, 7), true, ((mkRat (91181) 500000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [34, 368, 390, 11, 376, 13, 46], ⟨areaIndex (4, 5, 6), true, ((mkRat (23293) 200000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [379, 20, 385, 17, 36, 373, 366], ⟨areaIndex (6, 8, 9), true, ((mkRat (101359) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 4 6 9), [367, 37, 378, 387, 9, 34, 49], ⟨areaIndex (0, 6, 9), true, ((mkRat (38213) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [391, 6, 10], ⟨areaIndex (0, 4, 6), true, ((mkRat (60493) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [388, 6, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (188801) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [13, 393, 392], ⟨areaIndex (0, 8, 9), true, ((mkRat (347211) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [17, 382, 391], ⟨areaIndex (3, 4, 5), true, ((mkRat (376577) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [20, 28, 389], ⟨areaIndex (3, 4, 8), true, ((mkRat (187719) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [28, 25, 392], ⟨areaIndex (3, 6, 8), true, ((mkRat (287359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [40, 397, 6, 386, 40], ⟨areaIndex (0, 3, 5), false, ((mkRat (64947) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [42, 399, 13, 381, 42], ⟨areaIndex (0, 3, 6), false, ((mkRat (285483) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [42, 28, 396, 58, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (255557) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 8 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 395 (0, 4, 8) false, [((mkRat (-188801) 500000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 398 (3, 4, 8) false, [((mkRat (-687719) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 33 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 15 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 23 (3, 6, 7) false, [((mkRat (-279) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 20 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 34 (5, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [4, 9]), (1, [5, 6]), (-1, [5, 8]), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 6 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 11 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 400 (0, 3, 5) true, [((mkRat (64947) 125000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 401 (0, 3, 6) true, [((mkRat (285483) 500000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 402 (0, 3, 9) true, [((mkRat (255557) 500000), []), (1, [2, 12]), (-1, [13])]⟩,
    ⟨.endpoint 394 (0, 4, 6) false, [((mkRat (-60493) 200000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 9 (0, 4, 9) false, [((mkRat (-347) 500), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 22 (3, 5, 8) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.endpoint 399 (3, 6, 8) false, [((mkRat (-287359) 1000000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩],
    [⟨0, 1, true, ((mkRat (218527) 500000))⟩,
    ⟨0, 2, true, ((mkRat (104169) 1000000))⟩,
    ⟨1, 8, true, ((mkRat (373751) 500000))⟩,
    ⟨2, 10, true, ((mkRat (471973) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (104169) 1000000))⟩,
    ⟨4, 10, true, ((mkRat (523263) 1000000))⟩,
    ⟨5, 9, false, ((mkRat (880153) 1000000))⟩,
    ⟨6, 0, false, ((mkRat (892759) 1000000))⟩,
    ⟨7, 0, true, ((mkRat (111203) 250000))⟩,
    ⟨8, 6, false, ((mkRat (640457) 1000000))⟩,
    ⟨8, 9, true, ((mkRat (256893) 500000))⟩,
    ⟨9, 13, true, ((mkRat (85963) 250000))⟩,
    ⟨10, 7, true, ((mkRat (191571) 500000))⟩,
    ⟨11, 4, true, ((mkRat (58247) 500000))⟩,
    ⟨12, 5, true, ((mkRat (22559) 100000))⟩,
    ⟨13, 5, false, ((mkRat (282033) 500000))⟩,
    ⟨14, 7, false, ((mkRat (44203) 62500))⟩,
    ⟨15, 13, false, ((mkRat (694991) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (42797) 125000))⟩,
    ⟨17, 12, true, ((mkRat (364909) 500000))⟩,
    ⟨18, 2, false, ((mkRat (13297) 62500))⟩,
    ⟨18, 4, false, ((mkRat (209057) 1000000))⟩,
    ⟨18, 11, true, ((mkRat (181229) 200000))⟩,
    ⟨19, 1, false, ((mkRat (892759) 1000000))⟩,
    ⟨20, 3, false, ((mkRat (394971) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (54641) 125000))⟩,
    ⟨1, 8, true, ((mkRat (2336) 3125))⟩,
    ⟨7, 0, true, ((mkRat (222427) 500000))⟩,
    ⟨8, 9, true, ((mkRat (528423) 1000000))⟩,
    ⟨10, 7, true, ((mkRat (78843) 200000))⟩,
    ⟨13, 5, false, ((mkRat (282027) 500000))⟩,
    ⟨14, 7, false, ((mkRat (28289) 40000))⟩,
    ⟨15, 13, false, ((mkRat (8687) 12500))⟩,
    ⟨16, 6, true, ((mkRat (343529) 1000000))⟩,
    ⟨21, 6, false, ((mkRat (25617) 40000))⟩,
    ⟨1, 8, true, ((mkRat (149809) 200000))⟩,
    ⟨8, 9, true, ((mkRat (33073) 62500))⟩,
    ⟨10, 7, true, ((mkRat (394783) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (343589) 1000000))⟩,
    ⟨21, 6, false, ((mkRat (640349) 1000000))⟩],
    [((mkRat (222427) 500000), (mkRat (892759) 1000000)), ((mkRat (54641) 125000), (mkRat (892759) 1000000)), ((mkRat (104169) 1000000), (mkRat (13297) 62500)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (58247) 500000), (mkRat (209057) 1000000)), ((mkRat (22559) 100000), (mkRat (282027) 500000)), ((mkRat (343589) 1000000), (mkRat (640349) 1000000)), ((mkRat (394783) 1000000), (mkRat (28289) 40000)), ((mkRat (149809) 200000), 1), ((mkRat (33073) 62500), (mkRat (880153) 1000000)), ((mkRat (523263) 1000000), (mkRat (880157) 1000000)), ((mkRat (181229) 200000), 1), ((mkRat (364909) 500000), (mkRat (864131) 1000000)), ((mkRat (85963) 250000), (mkRat (8687) 12500))]⟩⟩

def bittt_node_rmmppmmmmpStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-11319544071) 62500000000)),
    .box (0, 3, 6) true ((mkRat (-16159216847) 62500000000)),
    .box (0, 3, 9) true ((mkRat (-10000400093) 62500000000)),
    .box (0, 4, 6) false ((mkRat (-2570225381) 40000000000)),
    .box (0, 4, 9) false ((mkRat (-5691611923) 12500000000)),
    .box (0, 5, 7) false ((mkRat (15025084171) 1000000000000)),
    .box (0, 5, 9) false ((mkRat (-193533899) 10000000000)),
    .box (0, 8, 9) false ((mkRat (-4964702289) 100000000000)),
    .box (1, 2, 9) true ((mkRat (-161509923449) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (26312825637) 500000000000)),
    .box (1, 5, 6) true ((mkRat (86797293847) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (25588540323) 500000000000)),
    .box (1, 6, 8) true ((mkRat (1131768107) 15625000000)),
    .box (1, 8, 9) false ((mkRat (-22654048377) 200000000000)),
    .box (2, 4, 5) true ((mkRat (-20132072107) 500000000000)),
    .box (2, 4, 9) false ((mkRat (-514024961) 62500000000)),
    .box (2, 5, 6) false ((mkRat (19923804257) 500000000000)),
    .box (2, 5, 7) false ((mkRat (-95526615479) 500000000000)),
    .box (2, 5, 8) false ((mkRat (-45219318189) 200000000000)),
    .box (2, 5, 9) false ((mkRat (-14318477729) 100000000000)),
    .box (2, 6, 7) false ((mkRat (27863021901) 500000000000)),
    .box (2, 6, 9) false ((mkRat (5688853081) 200000000000)),
    .box (3, 4, 5) true ((mkRat (-148286009599) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-15238227121) 40000000000)),
    .box (3, 5, 9) false ((mkRat (-68571487) 7812500000)),
    .box (3, 6, 8) false ((mkRat (-116545263) 125000000000)),
    .box (3, 6, 9) false ((mkRat (43223728993) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-88319189581) 500000000000)),
    .box (4, 5, 9) true ((mkRat (-101343208411) 500000000000)),
    .box (4, 6, 7) true ((mkRat (3182356543) 50000000000)),
    .box (5, 8, 9) false ((mkRat (-7882459071) 200000000000)),
    .box (6, 8, 9) false ((mkRat (13116899619) 500000000000)),
    .support ⟨(0, 5, 6), [], 7, ((0, 6, 7), false)⟩ 3 7 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 9), [], 4, ((4, 6, 9), true)⟩ 8 4 true,
    .capacity ⟨(4, 5, 7), [6], 9, ((5, 7, 9), false)⟩ true ((mkRat (138452674087) 200000000000)),
    .plucker ⟨6, 0, 2, 5, 9⟩ ((0, 6, 9), false),
    .plucker ⟨7, 1, 3, 5, 9⟩ ((1, 7, 9), false),
    .plucker ⟨7, 3, 5, 6, 9⟩ ((6, 7, 9), false)],
   ⟨[(.floor (0, 3, 4) true, ((mkRat (57248070613) 62500000000))),
    (.floor (0, 3, 5) true, ((mkRat (11319544071) 62500000000))),
    (.floor (0, 3, 8) true, ((mkRat (44930614871) 62500000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [6], ((mkRat (279) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (148286009599) 500000000000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 6, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6], ((mkRat (279) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989148819439) 1000000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (275959468257) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (945492216553) 1000000000000))),
    (.cap (0, 4, 6) false .box, ((mkRat (599224849673) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (59054818663) 62500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (157152956299) 200000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (207078070253) 250000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (45194122801) 62500000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (173788526507) 250000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (776920606583) 1000000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (138452674087) 200000000000))),
    (.cap (4, 5, 9) true .box, ((mkRat (29238127721) 50000000000))),
    (.cap (5, 7, 8) true .box, ((mkRat (280354880989) 500000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [35, 1, 3], ⟨areaIndex (3, 4, 5), false, ((mkRat (715037) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [37, 20, 10], ⟨areaIndex (0, 3, 6), false, ((mkRat (573493) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [37, 24, 11], ⟨areaIndex (0, 3, 9), false, ((mkRat (573493) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 6), [44, 20, 30], ⟨areaIndex (3, 5, 6), false, ((mkRat (404921) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [0, 8, 2, 3, 40], ⟨areaIndex (0, 3, 5), true, ((mkRat (38699) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 7⟩), [5, 7, 3, 9, 38], ⟨areaIndex (0, 5, 7), true, ((mkRat (61071) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [16, 2, 24, 0, 43], ⟨areaIndex (0, 3, 9), true, ((mkRat (54679) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [16, 18, 12, 24, 43], ⟨areaIndex (3, 5, 9), true, ((mkRat (132521) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [12, 8, 18, 3, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (83457) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [17, 30, 18, 29, 47], ⟨areaIndex (3, 5, 6), true, ((mkRat (80691) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [13, 7, 57, 4, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (11699) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [13, 9, 19, 4, 49], ⟨areaIndex (4, 6, 7), true, ((mkRat (37703) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [19, 30, 20, 29, 51], ⟨areaIndex (6, 7, 8), true, ((mkRat (64079) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 5, 6⟩), [18, 10, 20, 8, 37], ⟨areaIndex (5, 6, 8), true, ((mkRat (19141) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [16, 11, 24, 6, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (31557) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [29, 2, 19, 8, 17, 10, 42], ⟨areaIndex (3, 5, 6), true, ((mkRat (164223) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [7, 14, 29, 0, 53, 13, 48], ⟨areaIndex (0, 6, 7), true, ((mkRat (171307) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 4 5 7 9), [25, 24, 32, 15, 26, 22, 44], ⟨areaIndex (4, 7, 9), true, ((mkRat (100191) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 4 6 9), [4, 32, 27, 53, 6, 29, 45], ⟨areaIndex (0, 6, 9), true, ((mkRat (147123) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [35, 52, 3], ⟨areaIndex (3, 4, 5), false, ((mkRat (351327) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [56, 3, 8], ⟨areaIndex (0, 4, 8), true, ((mkRat (176457) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [27, 41, 66], ⟨areaIndex (0, 4, 6), false, ((mkRat (58819) 100000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [10, 66, 33], ⟨areaIndex (0, 8, 9), true, ((mkRat (333123) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [13, 63, 58], ⟨areaIndex (3, 4, 5), true, ((mkRat (70163) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [16, 23, 65], ⟨areaIndex (3, 4, 7), true, ((mkRat (286191) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [16, 24, 62], ⟨areaIndex (3, 4, 8), true, ((mkRat (68757) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [44, 63, 61], ⟨areaIndex (3, 6, 8), false, ((mkRat (516993) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [23, 55, 32], ⟨areaIndex (3, 5, 7), true, ((mkRat (318521) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [58, 59, 29], ⟨areaIndex (4, 5, 7), true, ((mkRat (84351) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [58, 27, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (34949) 125000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [29, 61, 60], ⟨areaIndex (5, 7, 8), true, ((mkRat (316863) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 8, 9)), [61, 31, 33], ⟨areaIndex (5, 8, 9), true, ((mkRat (56341) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [35, 71, 3, 52, 35], ⟨areaIndex (0, 3, 5), false, ((mkRat (272667) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 24, 70, 54, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (51937) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [69, 58, 7, 3, 49, 13], ⟨areaIndex (3, 5, 6), false, ((mkRat (377437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [74, 33, 24, 21, 63, 18], ⟨areaIndex (3, 5, 9), true, ((mkRat (77191) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [46, 31, 27, 58, 0, 52, 54], ⟨areaIndex (0, 3, 6), true, ((mkRat (312433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [46, 31, 27, 58, 28, 78, 34], ⟨areaIndex (6, 7, 8), true, ((mkRat (64301) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [47, 85, 61, 29, 75, 18], ⟨areaIndex (3, 5, 6), true, ((mkRat (84737) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [47, 85, 61, 29, 44, 22], ⟨areaIndex (3, 6, 8), false, ((mkRat (499577) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [35, 13, 84], ⟨areaIndex (0, 4, 6), false, ((mkRat (145929) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [64, 10, 85], ⟨areaIndex (0, 7, 8), true, ((mkRat (392909) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [13, 86, 58], ⟨areaIndex (3, 4, 5), true, ((mkRat (178033) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [23, 83, 32], ⟨areaIndex (3, 5, 7), true, ((mkRat (170191) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [0, 7, 84, 3, 88], ⟨areaIndex (0, 3, 5), true, ((mkRat (97857) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 7⟩), [5, 7, 3, 64, 88], ⟨areaIndex (0, 5, 7), true, ((mkRat (17233) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [6, 7, 3, 66, 88], ⟨areaIndex (0, 5, 9), true, ((mkRat (134011) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [24, 86, 18, 21, 87], ⟨areaIndex (3, 5, 9), true, ((mkRat (80371) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [90, 8, 18, 3, 80], ⟨areaIndex (4, 5, 8), true, ((mkRat (7163) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [91, 61, 18, 29, 47], ⟨areaIndex (3, 5, 6), true, ((mkRat (34641) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [19, 61, 20, 29, 82], ⟨areaIndex (6, 7, 8), true, ((mkRat (13949) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [16, 70, 24, 6, 81], ⟨areaIndex (4, 8, 9), true, ((mkRat (183919) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [13, 89, 19, 68, 72, 10, 37], ⟨areaIndex (4, 6, 7), true, ((mkRat (21367) 125000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [29, 68, 100, 8, 76, 10, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (110767) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [7, 72, 29, 0, 93, 13, 67], ⟨areaIndex (0, 6, 7), true, ((mkRat (177359) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 9), [7, 16, 31, 0, 94, 13, 67], ⟨areaIndex (0, 6, 9), true, ((mkRat (151279) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [61, 16, 79, 13, 31, 73, 67], ⟨areaIndex (6, 8, 9), true, ((mkRat (47727) 500000))⟩⟩,
    ⟨.relation (.six 3 8 4 5 7 9), [76, 24, 32, 73, 77, 22, 44], ⟨areaIndex (4, 7, 9), true, ((mkRat (1797) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [35, 92, 3], ⟨areaIndex (3, 4, 5), false, ((mkRat (140087) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [101, 3, 7], ⟨areaIndex (0, 4, 6), true, ((mkRat (296767) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [96, 3, 8], ⟨areaIndex (0, 4, 8), true, ((mkRat (14603) 40000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [102, 10, 98], ⟨areaIndex (0, 7, 8), true, ((mkRat (409849) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [10, 103, 104], ⟨areaIndex (0, 8, 9), true, ((mkRat (339733) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [13, 97, 101], ⟨areaIndex (3, 4, 5), true, ((mkRat (94243) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [16, 23, 105], ⟨areaIndex (3, 4, 7), true, ((mkRat (18813) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [16, 24, 99], ⟨areaIndex (3, 4, 8), true, ((mkRat (369919) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [23, 95, 32], ⟨areaIndex (3, 5, 7), true, ((mkRat (173371) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [24, 21, 104], ⟨areaIndex (3, 6, 8), true, ((mkRat (140727) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [101, 100, 29], ⟨areaIndex (4, 5, 7), true, ((mkRat (374703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [35, 111, 3, 92, 35], ⟨areaIndex (0, 3, 5), false, ((mkRat (519177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [35, 13, 107, 84, 6, 16], ⟨areaIndex (4, 6, 9), true, ((mkRat (2911) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [37, 115, 10, 84, 37], ⟨areaIndex (0, 3, 6), false, ((mkRat (571039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [37, 115, 10, 84, 8, 18], ⟨areaIndex (5, 6, 8), true, ((mkRat (95947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 24, 110, 54, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (12819) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [88, 101, 7, 3, 119, 13], ⟨areaIndex (3, 5, 6), false, ((mkRat (187131) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [87, 104, 24, 21, 97, 18], ⟨areaIndex (3, 5, 9), true, ((mkRat (40359) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [46, 31, 118, 101, 0, 92, 54], ⟨areaIndex (0, 3, 6), true, ((mkRat (314619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [47, 98, 120, 29, 114, 18], ⟨areaIndex (3, 5, 6), true, ((mkRat (174441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [47, 98, 120, 29, 44, 22], ⟨areaIndex (3, 6, 8), false, ((mkRat (249601) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [35, 13, 124], ⟨areaIndex (0, 4, 6), false, ((mkRat (58153) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [13, 125, 101], ⟨areaIndex (3, 4, 5), true, ((mkRat (11819) 31250))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [23, 123, 32], ⟨areaIndex (3, 5, 7), true, ((mkRat (86859) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [101, 118, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (296919) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 8, 9) 6), [120, 31, 104], ⟨areaIndex (5, 8, 9), true, ((mkRat (284401) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [0, 7, 124, 3, 127], ⟨areaIndex (0, 3, 5), true, ((mkRat (196799) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 7⟩), [5, 7, 3, 102, 127], ⟨areaIndex (0, 5, 7), true, ((mkRat (2787) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [6, 7, 3, 103, 127], ⟨areaIndex (0, 5, 9), true, ((mkRat (135179) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [24, 125, 18, 21, 126], ⟨areaIndex (3, 5, 9), true, ((mkRat (40447) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [128, 8, 18, 3, 117], ⟨areaIndex (4, 5, 8), true, ((mkRat (3001) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [129, 120, 18, 29, 47], ⟨areaIndex (3, 5, 6), true, ((mkRat (174559) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [19, 120, 115, 29, 122], ⟨areaIndex (6, 7, 8), true, ((mkRat (141463) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [16, 110, 24, 6, 121], ⟨areaIndex (4, 8, 9), true, ((mkRat (187489) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [13, 109, 19, 108, 112, 10, 37], ⟨areaIndex (4, 6, 7), true, ((mkRat (11103) 62500))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [29, 108, 140, 8, 116, 10, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (117991) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [7, 112, 29, 0, 133, 13, 106], ⟨areaIndex (0, 6, 7), true, ((mkRat (36017) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 9), [7, 16, 31, 0, 134, 13, 106], ⟨areaIndex (0, 6, 9), true, ((mkRat (151913) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [120, 16, 131, 13, 31, 113, 106], ⟨areaIndex (6, 8, 9), true, ((mkRat (3113) 31250))⟩⟩,
    ⟨.relation (.six 3 8 4 5 7 9), [116, 24, 32, 113, 130, 22, 44], ⟨areaIndex (4, 7, 9), true, ((mkRat (4987) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [35, 132, 3], ⟨areaIndex (3, 4, 5), false, ((mkRat (13987) 20000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [141, 3, 7], ⟨areaIndex (0, 4, 6), true, ((mkRat (303991) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [136, 3, 8], ⟨areaIndex (0, 4, 8), true, ((mkRat (23629) 62500))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [142, 10, 138], ⟨areaIndex (0, 7, 8), true, ((mkRat (103637) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [10, 143, 144], ⟨areaIndex (0, 8, 9), true, ((mkRat (344529) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [13, 137, 141], ⟨areaIndex (3, 4, 5), true, ((mkRat (7711) 20000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [16, 23, 145], ⟨areaIndex (3, 4, 7), true, ((mkRat (12427) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [16, 24, 139], ⟨areaIndex (3, 4, 8), true, ((mkRat (373489) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [23, 135, 32], ⟨areaIndex (3, 5, 7), true, ((mkRat (86947) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [24, 21, 144], ⟨areaIndex (3, 6, 8), true, ((mkRat (17851) 62500))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [141, 140, 29], ⟨areaIndex (4, 5, 7), true, ((mkRat (388639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [35, 151, 3, 132, 35], ⟨areaIndex (0, 3, 5), false, ((mkRat (510599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [35, 13, 147, 124, 6, 16], ⟨areaIndex (4, 6, 9), true, ((mkRat (93831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [37, 155, 10, 124, 37], ⟨areaIndex (0, 3, 6), false, ((mkRat (566877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [37, 155, 10, 124, 8, 18], ⟨areaIndex (5, 6, 8), true, ((mkRat (24089) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 24, 150, 54, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (126991) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [127, 141, 7, 3, 159, 13], ⟨areaIndex (3, 5, 6), false, ((mkRat (370691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [126, 144, 24, 21, 137, 18], ⟨areaIndex (3, 5, 9), true, ((mkRat (16181) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [46, 31, 158, 141, 0, 132, 54], ⟨areaIndex (0, 3, 6), true, ((mkRat (315597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [47, 138, 160, 29, 154, 18], ⟨areaIndex (3, 5, 6), true, ((mkRat (174873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [47, 138, 160, 29, 44, 22], ⟨areaIndex (3, 6, 8), false, ((mkRat (498567) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [35, 13, 164], ⟨areaIndex (0, 4, 6), false, ((mkRat (72569) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [13, 165, 141], ⟨areaIndex (3, 4, 5), true, ((mkRat (48233) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [23, 163, 32], ⟨areaIndex (3, 5, 7), true, ((mkRat (34781) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [141, 158, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (152411) 500000))⟩⟩,
    ⟨.relation (.fan (5, 8, 9) 6), [160, 31, 144], ⟨areaIndex (5, 8, 9), true, ((mkRat (72243) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [0, 7, 164, 3, 167], ⟨areaIndex (0, 3, 5), true, ((mkRat (197287) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 7⟩), [5, 7, 3, 142, 167], ⟨areaIndex (0, 5, 7), true, ((mkRat (140021) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [24, 165, 18, 21, 166], ⟨areaIndex (3, 5, 9), true, ((mkRat (81037) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [168, 8, 18, 3, 157], ⟨areaIndex (4, 5, 8), true, ((mkRat (39337) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [169, 160, 18, 29, 47], ⟨areaIndex (3, 5, 6), true, ((mkRat (174877) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [19, 160, 155, 29, 162], ⟨areaIndex (6, 7, 8), true, ((mkRat (72089) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [16, 150, 24, 6, 161], ⟨areaIndex (4, 8, 9), true, ((mkRat (190137) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [13, 149, 19, 148, 152, 10, 37], ⟨areaIndex (4, 6, 7), true, ((mkRat (91447) 500000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [29, 148, 179, 8, 156, 10, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (122129) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [7, 152, 29, 0, 173, 13, 146], ⟨areaIndex (0, 6, 7), true, ((mkRat (181739) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [160, 16, 171, 13, 31, 153, 146], ⟨areaIndex (6, 8, 9), true, ((mkRat (100907) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 4 5 7 9), [156, 24, 32, 153, 170, 22, 44], ⟨areaIndex (4, 7, 9), true, ((mkRat (127717) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 4 6 9), [147, 32, 158, 173, 6, 29, 45], ⟨areaIndex (0, 6, 9), true, ((mkRat (3061) 20000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [180, 3, 7], ⟨areaIndex (0, 4, 6), true, ((mkRat (308129) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [175, 3, 8], ⟨areaIndex (0, 4, 8), true, ((mkRat (76537) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [179, 39, 181], ⟨areaIndex (0, 4, 6), false, ((mkRat (116049) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [181, 10, 177], ⟨areaIndex (0, 7, 8), true, ((mkRat (418917) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [10, 184, 182], ⟨areaIndex (0, 8, 9), true, ((mkRat (346957) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [13, 176, 180], ⟨areaIndex (3, 4, 5), true, ((mkRat (195003) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [16, 23, 183], ⟨areaIndex (3, 4, 7), true, ((mkRat (313717) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [16, 24, 178], ⟨areaIndex (3, 4, 8), true, ((mkRat (376137) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [23, 174, 32], ⟨areaIndex (3, 5, 7), true, ((mkRat (174037) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [24, 21, 182], ⟨areaIndex (3, 6, 8), true, ((mkRat (286907) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [180, 179, 29], ⟨areaIndex (4, 5, 7), true, ((mkRat (398023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [35, 190, 3, 172, 35], ⟨areaIndex (0, 3, 5), false, ((mkRat (506143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [35, 13, 185, 164, 6, 16], ⟨areaIndex (4, 6, 9), true, ((mkRat (4711) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [37, 194, 10, 164, 37], ⟨areaIndex (0, 3, 6), false, ((mkRat (282793) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [37, 194, 10, 164, 8, 18], ⟨areaIndex (5, 6, 8), true, ((mkRat (96483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 24, 189, 54, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (7899) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [187, 180, 7, 3, 0, 164], ⟨areaIndex (0, 3, 5), true, ((mkRat (197391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [187, 180, 7, 3, 198, 13], ⟨areaIndex (3, 5, 6), false, ((mkRat (18469) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [46, 31, 197, 180, 0, 201, 54], ⟨areaIndex (0, 3, 6), true, ((mkRat (158063) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [47, 177, 199, 29, 193, 18], ⟨areaIndex (3, 5, 6), true, ((mkRat (175001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [47, 177, 199, 29, 44, 22], ⟨areaIndex (3, 6, 8), false, ((mkRat (49837) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [35, 201, 3], ⟨areaIndex (3, 4, 5), false, ((mkRat (349379) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [35, 13, 203], ⟨areaIndex (0, 4, 6), false, ((mkRat (580023) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [13, 204, 180], ⟨areaIndex (3, 4, 5), true, ((mkRat (39013) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [180, 197, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (309349) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 8, 9) 6), [199, 31, 182], ⟨areaIndex (5, 8, 9), true, ((mkRat (29039) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [0, 7, 203, 3, 207], ⟨areaIndex (0, 3, 5), true, ((mkRat (12347) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 7⟩), [5, 7, 3, 181, 207], ⟨areaIndex (0, 5, 7), true, ((mkRat (70207) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [24, 204, 18, 21, 205], ⟨areaIndex (3, 5, 9), true, ((mkRat (81081) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [208, 8, 18, 3, 196], ⟨areaIndex (4, 5, 8), true, ((mkRat (249) 1250))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [19, 199, 194, 29, 202], ⟨areaIndex (6, 7, 8), true, ((mkRat (145111) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [16, 189, 24, 6, 200], ⟨areaIndex (4, 8, 9), true, ((mkRat (191497) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [13, 188, 19, 186, 191, 10, 37], ⟨areaIndex (4, 6, 7), true, ((mkRat (184987) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [29, 186, 217, 8, 195, 10, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (124199) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [7, 191, 29, 0, 212, 13, 206], ⟨areaIndex (0, 6, 7), true, ((mkRat (182351) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [199, 16, 210, 13, 31, 192, 206], ⟨areaIndex (6, 8, 9), true, ((mkRat (101551) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 4 5 7 9), [195, 24, 32, 192, 209, 22, 44], ⟨areaIndex (4, 7, 9), true, ((mkRat (129699) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 4 6 9), [185, 32, 197, 212, 6, 29, 45], ⟨areaIndex (0, 6, 9), true, ((mkRat (76869) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [218, 3, 7], ⟨areaIndex (0, 4, 6), true, ((mkRat (310199) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [214, 3, 8], ⟨areaIndex (0, 4, 8), true, ((mkRat (963) 2500))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [217, 39, 219], ⟨areaIndex (0, 4, 6), false, ((mkRat (28877) 50000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [219, 10, 215], ⟨areaIndex (0, 7, 8), true, ((mkRat (210231) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [10, 222, 220], ⟨areaIndex (0, 8, 9), true, ((mkRat (348289) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [13, 204, 218], ⟨areaIndex (3, 4, 5), true, ((mkRat (1961) 5000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [16, 23, 221], ⟨areaIndex (3, 4, 7), true, ((mkRat (315699) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [16, 24, 216], ⟨areaIndex (3, 4, 8), true, ((mkRat (377497) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [23, 213, 32], ⟨areaIndex (3, 5, 7), true, ((mkRat (174081) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [24, 21, 220], ⟨areaIndex (3, 6, 8), true, ((mkRat (287551) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [218, 217, 29], ⟨areaIndex (4, 5, 7), true, ((mkRat (201093) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [35, 228, 3, 211, 35], ⟨areaIndex (0, 3, 5), false, ((mkRat (503949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [35, 13, 223, 203, 6, 16], ⟨areaIndex (4, 6, 9), true, ((mkRat (18883) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [37, 232, 10, 203, 37], ⟨areaIndex (0, 3, 6), false, ((mkRat (282471) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [37, 232, 10, 203, 8, 18], ⟨areaIndex (5, 6, 8), true, ((mkRat (48273) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 24, 227, 54, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (126051) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [225, 218, 7, 3, 0, 203], ⟨areaIndex (0, 3, 5), true, ((mkRat (198401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 7, false⟩, [225, 218, 7, 3, 5, 219], ⟨areaIndex (0, 5, 7), true, ((mkRat (35279) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [225, 218, 7, 3, 236, 13], ⟨areaIndex (3, 5, 6), false, ((mkRat (46003) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [46, 31, 235, 218, 0, 239, 54], ⟨areaIndex (0, 3, 6), true, ((mkRat (316837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [47, 215, 237, 29, 231, 18], ⟨areaIndex (3, 5, 6), true, ((mkRat (10941) 62500))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [47, 215, 237, 29, 44, 22], ⟨areaIndex (3, 6, 8), false, ((mkRat (498273) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [35, 239, 3], ⟨areaIndex (3, 4, 5), false, ((mkRat (174437) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [13, 243, 218], ⟨areaIndex (3, 4, 5), true, ((mkRat (78451) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [218, 235, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (155807) 500000))⟩⟩,
    ⟨.relation (.fan (5, 8, 9) 6), [237, 31, 220], ⟨areaIndex (5, 8, 9), true, ((mkRat (291097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [0, 7, 242, 3, 225], ⟨areaIndex (0, 3, 5), true, ((mkRat (49629) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [24, 243, 18, 21, 244], ⟨areaIndex (3, 5, 9), true, ((mkRat (40551) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [246, 8, 18, 3, 234], ⟨areaIndex (4, 5, 8), true, ((mkRat (10023) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [19, 237, 232, 29, 241], ⟨areaIndex (6, 7, 8), true, ((mkRat (2279) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [16, 227, 24, 6, 238], ⟨areaIndex (4, 8, 9), true, ((mkRat (192249) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [13, 226, 19, 224, 229, 10, 37], ⟨areaIndex (4, 6, 7), true, ((mkRat (46519) 250000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [29, 224, 254, 8, 233, 10, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (62599) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [7, 229, 29, 0, 240, 13, 245], ⟨areaIndex (0, 6, 7), true, ((mkRat (45743) 250000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [237, 16, 248, 13, 31, 230, 245], ⟨areaIndex (6, 8, 9), true, ((mkRat (50991) 500000))⟩⟩,
    ⟨.relation (.six 3 8 4 5 7 9), [233, 24, 32, 230, 247, 22, 44], ⟨areaIndex (4, 7, 9), true, ((mkRat (130631) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 4 6 9), [223, 32, 235, 240, 6, 29, 45], ⟨areaIndex (0, 6, 9), true, ((mkRat (19269) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [255, 3, 7], ⟨areaIndex (0, 4, 6), true, ((mkRat (155599) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [251, 3, 8], ⟨areaIndex (0, 4, 8), true, ((mkRat (19323) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [254, 39, 256], ⟨areaIndex (0, 4, 6), false, ((mkRat (57583) 100000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [256, 10, 252], ⟨areaIndex (0, 7, 8), true, ((mkRat (105457) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [10, 259, 257], ⟨areaIndex (0, 8, 9), true, ((mkRat (174567) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [13, 243, 255], ⟨areaIndex (3, 4, 5), true, ((mkRat (196627) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [16, 23, 258], ⟨areaIndex (3, 4, 7), true, ((mkRat (316631) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [16, 24, 253], ⟨areaIndex (3, 4, 8), true, ((mkRat (378249) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [23, 250, 32], ⟨areaIndex (3, 5, 7), true, ((mkRat (87051) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [24, 21, 257], ⟨areaIndex (3, 6, 8), true, ((mkRat (143991) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [255, 254, 29], ⟨areaIndex (4, 5, 7), true, ((mkRat (202137) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [35, 265, 3, 249, 35], ⟨areaIndex (0, 3, 5), false, ((mkRat (100579) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [35, 13, 260, 242, 6, 16], ⟨areaIndex (4, 6, 9), true, ((mkRat (23627) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [37, 269, 10, 242, 37], ⟨areaIndex (0, 3, 6), false, ((mkRat (564511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [37, 269, 10, 242, 8, 18], ⟨areaIndex (5, 6, 8), true, ((mkRat (96589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 24, 264, 54, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (503359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [262, 255, 7, 3, 0, 242], ⟨areaIndex (0, 3, 5), true, ((mkRat (39821) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 7, false⟩, [262, 255, 7, 3, 5, 256], ⟨areaIndex (0, 5, 7), true, ((mkRat (35409) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [262, 255, 7, 3, 273, 13], ⟨areaIndex (3, 5, 6), false, ((mkRat (91787) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [46, 31, 272, 255, 0, 276, 54], ⟨areaIndex (0, 3, 6), true, ((mkRat (317313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [47, 252, 274, 29, 268, 18], ⟨areaIndex (3, 5, 6), true, ((mkRat (17509) 100000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [47, 252, 274, 29, 44, 22], ⟨areaIndex (3, 6, 8), false, ((mkRat (249103) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [35, 276, 3], ⟨areaIndex (3, 4, 5), false, ((mkRat (174261) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [13, 280, 255], ⟨areaIndex (3, 4, 5), true, ((mkRat (49161) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [255, 272, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (156353) 500000))⟩⟩,
    ⟨.relation (.fan (5, 8, 9) 6), [274, 31, 257], ⟨areaIndex (5, 8, 9), true, ((mkRat (291571) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [0, 7, 279, 3, 262], ⟨areaIndex (0, 3, 5), true, ((mkRat (99591) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [24, 280, 18, 21, 281], ⟨areaIndex (3, 5, 9), true, ((mkRat (20279) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [283, 8, 18, 3, 271], ⟨areaIndex (4, 5, 8), true, ((mkRat (201071) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [19, 274, 269, 29, 278], ⟨areaIndex (6, 7, 8), true, ((mkRat (73173) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [16, 264, 24, 6, 275], ⟨areaIndex (4, 8, 9), true, ((mkRat (24091) 125000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [13, 263, 19, 261, 266, 10, 37], ⟨areaIndex (4, 6, 7), true, ((mkRat (93337) 500000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [29, 261, 291, 8, 270, 10, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (62853) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [7, 266, 29, 0, 277, 13, 282], ⟨areaIndex (0, 6, 7), true, ((mkRat (183351) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [274, 16, 285, 13, 31, 267, 282], ⟨areaIndex (6, 8, 9), true, ((mkRat (51127) 500000))⟩⟩,
    ⟨.relation (.six 3 8 4 5 7 9), [270, 24, 32, 267, 284, 22, 44], ⟨areaIndex (4, 7, 9), true, ((mkRat (65551) 500000))⟩⟩,
    ⟨.relation (.six 5 7 0 4 6 9), [260, 32, 272, 277, 6, 29, 45], ⟨areaIndex (0, 6, 9), true, ((mkRat (19297) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [292, 3, 7], ⟨areaIndex (0, 4, 6), true, ((mkRat (155853) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [288, 3, 8], ⟨areaIndex (0, 4, 8), true, ((mkRat (387071) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [291, 39, 293], ⟨areaIndex (0, 4, 6), false, ((mkRat (574853) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [293, 10, 289], ⟨areaIndex (0, 7, 8), true, ((mkRat (422697) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [10, 296, 294], ⟨areaIndex (0, 8, 9), true, ((mkRat (34963) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [13, 280, 292], ⟨areaIndex (3, 4, 5), true, ((mkRat (98449) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [16, 23, 295], ⟨areaIndex (3, 4, 7), true, ((mkRat (158551) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [16, 24, 290], ⟨areaIndex (3, 4, 8), true, ((mkRat (47341) 125000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [23, 287, 32], ⟨areaIndex (3, 5, 7), true, ((mkRat (43529) 125000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [24, 21, 294], ⟨areaIndex (3, 6, 8), true, ((mkRat (144127) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [292, 291, 29], ⟨areaIndex (4, 5, 7), true, ((mkRat (20269) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [35, 302, 3, 286, 35], ⟨areaIndex (0, 3, 5), false, ((mkRat (502353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [35, 13, 297, 279, 6, 16], ⟨areaIndex (4, 6, 9), true, ((mkRat (23639) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [37, 306, 10, 279, 37], ⟨areaIndex (0, 3, 6), false, ((mkRat (564239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [37, 306, 10, 279, 8, 18], ⟨areaIndex (5, 6, 8), true, ((mkRat (19323) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 24, 301, 54, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (502863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [299, 292, 7, 3, 0, 279], ⟨areaIndex (0, 3, 5), true, ((mkRat (1247) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 7, false⟩, [299, 292, 7, 3, 5, 293], ⟨areaIndex (0, 5, 7), true, ((mkRat (70969) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [299, 292, 7, 3, 310, 13], ⟨areaIndex (3, 5, 6), false, ((mkRat (91657) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [46, 31, 309, 292, 0, 313, 54], ⟨areaIndex (0, 3, 6), true, ((mkRat (317589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [47, 289, 311, 29, 305, 18], ⟨areaIndex (3, 5, 6), true, ((mkRat (17511) 100000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [47, 289, 311, 29, 44, 22], ⟨areaIndex (3, 6, 8), false, ((mkRat (99633) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [35, 313, 3], ⟨areaIndex (3, 4, 5), false, ((mkRat (696629) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [13, 317, 292], ⟨areaIndex (3, 4, 5), true, ((mkRat (49227) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [292, 309, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (156631) 500000))⟩⟩,
    ⟨.relation (.fan (5, 8, 9) 6), [311, 31, 294], ⟨areaIndex (5, 8, 9), true, ((mkRat (291869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [0, 7, 316, 3, 299], ⟨areaIndex (0, 3, 5), true, ((mkRat (39913) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [24, 317, 18, 21, 318], ⟨areaIndex (3, 5, 9), true, ((mkRat (162249) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [320, 8, 18, 3, 308], ⟨areaIndex (4, 5, 8), true, ((mkRat (100693) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [19, 311, 306, 29, 315], ⟨areaIndex (6, 7, 8), true, ((mkRat (73321) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [16, 301, 24, 6, 312], ⟨areaIndex (4, 8, 9), true, ((mkRat (19301) 100000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [13, 300, 19, 298, 303, 10, 37], ⟨areaIndex (4, 6, 7), true, ((mkRat (93493) 500000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [29, 298, 328, 8, 307, 10, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (125967) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [7, 303, 29, 0, 314, 13, 319], ⟨areaIndex (0, 6, 7), true, ((mkRat (183563) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [311, 16, 322, 13, 31, 304, 319], ⟨areaIndex (6, 8, 9), true, ((mkRat (51211) 500000))⟩⟩,
    ⟨.relation (.six 3 8 4 5 7 9), [307, 24, 32, 304, 321, 22, 44], ⟨areaIndex (4, 7, 9), true, ((mkRat (65679) 500000))⟩⟩,
    ⟨.relation (.six 5 7 0 4 6 9), [297, 32, 309, 314, 6, 29, 45], ⟨areaIndex (0, 6, 9), true, ((mkRat (30899) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [329, 3, 7], ⟨areaIndex (0, 4, 6), true, ((mkRat (311967) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [325, 3, 8], ⟨areaIndex (0, 4, 8), true, ((mkRat (193693) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [328, 39, 330], ⟨areaIndex (0, 4, 6), false, ((mkRat (574329) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [330, 10, 326], ⟨areaIndex (0, 7, 8), true, ((mkRat (84641) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [10, 333, 331], ⟨areaIndex (0, 8, 9), true, ((mkRat (349917) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [13, 317, 329], ⟨areaIndex (3, 4, 5), true, ((mkRat (394077) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [16, 23, 332], ⟨areaIndex (3, 4, 7), true, ((mkRat (158679) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [16, 24, 327], ⟨areaIndex (3, 4, 8), true, ((mkRat (37901) 100000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [23, 324, 32], ⟨areaIndex (3, 5, 7), true, ((mkRat (348249) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [24, 21, 331], ⟨areaIndex (3, 6, 8), true, ((mkRat (144211) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [329, 328, 29], ⟨areaIndex (4, 5, 7), true, ((mkRat (405953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [35, 339, 3, 323, 35], ⟨areaIndex (0, 3, 5), false, ((mkRat (62759) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [35, 13, 334, 316, 6, 16], ⟨areaIndex (4, 6, 9), true, ((mkRat (94581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [37, 343, 10, 316, 37], ⟨areaIndex (0, 3, 6), false, ((mkRat (564071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [37, 343, 10, 316, 8, 18], ⟨areaIndex (5, 6, 8), true, ((mkRat (12079) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 24, 338, 54, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (31411) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [336, 329, 7, 3, 0, 316], ⟨areaIndex (0, 3, 5), true, ((mkRat (199747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 7, false⟩, [336, 329, 7, 3, 5, 330], ⟨areaIndex (0, 5, 7), true, ((mkRat (71051) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [336, 329, 7, 3, 347, 13], ⟨areaIndex (3, 5, 6), false, ((mkRat (183167) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [46, 31, 346, 329, 0, 350, 54], ⟨areaIndex (0, 3, 6), true, ((mkRat (15887) 50000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [47, 326, 348, 29, 342, 18], ⟨areaIndex (3, 5, 6), true, ((mkRat (43781) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [47, 326, 348, 29, 44, 22], ⟨areaIndex (3, 6, 8), false, ((mkRat (498139) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [35, 350, 3], ⟨areaIndex (3, 4, 5), false, ((mkRat (348201) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [13, 354, 329], ⟨areaIndex (3, 4, 5), true, ((mkRat (394091) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [329, 346, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (78387) 250000))⟩⟩,
    ⟨.relation (.fan (5, 8, 9) 6), [348, 31, 331], ⟨areaIndex (5, 8, 9), true, ((mkRat (146027) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [24, 354, 18, 21, 355], ⟨areaIndex (3, 5, 9), true, ((mkRat (8113) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [357, 8, 18, 3, 345], ⟨areaIndex (4, 5, 8), true, ((mkRat (201549) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [19, 348, 343, 29, 352], ⟨areaIndex (6, 7, 8), true, ((mkRat (29363) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [16, 338, 24, 6, 349], ⟨areaIndex (4, 8, 9), true, ((mkRat (193173) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [13, 337, 19, 335, 340, 10, 37], ⟨areaIndex (4, 6, 7), true, ((mkRat (93577) 500000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [29, 335, 364, 8, 344, 10, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (126103) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [7, 340, 29, 0, 351, 13, 356], ⟨areaIndex (0, 6, 7), true, ((mkRat (183679) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [348, 16, 359, 13, 31, 341, 356], ⟨areaIndex (6, 8, 9), true, ((mkRat (2563) 25000))⟩⟩,
    ⟨.relation (.six 3 8 4 5 7 9), [344, 24, 32, 341, 358, 22, 44], ⟨areaIndex (4, 7, 9), true, ((mkRat (26299) 200000))⟩⟩,
    ⟨.relation (.six 5 7 0 4 6 9), [334, 32, 346, 351, 6, 29, 45], ⟨areaIndex (0, 6, 9), true, ((mkRat (77279) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [365, 3, 7], ⟨areaIndex (0, 4, 6), true, ((mkRat (312103) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [361, 3, 8], ⟨areaIndex (0, 4, 8), true, ((mkRat (387549) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [364, 39, 366], ⟨areaIndex (0, 4, 6), false, ((mkRat (114809) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [366, 10, 362], ⟨areaIndex (0, 7, 8), true, ((mkRat (211747) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [10, 369, 367], ⟨areaIndex (0, 8, 9), true, ((mkRat (175039) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [16, 23, 368], ⟨areaIndex (3, 4, 7), true, ((mkRat (63499) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [16, 24, 363], ⟨areaIndex (3, 4, 8), true, ((mkRat (379173) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [23, 360, 32], ⟨areaIndex (3, 5, 7), true, ((mkRat (17413) 50000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [24, 21, 367], ⟨areaIndex (3, 6, 8), true, ((mkRat (7213) 25000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [365, 364, 29], ⟨areaIndex (4, 5, 7), true, ((mkRat (406257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [35, 13, 370, 353, 6, 16], ⟨areaIndex (4, 6, 9), true, ((mkRat (47297) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [37, 378, 10, 353, 8, 18], ⟨areaIndex (5, 6, 8), true, ((mkRat (48321) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 24, 374, 54, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (100483) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [372, 365, 7, 3, 0, 353], ⟨areaIndex (0, 3, 5), true, ((mkRat (199871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 7, false⟩, [372, 365, 7, 3, 5, 366], ⟨areaIndex (0, 5, 7), true, ((mkRat (142191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [46, 31, 380, 365, 0, 383, 54], ⟨areaIndex (0, 3, 6), true, ((mkRat (158911) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [47, 362, 381, 29, 377, 18], ⟨areaIndex (3, 5, 6), true, ((mkRat (43783) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [35, 383, 3], ⟨areaIndex (3, 4, 5), false, ((mkRat (348139) 500000))⟩⟩,
    ⟨.relation (.fan (5, 8, 9) 6), [381, 31, 367], ⟨areaIndex (5, 8, 9), true, ((mkRat (146081) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [0, 7, 385, 3, 372], ⟨areaIndex (0, 3, 5), true, ((mkRat (49971) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [16, 374, 24, 6, 382], ⟨areaIndex (4, 8, 9), true, ((mkRat (38653) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [13, 373, 19, 371, 375, 10, 37], ⟨areaIndex (4, 6, 7), true, ((mkRat (46811) 250000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [29, 371, 391, 8, 379, 10, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (63087) 500000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [381, 16, 388, 13, 31, 376, 387], ⟨areaIndex (6, 8, 9), true, ((mkRat (6411) 62500))⟩⟩,
    ⟨.relation (.six 5 7 0 4 6 9), [370, 32, 380, 384, 6, 29, 45], ⟨areaIndex (0, 6, 9), true, ((mkRat (154591) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [392, 3, 7], ⟨areaIndex (0, 4, 6), true, ((mkRat (156087) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [10, 394, 393], ⟨areaIndex (0, 8, 9), true, ((mkRat (350167) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [13, 386, 392], ⟨areaIndex (3, 4, 5), true, ((mkRat (197153) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [16, 24, 390], ⟨areaIndex (3, 4, 8), true, ((mkRat (75853) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [24, 21, 393], ⟨areaIndex (3, 6, 8), true, ((mkRat (4509) 15625))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [392, 391, 29], ⟨areaIndex (4, 5, 7), true, ((mkRat (203209) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [35, 397, 3, 389, 35], ⟨areaIndex (0, 3, 5), false, ((mkRat (501843) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [37, 399, 10, 385, 37], ⟨areaIndex (0, 3, 6), false, ((mkRat (563917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 24, 396, 54, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (251163) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 5 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 398 (3, 4, 8) false, [((mkRat (-275853) 200000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 19 (3, 6, 7) false, [((mkRat (-279) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 29 (5, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [4, 9]), (1, [5, 6]), (-1, [5, 8]), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 401 (0, 3, 5) true, [((mkRat (501843) 1000000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 402 (0, 3, 6) true, [((mkRat (563917) 1000000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 403 (0, 3, 9) true, [((mkRat (251163) 500000), []), (1, [2, 12]), (-1, [13])]⟩,
    ⟨.endpoint 395 (0, 4, 6) false, [((mkRat (-156087) 500000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 399 (3, 6, 8) false, [((mkRat (-4509) 15625), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 400 (4, 5, 7) true, [((mkRat (-203209) 500000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩],
    [⟨0, 8, true, ((mkRat (374561) 500000))⟩,
    ⟨1, 10, true, ((mkRat (105507) 200000))⟩,
    ⟨2, 9, true, ((mkRat (529207) 1000000))⟩,
    ⟨3, 7, true, ((mkRat (394813) 1000000))⟩,
    ⟨4, 5, false, ((mkRat (546321) 1000000))⟩,
    ⟨5, 7, false, ((mkRat (700153) 1000000))⟩,
    ⟨6, 13, false, ((mkRat (171543) 250000))⟩,
    ⟨7, 6, true, ((mkRat (353301) 1000000))⟩,
    ⟨8, 6, false, ((mkRat (319493) 500000))⟩,
    ⟨9, 5, false, ((mkRat (1703) 3125))⟩,
    ⟨2, 9, true, ((mkRat (53559) 100000))⟩,
    ⟨3, 7, true, ((mkRat (79941) 200000))⟩,
    ⟨5, 7, false, ((mkRat (699863) 1000000))⟩,
    ⟨7, 6, true, ((mkRat (35381) 100000))⟩,
    ⟨8, 6, false, ((mkRat (159583) 250000))⟩,
    ⟨9, 5, false, ((mkRat (21787) 40000))⟩,
    ⟨0, 8, true, ((mkRat (749791) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (53593) 100000))⟩,
    ⟨3, 7, true, ((mkRat (399967) 1000000))⟩,
    ⟨5, 7, false, ((mkRat (174931) 250000))⟩,
    ⟨7, 6, true, ((mkRat (176919) 500000))⟩,
    ⟨8, 6, false, ((mkRat (638297) 1000000))⟩],
    [((mkRat (222427) 500000), (mkRat (892759) 1000000)), ((mkRat (54641) 125000), (mkRat (892759) 1000000)), ((mkRat (104169) 1000000), (mkRat (13297) 62500)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (58247) 500000), (mkRat (209057) 1000000)), ((mkRat (22559) 100000), (mkRat (21787) 40000)), ((mkRat (176919) 500000), (mkRat (638297) 1000000)), ((mkRat (399967) 1000000), (mkRat (174931) 250000)), ((mkRat (749791) 1000000), 1), ((mkRat (53593) 100000), (mkRat (880153) 1000000)), ((mkRat (105507) 200000), (mkRat (880157) 1000000)), ((mkRat (181229) 200000), 1), ((mkRat (364909) 500000), (mkRat (864131) 1000000)), ((mkRat (85963) 250000), (mkRat (171543) 250000))]⟩⟩

def bittt_node_rmmppmmmmpStage0Input : Box := [((mkRat (222343) 500000), (mkRat (446389) 500000)), ((mkRat (273) 625), (mkRat (446389) 500000)), ((mkRat (104151) 1000000), (mkRat (53197) 250000)), ((mkRat (104151) 1000000), (mkRat (394983) 1000000)), ((mkRat (58233) 500000), (mkRat (209077) 1000000)), ((mkRat (225543) 1000000), (mkRat (59971) 100000)), ((mkRat (79719) 250000), (mkRat (640471) 1000000)), ((mkRat (3063) 8000), (mkRat (376919) 500000)), ((mkRat (149489) 200000), 1), ((mkRat (256849) 500000), (mkRat (176033) 200000)), ((mkRat (467351) 1000000), (mkRat (880157) 1000000)), ((mkRat (453049) 500000), 1), ((mkRat (145961) 200000), (mkRat (864131) 1000000)), ((mkRat (85947) 250000), (mkRat (749081) 1000000))]

def bittt_node_rmmppmmmmpStage0Facts0 : List SFact := (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmmppmmmmpStage0SignData1 : List SignStep := (bittt_node_rmmppmmmmpStage0.signs.drop 0).take 8
def bittt_node_rmmppmmmmpStage0Facts1 : List SFact := bittt_node_rmmppmmmmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpStage0Facts0
theorem bittt_node_rmmppmmmmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts0 bittt_node_rmmppmmmmpStage0SignData1 = some bittt_node_rmmppmmmmpStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppmmmmpStage0SignData2 : List SignStep := (bittt_node_rmmppmmmmpStage0.signs.drop 8).take 8
def bittt_node_rmmppmmmmpStage0Facts2 : List SFact := bittt_node_rmmppmmmmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpStage0Facts1
theorem bittt_node_rmmppmmmmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts1 bittt_node_rmmppmmmmpStage0SignData2 = some bittt_node_rmmppmmmmpStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppmmmmpStage0SignData3 : List SignStep := (bittt_node_rmmppmmmmpStage0.signs.drop 16).take 8
def bittt_node_rmmppmmmmpStage0Facts3 : List SFact := bittt_node_rmmppmmmmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpStage0Facts2
theorem bittt_node_rmmppmmmmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts2 bittt_node_rmmppmmmmpStage0SignData3 = some bittt_node_rmmppmmmmpStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppmmmmpStage0SignData4 : List SignStep := (bittt_node_rmmppmmmmpStage0.signs.drop 24).take 8
def bittt_node_rmmppmmmmpStage0Facts4 : List SFact := bittt_node_rmmppmmmmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpStage0Facts3
theorem bittt_node_rmmppmmmmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts3 bittt_node_rmmppmmmmpStage0SignData4 = some bittt_node_rmmppmmmmpStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppmmmmpStage0SignData5 : List SignStep := (bittt_node_rmmppmmmmpStage0.signs.drop 32).take 8
def bittt_node_rmmppmmmmpStage0Facts5 : List SFact := bittt_node_rmmppmmmmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpStage0Facts4
theorem bittt_node_rmmppmmmmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts4 bittt_node_rmmppmmmmpStage0SignData5 = some bittt_node_rmmppmmmmpStage0Facts5 := by
  decide +kernel

def bittt_node_rmmppmmmmpStage0SignData6 : List SignStep := (bittt_node_rmmppmmmmpStage0.signs.drop 40).take 1
def bittt_node_rmmppmmmmpStage0Facts6 : List SFact := bittt_node_rmmppmmmmpStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpStage0Facts5
theorem bittt_node_rmmppmmmmpStage0Signs6_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts5 bittt_node_rmmppmmmmpStage0SignData6 = some bittt_node_rmmppmmmmpStage0Facts6 := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts0 bittt_node_rmmppmmmmpStage0.signs = some bittt_node_rmmppmmmmpStage0Facts6 := by
  let chunks := bittt_node_rmmppmmmmpStage0SignData1 ++ (bittt_node_rmmppmmmmpStage0SignData2 ++ (bittt_node_rmmppmmmmpStage0SignData3 ++ (bittt_node_rmmppmmmmpStage0SignData4 ++ (bittt_node_rmmppmmmmpStage0SignData5 ++ (bittt_node_rmmppmmmmpStage0SignData6)))))
  have hSteps : chunks = bittt_node_rmmppmmmmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts0 steps = some bittt_node_rmmppmmmmpStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rmmppmmmmpStage0Signs1_checked (replaySigns_compose bittt_node_rmmppmmmmpStage0Signs2_checked (replaySigns_compose bittt_node_rmmppmmmmpStage0Signs3_checked (replaySigns_compose bittt_node_rmmppmmmmpStage0Signs4_checked (replaySigns_compose bittt_node_rmmppmmmmpStage0Signs5_checked (bittt_node_rmmppmmmmpStage0Signs6_checked))))))

theorem bittt_node_rmmppmmmmpStage0Seeds0_checked :
    (listSlice bittt_node_rmmppmmmmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Seeds1_checked :
    (listSlice bittt_node_rmmppmmmmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Seeds2_checked :
    (listSlice bittt_node_rmmppmmmmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Seeds3_checked :
    (listSlice bittt_node_rmmppmmmmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Seeds4_checked :
    (listSlice bittt_node_rmmppmmmmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Seeds5_checked :
    (listSlice bittt_node_rmmppmmmmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Seeds6_checked :
    (listSlice bittt_node_rmmppmmmmpStage0.area.seeds (48,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Seeds_checked : bittt_node_rmmppmmmmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmmmpStage0Seeds0_checked, bittt_node_rmmppmmmmpStage0Seeds1_checked, bittt_node_rmmppmmmmpStage0Seeds2_checked, bittt_node_rmmppmmmmpStage0Seeds3_checked, bittt_node_rmmppmmmmpStage0Seeds4_checked, bittt_node_rmmppmmmmpStage0Seeds5_checked, bittt_node_rmmppmmmmpStage0Seeds6_checked]

def bittt_node_rmmppmmmmpStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (228988089349) 250000000000))⟩,
    ⟨35, true, ((mkRat (45263480831) 250000000000))⟩,
    ⟨38, true, ((mkRat (179702788071) 250000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (279) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (989152569199) 1000000000000))⟩,
    ⟨35, false, ((mkRat (293789974817) 500000000000))⟩,
    ⟨38, false, ((mkRat (951324925999) 1000000000000))⟩,
    ⟨46, false, ((mkRat (4804753487) 8000000000))⟩,
    ⟨48, false, ((mkRat (392892993601) 500000000000))⟩,
    ⟨49, false, ((mkRat (207081284003) 250000000000))⟩,
    ⟨78, false, ((mkRat (379961363001) 500000000000))⟩,
    ⟨348, false, ((mkRat (347592099547) 500000000000))⟩,
    ⟨358, false, ((mkRat (77696506891) 100000000000))⟩,
    ⟨457, false, ((mkRat (86540095121) 125000000000))⟩,
    ⟨459, false, ((mkRat (4683854107) 8000000000))⟩,
    ⟨578, false, ((mkRat (583149823863) 1000000000000))⟩,
    ⟨345, false, ((mkRat (715099) 1000000))⟩,
    ⟨36, false, ((mkRat (23173) 40000))⟩,
    ⟨39, false, ((mkRat (23173) 40000))⟩,
    ⟨356, false, ((mkRat (202483) 500000))⟩,
    ⟨35, true, ((mkRat (96739) 500000))⟩,
    ⟨57, true, ((mkRat (15233) 125000))⟩,
    ⟨39, true, ((mkRat (109347) 500000))⟩,
    ⟨359, true, ((mkRat (26033) 200000))⟩,
    ⟨458, true, ((mkRat (77001) 500000))⟩,
    ⟨467, true, ((mkRat (74647) 500000))⟩,
    ⟨678, true, ((mkRat (8009) 62500))⟩,
    ⟨568, true, ((mkRat (47559) 500000))⟩,
    ⟨489, true, ((mkRat (156197) 1000000))⟩,
    ⟨356, true, ((mkRat (156257) 1000000))⟩,
    ⟨67, true, ((mkRat (85627) 500000))⟩,
    ⟨479, true, ((mkRat (20037) 200000))⟩,
    ⟨69, true, ((mkRat (147073) 1000000))⟩,
    ⟨345, false, ((mkRat (28107) 40000))⟩,
    ⟨89, false, ((mkRat (639631) 1000000))⟩,
    ⟨48, true, ((mkRat (170001) 500000))⟩,
    ⟨46, false, ((mkRat (588253) 1000000))⟩,
    ⟨89, true, ((mkRat (333073) 1000000))⟩,
    ⟨345, true, ((mkRat (342257) 1000000))⟩,
    ⟨347, true, ((mkRat (57237) 200000))⟩,
    ⟨348, true, ((mkRat (342197) 1000000))⟩,
    ⟨368, false, ((mkRat (525591) 1000000))⟩,
    ⟨357, true, ((mkRat (63233) 200000))⟩,
    ⟨457, true, ((mkRat (167647) 500000))⟩,
    ⟨578, true, ((mkRat (158131) 500000))⟩,
    ⟨589, true, ((mkRat (140559) 500000))⟩,
    ⟨35, false, ((mkRat (69237) 125000))⟩,
    ⟨39, false, ((mkRat (131313) 250000))⟩,
    ⟨356, false, ((mkRat (190723) 500000))⟩,
    ⟨359, true, ((mkRat (150447) 1000000))⟩,
    ⟨36, true, ((mkRat (312243) 1000000))⟩,
    ⟨678, true, ((mkRat (128463) 1000000))⟩,
    ⟨356, true, ((mkRat (20281) 125000))⟩,
    ⟨368, false, ((mkRat (127789) 250000))⟩,
    ⟨46, false, ((mkRat (58391) 100000))⟩,
    ⟨78, true, ((mkRat (392717) 1000000))⟩,
    ⟨345, true, ((mkRat (43531) 125000))⟩,
    ⟨357, true, ((mkRat (336447) 1000000))⟩,
    ⟨35, true, ((mkRat (6113) 31250))⟩,
    ⟨57, true, ((mkRat (137809) 1000000))⟩,
    ⟨59, true, ((mkRat (66979) 500000))⟩,
    ⟨359, true, ((mkRat (77893) 500000))⟩,
    ⟨458, true, ((mkRat (34999) 200000))⟩,
    ⟨356, true, ((mkRat (41389) 250000))⟩,
    ⟨678, true, ((mkRat (68797) 500000))⟩,
    ⟨489, true, ((mkRat (181851) 1000000))⟩,
    ⟨467, true, ((mkRat (83041) 500000))⟩,
    ⟨456, true, ((mkRat (51761) 500000))⟩,
    ⟨67, true, ((mkRat (177343) 1000000))⟩,
    ⟨69, true, ((mkRat (30253) 200000))⟩,
    ⟨689, true, ((mkRat (19017) 200000))⟩,
    ⟨479, true, ((mkRat (14311) 125000))⟩,
    ⟨345, false, ((mkRat (700537) 1000000))⟩,
    ⟨48, true, ((mkRat (72199) 200000))⟩,
    ⟨78, true, ((mkRat (407937) 1000000))⟩,
    ⟨89, true, ((mkRat (6787) 20000))⟩,
    ⟨345, true, ((mkRat (181039) 500000))⟩,
    ⟨347, true, ((mkRat (37561) 125000))⟩,
    ⟨348, true, ((mkRat (367851) 1000000))⟩,
    ⟨357, true, ((mkRat (170893) 500000))⟩,
    ⟨368, true, ((mkRat (56217) 200000))⟩,
    ⟨457, true, ((mkRat (90651) 250000))⟩,
    ⟨459, true, ((mkRat (144761) 500000))⟩,
    ⟨35, false, ((mkRat (21363) 40000))⟩,
    ⟨36, false, ((mkRat (14431) 25000))⟩,
    ⟨568, true, ((mkRat (47661) 500000))⟩,
    ⟨39, false, ((mkRat (20759) 40000))⟩,
    ⟨356, false, ((mkRat (378553) 1000000))⟩,
    ⟨359, true, ((mkRat (39097) 250000))⟩,
    ⟨36, true, ((mkRat (314117) 1000000))⟩,
    ⟨356, true, ((mkRat (83273) 500000))⟩,
    ⟨368, false, ((mkRat (510851) 1000000))⟩,
    ⟨46, false, ((mkRat (145509) 250000))⟩,
    ⟨345, true, ((mkRat (90767) 250000))⟩,
    ⟨357, true, ((mkRat (85597) 250000))⟩,
    ⟨589, true, ((mkRat (283407) 1000000))⟩,
    ⟨35, true, ((mkRat (39309) 200000))⟩,
    ⟨57, true, ((mkRat (69613) 500000))⟩,
    ⟨59, true, ((mkRat (135059) 1000000))⟩,
    ⟨359, true, ((mkRat (156661) 1000000))⟩,
    ⟨458, true, ((mkRat (18407) 100000))⟩,
    ⟨356, true, ((mkRat (33329) 200000))⟩,
    ⟨678, true, ((mkRat (34827) 250000))⟩,
    ⟨489, true, ((mkRat (7407) 40000))⟩,
    ⟨467, true, ((mkRat (1401) 8000))⟩,
    ⟨456, true, ((mkRat (54993) 500000))⟩,
    ⟨67, true, ((mkRat (179971) 1000000))⟩,
    ⟨69, true, ((mkRat (151873) 1000000))⟩,
    ⟨689, true, ((mkRat (12389) 125000))⟩,
    ⟨479, true, ((mkRat (122087) 1000000))⟩,
    ⟨345, false, ((mkRat (87451) 125000))⟩,
    ⟨46, true, ((mkRat (147993) 500000))⟩,
    ⟨48, true, ((mkRat (37007) 100000))⟩,
    ⟨78, true, ((mkRat (412279) 1000000))⟩,
    ⟨89, true, ((mkRat (68797) 200000))⟩,
    ⟨345, true, ((mkRat (369631) 1000000))⟩,
    ⟨347, true, ((mkRat (308087) 1000000))⟩,
    ⟨348, true, ((mkRat (14847) 40000))⟩,
    ⟨357, true, ((mkRat (342661) 1000000))⟩,
    ⟨368, true, ((mkRat (35639) 125000))⟩,
    ⟨457, true, ((mkRat (378111) 1000000))⟩,
    ⟨35, false, ((mkRat (263261) 500000))⟩,
    ⟨469, true, ((mkRat (46539) 500000))⟩,
    ⟨36, false, ((mkRat (573213) 1000000))⟩,
    ⟨568, true, ((mkRat (23929) 250000))⟩,
    ⟨39, false, ((mkRat (25717) 50000))⟩,
    ⟨356, false, ((mkRat (375173) 1000000))⟩,
    ⟨359, true, ((mkRat (156679) 1000000))⟩,
    ⟨36, true, ((mkRat (314979) 1000000))⟩,
    ⟨356, true, ((mkRat (166921) 1000000))⟩,
    ⟨368, false, ((mkRat (510263) 1000000))⟩,
    ⟨46, false, ((mkRat (290587) 500000))⟩,
    ⟨345, true, ((mkRat (369907) 1000000))⟩,
    ⟨357, true, ((mkRat (342679) 1000000))⟩,
    ⟨459, true, ((mkRat (4626) 15625))⟩,
    ⟨589, true, ((mkRat (71957) 250000))⟩,
    ⟨35, true, ((mkRat (98487) 500000))⟩,
    ⟨57, true, ((mkRat (139853) 1000000))⟩,
    ⟨59, true, ((mkRat (135357) 1000000))⟩,
    ⟨359, true, ((mkRat (15691) 100000))⟩,
    ⟨458, true, ((mkRat (93959) 500000))⟩,
    ⟨356, true, ((mkRat (41731) 250000))⟩,
    ⟨678, true, ((mkRat (28371) 200000))⟩,
    ⟨489, true, ((mkRat (93841) 500000))⟩,
    ⟨467, true, ((mkRat (89477) 500000))⟩,
    ⟨456, true, ((mkRat (113463) 1000000))⟩,
    ⟨67, true, ((mkRat (22663) 125000))⟩,
    ⟨69, true, ((mkRat (76057) 500000))⟩,
    ⟨689, true, ((mkRat (4013) 40000))⟩,
    ⟨479, true, ((mkRat (31281) 250000))⟩,
    ⟨345, false, ((mkRat (699179) 1000000))⟩,
    ⟨46, true, ((mkRat (299463) 1000000))⟩,
    ⟨48, true, ((mkRat (186959) 500000))⟩,
    ⟨78, true, ((mkRat (416159) 1000000))⟩,
    ⟨89, true, ((mkRat (345439) 1000000))⟩,
    ⟨345, true, ((mkRat (373387) 1000000))⟩,
    ⟨347, true, ((mkRat (77781) 250000))⟩,
    ⟨348, true, ((mkRat (186841) 500000))⟩,
    ⟨357, true, ((mkRat (34291) 100000))⟩,
    ⟨368, true, ((mkRat (11453) 40000))⟩,
    ⟨457, true, ((mkRat (385417) 1000000))⟩,
    ⟨35, false, ((mkRat (261383) 500000))⟩,
    ⟨469, true, ((mkRat (18681) 200000))⟩,
    ⟨36, false, ((mkRat (143) 250))⟩,
    ⟨568, true, ((mkRat (19167) 200000))⟩,
    ⟨39, false, ((mkRat (256443) 500000))⟩,
    ⟨356, false, ((mkRat (74811) 200000))⟩,
    ⟨36, true, ((mkRat (78847) 250000))⟩,
    ⟨356, true, ((mkRat (20879) 125000))⟩,
    ⟨368, false, ((mkRat (255043) 500000))⟩,
    ⟨46, false, ((mkRat (116153) 200000))⟩,
    ⟨345, true, ((mkRat (74699) 200000))⟩,
    ⟨459, true, ((mkRat (74967) 250000))⟩,
    ⟨589, true, ((mkRat (7229) 25000))⟩,
    ⟨35, true, ((mkRat (98589) 500000))⟩,
    ⟨57, true, ((mkRat (28033) 200000))⟩,
    ⟨359, true, ((mkRat (31397) 200000))⟩,
    ⟨458, true, ((mkRat (189907) 1000000))⟩,
    ⟨678, true, ((mkRat (142669) 1000000))⟩,
    ⟨489, true, ((mkRat (94239) 500000))⟩,
    ⟨467, true, ((mkRat (90379) 500000))⟩,
    ⟨456, true, ((mkRat (115049) 1000000))⟩,
    ⟨67, true, ((mkRat (181861) 1000000))⟩,
    ⟨689, true, ((mkRat (50457) 500000))⟩,
    ⟨479, true, ((mkRat (63377) 500000))⟩,
    ⟨69, true, ((mkRat (152363) 1000000))⟩,
    ⟨345, false, ((mkRat (27959) 40000))⟩,
    ⟨46, true, ((mkRat (301049) 1000000))⟩,
    ⟨48, true, ((mkRat (375907) 1000000))⟩,
    ⟨78, true, ((mkRat (41753) 100000))⟩,
    ⟨89, true, ((mkRat (346277) 1000000))⟩,
    ⟨345, true, ((mkRat (375081) 1000000))⟩,
    ⟨347, true, ((mkRat (156377) 500000))⟩,
    ⟨348, true, ((mkRat (187239) 500000))⟩,
    ⟨357, true, ((mkRat (68597) 200000))⟩,
    ⟨368, true, ((mkRat (143457) 500000))⟩,
    ⟨457, true, ((mkRat (388807) 1000000))⟩,
    ⟨35, false, ((mkRat (32567) 62500))⟩,
    ⟨469, true, ((mkRat (46777) 500000))⟩,
    ⟨36, false, ((mkRat (571411) 1000000))⟩,
    ⟨568, true, ((mkRat (23973) 250000))⟩,
    ⟨39, false, ((mkRat (32003) 62500))⟩,
    ⟨356, false, ((mkRat (74703) 200000))⟩,
    ⟨36, true, ((mkRat (157789) 500000))⟩,
    ⟨356, true, ((mkRat (83539) 500000))⟩,
    ⟨368, false, ((mkRat (510001) 1000000))⟩,
    ⟨46, false, ((mkRat (23223) 40000))⟩,
    ⟨345, true, ((mkRat (375127) 1000000))⟩,
    ⟨459, true, ((mkRat (301603) 1000000))⟩,
    ⟨589, true, ((mkRat (144903) 500000))⟩,
    ⟨35, true, ((mkRat (197273) 1000000))⟩,
    ⟨57, true, ((mkRat (1403) 10000))⟩,
    ⟨359, true, ((mkRat (157019) 1000000))⟩,
    ⟨458, true, ((mkRat (38163) 200000))⟩,
    ⟨678, true, ((mkRat (17883) 125000))⟩,
    ⟨489, true, ((mkRat (94469) 500000))⟩,
    ⟨467, true, ((mkRat (36327) 200000))⟩,
    ⟨456, true, ((mkRat (23163) 200000))⟩,
    ⟨67, true, ((mkRat (45537) 250000))⟩,
    ⟨689, true, ((mkRat (50571) 500000))⟩,
    ⟨479, true, ((mkRat (127463) 1000000))⟩,
    ⟨69, true, ((mkRat (9539) 62500))⟩,
    ⟨345, false, ((mkRat (2184) 3125))⟩,
    ⟨46, true, ((mkRat (60363) 200000))⟩,
    ⟨48, true, ((mkRat (75363) 200000))⟩,
    ⟨78, true, ((mkRat (104553) 250000))⟩,
    ⟨89, true, ((mkRat (173383) 500000))⟩,
    ⟨345, true, ((mkRat (375893) 1000000))⟩,
    ⟨347, true, ((mkRat (313463) 1000000))⟩,
    ⟨348, true, ((mkRat (187469) 500000))⟩,
    ⟨357, true, ((mkRat (343019) 1000000))⟩,
    ⟨368, true, ((mkRat (143571) 500000))⟩,
    ⟨457, true, ((mkRat (7809) 20000))⟩,
    ⟨35, false, ((mkRat (26013) 50000))⟩,
    ⟨469, true, ((mkRat (46813) 500000))⟩,
    ⟨36, false, ((mkRat (571183) 1000000))⟩,
    ⟨568, true, ((mkRat (47957) 500000))⟩,
    ⟨39, false, ((mkRat (511559) 1000000))⟩,
    ⟨356, false, ((mkRat (74659) 200000))⟩,
    ⟨36, true, ((mkRat (315667) 1000000))⟩,
    ⟨356, true, ((mkRat (20887) 125000))⟩,
    ⟨368, false, ((mkRat (31873) 62500))⟩,
    ⟨46, false, ((mkRat (290243) 500000))⟩,
    ⟨345, true, ((mkRat (375911) 1000000))⟩,
    ⟨459, true, ((mkRat (302441) 1000000))⟩,
    ⟨589, true, ((mkRat (36257) 125000))⟩,
    ⟨35, true, ((mkRat (98659) 500000))⟩,
    ⟨57, true, ((mkRat (8773) 62500))⟩,
    ⟨359, true, ((mkRat (157033) 1000000))⟩,
    ⟨458, true, ((mkRat (191253) 1000000))⟩,
    ⟨678, true, ((mkRat (71611) 500000))⟩,
    ⟨489, true, ((mkRat (23651) 125000))⟩,
    ⟨467, true, ((mkRat (182037) 1000000))⟩,
    ⟨456, true, ((mkRat (7261) 62500))⟩,
    ⟨67, true, ((mkRat (182277) 1000000))⟩,
    ⟨689, true, ((mkRat (50627) 500000))⟩,
    ⟨479, true, ((mkRat (25563) 200000))⟩,
    ⟨69, true, ((mkRat (152751) 1000000))⟩,
    ⟨345, false, ((mkRat (139767) 200000))⟩,
    ⟨46, true, ((mkRat (9443) 31250))⟩,
    ⟨48, true, ((mkRat (377253) 1000000))⟩,
    ⟨78, true, ((mkRat (418499) 1000000))⟩,
    ⟨89, true, ((mkRat (69401) 200000))⟩,
    ⟨345, true, ((mkRat (23517) 62500))⟩,
    ⟨347, true, ((mkRat (62763) 200000))⟩,
    ⟨348, true, ((mkRat (46901) 125000))⟩,
    ⟨357, true, ((mkRat (343033) 1000000))⟩,
    ⟨368, true, ((mkRat (143627) 500000))⟩,
    ⟨457, true, ((mkRat (391213) 1000000))⟩,
    ⟨35, false, ((mkRat (519881) 1000000))⟩,
    ⟨469, true, ((mkRat (4683) 50000))⟩,
    ⟨36, false, ((mkRat (571071) 1000000))⟩,
    ⟨568, true, ((mkRat (3837) 40000))⟩,
    ⟨39, false, ((mkRat (12783) 25000))⟩,
    ⟨356, false, ((mkRat (373189) 1000000))⟩,
    ⟨36, true, ((mkRat (31571) 100000))⟩,
    ⟨356, true, ((mkRat (33421) 200000))⟩,
    ⟨368, false, ((mkRat (7968) 15625))⟩,
    ⟨46, false, ((mkRat (580443) 1000000))⟩,
    ⟨345, true, ((mkRat (376281) 1000000))⟩,
    ⟨459, true, ((mkRat (75709) 250000))⟩,
    ⟨589, true, ((mkRat (290179) 1000000))⟩,
    ⟨35, true, ((mkRat (197339) 1000000))⟩,
    ⟨57, true, ((mkRat (140399) 1000000))⟩,
    ⟨359, true, ((mkRat (157039) 1000000))⟩,
    ⟨458, true, ((mkRat (191459) 1000000))⟩,
    ⟨678, true, ((mkRat (143299) 1000000))⟩,
    ⟨489, true, ((mkRat (9467) 50000))⟩,
    ⟨467, true, ((mkRat (45557) 250000))⟩,
    ⟨456, true, ((mkRat (58173) 500000))⟩,
    ⟨67, true, ((mkRat (182339) 1000000))⟩,
    ⟨689, true, ((mkRat (50657) 500000))⟩,
    ⟨479, true, ((mkRat (63993) 500000))⟩,
    ⟨69, true, ((mkRat (15281) 100000))⟩,
    ⟨345, false, ((mkRat (349407) 500000))⟩,
    ⟨46, true, ((mkRat (151173) 500000))⟩,
    ⟨48, true, ((mkRat (377459) 1000000))⟩,
    ⟨78, true, ((mkRat (209319) 500000))⟩,
    ⟨89, true, ((mkRat (86781) 250000))⟩,
    ⟨345, true, ((mkRat (376451) 1000000))⟩,
    ⟨347, true, ((mkRat (156993) 500000))⟩,
    ⟨348, true, ((mkRat (18767) 50000))⟩,
    ⟨357, true, ((mkRat (343039) 1000000))⟩,
    ⟨368, true, ((mkRat (143657) 500000))⟩,
    ⟨457, true, ((mkRat (195787) 500000))⟩,
    ⟨35, false, ((mkRat (259851) 500000))⟩,
    ⟨469, true, ((mkRat (23419) 250000))⟩,
    ⟨36, false, ((mkRat (571011) 1000000))⟩,
    ⟨568, true, ((mkRat (95931) 1000000))⟩,
    ⟨39, false, ((mkRat (511201) 1000000))⟩,
    ⟨356, false, ((mkRat (373133) 1000000))⟩,
    ⟨36, true, ((mkRat (315729) 1000000))⟩,
    ⟨356, true, ((mkRat (167109) 1000000))⟩,
    ⟨368, false, ((mkRat (509943) 1000000))⟩,
    ⟨46, false, ((mkRat (72553) 125000))⟩,
    ⟨345, true, ((mkRat (75291) 200000))⟩,
    ⟨459, true, ((mkRat (151511) 500000))⟩,
    ⟨589, true, ((mkRat (58049) 200000))⟩,
    ⟨35, true, ((mkRat (197349) 1000000))⟩,
    ⟨57, true, ((mkRat (140413) 1000000))⟩,
    ⟨359, true, ((mkRat (157043) 1000000))⟩,
    ⟨458, true, ((mkRat (47889) 250000))⟩,
    ⟨678, true, ((mkRat (7167) 50000))⟩,
    ⟨489, true, ((mkRat (37881) 200000))⟩,
    ⟨467, true, ((mkRat (182319) 1000000))⟩,
    ⟨456, true, ((mkRat (116427) 1000000))⟩,
    ⟨67, true, ((mkRat (182369) 1000000))⟩,
    ⟨689, true, ((mkRat (3167) 31250))⟩,
    ⟨479, true, ((mkRat (128067) 1000000))⟩,
    ⟨69, true, ((mkRat (76419) 500000))⟩,
    ⟨345, false, ((mkRat (174701) 250000))⟩,
    ⟨46, true, ((mkRat (302427) 1000000))⟩,
    ⟨48, true, ((mkRat (94389) 250000))⟩,
    ⟨78, true, ((mkRat (418709) 1000000))⟩,
    ⟨89, true, ((mkRat (173591) 500000))⟩,
    ⟨345, true, ((mkRat (47067) 125000))⟩,
    ⟨347, true, ((mkRat (314067) 1000000))⟩,
    ⟨348, true, ((mkRat (75081) 200000))⟩,
    ⟨357, true, ((mkRat (343043) 1000000))⟩,
    ⟨368, true, ((mkRat (17959) 62500))⟩,
    ⟨457, true, ((mkRat (195873) 500000))⟩,
    ⟨35, false, ((mkRat (519617) 1000000))⟩,
    ⟨469, true, ((mkRat (93683) 1000000))⟩,
    ⟨568, true, ((mkRat (47967) 500000))⟩,
    ⟨39, false, ((mkRat (511143) 1000000))⟩,
    ⟨36, true, ((mkRat (315739) 1000000))⟩,
    ⟨356, true, ((mkRat (20889) 125000))⟩,
    ⟨46, false, ((mkRat (290207) 500000))⟩,
    ⟨345, true, ((mkRat (376539) 1000000))⟩,
    ⟨589, true, ((mkRat (145139) 500000))⟩,
    ⟨35, true, ((mkRat (98677) 500000))⟩,
    ⟨57, true, ((mkRat (140421) 1000000))⟩,
    ⟨458, true, ((mkRat (95801) 500000))⟩,
    ⟨489, true, ((mkRat (94719) 500000))⟩,
    ⟨467, true, ((mkRat (91181) 500000))⟩,
    ⟨456, true, ((mkRat (23293) 200000))⟩,
    ⟨689, true, ((mkRat (101359) 1000000))⟩,
    ⟨69, true, ((mkRat (38213) 250000))⟩,
    ⟨46, true, ((mkRat (60493) 200000))⟩,
    ⟨48, true, ((mkRat (188801) 500000))⟩,
    ⟨89, true, ((mkRat (347211) 1000000))⟩,
    ⟨345, true, ((mkRat (376577) 1000000))⟩,
    ⟨348, true, ((mkRat (187719) 500000))⟩,
    ⟨368, true, ((mkRat (287359) 1000000))⟩,
    ⟨35, false, ((mkRat (64947) 125000))⟩,
    ⟨36, false, ((mkRat (285483) 500000))⟩,
    ⟨39, false, ((mkRat (255557) 500000))⟩]
theorem bittt_node_rmmppmmmmpStage0Records_eq : bittt_node_rmmppmmmmpStage0Records = bittt_node_rmmppmmmmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppmmmmpStage0Area0_checked :
    bittt_node_rmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Area1_checked :
    bittt_node_rmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Area2_checked :
    bittt_node_rmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Area3_checked :
    bittt_node_rmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Area4_checked :
    bittt_node_rmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Area5_checked :
    bittt_node_rmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Area6_checked :
    bittt_node_rmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Area7_checked :
    bittt_node_rmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Area8_checked :
    bittt_node_rmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Area9_checked :
    bittt_node_rmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Area10_checked :
    bittt_node_rmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Area11_checked :
    bittt_node_rmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Area12_checked :
    bittt_node_rmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Area13_checked :
    bittt_node_rmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Area14_checked :
    bittt_node_rmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Area15_checked :
    bittt_node_rmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Area16_checked :
    bittt_node_rmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Area17_checked :
    bittt_node_rmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Area18_checked :
    bittt_node_rmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Area19_checked :
    bittt_node_rmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Area20_checked :
    bittt_node_rmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Area21_checked :
    bittt_node_rmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Area22_checked :
    bittt_node_rmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Area23_checked :
    bittt_node_rmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Area24_checked :
    bittt_node_rmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Area25_checked :
    bittt_node_rmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Area26_checked :
    bittt_node_rmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Area27_checked :
    bittt_node_rmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Area28_checked :
    bittt_node_rmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Area29_checked :
    bittt_node_rmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records (348,3) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Area_checked :
    bittt_node_rmmppmmmmpStage0.area.check .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppmmmmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 3)] bittt_node_rmmppmmmmpStage0Records_eq (by decide +kernel) bittt_node_rmmppmmmmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmmmpStage0Area0_checked, bittt_node_rmmppmmmmpStage0Area1_checked, bittt_node_rmmppmmmmpStage0Area2_checked, bittt_node_rmmppmmmmpStage0Area3_checked, bittt_node_rmmppmmmmpStage0Area4_checked, bittt_node_rmmppmmmmpStage0Area5_checked, bittt_node_rmmppmmmmpStage0Area6_checked, bittt_node_rmmppmmmmpStage0Area7_checked, bittt_node_rmmppmmmmpStage0Area8_checked, bittt_node_rmmppmmmmpStage0Area9_checked, bittt_node_rmmppmmmmpStage0Area10_checked, bittt_node_rmmppmmmmpStage0Area11_checked, bittt_node_rmmppmmmmpStage0Area12_checked, bittt_node_rmmppmmmmpStage0Area13_checked, bittt_node_rmmppmmmmpStage0Area14_checked, bittt_node_rmmppmmmmpStage0Area15_checked, bittt_node_rmmppmmmmpStage0Area16_checked, bittt_node_rmmppmmmmpStage0Area17_checked, bittt_node_rmmppmmmmpStage0Area18_checked, bittt_node_rmmppmmmmpStage0Area19_checked, bittt_node_rmmppmmmmpStage0Area20_checked, bittt_node_rmmppmmmmpStage0Area21_checked, bittt_node_rmmppmmmmpStage0Area22_checked, bittt_node_rmmppmmmmpStage0Area23_checked, bittt_node_rmmppmmmmpStage0Area24_checked, bittt_node_rmmppmmmmpStage0Area25_checked, bittt_node_rmmppmmmmpStage0Area26_checked, bittt_node_rmmppmmmmpStage0Area27_checked, bittt_node_rmmppmmmmpStage0Area28_checked, bittt_node_rmmppmmmmpStage0Area29_checked]

theorem bittt_node_rmmppmmmmpStage0Factors0_checked :
    (listSlice bittt_node_rmmppmmmmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Factors1_checked :
    (listSlice bittt_node_rmmppmmmmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Factors2_checked :
    (listSlice bittt_node_rmmppmmmmpStage0.coordinate.factors (16,6)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Factors_checked : bittt_node_rmmppmmmmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmmmpStage0Factors0_checked, bittt_node_rmmppmmmmpStage0Factors1_checked, bittt_node_rmmppmmmmpStage0Factors2_checked]

def bittt_node_rmmppmmmmpStage0CutData1 : List Cut := (bittt_node_rmmppmmmmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppmmmmpStage0CutBox1 : Box := [((mkRat (222343) 500000), (mkRat (446389) 500000)), ((mkRat (218527) 500000), (mkRat (446389) 500000)), ((mkRat (104169) 1000000), (mkRat (53197) 250000)), ((mkRat (104169) 1000000), (mkRat (394983) 1000000)), ((mkRat (58233) 500000), (mkRat (209077) 1000000)), ((mkRat (225543) 1000000), (mkRat (59971) 100000)), ((mkRat (79719) 250000), (mkRat (640471) 1000000)), ((mkRat (3063) 8000), (mkRat (376919) 500000)), ((mkRat (373751) 500000), 1), ((mkRat (256849) 500000), (mkRat (176033) 200000)), ((mkRat (471973) 1000000), (mkRat (880157) 1000000)), ((mkRat (453049) 500000), 1), ((mkRat (145961) 200000), (mkRat (864131) 1000000)), ((mkRat (85947) 250000), (mkRat (749081) 1000000))]
theorem bittt_node_rmmppmmmmpStage0Cut1_checked : fastRefineBox (bittt_node_rmmppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0CutData1 = some bittt_node_rmmppmmmmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppmmmmpStage0CutData2 : List Cut := (bittt_node_rmmppmmmmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppmmmmpStage0CutBox2 : Box := [((mkRat (111203) 250000), (mkRat (892759) 1000000)), ((mkRat (218527) 500000), (mkRat (446389) 500000)), ((mkRat (104169) 1000000), (mkRat (53197) 250000)), ((mkRat (104169) 1000000), (mkRat (394983) 1000000)), ((mkRat (58233) 500000), (mkRat (209077) 1000000)), ((mkRat (225543) 1000000), (mkRat (59971) 100000)), ((mkRat (79719) 250000), (mkRat (640457) 1000000)), ((mkRat (3063) 8000), (mkRat (376919) 500000)), ((mkRat (373751) 500000), 1), ((mkRat (256849) 500000), (mkRat (880153) 1000000)), ((mkRat (523263) 1000000), (mkRat (880157) 1000000)), ((mkRat (453049) 500000), 1), ((mkRat (145961) 200000), (mkRat (864131) 1000000)), ((mkRat (85947) 250000), (mkRat (749081) 1000000))]
theorem bittt_node_rmmppmmmmpStage0Cut2_checked : fastRefineBox (bittt_node_rmmppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpStage0CutBox1 bittt_node_rmmppmmmmpStage0CutData2 = some bittt_node_rmmppmmmmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppmmmmpStage0CutData3 : List Cut := (bittt_node_rmmppmmmmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppmmmmpStage0CutBox3 : Box := [((mkRat (111203) 250000), (mkRat (892759) 1000000)), ((mkRat (218527) 500000), (mkRat (446389) 500000)), ((mkRat (104169) 1000000), (mkRat (53197) 250000)), ((mkRat (104169) 1000000), (mkRat (394983) 1000000)), ((mkRat (58247) 500000), (mkRat (209077) 1000000)), ((mkRat (22559) 100000), (mkRat (59971) 100000)), ((mkRat (79719) 250000), (mkRat (640457) 1000000)), ((mkRat (191571) 500000), (mkRat (376919) 500000)), ((mkRat (373751) 500000), 1), ((mkRat (256893) 500000), (mkRat (880153) 1000000)), ((mkRat (523263) 1000000), (mkRat (880157) 1000000)), ((mkRat (453049) 500000), 1), ((mkRat (145961) 200000), (mkRat (864131) 1000000)), ((mkRat (85963) 250000), (mkRat (749081) 1000000))]
theorem bittt_node_rmmppmmmmpStage0Cut3_checked : fastRefineBox (bittt_node_rmmppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpStage0CutBox2 bittt_node_rmmppmmmmpStage0CutData3 = some bittt_node_rmmppmmmmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppmmmmpStage0CutData4 : List Cut := (bittt_node_rmmppmmmmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppmmmmpStage0CutBox4 : Box := [((mkRat (111203) 250000), (mkRat (892759) 1000000)), ((mkRat (218527) 500000), (mkRat (446389) 500000)), ((mkRat (104169) 1000000), (mkRat (53197) 250000)), ((mkRat (104169) 1000000), (mkRat (394983) 1000000)), ((mkRat (58247) 500000), (mkRat (209077) 1000000)), ((mkRat (22559) 100000), (mkRat (282033) 500000)), ((mkRat (42797) 125000), (mkRat (640457) 1000000)), ((mkRat (191571) 500000), (mkRat (44203) 62500)), ((mkRat (373751) 500000), 1), ((mkRat (256893) 500000), (mkRat (880153) 1000000)), ((mkRat (523263) 1000000), (mkRat (880157) 1000000)), ((mkRat (453049) 500000), 1), ((mkRat (364909) 500000), (mkRat (864131) 1000000)), ((mkRat (85963) 250000), (mkRat (694991) 1000000))]
theorem bittt_node_rmmppmmmmpStage0Cut4_checked : fastRefineBox (bittt_node_rmmppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpStage0CutBox3 bittt_node_rmmppmmmmpStage0CutData4 = some bittt_node_rmmppmmmmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppmmmmpStage0CutData5 : List Cut := (bittt_node_rmmppmmmmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppmmmmpStage0CutBox5 : Box := [((mkRat (111203) 250000), (mkRat (892759) 1000000)), ((mkRat (218527) 500000), (mkRat (892759) 1000000)), ((mkRat (104169) 1000000), (mkRat (13297) 62500)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (58247) 500000), (mkRat (209057) 1000000)), ((mkRat (22559) 100000), (mkRat (282033) 500000)), ((mkRat (42797) 125000), (mkRat (640457) 1000000)), ((mkRat (191571) 500000), (mkRat (44203) 62500)), ((mkRat (373751) 500000), 1), ((mkRat (256893) 500000), (mkRat (880153) 1000000)), ((mkRat (523263) 1000000), (mkRat (880157) 1000000)), ((mkRat (181229) 200000), 1), ((mkRat (364909) 500000), (mkRat (864131) 1000000)), ((mkRat (85963) 250000), (mkRat (694991) 1000000))]
theorem bittt_node_rmmppmmmmpStage0Cut5_checked : fastRefineBox (bittt_node_rmmppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpStage0CutBox4 bittt_node_rmmppmmmmpStage0CutData5 = some bittt_node_rmmppmmmmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppmmmmpStage0CutData6 : List Cut := (bittt_node_rmmppmmmmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppmmmmpStage0CutBox6 : Box := [((mkRat (222427) 500000), (mkRat (892759) 1000000)), ((mkRat (54641) 125000), (mkRat (892759) 1000000)), ((mkRat (104169) 1000000), (mkRat (13297) 62500)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (58247) 500000), (mkRat (209057) 1000000)), ((mkRat (22559) 100000), (mkRat (282033) 500000)), ((mkRat (42797) 125000), (mkRat (640457) 1000000)), ((mkRat (78843) 200000), (mkRat (44203) 62500)), ((mkRat (2336) 3125), 1), ((mkRat (528423) 1000000), (mkRat (880153) 1000000)), ((mkRat (523263) 1000000), (mkRat (880157) 1000000)), ((mkRat (181229) 200000), 1), ((mkRat (364909) 500000), (mkRat (864131) 1000000)), ((mkRat (85963) 250000), (mkRat (694991) 1000000))]
theorem bittt_node_rmmppmmmmpStage0Cut6_checked : fastRefineBox (bittt_node_rmmppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpStage0CutBox5 bittt_node_rmmppmmmmpStage0CutData6 = some bittt_node_rmmppmmmmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmppmmmmpStage0CutData7 : List Cut := (bittt_node_rmmppmmmmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmppmmmmpStage0CutBox7 : Box := [((mkRat (222427) 500000), (mkRat (892759) 1000000)), ((mkRat (54641) 125000), (mkRat (892759) 1000000)), ((mkRat (104169) 1000000), (mkRat (13297) 62500)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (58247) 500000), (mkRat (209057) 1000000)), ((mkRat (22559) 100000), (mkRat (282027) 500000)), ((mkRat (343529) 1000000), (mkRat (25617) 40000)), ((mkRat (78843) 200000), (mkRat (28289) 40000)), ((mkRat (2336) 3125), 1), ((mkRat (528423) 1000000), (mkRat (880153) 1000000)), ((mkRat (523263) 1000000), (mkRat (880157) 1000000)), ((mkRat (181229) 200000), 1), ((mkRat (364909) 500000), (mkRat (864131) 1000000)), ((mkRat (85963) 250000), (mkRat (8687) 12500))]
theorem bittt_node_rmmppmmmmpStage0Cut7_checked : fastRefineBox (bittt_node_rmmppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpStage0CutBox6 bittt_node_rmmppmmmmpStage0CutData7 = some bittt_node_rmmppmmmmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmppmmmmpStage0CutData8 : List Cut := (bittt_node_rmmppmmmmpStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmppmmmmpStage0CutBox8 : Box := [((mkRat (222427) 500000), (mkRat (892759) 1000000)), ((mkRat (54641) 125000), (mkRat (892759) 1000000)), ((mkRat (104169) 1000000), (mkRat (13297) 62500)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (58247) 500000), (mkRat (209057) 1000000)), ((mkRat (22559) 100000), (mkRat (282027) 500000)), ((mkRat (343589) 1000000), (mkRat (640349) 1000000)), ((mkRat (394783) 1000000), (mkRat (28289) 40000)), ((mkRat (149809) 200000), 1), ((mkRat (33073) 62500), (mkRat (880153) 1000000)), ((mkRat (523263) 1000000), (mkRat (880157) 1000000)), ((mkRat (181229) 200000), 1), ((mkRat (364909) 500000), (mkRat (864131) 1000000)), ((mkRat (85963) 250000), (mkRat (8687) 12500))]
theorem bittt_node_rmmppmmmmpStage0Cut8_checked : fastRefineBox (bittt_node_rmmppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpStage0CutBox7 bittt_node_rmmppmmmmpStage0CutData8 = some bittt_node_rmmppmmmmpStage0CutBox8 := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0.coordinate.updates = some bittt_node_rmmppmmmmpStage0.coordinate.final := by
  let chunks := bittt_node_rmmppmmmmpStage0CutData1 ++ (bittt_node_rmmppmmmmpStage0CutData2 ++ (bittt_node_rmmppmmmmpStage0CutData3 ++ (bittt_node_rmmppmmmmpStage0CutData4 ++ (bittt_node_rmmppmmmmpStage0CutData5 ++ (bittt_node_rmmppmmmmpStage0CutData6 ++ (bittt_node_rmmppmmmmpStage0CutData7 ++ (bittt_node_rmmppmmmmpStage0CutData8)))))))
  have hUpdates : chunks = bittt_node_rmmppmmmmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppmmmmpStage0CutBox8 = bittt_node_rmmppmmmmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpStage0Input updates = some bittt_node_rmmppmmmmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppmmmmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppmmmmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppmmmmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppmmmmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppmmmmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmppmmmmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmppmmmmpStage0Cut7_checked (bittt_node_rmmppmmmmpStage0Cut8_checked)))))))))

theorem bittt_node_rmmppmmmmpStage0Coordinate_checked :
    bittt_node_rmmppmmmmpStage0.coordinate.check .bittt bittt_node_rmmppmmmmpStage0Input bittt_node_rmmppmmmmpStage0Facts6 bittt_node_rmmppmmmmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppmmmmpStage0Factors_checked bittt_node_rmmppmmmmpStage0Cuts_checked

theorem bittt_node_rmmppmmmmpStage0_checked : bittt_node_rmmppmmmmpStage0.check .bittt bittt_node_rmmppmmmmpStage0Input (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppmmmmpStage0Signs_checked bittt_node_rmmppmmmmpStage0Area_checked (bittt_node_rmmppmmmmpStage0Records_eq ▸ bittt_node_rmmppmmmmpStage0Coordinate_checked)

def bittt_node_rmmppmmmmpStage1Input : Box := [((mkRat (222427) 500000), (mkRat (892759) 1000000)), ((mkRat (54641) 125000), (mkRat (892759) 1000000)), ((mkRat (104169) 1000000), (mkRat (13297) 62500)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (58247) 500000), (mkRat (209057) 1000000)), ((mkRat (22559) 100000), (mkRat (282027) 500000)), ((mkRat (343589) 1000000), (mkRat (640349) 1000000)), ((mkRat (394783) 1000000), (mkRat (28289) 40000)), ((mkRat (149809) 200000), 1), ((mkRat (33073) 62500), (mkRat (880153) 1000000)), ((mkRat (523263) 1000000), (mkRat (880157) 1000000)), ((mkRat (181229) 200000), 1), ((mkRat (364909) 500000), (mkRat (864131) 1000000)), ((mkRat (85963) 250000), (mkRat (8687) 12500))]

def bittt_node_rmmppmmmmpStage1Facts0 : List SFact := (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmmppmmmmpStage1SignData1 : List SignStep := (bittt_node_rmmppmmmmpStage1.signs.drop 0).take 8
def bittt_node_rmmppmmmmpStage1Facts1 : List SFact := bittt_node_rmmppmmmmpStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpStage1Facts0
theorem bittt_node_rmmppmmmmpStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts0 bittt_node_rmmppmmmmpStage1SignData1 = some bittt_node_rmmppmmmmpStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppmmmmpStage1SignData2 : List SignStep := (bittt_node_rmmppmmmmpStage1.signs.drop 8).take 8
def bittt_node_rmmppmmmmpStage1Facts2 : List SFact := bittt_node_rmmppmmmmpStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpStage1Facts1
theorem bittt_node_rmmppmmmmpStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts1 bittt_node_rmmppmmmmpStage1SignData2 = some bittt_node_rmmppmmmmpStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppmmmmpStage1SignData3 : List SignStep := (bittt_node_rmmppmmmmpStage1.signs.drop 16).take 8
def bittt_node_rmmppmmmmpStage1Facts3 : List SFact := bittt_node_rmmppmmmmpStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpStage1Facts2
theorem bittt_node_rmmppmmmmpStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts2 bittt_node_rmmppmmmmpStage1SignData3 = some bittt_node_rmmppmmmmpStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppmmmmpStage1SignData4 : List SignStep := (bittt_node_rmmppmmmmpStage1.signs.drop 24).take 8
def bittt_node_rmmppmmmmpStage1Facts4 : List SFact := bittt_node_rmmppmmmmpStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpStage1Facts3
theorem bittt_node_rmmppmmmmpStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts3 bittt_node_rmmppmmmmpStage1SignData4 = some bittt_node_rmmppmmmmpStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppmmmmpStage1SignData5 : List SignStep := (bittt_node_rmmppmmmmpStage1.signs.drop 32).take 8
def bittt_node_rmmppmmmmpStage1Facts5 : List SFact := bittt_node_rmmppmmmmpStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpStage1Facts4
theorem bittt_node_rmmppmmmmpStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts4 bittt_node_rmmppmmmmpStage1SignData5 = some bittt_node_rmmppmmmmpStage1Facts5 := by
  decide +kernel

def bittt_node_rmmppmmmmpStage1SignData6 : List SignStep := (bittt_node_rmmppmmmmpStage1.signs.drop 40).take 1
def bittt_node_rmmppmmmmpStage1Facts6 : List SFact := bittt_node_rmmppmmmmpStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpStage1Facts5
theorem bittt_node_rmmppmmmmpStage1Signs6_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts5 bittt_node_rmmppmmmmpStage1SignData6 = some bittt_node_rmmppmmmmpStage1Facts6 := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts0 bittt_node_rmmppmmmmpStage1.signs = some bittt_node_rmmppmmmmpStage1Facts6 := by
  let chunks := bittt_node_rmmppmmmmpStage1SignData1 ++ (bittt_node_rmmppmmmmpStage1SignData2 ++ (bittt_node_rmmppmmmmpStage1SignData3 ++ (bittt_node_rmmppmmmmpStage1SignData4 ++ (bittt_node_rmmppmmmmpStage1SignData5 ++ (bittt_node_rmmppmmmmpStage1SignData6)))))
  have hSteps : chunks = bittt_node_rmmppmmmmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts0 steps = some bittt_node_rmmppmmmmpStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rmmppmmmmpStage1Signs1_checked (replaySigns_compose bittt_node_rmmppmmmmpStage1Signs2_checked (replaySigns_compose bittt_node_rmmppmmmmpStage1Signs3_checked (replaySigns_compose bittt_node_rmmppmmmmpStage1Signs4_checked (replaySigns_compose bittt_node_rmmppmmmmpStage1Signs5_checked (bittt_node_rmmppmmmmpStage1Signs6_checked))))))

theorem bittt_node_rmmppmmmmpStage1Seeds0_checked :
    (listSlice bittt_node_rmmppmmmmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Seeds1_checked :
    (listSlice bittt_node_rmmppmmmmpStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Seeds2_checked :
    (listSlice bittt_node_rmmppmmmmpStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Seeds3_checked :
    (listSlice bittt_node_rmmppmmmmpStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Seeds4_checked :
    (listSlice bittt_node_rmmppmmmmpStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Seeds5_checked :
    (listSlice bittt_node_rmmppmmmmpStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Seeds_checked : bittt_node_rmmppmmmmpStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmmmpStage1Seeds0_checked, bittt_node_rmmppmmmmpStage1Seeds1_checked, bittt_node_rmmppmmmmpStage1Seeds2_checked, bittt_node_rmmppmmmmpStage1Seeds3_checked, bittt_node_rmmppmmmmpStage1Seeds4_checked, bittt_node_rmmppmmmmpStage1Seeds5_checked]

def bittt_node_rmmppmmmmpStage1Records : Array Endpoint := #[⟨34, true, ((mkRat (57248070613) 62500000000))⟩,
    ⟨35, true, ((mkRat (11319544071) 62500000000))⟩,
    ⟨38, true, ((mkRat (44930614871) 62500000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨345, true, ((mkRat (148286009599) 500000000000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (279) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (989148819439) 1000000000000))⟩,
    ⟨35, false, ((mkRat (275959468257) 500000000000))⟩,
    ⟨38, false, ((mkRat (945492216553) 1000000000000))⟩,
    ⟨46, false, ((mkRat (599224849673) 1000000000000))⟩,
    ⟨47, false, ((mkRat (59054818663) 62500000000))⟩,
    ⟨48, false, ((mkRat (157152956299) 200000000000))⟩,
    ⟨49, false, ((mkRat (207078070253) 250000000000))⟩,
    ⟨78, false, ((mkRat (45194122801) 62500000000))⟩,
    ⟨348, false, ((mkRat (173788526507) 250000000000))⟩,
    ⟨358, false, ((mkRat (776920606583) 1000000000000))⟩,
    ⟨457, false, ((mkRat (138452674087) 200000000000))⟩,
    ⟨459, false, ((mkRat (29238127721) 50000000000))⟩,
    ⟨578, false, ((mkRat (280354880989) 500000000000))⟩,
    ⟨345, false, ((mkRat (715037) 1000000))⟩,
    ⟨36, false, ((mkRat (573493) 1000000))⟩,
    ⟨39, false, ((mkRat (573493) 1000000))⟩,
    ⟨356, false, ((mkRat (404921) 1000000))⟩,
    ⟨35, true, ((mkRat (38699) 200000))⟩,
    ⟨57, true, ((mkRat (61071) 500000))⟩,
    ⟨39, true, ((mkRat (54679) 250000))⟩,
    ⟨359, true, ((mkRat (132521) 1000000))⟩,
    ⟨458, true, ((mkRat (83457) 500000))⟩,
    ⟨356, true, ((mkRat (80691) 500000))⟩,
    ⟨456, true, ((mkRat (11699) 125000))⟩,
    ⟨467, true, ((mkRat (37703) 250000))⟩,
    ⟨678, true, ((mkRat (64079) 500000))⟩,
    ⟨568, true, ((mkRat (19141) 200000))⟩,
    ⟨489, true, ((mkRat (31557) 200000))⟩,
    ⟨356, true, ((mkRat (164223) 1000000))⟩,
    ⟨67, true, ((mkRat (171307) 1000000))⟩,
    ⟨479, true, ((mkRat (100191) 1000000))⟩,
    ⟨69, true, ((mkRat (147123) 1000000))⟩,
    ⟨345, false, ((mkRat (351327) 500000))⟩,
    ⟨48, true, ((mkRat (176457) 500000))⟩,
    ⟨46, false, ((mkRat (58819) 100000))⟩,
    ⟨89, true, ((mkRat (333123) 1000000))⟩,
    ⟨345, true, ((mkRat (70163) 200000))⟩,
    ⟨347, true, ((mkRat (286191) 1000000))⟩,
    ⟨348, true, ((mkRat (68757) 200000))⟩,
    ⟨368, false, ((mkRat (516993) 1000000))⟩,
    ⟨357, true, ((mkRat (318521) 1000000))⟩,
    ⟨457, true, ((mkRat (84351) 250000))⟩,
    ⟨459, true, ((mkRat (34949) 125000))⟩,
    ⟨578, true, ((mkRat (316863) 1000000))⟩,
    ⟨589, true, ((mkRat (56341) 200000))⟩,
    ⟨35, false, ((mkRat (272667) 500000))⟩,
    ⟨39, false, ((mkRat (51937) 100000))⟩,
    ⟨356, false, ((mkRat (377437) 1000000))⟩,
    ⟨359, true, ((mkRat (77191) 500000))⟩,
    ⟨36, true, ((mkRat (312433) 1000000))⟩,
    ⟨678, true, ((mkRat (64301) 500000))⟩,
    ⟨356, true, ((mkRat (84737) 500000))⟩,
    ⟨368, false, ((mkRat (499577) 1000000))⟩,
    ⟨46, false, ((mkRat (145929) 250000))⟩,
    ⟨78, true, ((mkRat (392909) 1000000))⟩,
    ⟨345, true, ((mkRat (178033) 500000))⟩,
    ⟨357, true, ((mkRat (170191) 500000))⟩,
    ⟨35, true, ((mkRat (97857) 500000))⟩,
    ⟨57, true, ((mkRat (17233) 125000))⟩,
    ⟨59, true, ((mkRat (134011) 1000000))⟩,
    ⟨359, true, ((mkRat (80371) 500000))⟩,
    ⟨458, true, ((mkRat (7163) 40000))⟩,
    ⟨356, true, ((mkRat (34641) 200000))⟩,
    ⟨678, true, ((mkRat (13949) 100000))⟩,
    ⟨489, true, ((mkRat (183919) 1000000))⟩,
    ⟨467, true, ((mkRat (21367) 125000))⟩,
    ⟨456, true, ((mkRat (110767) 1000000))⟩,
    ⟨67, true, ((mkRat (177359) 1000000))⟩,
    ⟨69, true, ((mkRat (151279) 1000000))⟩,
    ⟨689, true, ((mkRat (47727) 500000))⟩,
    ⟨479, true, ((mkRat (1797) 15625))⟩,
    ⟨345, false, ((mkRat (140087) 200000))⟩,
    ⟨46, true, ((mkRat (296767) 1000000))⟩,
    ⟨48, true, ((mkRat (14603) 40000))⟩,
    ⟨78, true, ((mkRat (409849) 1000000))⟩,
    ⟨89, true, ((mkRat (339733) 1000000))⟩,
    ⟨345, true, ((mkRat (94243) 250000))⟩,
    ⟨347, true, ((mkRat (18813) 62500))⟩,
    ⟨348, true, ((mkRat (369919) 1000000))⟩,
    ⟨357, true, ((mkRat (173371) 500000))⟩,
    ⟨368, true, ((mkRat (140727) 500000))⟩,
    ⟨457, true, ((mkRat (374703) 1000000))⟩,
    ⟨35, false, ((mkRat (519177) 1000000))⟩,
    ⟨469, true, ((mkRat (2911) 31250))⟩,
    ⟨36, false, ((mkRat (571039) 1000000))⟩,
    ⟨568, true, ((mkRat (95947) 1000000))⟩,
    ⟨39, false, ((mkRat (12819) 25000))⟩,
    ⟨356, false, ((mkRat (187131) 500000))⟩,
    ⟨359, true, ((mkRat (40359) 250000))⟩,
    ⟨36, true, ((mkRat (314619) 1000000))⟩,
    ⟨356, true, ((mkRat (174441) 1000000))⟩,
    ⟨368, false, ((mkRat (249601) 500000))⟩,
    ⟨46, false, ((mkRat (58153) 100000))⟩,
    ⟨345, true, ((mkRat (11819) 31250))⟩,
    ⟨357, true, ((mkRat (86859) 250000))⟩,
    ⟨459, true, ((mkRat (296919) 1000000))⟩,
    ⟨589, true, ((mkRat (284401) 1000000))⟩,
    ⟨35, true, ((mkRat (196799) 1000000))⟩,
    ⟨57, true, ((mkRat (2787) 20000))⟩,
    ⟨59, true, ((mkRat (135179) 1000000))⟩,
    ⟨359, true, ((mkRat (40447) 250000))⟩,
    ⟨458, true, ((mkRat (3001) 15625))⟩,
    ⟨356, true, ((mkRat (174559) 1000000))⟩,
    ⟨678, true, ((mkRat (141463) 1000000))⟩,
    ⟨489, true, ((mkRat (187489) 1000000))⟩,
    ⟨467, true, ((mkRat (11103) 62500))⟩,
    ⟨456, true, ((mkRat (117991) 1000000))⟩,
    ⟨67, true, ((mkRat (36017) 200000))⟩,
    ⟨69, true, ((mkRat (151913) 1000000))⟩,
    ⟨689, true, ((mkRat (3113) 31250))⟩,
    ⟨479, true, ((mkRat (4987) 40000))⟩,
    ⟨345, false, ((mkRat (13987) 20000))⟩,
    ⟨46, true, ((mkRat (303991) 1000000))⟩,
    ⟨48, true, ((mkRat (23629) 62500))⟩,
    ⟨78, true, ((mkRat (103637) 250000))⟩,
    ⟨89, true, ((mkRat (344529) 1000000))⟩,
    ⟨345, true, ((mkRat (7711) 20000))⟩,
    ⟨347, true, ((mkRat (12427) 40000))⟩,
    ⟨348, true, ((mkRat (373489) 1000000))⟩,
    ⟨357, true, ((mkRat (86947) 250000))⟩,
    ⟨368, true, ((mkRat (17851) 62500))⟩,
    ⟨457, true, ((mkRat (388639) 1000000))⟩,
    ⟨35, false, ((mkRat (510599) 1000000))⟩,
    ⟨469, true, ((mkRat (93831) 1000000))⟩,
    ⟨36, false, ((mkRat (566877) 1000000))⟩,
    ⟨568, true, ((mkRat (24089) 250000))⟩,
    ⟨39, false, ((mkRat (126991) 250000))⟩,
    ⟨356, false, ((mkRat (370691) 1000000))⟩,
    ⟨359, true, ((mkRat (16181) 100000))⟩,
    ⟨36, true, ((mkRat (315597) 1000000))⟩,
    ⟨356, true, ((mkRat (174873) 1000000))⟩,
    ⟨368, false, ((mkRat (498567) 1000000))⟩,
    ⟨46, false, ((mkRat (72569) 125000))⟩,
    ⟨345, true, ((mkRat (48233) 125000))⟩,
    ⟨357, true, ((mkRat (34781) 100000))⟩,
    ⟨459, true, ((mkRat (152411) 500000))⟩,
    ⟨589, true, ((mkRat (72243) 250000))⟩,
    ⟨35, true, ((mkRat (197287) 1000000))⟩,
    ⟨57, true, ((mkRat (140021) 1000000))⟩,
    ⟨359, true, ((mkRat (81037) 500000))⟩,
    ⟨458, true, ((mkRat (39337) 200000))⟩,
    ⟨356, true, ((mkRat (174877) 1000000))⟩,
    ⟨678, true, ((mkRat (72089) 500000))⟩,
    ⟨489, true, ((mkRat (190137) 1000000))⟩,
    ⟨467, true, ((mkRat (91447) 500000))⟩,
    ⟨456, true, ((mkRat (122129) 1000000))⟩,
    ⟨67, true, ((mkRat (181739) 1000000))⟩,
    ⟨689, true, ((mkRat (100907) 1000000))⟩,
    ⟨479, true, ((mkRat (127717) 1000000))⟩,
    ⟨69, true, ((mkRat (3061) 20000))⟩,
    ⟨46, true, ((mkRat (308129) 1000000))⟩,
    ⟨48, true, ((mkRat (76537) 200000))⟩,
    ⟨46, false, ((mkRat (116049) 200000))⟩,
    ⟨78, true, ((mkRat (418917) 1000000))⟩,
    ⟨89, true, ((mkRat (346957) 1000000))⟩,
    ⟨345, true, ((mkRat (195003) 500000))⟩,
    ⟨347, true, ((mkRat (313717) 1000000))⟩,
    ⟨348, true, ((mkRat (376137) 1000000))⟩,
    ⟨357, true, ((mkRat (174037) 500000))⟩,
    ⟨368, true, ((mkRat (286907) 1000000))⟩,
    ⟨457, true, ((mkRat (398023) 1000000))⟩,
    ⟨35, false, ((mkRat (506143) 1000000))⟩,
    ⟨469, true, ((mkRat (4711) 50000))⟩,
    ⟨36, false, ((mkRat (282793) 500000))⟩,
    ⟨568, true, ((mkRat (96483) 1000000))⟩,
    ⟨39, false, ((mkRat (7899) 15625))⟩,
    ⟨35, true, ((mkRat (197391) 1000000))⟩,
    ⟨356, false, ((mkRat (18469) 50000))⟩,
    ⟨36, true, ((mkRat (158063) 500000))⟩,
    ⟨356, true, ((mkRat (175001) 1000000))⟩,
    ⟨368, false, ((mkRat (49837) 100000))⟩,
    ⟨345, false, ((mkRat (349379) 500000))⟩,
    ⟨46, false, ((mkRat (580023) 1000000))⟩,
    ⟨345, true, ((mkRat (39013) 100000))⟩,
    ⟨459, true, ((mkRat (309349) 1000000))⟩,
    ⟨589, true, ((mkRat (29039) 100000))⟩,
    ⟨35, true, ((mkRat (12347) 62500))⟩,
    ⟨57, true, ((mkRat (70207) 500000))⟩,
    ⟨359, true, ((mkRat (81081) 500000))⟩,
    ⟨458, true, ((mkRat (249) 1250))⟩,
    ⟨678, true, ((mkRat (145111) 1000000))⟩,
    ⟨489, true, ((mkRat (191497) 1000000))⟩,
    ⟨467, true, ((mkRat (184987) 1000000))⟩,
    ⟨456, true, ((mkRat (124199) 1000000))⟩,
    ⟨67, true, ((mkRat (182351) 1000000))⟩,
    ⟨689, true, ((mkRat (101551) 1000000))⟩,
    ⟨479, true, ((mkRat (129699) 1000000))⟩,
    ⟨69, true, ((mkRat (76869) 500000))⟩,
    ⟨46, true, ((mkRat (310199) 1000000))⟩,
    ⟨48, true, ((mkRat (963) 2500))⟩,
    ⟨46, false, ((mkRat (28877) 50000))⟩,
    ⟨78, true, ((mkRat (210231) 500000))⟩,
    ⟨89, true, ((mkRat (348289) 1000000))⟩,
    ⟨345, true, ((mkRat (1961) 5000))⟩,
    ⟨347, true, ((mkRat (315699) 1000000))⟩,
    ⟨348, true, ((mkRat (377497) 1000000))⟩,
    ⟨357, true, ((mkRat (174081) 500000))⟩,
    ⟨368, true, ((mkRat (287551) 1000000))⟩,
    ⟨457, true, ((mkRat (201093) 500000))⟩,
    ⟨35, false, ((mkRat (503949) 1000000))⟩,
    ⟨469, true, ((mkRat (18883) 200000))⟩,
    ⟨36, false, ((mkRat (282471) 500000))⟩,
    ⟨568, true, ((mkRat (48273) 500000))⟩,
    ⟨39, false, ((mkRat (126051) 250000))⟩,
    ⟨35, true, ((mkRat (198401) 1000000))⟩,
    ⟨57, true, ((mkRat (35279) 250000))⟩,
    ⟨356, false, ((mkRat (46003) 125000))⟩,
    ⟨36, true, ((mkRat (316837) 1000000))⟩,
    ⟨356, true, ((mkRat (10941) 62500))⟩,
    ⟨368, false, ((mkRat (498273) 1000000))⟩,
    ⟨345, false, ((mkRat (174437) 250000))⟩,
    ⟨345, true, ((mkRat (78451) 200000))⟩,
    ⟨459, true, ((mkRat (155807) 500000))⟩,
    ⟨589, true, ((mkRat (291097) 1000000))⟩,
    ⟨35, true, ((mkRat (49629) 250000))⟩,
    ⟨359, true, ((mkRat (40551) 250000))⟩,
    ⟨458, true, ((mkRat (10023) 50000))⟩,
    ⟨678, true, ((mkRat (2279) 15625))⟩,
    ⟨489, true, ((mkRat (192249) 1000000))⟩,
    ⟨467, true, ((mkRat (46519) 250000))⟩,
    ⟨456, true, ((mkRat (62599) 500000))⟩,
    ⟨67, true, ((mkRat (45743) 250000))⟩,
    ⟨689, true, ((mkRat (50991) 500000))⟩,
    ⟨479, true, ((mkRat (130631) 1000000))⟩,
    ⟨69, true, ((mkRat (19269) 125000))⟩,
    ⟨46, true, ((mkRat (155599) 500000))⟩,
    ⟨48, true, ((mkRat (19323) 50000))⟩,
    ⟨46, false, ((mkRat (57583) 100000))⟩,
    ⟨78, true, ((mkRat (105457) 250000))⟩,
    ⟨89, true, ((mkRat (174567) 500000))⟩,
    ⟨345, true, ((mkRat (196627) 500000))⟩,
    ⟨347, true, ((mkRat (316631) 1000000))⟩,
    ⟨348, true, ((mkRat (378249) 1000000))⟩,
    ⟨357, true, ((mkRat (87051) 250000))⟩,
    ⟨368, true, ((mkRat (143991) 500000))⟩,
    ⟨457, true, ((mkRat (202137) 500000))⟩,
    ⟨35, false, ((mkRat (100579) 200000))⟩,
    ⟨469, true, ((mkRat (23627) 250000))⟩,
    ⟨36, false, ((mkRat (564511) 1000000))⟩,
    ⟨568, true, ((mkRat (96589) 1000000))⟩,
    ⟨39, false, ((mkRat (503359) 1000000))⟩,
    ⟨35, true, ((mkRat (39821) 200000))⟩,
    ⟨57, true, ((mkRat (35409) 250000))⟩,
    ⟨356, false, ((mkRat (91787) 250000))⟩,
    ⟨36, true, ((mkRat (317313) 1000000))⟩,
    ⟨356, true, ((mkRat (17509) 100000))⟩,
    ⟨368, false, ((mkRat (249103) 500000))⟩,
    ⟨345, false, ((mkRat (174261) 250000))⟩,
    ⟨345, true, ((mkRat (49161) 125000))⟩,
    ⟨459, true, ((mkRat (156353) 500000))⟩,
    ⟨589, true, ((mkRat (291571) 1000000))⟩,
    ⟨35, true, ((mkRat (99591) 500000))⟩,
    ⟨359, true, ((mkRat (20279) 125000))⟩,
    ⟨458, true, ((mkRat (201071) 1000000))⟩,
    ⟨678, true, ((mkRat (73173) 500000))⟩,
    ⟨489, true, ((mkRat (24091) 125000))⟩,
    ⟨467, true, ((mkRat (93337) 500000))⟩,
    ⟨456, true, ((mkRat (62853) 500000))⟩,
    ⟨67, true, ((mkRat (183351) 1000000))⟩,
    ⟨689, true, ((mkRat (51127) 500000))⟩,
    ⟨479, true, ((mkRat (65551) 500000))⟩,
    ⟨69, true, ((mkRat (19297) 125000))⟩,
    ⟨46, true, ((mkRat (155853) 500000))⟩,
    ⟨48, true, ((mkRat (387071) 1000000))⟩,
    ⟨46, false, ((mkRat (574853) 1000000))⟩,
    ⟨78, true, ((mkRat (422697) 1000000))⟩,
    ⟨89, true, ((mkRat (34963) 100000))⟩,
    ⟨345, true, ((mkRat (98449) 250000))⟩,
    ⟨347, true, ((mkRat (158551) 500000))⟩,
    ⟨348, true, ((mkRat (47341) 125000))⟩,
    ⟨357, true, ((mkRat (43529) 125000))⟩,
    ⟨368, true, ((mkRat (144127) 500000))⟩,
    ⟨457, true, ((mkRat (20269) 50000))⟩,
    ⟨35, false, ((mkRat (502353) 1000000))⟩,
    ⟨469, true, ((mkRat (23639) 250000))⟩,
    ⟨36, false, ((mkRat (564239) 1000000))⟩,
    ⟨568, true, ((mkRat (19323) 200000))⟩,
    ⟨39, false, ((mkRat (502863) 1000000))⟩,
    ⟨35, true, ((mkRat (1247) 6250))⟩,
    ⟨57, true, ((mkRat (70969) 500000))⟩,
    ⟨356, false, ((mkRat (91657) 250000))⟩,
    ⟨36, true, ((mkRat (317589) 1000000))⟩,
    ⟨356, true, ((mkRat (17511) 100000))⟩,
    ⟨368, false, ((mkRat (99633) 200000))⟩,
    ⟨345, false, ((mkRat (696629) 1000000))⟩,
    ⟨345, true, ((mkRat (49227) 125000))⟩,
    ⟨459, true, ((mkRat (156631) 500000))⟩,
    ⟨589, true, ((mkRat (291869) 1000000))⟩,
    ⟨35, true, ((mkRat (39913) 200000))⟩,
    ⟨359, true, ((mkRat (162249) 1000000))⟩,
    ⟨458, true, ((mkRat (100693) 500000))⟩,
    ⟨678, true, ((mkRat (73321) 500000))⟩,
    ⟨489, true, ((mkRat (19301) 100000))⟩,
    ⟨467, true, ((mkRat (93493) 500000))⟩,
    ⟨456, true, ((mkRat (125967) 1000000))⟩,
    ⟨67, true, ((mkRat (183563) 1000000))⟩,
    ⟨689, true, ((mkRat (51211) 500000))⟩,
    ⟨479, true, ((mkRat (65679) 500000))⟩,
    ⟨69, true, ((mkRat (30899) 200000))⟩,
    ⟨46, true, ((mkRat (311967) 1000000))⟩,
    ⟨48, true, ((mkRat (193693) 500000))⟩,
    ⟨46, false, ((mkRat (574329) 1000000))⟩,
    ⟨78, true, ((mkRat (84641) 200000))⟩,
    ⟨89, true, ((mkRat (349917) 1000000))⟩,
    ⟨345, true, ((mkRat (394077) 1000000))⟩,
    ⟨347, true, ((mkRat (158679) 500000))⟩,
    ⟨348, true, ((mkRat (37901) 100000))⟩,
    ⟨357, true, ((mkRat (348249) 1000000))⟩,
    ⟨368, true, ((mkRat (144211) 500000))⟩,
    ⟨457, true, ((mkRat (405953) 1000000))⟩,
    ⟨35, false, ((mkRat (62759) 125000))⟩,
    ⟨469, true, ((mkRat (94581) 1000000))⟩,
    ⟨36, false, ((mkRat (564071) 1000000))⟩,
    ⟨568, true, ((mkRat (12079) 125000))⟩,
    ⟨39, false, ((mkRat (31411) 62500))⟩,
    ⟨35, true, ((mkRat (199747) 1000000))⟩,
    ⟨57, true, ((mkRat (71051) 500000))⟩,
    ⟨356, false, ((mkRat (183167) 500000))⟩,
    ⟨36, true, ((mkRat (15887) 50000))⟩,
    ⟨356, true, ((mkRat (43781) 250000))⟩,
    ⟨368, false, ((mkRat (498139) 1000000))⟩,
    ⟨345, false, ((mkRat (348201) 500000))⟩,
    ⟨345, true, ((mkRat (394091) 1000000))⟩,
    ⟨459, true, ((mkRat (78387) 250000))⟩,
    ⟨589, true, ((mkRat (146027) 500000))⟩,
    ⟨359, true, ((mkRat (8113) 50000))⟩,
    ⟨458, true, ((mkRat (201549) 1000000))⟩,
    ⟨678, true, ((mkRat (29363) 200000))⟩,
    ⟨489, true, ((mkRat (193173) 1000000))⟩,
    ⟨467, true, ((mkRat (93577) 500000))⟩,
    ⟨456, true, ((mkRat (126103) 1000000))⟩,
    ⟨67, true, ((mkRat (183679) 1000000))⟩,
    ⟨689, true, ((mkRat (2563) 25000))⟩,
    ⟨479, true, ((mkRat (26299) 200000))⟩,
    ⟨69, true, ((mkRat (77279) 500000))⟩,
    ⟨46, true, ((mkRat (312103) 1000000))⟩,
    ⟨48, true, ((mkRat (387549) 1000000))⟩,
    ⟨46, false, ((mkRat (114809) 200000))⟩,
    ⟨78, true, ((mkRat (211747) 500000))⟩,
    ⟨89, true, ((mkRat (175039) 500000))⟩,
    ⟨347, true, ((mkRat (63499) 200000))⟩,
    ⟨348, true, ((mkRat (379173) 1000000))⟩,
    ⟨357, true, ((mkRat (17413) 50000))⟩,
    ⟨368, true, ((mkRat (7213) 25000))⟩,
    ⟨457, true, ((mkRat (406257) 1000000))⟩,
    ⟨469, true, ((mkRat (47297) 500000))⟩,
    ⟨568, true, ((mkRat (48321) 500000))⟩,
    ⟨39, false, ((mkRat (100483) 200000))⟩,
    ⟨35, true, ((mkRat (199871) 1000000))⟩,
    ⟨57, true, ((mkRat (142191) 1000000))⟩,
    ⟨36, true, ((mkRat (158911) 500000))⟩,
    ⟨356, true, ((mkRat (43783) 250000))⟩,
    ⟨345, false, ((mkRat (348139) 500000))⟩,
    ⟨589, true, ((mkRat (146081) 500000))⟩,
    ⟨35, true, ((mkRat (49971) 250000))⟩,
    ⟨489, true, ((mkRat (38653) 200000))⟩,
    ⟨467, true, ((mkRat (46811) 250000))⟩,
    ⟨456, true, ((mkRat (63087) 500000))⟩,
    ⟨689, true, ((mkRat (6411) 62500))⟩,
    ⟨69, true, ((mkRat (154591) 1000000))⟩,
    ⟨46, true, ((mkRat (156087) 500000))⟩,
    ⟨89, true, ((mkRat (350167) 1000000))⟩,
    ⟨345, true, ((mkRat (197153) 500000))⟩,
    ⟨348, true, ((mkRat (75853) 200000))⟩,
    ⟨368, true, ((mkRat (4509) 15625))⟩,
    ⟨457, true, ((mkRat (203209) 500000))⟩,
    ⟨35, false, ((mkRat (501843) 1000000))⟩,
    ⟨36, false, ((mkRat (563917) 1000000))⟩,
    ⟨39, false, ((mkRat (251163) 500000))⟩]
theorem bittt_node_rmmppmmmmpStage1Records_eq : bittt_node_rmmppmmmmpStage1Records = bittt_node_rmmppmmmmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppmmmmpStage1Area0_checked :
    bittt_node_rmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 bittt_node_rmmppmmmmpStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Area1_checked :
    bittt_node_rmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 bittt_node_rmmppmmmmpStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Area2_checked :
    bittt_node_rmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 bittt_node_rmmppmmmmpStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Area3_checked :
    bittt_node_rmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 bittt_node_rmmppmmmmpStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Area4_checked :
    bittt_node_rmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 bittt_node_rmmppmmmmpStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Area5_checked :
    bittt_node_rmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 bittt_node_rmmppmmmmpStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Area6_checked :
    bittt_node_rmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 bittt_node_rmmppmmmmpStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Area7_checked :
    bittt_node_rmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 bittt_node_rmmppmmmmpStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Area8_checked :
    bittt_node_rmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 bittt_node_rmmppmmmmpStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Area9_checked :
    bittt_node_rmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 bittt_node_rmmppmmmmpStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Area10_checked :
    bittt_node_rmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 bittt_node_rmmppmmmmpStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Area11_checked :
    bittt_node_rmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 bittt_node_rmmppmmmmpStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Area12_checked :
    bittt_node_rmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 bittt_node_rmmppmmmmpStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Area13_checked :
    bittt_node_rmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 bittt_node_rmmppmmmmpStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Area14_checked :
    bittt_node_rmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 bittt_node_rmmppmmmmpStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Area15_checked :
    bittt_node_rmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 bittt_node_rmmppmmmmpStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Area16_checked :
    bittt_node_rmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 bittt_node_rmmppmmmmpStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Area17_checked :
    bittt_node_rmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 bittt_node_rmmppmmmmpStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Area18_checked :
    bittt_node_rmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 bittt_node_rmmppmmmmpStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Area19_checked :
    bittt_node_rmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 bittt_node_rmmppmmmmpStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Area20_checked :
    bittt_node_rmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 bittt_node_rmmppmmmmpStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Area21_checked :
    bittt_node_rmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 bittt_node_rmmppmmmmpStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Area22_checked :
    bittt_node_rmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 bittt_node_rmmppmmmmpStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Area23_checked :
    bittt_node_rmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 bittt_node_rmmppmmmmpStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Area24_checked :
    bittt_node_rmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 bittt_node_rmmppmmmmpStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Area25_checked :
    bittt_node_rmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 bittt_node_rmmppmmmmpStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Area26_checked :
    bittt_node_rmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 bittt_node_rmmppmmmmpStage1Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Area27_checked :
    bittt_node_rmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 bittt_node_rmmppmmmmpStage1Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Area28_checked :
    bittt_node_rmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 bittt_node_rmmppmmmmpStage1Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Area29_checked :
    bittt_node_rmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 bittt_node_rmmppmmmmpStage1Records (348,8) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Area_checked :
    bittt_node_rmmppmmmmpStage1.area.check .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppmmmmpStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 8)] bittt_node_rmmppmmmmpStage1Records_eq (by decide +kernel) bittt_node_rmmppmmmmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmmmpStage1Area0_checked, bittt_node_rmmppmmmmpStage1Area1_checked, bittt_node_rmmppmmmmpStage1Area2_checked, bittt_node_rmmppmmmmpStage1Area3_checked, bittt_node_rmmppmmmmpStage1Area4_checked, bittt_node_rmmppmmmmpStage1Area5_checked, bittt_node_rmmppmmmmpStage1Area6_checked, bittt_node_rmmppmmmmpStage1Area7_checked, bittt_node_rmmppmmmmpStage1Area8_checked, bittt_node_rmmppmmmmpStage1Area9_checked, bittt_node_rmmppmmmmpStage1Area10_checked, bittt_node_rmmppmmmmpStage1Area11_checked, bittt_node_rmmppmmmmpStage1Area12_checked, bittt_node_rmmppmmmmpStage1Area13_checked, bittt_node_rmmppmmmmpStage1Area14_checked, bittt_node_rmmppmmmmpStage1Area15_checked, bittt_node_rmmppmmmmpStage1Area16_checked, bittt_node_rmmppmmmmpStage1Area17_checked, bittt_node_rmmppmmmmpStage1Area18_checked, bittt_node_rmmppmmmmpStage1Area19_checked, bittt_node_rmmppmmmmpStage1Area20_checked, bittt_node_rmmppmmmmpStage1Area21_checked, bittt_node_rmmppmmmmpStage1Area22_checked, bittt_node_rmmppmmmmpStage1Area23_checked, bittt_node_rmmppmmmmpStage1Area24_checked, bittt_node_rmmppmmmmpStage1Area25_checked, bittt_node_rmmppmmmmpStage1Area26_checked, bittt_node_rmmppmmmmpStage1Area27_checked, bittt_node_rmmppmmmmpStage1Area28_checked, bittt_node_rmmppmmmmpStage1Area29_checked]

theorem bittt_node_rmmppmmmmpStage1Factors0_checked :
    (listSlice bittt_node_rmmppmmmmpStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 bittt_node_rmmppmmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Factors1_checked :
    (listSlice bittt_node_rmmppmmmmpStage1.coordinate.factors (8,2)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 bittt_node_rmmppmmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Factors_checked : bittt_node_rmmppmmmmpStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 bittt_node_rmmppmmmmpStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmmmpStage1Factors0_checked, bittt_node_rmmppmmmmpStage1Factors1_checked]

def bittt_node_rmmppmmmmpStage1CutData1 : List Cut := (bittt_node_rmmppmmmmpStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppmmmmpStage1CutBox1 : Box := [((mkRat (222427) 500000), (mkRat (892759) 1000000)), ((mkRat (54641) 125000), (mkRat (892759) 1000000)), ((mkRat (104169) 1000000), (mkRat (13297) 62500)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (58247) 500000), (mkRat (209057) 1000000)), ((mkRat (22559) 100000), (mkRat (546321) 1000000)), ((mkRat (343589) 1000000), (mkRat (640349) 1000000)), ((mkRat (394813) 1000000), (mkRat (28289) 40000)), ((mkRat (374561) 500000), 1), ((mkRat (529207) 1000000), (mkRat (880153) 1000000)), ((mkRat (105507) 200000), (mkRat (880157) 1000000)), ((mkRat (181229) 200000), 1), ((mkRat (364909) 500000), (mkRat (864131) 1000000)), ((mkRat (85963) 250000), (mkRat (8687) 12500))]
theorem bittt_node_rmmppmmmmpStage1Cut1_checked : fastRefineBox (bittt_node_rmmppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1CutData1 = some bittt_node_rmmppmmmmpStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppmmmmpStage1CutData2 : List Cut := (bittt_node_rmmppmmmmpStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmppmmmmpStage1CutBox2 : Box := [((mkRat (222427) 500000), (mkRat (892759) 1000000)), ((mkRat (54641) 125000), (mkRat (892759) 1000000)), ((mkRat (104169) 1000000), (mkRat (13297) 62500)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (58247) 500000), (mkRat (209057) 1000000)), ((mkRat (22559) 100000), (mkRat (1703) 3125)), ((mkRat (353301) 1000000), (mkRat (319493) 500000)), ((mkRat (394813) 1000000), (mkRat (700153) 1000000)), ((mkRat (374561) 500000), 1), ((mkRat (529207) 1000000), (mkRat (880153) 1000000)), ((mkRat (105507) 200000), (mkRat (880157) 1000000)), ((mkRat (181229) 200000), 1), ((mkRat (364909) 500000), (mkRat (864131) 1000000)), ((mkRat (85963) 250000), (mkRat (171543) 250000))]
theorem bittt_node_rmmppmmmmpStage1Cut2_checked : fastRefineBox (bittt_node_rmmppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpStage1CutBox1 bittt_node_rmmppmmmmpStage1CutData2 = some bittt_node_rmmppmmmmpStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmppmmmmpStage1CutData3 : List Cut := (bittt_node_rmmppmmmmpStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmppmmmmpStage1CutBox3 : Box := [((mkRat (222427) 500000), (mkRat (892759) 1000000)), ((mkRat (54641) 125000), (mkRat (892759) 1000000)), ((mkRat (104169) 1000000), (mkRat (13297) 62500)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (58247) 500000), (mkRat (209057) 1000000)), ((mkRat (22559) 100000), (mkRat (1703) 3125)), ((mkRat (35381) 100000), (mkRat (159583) 250000)), ((mkRat (79941) 200000), (mkRat (699863) 1000000)), ((mkRat (374561) 500000), 1), ((mkRat (53559) 100000), (mkRat (880153) 1000000)), ((mkRat (105507) 200000), (mkRat (880157) 1000000)), ((mkRat (181229) 200000), 1), ((mkRat (364909) 500000), (mkRat (864131) 1000000)), ((mkRat (85963) 250000), (mkRat (171543) 250000))]
theorem bittt_node_rmmppmmmmpStage1Cut3_checked : fastRefineBox (bittt_node_rmmppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpStage1CutBox2 bittt_node_rmmppmmmmpStage1CutData3 = some bittt_node_rmmppmmmmpStage1CutBox3 := by
  decide +kernel

def bittt_node_rmmppmmmmpStage1CutData4 : List Cut := (bittt_node_rmmppmmmmpStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmmppmmmmpStage1CutBox4 : Box := [((mkRat (222427) 500000), (mkRat (892759) 1000000)), ((mkRat (54641) 125000), (mkRat (892759) 1000000)), ((mkRat (104169) 1000000), (mkRat (13297) 62500)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (58247) 500000), (mkRat (209057) 1000000)), ((mkRat (22559) 100000), (mkRat (21787) 40000)), ((mkRat (35381) 100000), (mkRat (159583) 250000)), ((mkRat (399967) 1000000), (mkRat (174931) 250000)), ((mkRat (749791) 1000000), 1), ((mkRat (53593) 100000), (mkRat (880153) 1000000)), ((mkRat (105507) 200000), (mkRat (880157) 1000000)), ((mkRat (181229) 200000), 1), ((mkRat (364909) 500000), (mkRat (864131) 1000000)), ((mkRat (85963) 250000), (mkRat (171543) 250000))]
theorem bittt_node_rmmppmmmmpStage1Cut4_checked : fastRefineBox (bittt_node_rmmppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpStage1CutBox3 bittt_node_rmmppmmmmpStage1CutData4 = some bittt_node_rmmppmmmmpStage1CutBox4 := by
  decide +kernel

def bittt_node_rmmppmmmmpStage1CutData5 : List Cut := (bittt_node_rmmppmmmmpStage1.coordinate.updates.drop 20).take 2
def bittt_node_rmmppmmmmpStage1CutBox5 : Box := [((mkRat (222427) 500000), (mkRat (892759) 1000000)), ((mkRat (54641) 125000), (mkRat (892759) 1000000)), ((mkRat (104169) 1000000), (mkRat (13297) 62500)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (58247) 500000), (mkRat (209057) 1000000)), ((mkRat (22559) 100000), (mkRat (21787) 40000)), ((mkRat (176919) 500000), (mkRat (638297) 1000000)), ((mkRat (399967) 1000000), (mkRat (174931) 250000)), ((mkRat (749791) 1000000), 1), ((mkRat (53593) 100000), (mkRat (880153) 1000000)), ((mkRat (105507) 200000), (mkRat (880157) 1000000)), ((mkRat (181229) 200000), 1), ((mkRat (364909) 500000), (mkRat (864131) 1000000)), ((mkRat (85963) 250000), (mkRat (171543) 250000))]
theorem bittt_node_rmmppmmmmpStage1Cut5_checked : fastRefineBox (bittt_node_rmmppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpStage1CutBox4 bittt_node_rmmppmmmmpStage1CutData5 = some bittt_node_rmmppmmmmpStage1CutBox5 := by
  decide +kernel

theorem bittt_node_rmmppmmmmpStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1.coordinate.updates = some bittt_node_rmmppmmmmpStage1.coordinate.final := by
  let chunks := bittt_node_rmmppmmmmpStage1CutData1 ++ (bittt_node_rmmppmmmmpStage1CutData2 ++ (bittt_node_rmmppmmmmpStage1CutData3 ++ (bittt_node_rmmppmmmmpStage1CutData4 ++ (bittt_node_rmmppmmmmpStage1CutData5))))
  have hUpdates : chunks = bittt_node_rmmppmmmmpStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppmmmmpStage1CutBox5 = bittt_node_rmmppmmmmpStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpStage1Input updates = some bittt_node_rmmppmmmmpStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppmmmmpStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmppmmmmpStage1Cut2_checked (fastRefineBox_compose bittt_node_rmmppmmmmpStage1Cut3_checked (fastRefineBox_compose bittt_node_rmmppmmmmpStage1Cut4_checked (bittt_node_rmmppmmmmpStage1Cut5_checked))))))

theorem bittt_node_rmmppmmmmpStage1Coordinate_checked :
    bittt_node_rmmppmmmmpStage1.coordinate.check .bittt bittt_node_rmmppmmmmpStage1Input bittt_node_rmmppmmmmpStage1Facts6 bittt_node_rmmppmmmmpStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppmmmmpStage1Factors_checked bittt_node_rmmppmmmmpStage1Cuts_checked

theorem bittt_node_rmmppmmmmpStage1_checked : bittt_node_rmmppmmmmpStage1.check .bittt bittt_node_rmmppmmmmpStage1Input (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppmmmmpStage1Signs_checked bittt_node_rmmppmmmmpStage1Area_checked (bittt_node_rmmppmmmmpStage1Records_eq ▸ bittt_node_rmmppmmmmpStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
