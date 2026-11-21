module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppmmmm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppmmmmStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (21499) 250000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 5, 8), [], 0, ((0, 3, 5), true)⟩ 0 2 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 7), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨3, 0, 2, 5, 6⟩ ((0, 3, 6), true),
    .plucker ⟨5, 0, 1, 6, 9⟩ ((0, 5, 9), false),
    .plucker ⟨5, 0, 6, 8, 9⟩ ((5, 8, 9), false),
    .plucker ⟨6, 0, 3, 5, 7⟩ ((0, 6, 7), false),
    .plucker ⟨6, 0, 3, 5, 9⟩ ((0, 6, 9), false),
    .plucker ⟨6, 1, 4, 5, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 2, 3, 5, 7⟩ ((2, 6, 7), false),
    .plucker ⟨6, 2, 3, 5, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 3, 5, 8, 9⟩ ((6, 8, 9), false),
    .plucker ⟨8, 1, 3, 5, 9⟩ ((1, 8, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.floor (0, 3, 8) true, ((mkRat (7039044363) 28343750000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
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
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (5, 8, 9) false [6], ((mkRat (279) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (853009567) 1000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (839514031551) 1000000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (90743717747) 113375000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (51141158089) 62500000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (236506691761) 500000000000))),
    (.cap (5, 8, 9) false .box, ((mkRat (630031424701) 1000000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [48, 24, 7], ⟨areaIndex (0, 3, 5), false, ((mkRat (619351) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [48, 25, 8], ⟨areaIndex (0, 3, 6), false, ((mkRat (619351) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [51, 7, 12], ⟨areaIndex (4, 5, 8), false, ((mkRat (160011) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [52, 7, 13], ⟨areaIndex (4, 5, 9), false, ((mkRat (66701) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [52, 36, 15], ⟨areaIndex (0, 4, 6), false, ((mkRat (66701) 100000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [56, 33, 43], ⟨areaIndex (3, 5, 9), false, ((mkRat (446259) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [59, 51, 6, 7, 5], ⟨areaIndex (0, 5, 8), false, ((mkRat (291457) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 7⟩), [9, 11, 7, 14, 63], ⟨areaIndex (0, 5, 7), true, ((mkRat (109729) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [10, 11, 7, 15, 63], ⟨areaIndex (0, 5, 9), true, ((mkRat (109729) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [27, 28, 24, 33, 55], ⟨areaIndex (3, 5, 9), true, ((mkRat (126423) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [26, 8, 25, 9, 48], ⟨areaIndex (4, 6, 7), true, ((mkRat (1149) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [24, 12, 28, 7, 59], ⟨areaIndex (4, 5, 8), true, ((mkRat (73051) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [24, 12, 28, 7, 61], ⟨areaIndex (0, 3, 5), true, ((mkRat (141379) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 8, 9⟩), [28, 41, 68, 40, 58], ⟨areaIndex (3, 5, 6), true, ((mkRat (7569) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 5, 6, 7⟩), [31, 40, 29, 42, 56], ⟨areaIndex (6, 7, 8), true, ((mkRat (1057) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 5, 8⟩), [27, 43, 33, 35, 64], ⟨areaIndex (4, 8, 9), true, ((mkRat (58143) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [11, 26, 39, 5, 66, 25, 54], ⟨areaIndex (0, 6, 7), true, ((mkRat (28509) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 9), [11, 27, 41, 5, 67, 25, 54], ⟨areaIndex (0, 6, 9), true, ((mkRat (120933) 1000000))⟩⟩,
    ⟨.relation (.six 5 9 0 3 4 6), [5, 41, 25, 67, 8, 68, 62], ⟨areaIndex (0, 3, 6), true, ((mkRat (46257) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [26, 5, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [36, 52, 76], ⟨areaIndex (0, 4, 6), false, ((mkRat (639077) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [25, 72, 34], ⟨areaIndex (3, 4, 5), true, ((mkRat (9597) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 33, 74], ⟨areaIndex (3, 4, 8), true, ((mkRat (151143) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [34, 69, 39], ⟨areaIndex (4, 5, 7), true, ((mkRat (2637) 8000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [39, 40, 73], ⟨areaIndex (5, 7, 8), true, ((mkRat (2917) 10000))⟩⟩,
    ⟨.support (.relation (.supportPent (8, 3, 2, 0, 5) false)) ⟨areaIndex (3, 5, 8), areaIndex (0, 5, 8), areaIndex (0, 3, 8), (mkRat (1023) 1000)⟩, [28, 65], ⟨areaIndex (0, 3, 8), true, ((mkRat (37319) 125000))⟩⟩,
    ⟨.support (.relation (.supportPent (8, 7, 2, 0, 5) false)) ⟨areaIndex (5, 7, 8), areaIndex (0, 5, 8), areaIndex (0, 7, 8), (mkRat (1023) 1000)⟩, [83, 65], ⟨areaIndex (0, 7, 8), true, ((mkRat (62743) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [48, 80, 7, 71, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (591247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [79, 34, 11, 7, 5, 77], ⟨areaIndex (0, 3, 5), true, ((mkRat (148881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 7, false⟩, [79, 34, 11, 7, 9, 75], ⟨areaIndex (0, 5, 7), true, ((mkRat (15217) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [79, 34, 11, 7, 10, 76], ⟨areaIndex (0, 5, 9), true, ((mkRat (11859) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 8, true⟩, [50, 82, 88, 7, 51, 85], ⟨areaIndex (0, 5, 8), false, ((mkRat (225653) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [51, 70, 12, 7, 48, 81], ⟨areaIndex (3, 4, 5), false, ((mkRat (45881) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 7, 8, true⟩, [51, 70, 12, 7, 53, 57], ⟨areaIndex (5, 7, 8), false, ((mkRat (140747) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 7, false⟩, [52, 35, 89, 7, 78, 26, 32], ⟨areaIndex (3, 5, 7), true, ((mkRat (4341) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [55, 74, 33, 27, 5, 84], ⟨areaIndex (0, 3, 9), true, ((mkRat (147681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [55, 74, 33, 27, 48, 51], ⟨areaIndex (0, 4, 9), false, ((mkRat (168213) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 5, true⟩, [55, 74, 33, 27, 80, 28], ⟨areaIndex (3, 5, 9), true, ((mkRat (65037) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 5, true⟩, [55, 74, 33, 27, 91, 61], ⟨areaIndex (4, 5, 9), false, ((mkRat (313247) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 8, false⟩, [55, 74, 33, 27, 56, 70], ⟨areaIndex (5, 8, 9), false, ((mkRat (586641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 8, true⟩, [56, 43, 33, 96, 81, 70], ⟨areaIndex (4, 8, 9), true, ((mkRat (4787) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [97, 41, 36, 34, 5, 87, 94], ⟨areaIndex (0, 3, 6), true, ((mkRat (125171) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 3, 7, false⟩, [97, 41, 36, 34, 26, 93, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (63713) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [97, 41, 36, 34, 37, 83, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (1914) 15625))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [92, 102, 40, 39, 56, 31], ⟨areaIndex (3, 6, 8), false, ((mkRat (5897) 10000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 8), 6, 3, 5, true⟩, [98, 44, 41, 40, 28, 96], ⟨areaIndex (3, 5, 6), true, ((mkRat (1633) 12500))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [95, 36, 76], ⟨areaIndex (0, 4, 6), false, ((mkRat (156783) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [25, 104, 34], ⟨areaIndex (3, 4, 5), true, ((mkRat (1979) 6250))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [27, 33, 99], ⟨areaIndex (3, 4, 8), true, ((mkRat (12227) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 11, 100, 7, 105], ⟨areaIndex (0, 3, 5), true, ((mkRat (161403) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [10, 11, 7, 76, 105], ⟨areaIndex (0, 5, 9), true, ((mkRat (120849) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [27, 28, 106, 33, 55], ⟨areaIndex (3, 5, 9), true, ((mkRat (131313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [106, 12, 28, 7, 86], ⟨areaIndex (4, 5, 8), true, ((mkRat (19871) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 8, 9⟩), [28, 41, 110, 40, 98], ⟨areaIndex (3, 5, 6), true, ((mkRat (32709) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 9⟩), [107, 43, 33, 111, 56], ⟨areaIndex (4, 8, 9), true, ((mkRat (122293) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 9), [11, 27, 41, 5, 109, 25, 91], ⟨areaIndex (0, 6, 9), true, ((mkRat (66631) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [28, 108, 90], ⟨areaIndex (0, 3, 8), true, ((mkRat (404097) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [36, 95, 114], ⟨areaIndex (0, 4, 6), false, ((mkRat (614803) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [25, 112, 34], ⟨areaIndex (3, 4, 5), true, ((mkRat (79209) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 33, 113], ⟨areaIndex (3, 4, 8), true, ((mkRat (308293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [48, 117, 7, 108, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (116303) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [48, 117, 7, 108, 115, 51], ⟨areaIndex (0, 5, 8), false, ((mkRat (446639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [116, 34, 11, 7, 5, 100], ⟨areaIndex (0, 3, 5), true, ((mkRat (164639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [116, 34, 11, 7, 10, 114], ⟨areaIndex (0, 5, 9), true, ((mkRat (62569) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 7, false⟩, [116, 34, 11, 7, 78, 26, 101], ⟨areaIndex (3, 5, 7), true, ((mkRat (154421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [95, 35, 122, 7, 48, 27], ⟨areaIndex (3, 4, 5), false, ((mkRat (45247) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [55, 113, 33, 27, 5, 115], ⟨areaIndex (0, 3, 9), true, ((mkRat (80697) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 5, true⟩, [55, 113, 33, 27, 117, 28], ⟨areaIndex (3, 5, 9), true, ((mkRat (131339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 5, true⟩, [55, 113, 33, 27, 124, 61], ⟨areaIndex (4, 5, 9), false, ((mkRat (309493) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 8, false⟩, [55, 113, 33, 27, 56, 111], ⟨areaIndex (5, 8, 9), false, ((mkRat (584969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 8, true⟩, [56, 43, 33, 126, 118, 111], ⟨areaIndex (4, 8, 9), true, ((mkRat (24637) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [127, 41, 36, 34, 5, 121, 125], ⟨areaIndex (0, 3, 6), true, ((mkRat (263547) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 3, 7, false⟩, [127, 41, 36, 34, 26, 123, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (130173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 8), 6, 3, 5, true⟩, [128, 44, 41, 40, 28, 126], ⟨areaIndex (3, 5, 6), true, ((mkRat (65607) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [25, 132, 34], ⟨areaIndex (3, 4, 5), true, ((mkRat (158607) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [27, 33, 129], ⟨areaIndex (3, 4, 8), true, ((mkRat (61837) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 11, 130, 7, 116], ⟨areaIndex (0, 3, 5), true, ((mkRat (166637) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [27, 28, 133, 33, 55], ⟨areaIndex (3, 5, 9), true, ((mkRat (32847) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [133, 12, 28, 7, 119], ⟨areaIndex (4, 5, 8), true, ((mkRat (4043) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 8, 9⟩), [28, 41, 136, 40, 128], ⟨areaIndex (3, 5, 6), true, ((mkRat (65611) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 9⟩), [134, 43, 33, 137, 56], ⟨areaIndex (4, 8, 9), true, ((mkRat (61901) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 9), [11, 27, 41, 5, 122, 25, 124], ⟨areaIndex (0, 6, 9), true, ((mkRat (424) 3125))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [28, 135, 120], ⟨areaIndex (0, 3, 8), true, ((mkRat (206999) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [36, 95, 140], ⟨areaIndex (0, 4, 6), false, ((mkRat (122477) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [25, 138, 34], ⟨areaIndex (3, 4, 5), true, ((mkRat (158611) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 33, 139], ⟨areaIndex (3, 4, 8), true, ((mkRat (154901) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [48, 143, 7, 135, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (581129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [48, 143, 7, 135, 141, 51], ⟨areaIndex (0, 5, 8), false, ((mkRat (111347) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [142, 34, 11, 7, 5, 130], ⟨areaIndex (0, 3, 5), true, ((mkRat (33459) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [142, 34, 11, 7, 10, 140], ⟨areaIndex (0, 5, 9), true, ((mkRat (125999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 7, false⟩, [142, 34, 11, 7, 78, 26, 131], ⟨areaIndex (3, 5, 7), true, ((mkRat (3911) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [95, 35, 148, 7, 48, 27], ⟨areaIndex (3, 4, 5), false, ((mkRat (722937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [55, 139, 33, 27, 5, 141], ⟨areaIndex (0, 3, 9), true, ((mkRat (162681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 5, true⟩, [55, 139, 33, 27, 143, 28], ⟨areaIndex (3, 5, 9), true, ((mkRat (131389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 5, true⟩, [55, 139, 33, 27, 150, 61], ⟨areaIndex (4, 5, 9), false, ((mkRat (123647) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 8, false⟩, [55, 139, 33, 27, 56, 137], ⟨areaIndex (5, 8, 9), false, ((mkRat (146153) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 3, true⟩, [56, 43, 33, 152, 145, 49], ⟨areaIndex (0, 3, 9), false, ((mkRat (295553) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 8, true⟩, [56, 43, 33, 152, 144, 137], ⟨areaIndex (4, 8, 9), true, ((mkRat (124013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [153, 41, 36, 34, 5, 147, 151], ⟨areaIndex (0, 3, 6), true, ((mkRat (26497) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 3, 7, false⟩, [153, 41, 36, 34, 26, 149, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (65261) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 8), 6, 3, 5, true⟩, [154, 44, 41, 40, 28, 152], ⟨areaIndex (3, 5, 6), true, ((mkRat (65651) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [25, 159, 34], ⟨areaIndex (3, 4, 5), true, ((mkRat (158651) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [27, 33, 156], ⟨areaIndex (3, 4, 8), true, ((mkRat (310013) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 11, 157, 7, 142], ⟨areaIndex (0, 3, 5), true, ((mkRat (167511) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [23, 5, 27, 3, 155], ⟨areaIndex (2, 3, 4), true, ((mkRat (29297) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [27, 28, 160, 33, 55], ⟨areaIndex (3, 5, 9), true, ((mkRat (131399) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [161, 0, 20, 5, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (25851) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [160, 12, 28, 7, 145], ⟨areaIndex (4, 5, 8), true, ((mkRat (80921) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 8, 9⟩), [28, 41, 164, 40, 154], ⟨areaIndex (3, 5, 6), true, ((mkRat (16413) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 9⟩), [161, 43, 33, 166, 56], ⟨areaIndex (4, 8, 9), true, ((mkRat (62049) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 19, 163, 1, 5, 17, 47], ⟨areaIndex (1, 3, 5), true, ((mkRat (100211) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 9), [11, 27, 41, 5, 148, 25, 150], ⟨areaIndex (0, 6, 9), true, ((mkRat (135981) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [28, 162, 146], ⟨areaIndex (0, 3, 8), true, ((mkRat (416123) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [166, 7, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (173921) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [36, 95, 170], ⟨areaIndex (0, 4, 6), false, ((mkRat (153021) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [25, 167, 34], ⟨areaIndex (3, 4, 5), true, ((mkRat (39663) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 33, 168], ⟨areaIndex (3, 4, 8), true, ((mkRat (155049) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [48, 174, 7, 162, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (581047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [48, 174, 7, 162, 171, 51], ⟨areaIndex (0, 5, 8), false, ((mkRat (445121) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [173, 34, 11, 7, 5, 157], ⟨areaIndex (0, 3, 5), true, ((mkRat (167593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [173, 34, 11, 7, 10, 170], ⟨areaIndex (0, 5, 9), true, ((mkRat (126107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 7, false⟩, [173, 34, 11, 7, 78, 26, 158], ⟨areaIndex (3, 5, 7), true, ((mkRat (19587) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 3, false⟩, [95, 35, 179, 7, 46, 165, 18], ⟨areaIndex (1, 3, 5), false, ((mkRat (354913) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [95, 35, 179, 7, 48, 27], ⟨areaIndex (3, 4, 5), false, ((mkRat (72281) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [55, 168, 33, 27, 5, 171], ⟨areaIndex (0, 3, 9), true, ((mkRat (162957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 5, true⟩, [55, 168, 33, 27, 174, 28], ⟨areaIndex (3, 5, 9), true, ((mkRat (657) 5000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 5, true⟩, [55, 168, 33, 27, 182, 61], ⟨areaIndex (4, 5, 9), false, ((mkRat (618141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 8, false⟩, [55, 168, 33, 27, 56, 166], ⟨areaIndex (5, 8, 9), false, ((mkRat (146149) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 3, true⟩, [56, 43, 33, 184, 176, 49], ⟨areaIndex (0, 3, 9), false, ((mkRat (591097) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 8, true⟩, [56, 43, 33, 184, 175, 166], ⟨areaIndex (4, 8, 9), true, ((mkRat (124127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [185, 41, 36, 34, 5, 178, 183], ⟨areaIndex (0, 3, 6), true, ((mkRat (33153) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 3, 7, false⟩, [185, 41, 36, 34, 26, 180, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (130567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 8), 6, 3, 5, true⟩, [186, 44, 41, 40, 28, 184], ⟨areaIndex (3, 5, 6), true, ((mkRat (32827) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(3, 8, 4, 1, 5), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 5) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 5, 8) false [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (1, 3, 8) true .box), ((mkRat (440854711739) 500000000000))⟩, ⟨.seed (.cost (1, 3, 5) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 5, 8) true .box), ((mkRat (23976504643) 31250000000))⟩⟩) ⟨areaIndex (3, 5, 8), areaIndex (1, 3, 5), areaIndex (1, 3, 8), (mkRat (20164) 15625)⟩, [28, 181], ⟨areaIndex (1, 3, 8), true, ((mkRat (312271) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [25, 191, 34], ⟨areaIndex (3, 4, 5), true, ((mkRat (79327) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [27, 33, 188], ⟨areaIndex (3, 4, 8), true, ((mkRat (310127) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 11, 189, 7, 173], ⟨areaIndex (0, 3, 5), true, ((mkRat (10477) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [23, 5, 27, 3, 187], ⟨areaIndex (2, 3, 4), true, ((mkRat (146487) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [193, 12, 28, 7, 176], ⟨areaIndex (4, 5, 8), true, ((mkRat (32373) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 9⟩), [194, 43, 33, 197, 56], ⟨areaIndex (4, 8, 9), true, ((mkRat (6207) 50000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [169, 172, 28, 0, 192, 7, 48], ⟨areaIndex (1, 5, 8), true, ((mkRat (129561) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 9), [11, 27, 41, 5, 179, 25, 182], ⟨areaIndex (0, 6, 9), true, ((mkRat (136019) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [193, 48, 7], ⟨areaIndex (0, 3, 5), false, ((mkRat (581043) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [28, 195, 177], ⟨areaIndex (0, 3, 8), true, ((mkRat (416511) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [36, 95, 200], ⟨areaIndex (0, 4, 6), false, ((mkRat (306023) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 33, 198], ⟨areaIndex (3, 4, 8), true, ((mkRat (15507) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [48, 193, 7, 195, 202, 51], ⟨areaIndex (0, 5, 8), false, ((mkRat (445081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [203, 34, 11, 7, 5, 189], ⟨areaIndex (0, 3, 5), true, ((mkRat (83821) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [203, 34, 11, 7, 10, 200], ⟨areaIndex (0, 5, 9), true, ((mkRat (3153) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 7, false⟩, [203, 34, 11, 7, 78, 26, 190], ⟨areaIndex (3, 5, 7), true, ((mkRat (156729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [95, 35, 207, 7, 48, 27], ⟨areaIndex (3, 4, 5), false, ((mkRat (144559) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [55, 198, 33, 27, 5, 202], ⟨areaIndex (0, 3, 9), true, ((mkRat (163007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 5, true⟩, [55, 198, 33, 27, 209, 61], ⟨areaIndex (4, 5, 9), false, ((mkRat (61813) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 8, true⟩, [56, 43, 33, 184, 204, 197], ⟨areaIndex (4, 8, 9), true, ((mkRat (7759) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 5, false⟩, [103, 44, 33, 30, 169, 21, 199], ⟨areaIndex (1, 5, 9), true, ((mkRat (99903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [211, 41, 36, 34, 5, 206, 210], ⟨areaIndex (0, 3, 6), true, ((mkRat (66317) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 3, 7, false⟩, [211, 41, 36, 34, 26, 208, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (32643) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [27, 33, 212], ⟨areaIndex (3, 4, 8), true, ((mkRat (4846) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 11, 214, 7, 203], ⟨areaIndex (0, 3, 5), true, ((mkRat (167649) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [193, 12, 28, 7, 201], ⟨areaIndex (4, 5, 8), true, ((mkRat (80933) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 9⟩), [216, 43, 33, 218, 56], ⟨areaIndex (4, 8, 9), true, ((mkRat (62073) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [16, 217, 19, 3, 17, 5, 46], ⟨areaIndex (2, 4, 5), true, ((mkRat (102179) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 9), [11, 27, 41, 5, 207, 25, 209], ⟨areaIndex (0, 6, 9), true, ((mkRat (17003) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [220, 4, 7], ⟨areaIndex (0, 2, 4), true, ((mkRat (288179) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [28, 217, 205], ⟨areaIndex (0, 3, 8), true, ((mkRat (52071) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [218, 7, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (173933) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [36, 95, 221], ⟨areaIndex (0, 4, 6), false, ((mkRat (612041) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 33, 219], ⟨areaIndex (3, 4, 8), true, ((mkRat (155073) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [48, 193, 7, 217, 223, 51], ⟨areaIndex (0, 5, 8), false, ((mkRat (111269) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [48, 25, 8, 214, 224, 226], ⟨areaIndex (4, 6, 8), true, ((mkRat (119919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [225, 34, 11, 7, 5, 214], ⟨areaIndex (0, 3, 5), true, ((mkRat (3353) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 4, false⟩, [225, 34, 11, 7, 225], ⟨areaIndex (0, 4, 5), false, ((mkRat (426041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [225, 34, 11, 7, 10, 221], ⟨areaIndex (0, 5, 9), true, ((mkRat (63061) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 7, false⟩, [225, 34, 11, 7, 78, 26, 215], ⟨areaIndex (3, 5, 7), true, ((mkRat (156733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [95, 35, 231, 7, 48, 27], ⟨areaIndex (3, 4, 5), false, ((mkRat (90349) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [55, 219, 33, 27, 5, 223], ⟨areaIndex (0, 3, 9), true, ((mkRat (32603) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 5, true⟩, [55, 219, 33, 27, 233, 61], ⟨areaIndex (4, 5, 9), false, ((mkRat (38633) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [235, 41, 36, 34, 5, 229, 234], ⟨areaIndex (0, 3, 6), true, ((mkRat (10611) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 3, 7, false⟩, [235, 41, 36, 34, 26, 232, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (130573) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [213, 1, 231], ⟨areaIndex (0, 1, 9), true, ((mkRat (12761) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 11, 236, 7, 225], ⟨areaIndex (0, 3, 5), true, ((mkRat (167651) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 0 2 3 4), [3, 218, 196, 12, 222, 28, 48], ⟨areaIndex (2, 5, 8), true, ((mkRat (57667) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [28, 239, 227], ⟨areaIndex (0, 3, 8), true, ((mkRat (16663) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [55, 219, 33, 27, 5, 241], ⟨areaIndex (0, 3, 9), true, ((mkRat (20377) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [235, 41, 36, 34, 5, 239, 242], ⟨areaIndex (0, 3, 6), true, ((mkRat (66319) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 11, 243, 7, 225], ⟨areaIndex (0, 3, 5), true, ((mkRat (41913) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [169, 244, 1], ⟨areaIndex (0, 1, 3), true, ((mkRat (360863) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 222 (0, 2, 4) true, [((mkRat (-288179) 1000000), []), (1, [1])]⟩,
    ⟨.endpoint 245 (0, 1, 3) false, [((mkRat (-360863) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 9 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 224 (0, 4, 8) false, [((mkRat (-173933) 500000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 226 (3, 4, 8) false, [((mkRat (-655073) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 237 (3, 6, 7) false, [((mkRat (-130573) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 228 (4, 6, 8) true, [((mkRat (-119919) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 219 (4, 8, 9) false, [((mkRat (-62073) 500000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 27 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 238 (0, 1, 9) false, [((mkRat (-12761) 40000), []), (1, [0, 12])]⟩,
    ⟨.endpoint 11 (0, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [5, 6])]⟩,
    ⟨.endpoint 7 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 230 (0, 4, 5) false, [((mkRat (426041) 1000000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 12 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 8 (0, 4, 6) false, [((mkRat (-279) 1000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 10 (0, 4, 9) false, [((mkRat (-347) 500), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 240 (2, 5, 8) false, [((mkRat (-57667) 250000), []), (-1, [1, 5]), (1, [1, 11]), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 28 (3, 5, 8) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 82 (4, 5, 7) true, [((mkRat (-2637) 8000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 201 (0, 3, 5) true, [((mkRat (581043) 1000000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 29 (3, 6, 8) false, [((mkRat (-279) 1000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 243 (0, 3, 6) true, [((mkRat (-66319) 250000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 60 (0, 3, 6) true, [((mkRat (619351) 1000000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 231 (0, 5, 9) false, [((mkRat (-63061) 500000), []), (-1, [4, 13]), (1, [5, 12])]⟩,
    ⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 22 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 20 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 2 (0, 1, 6) false, [((mkRat (-279) 1000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 32 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 38 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 33 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 39 (5, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [4, 9]), (1, [5, 6]), (-1, [5, 8]), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 41 (5, 6, 9) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [4, 13]), (1, [5, 6]), (-1, [5, 12]), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (0, 8, 4, 1) [5] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 31 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 37 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 187 (0, 3, 9) true, [((mkRat (591097) 1000000), []), (1, [2, 12]), (-1, [13])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 1, true, ((mkRat (288179) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (360863) 1000000))⟩,
    ⟨2, 8, true, ((mkRat (91407) 125000))⟩,
    ⟨3, 10, true, ((mkRat (50497) 125000))⟩,
    ⟨4, 10, true, ((mkRat (434947) 1000000))⟩,
    ⟨5, 6, false, ((mkRat (417271) 500000))⟩,
    ⟨6, 7, false, ((mkRat (426039) 500000))⟩,
    ⟨7, 13, false, ((mkRat (168537) 200000))⟩,
    ⟨8, 12, true, ((mkRat (7057) 20000))⟩,
    ⟨9, 0, true, ((mkRat (361643) 1000000))⟩,
    ⟨10, 5, true, ((mkRat (69781) 500000))⟩,
    ⟨11, 4, true, ((mkRat (105979) 1000000))⟩,
    ⟨12, 4, false, ((mkRat (188403) 250000))⟩,
    ⟨13, 5, true, ((mkRat (177907) 1000000))⟩,
    ⟨14, 6, true, ((mkRat (30247) 100000))⟩,
    ⟨15, 12, true, ((mkRat (90393) 125000))⟩,
    ⟨16, 4, false, ((mkRat (748367) 1000000))⟩,
    ⟨17, 2, false, ((mkRat (75611) 250000))⟩,
    ⟨17, 4, false, ((mkRat (223809) 1000000))⟩,
    ⟨17, 11, true, ((mkRat (44023) 50000))⟩,
    ⟨18, 5, false, ((mkRat (372871) 500000))⟩,
    ⟨19, 5, false, ((mkRat (648733) 1000000))⟩,
    ⟨20, 6, false, ((mkRat (335843) 500000))⟩,
    ⟨21, 7, true, ((mkRat (58681) 200000))⟩,
    ⟨22, 7, false, ((mkRat (822499) 1000000))⟩,
    ⟨23, 5, true, ((mkRat (180619) 1000000))⟩,
    ⟨24, 1, true, ((mkRat (153747) 500000))⟩,
    ⟨25, 1, false, ((mkRat (122473) 125000))⟩,
    ⟨26, 0, false, ((mkRat (453209) 500000))⟩,
    ⟨27, 0, true, ((mkRat (103883) 250000))⟩,
    ⟨28, 6, true, ((mkRat (61561) 200000))⟩,
    ⟨29, 9, true, ((mkRat (214457) 500000))⟩,
    ⟨30, 13, false, ((mkRat (163119) 200000))⟩,
    ⟨31, 12, false, ((mkRat (868831) 1000000))⟩,
    ⟨10, 5, true, ((mkRat (184751) 1000000))⟩,
    ⟨32, 7, true, ((mkRat (330989) 1000000))⟩,
    ⟨33, 7, true, ((mkRat (340693) 1000000))⟩,
    ⟨11, 4, true, ((mkRat (110181) 1000000))⟩,
    ⟨13, 5, true, ((mkRat (215393) 1000000))⟩,
    ⟨14, 6, true, ((mkRat (77671) 250000))⟩,
    ⟨17, 2, false, ((mkRat (228197) 1000000))⟩,
    ⟨17, 4, false, ((mkRat (109469) 500000))⟩,
    ⟨17, 11, true, ((mkRat (889143) 1000000))⟩,
    ⟨19, 5, false, ((mkRat (157751) 250000))⟩,
    ⟨20, 6, false, ((mkRat (66021) 100000))⟩,
    ⟨22, 7, false, ((mkRat (770009) 1000000))⟩,
    ⟨34, 1, false, ((mkRat (453209) 500000))⟩,
    ⟨35, 10, true, ((mkRat (6907) 15625))⟩,
    ⟨24, 1, true, ((mkRat (203771) 500000))⟩,
    ⟨24, 2, true, ((mkRat (102601) 1000000))⟩,
    ⟨2, 8, true, ((mkRat (733889) 1000000))⟩,
    ⟨36, 3, true, ((mkRat (102601) 1000000))⟩,
    ⟨37, 10, false, ((mkRat (440351) 500000))⟩,
    ⟨4, 10, true, ((mkRat (224103) 500000))⟩,
    ⟨38, 9, false, ((mkRat (880479) 1000000))⟩,
    ⟨26, 0, false, ((mkRat (224707) 250000))⟩,
    ⟨27, 0, true, ((mkRat (424777) 1000000))⟩,
    ⟨29, 9, true, ((mkRat (87703) 200000))⟩,
    ⟨8, 13, true, ((mkRat (168701) 500000))⟩,
    ⟨30, 13, false, ((mkRat (20343) 25000))⟩,
    ⟨31, 12, false, ((mkRat (432577) 500000))⟩,
    ⟨32, 7, true, ((mkRat (36067) 100000))⟩,
    ⟨33, 7, true, ((mkRat (185489) 500000))⟩,
    ⟨11, 4, true, ((mkRat (115099) 1000000))⟩,
    ⟨13, 5, true, ((mkRat (221799) 1000000))⟩,
    ⟨39, 13, false, ((mkRat (788523) 1000000))⟩,
    ⟨14, 6, true, ((mkRat (158531) 500000))⟩,
    ⟨15, 12, true, ((mkRat (728617) 1000000))⟩,
    ⟨17, 2, false, ((mkRat (214787) 1000000))⟩,
    ⟨17, 4, false, ((mkRat (210809) 1000000))⟩,
    ⟨17, 11, true, ((mkRat (902939) 1000000))⟩,
    ⟨19, 5, false, ((mkRat (626323) 1000000))⟩,
    ⟨20, 6, false, ((mkRat (26137) 40000))⟩,
    ⟨22, 7, false, ((mkRat (759699) 1000000))⟩,
    ⟨34, 1, false, ((mkRat (224707) 250000))⟩,
    ⟨40, 3, false, ((mkRat (99007) 250000))⟩,
    ⟨35, 10, true, ((mkRat (449421) 1000000))⟩],
    [((mkRat (424777) 1000000), (mkRat (224707) 250000)), ((mkRat (203771) 500000), (mkRat (224707) 250000)), ((mkRat (102601) 1000000), (mkRat (214787) 1000000)), ((mkRat (102601) 1000000), (mkRat (99007) 250000)), ((mkRat (115099) 1000000), (mkRat (210809) 1000000)), ((mkRat (221799) 1000000), (mkRat (626323) 1000000)), ((mkRat (158531) 500000), (mkRat (26137) 40000)), ((mkRat (185489) 500000), (mkRat (759699) 1000000)), ((mkRat (733889) 1000000), 1), ((mkRat (87703) 200000), (mkRat (880479) 1000000)), ((mkRat (449421) 1000000), (mkRat (440351) 500000)), ((mkRat (902939) 1000000), 1), ((mkRat (728617) 1000000), (mkRat (432577) 500000)), ((mkRat (168701) 500000), (mkRat (788523) 1000000))]⟩⟩

def bittt_node_rmmppmmmmStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-176519967317) 1000000000000)),
    .box (0, 3, 6) true ((mkRat (-9225232181) 40000000000)),
    .box (0, 3, 9) true ((mkRat (-75789083901) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-4049981107) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-104084953339) 250000000000)),
    .box (0, 5, 7) false ((mkRat (14273157) 625000000)),
    .box (0, 5, 9) false ((mkRat (1155305781) 250000000000)),
    .box (0, 8, 9) false ((mkRat (36557077783) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-37568988037) 250000000000)),
    .box (1, 3, 9) true ((mkRat (63022098703) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (-14022566131) 500000000000)),
    .box (2, 4, 5) true ((mkRat (-5741438057) 1000000000000)),
    .box (2, 4, 9) false ((mkRat (706593) 1250000000)),
    .box (2, 5, 7) false ((mkRat (-39663452437) 250000000000)),
    .box (2, 5, 8) false ((mkRat (-11682913663) 62500000000)),
    .box (2, 5, 9) false ((mkRat (-25106384497) 200000000000)),
    .box (2, 6, 9) false ((mkRat (74772639459) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-238231615131) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-39562535711) 125000000000)),
    .box (3, 5, 9) false ((mkRat (14917219823) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (5275451087) 62500000000)),
    .box (4, 5, 7) true ((mkRat (-37097111249) 250000000000)),
    .box (4, 5, 9) true ((mkRat (-2534834007) 15625000000)),
    .box (5, 8, 9) false ((mkRat (6736174853) 250000000000)),
    .box (6, 8, 9) false ((mkRat (18844943777) 250000000000)),
    .support ⟨(0, 5, 6), [], 7, ((0, 6, 7), false)⟩ 3 7 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(5, 7, 8), [6], 9, ((5, 7, 9), false)⟩ true ((mkRat (616177916549) 1000000000000)),
    .plucker ⟨6, 0, 2, 3, 7⟩ ((2, 6, 7), false),
    .plucker ⟨6, 0, 2, 5, 9⟩ ((0, 6, 9), false),
    .plucker ⟨6, 1, 4, 5, 8⟩ ((1, 6, 8), true),
    .plucker ⟨7, 1, 3, 5, 9⟩ ((1, 7, 9), false),
    .plucker ⟨7, 3, 5, 6, 9⟩ ((6, 7, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (228734583491) 250000000000))),
    (.floor (0, 3, 8) true, ((mkRat (356887829763) 500000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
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
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [6], ((mkRat (279) 1000))),
    (.cost (6, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989473034799) 1000000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (953888955979) 1000000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (788059555661) 1000000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (698267059299) 1000000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (155977837899) 200000000000))),
    (.cap (3, 6, 7) false .box, ((mkRat (132810611391) 250000000000))),
    (.cap (3, 8, 9) true .box, ((mkRat (215527543119) 1000000000000))),
    (.cap (4, 5, 9) true .box, ((mkRat (590776467607) 1000000000000))),
    (.cap (5, 7, 8) true .box, ((mkRat (616177916549) 1000000000000)))], #[⟨.relation (.fan (0, 3, 4) 6), [35, 13, 6], ⟨areaIndex (0, 3, 6), false, ((mkRat (308737) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 6), [39, 18, 28], ⟨areaIndex (3, 5, 6), false, ((mkRat (40789) 100000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [39, 22, 31], ⟨areaIndex (3, 5, 9), false, ((mkRat (40789) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [3, 10, 4, 5, 37], ⟨areaIndex (0, 3, 5), true, ((mkRat (96103) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [14, 4, 22, 3, 38], ⟨areaIndex (0, 3, 9), true, ((mkRat (216923) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [14, 16, 12, 22, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (12959) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [15, 28, 16, 27, 43], ⟨areaIndex (3, 5, 6), true, ((mkRat (29371) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [17, 28, 18, 27, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (5089) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 5, 8⟩), [14, 31, 22, 24, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (5089) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [13, 50, 23], ⟨areaIndex (3, 4, 5), true, ((mkRat (66571) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [39, 50, 28], ⟨areaIndex (3, 6, 8), false, ((mkRat (108007) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [21, 49, 30], ⟨areaIndex (3, 5, 7), true, ((mkRat (31559) 100000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [27, 28, 51], ⟨areaIndex (5, 7, 8), true, ((mkRat (12529) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [35, 53, 5, 47, 35], ⟨areaIndex (0, 3, 5), false, ((mkRat (563619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [35, 53, 5, 47, 4, 37], ⟨areaIndex (0, 5, 8), false, ((mkRat (381803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 5, true⟩, [38, 52, 22, 14, 53, 16], ⟨areaIndex (3, 5, 9), true, ((mkRat (136763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 3, true⟩, [39, 31, 22, 59, 57, 36], ⟨areaIndex (0, 3, 9), false, ((mkRat (566103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [54, 33, 22, 19, 50, 16], ⟨areaIndex (3, 5, 9), true, ((mkRat (36201) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [42, 29, 25, 23, 3, 47, 48], ⟨areaIndex (0, 3, 6), true, ((mkRat (309869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [42, 29, 25, 23, 26, 56, 34], ⟨areaIndex (6, 7, 8), true, ((mkRat (127667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [43, 63, 28, 27, 55, 16], ⟨areaIndex (3, 5, 6), true, ((mkRat (152377) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [43, 63, 28, 27, 39, 20], ⟨areaIndex (3, 6, 8), false, ((mkRat (106087) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [35, 13, 62], ⟨areaIndex (0, 4, 6), false, ((mkRat (117321) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [13, 64, 23], ⟨areaIndex (3, 4, 5), true, ((mkRat (338377) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [21, 61, 30], ⟨areaIndex (3, 5, 7), true, ((mkRat (82701) 250000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 6), [27, 28, 63], ⟨areaIndex (5, 7, 8), true, ((mkRat (313667) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 9, 62, 5, 66], ⟨areaIndex (0, 3, 5), true, ((mkRat (9709) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [22, 64, 16, 19, 65], ⟨areaIndex (3, 5, 9), true, ((mkRat (148393) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [67, 10, 16, 5, 57], ⟨areaIndex (4, 5, 8), true, ((mkRat (170347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [68, 28, 16, 27, 43], ⟨areaIndex (3, 5, 6), true, ((mkRat (77337) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 5, 9⟩), [4, 31, 41, 58, 39], ⟨areaIndex (0, 8, 9), true, ((mkRat (74917) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [14, 74, 22, 8, 60], ⟨areaIndex (4, 8, 9), true, ((mkRat (1109) 8000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [72, 5, 10], ⟨areaIndex (0, 4, 8), true, ((mkRat (356347) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [13, 73, 23], ⟨areaIndex (3, 4, 5), true, ((mkRat (170337) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [14, 22, 75], ⟨areaIndex (3, 4, 8), true, ((mkRat (2597) 8000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [21, 71, 30], ⟨areaIndex (3, 5, 7), true, ((mkRat (334393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [35, 77, 5, 70, 35], ⟨areaIndex (0, 3, 5), false, ((mkRat (2779) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [35, 13, 6, 62, 76, 78], ⟨areaIndex (4, 6, 8), true, ((mkRat (62513) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 4, 8, true⟩, [40, 32, 21, 19, 78, 81, 26], ⟨areaIndex (4, 8, 9), true, ((mkRat (27831) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [65, 33, 22, 19, 73, 16], ⟨areaIndex (3, 5, 9), true, ((mkRat (37199) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [42, 29, 25, 23, 3, 70, 48], ⟨areaIndex (0, 3, 6), true, ((mkRat (311221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [42, 29, 25, 23, 26, 69, 34], ⟨areaIndex (6, 7, 8), true, ((mkRat (127737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [43, 85, 28, 27, 79, 16], ⟨areaIndex (3, 5, 6), true, ((mkRat (31043) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [35, 13, 84], ⟨areaIndex (0, 4, 6), false, ((mkRat (585253) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [13, 86, 23], ⟨areaIndex (3, 4, 5), true, ((mkRat (68243) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [14, 22, 82], ⟨areaIndex (3, 4, 8), true, ((mkRat (65031) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [21, 83, 30], ⟨areaIndex (3, 5, 7), true, ((mkRat (83699) 250000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 6), [27, 28, 85], ⟨areaIndex (5, 7, 8), true, ((mkRat (313737) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 9, 84, 5, 87], ⟨areaIndex (0, 3, 5), true, ((mkRat (194843) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [22, 86, 16, 19, 65], ⟨areaIndex (3, 5, 9), true, ((mkRat (14889) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [88, 10, 16, 5, 80], ⟨areaIndex (4, 5, 8), true, ((mkRat (86609) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [90, 28, 16, 27, 43], ⟨areaIndex (3, 5, 6), true, ((mkRat (38819) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [94, 5, 10], ⟨areaIndex (0, 4, 8), true, ((mkRat (179609) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [13, 95, 23], ⟨areaIndex (3, 4, 5), true, ((mkRat (85319) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [21, 93, 30], ⟨areaIndex (3, 5, 7), true, ((mkRat (33489) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [35, 97, 5, 92, 35], ⟨areaIndex (0, 3, 5), false, ((mkRat (277599) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [35, 13, 6, 84, 96, 89], ⟨areaIndex (4, 6, 8), true, ((mkRat (62723) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 4, 8, true⟩, [40, 32, 21, 19, 89, 100, 26], ⟨areaIndex (4, 8, 9), true, ((mkRat (139321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [65, 33, 22, 19, 95, 16], ⟨areaIndex (3, 5, 9), true, ((mkRat (148901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [42, 29, 25, 23, 3, 92, 48], ⟨areaIndex (0, 3, 6), true, ((mkRat (77919) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [42, 29, 25, 23, 26, 91, 34], ⟨areaIndex (6, 7, 8), true, ((mkRat (31937) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [43, 104, 28, 27, 98, 16], ⟨areaIndex (3, 5, 6), true, ((mkRat (15529) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [35, 13, 103], ⟨areaIndex (0, 4, 6), false, ((mkRat (292399) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [13, 105, 23], ⟨areaIndex (3, 4, 5), true, ((mkRat (34129) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [14, 22, 101], ⟨areaIndex (3, 4, 8), true, ((mkRat (325321) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [21, 102, 30], ⟨areaIndex (3, 5, 7), true, ((mkRat (334901) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 9, 103, 5, 106], ⟨areaIndex (0, 3, 5), true, ((mkRat (195067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [22, 105, 16, 19, 65], ⟨areaIndex (3, 5, 9), true, ((mkRat (18613) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [107, 10, 16, 5, 99], ⟨areaIndex (4, 5, 8), true, ((mkRat (173419) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [109, 28, 16, 27, 43], ⟨areaIndex (3, 5, 6), true, ((mkRat (38823) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [112, 5, 10], ⟨areaIndex (0, 4, 8), true, ((mkRat (359419) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [13, 113, 23], ⟨areaIndex (3, 4, 5), true, ((mkRat (85323) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [21, 111, 30], ⟨areaIndex (3, 5, 7), true, ((mkRat (41863) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [35, 115, 5, 110, 35], ⟨areaIndex (0, 3, 5), false, ((mkRat (277591) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [35, 13, 6, 103, 114, 108], ⟨areaIndex (4, 6, 8), true, ((mkRat (125511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 3, true⟩, [39, 31, 22, 111, 117, 36], ⟨areaIndex (0, 3, 9), false, ((mkRat (565097) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 4, 8, true⟩, [40, 32, 21, 19, 108, 118, 26], ⟨areaIndex (4, 8, 9), true, ((mkRat (139361) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [14, 22, 120], ⟨areaIndex (3, 4, 8), true, ((mkRat (325361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [121, 6, 13, 114, 35], ⟨areaIndex (4, 6, 8), true, ((mkRat (125523) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [115, 10, 16, 5, 117], ⟨areaIndex (4, 5, 8), true, ((mkRat (10839) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [123, 5, 10], ⟨areaIndex (0, 4, 8), true, ((mkRat (5616) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 4, 8, true⟩, [40, 32, 21, 19, 121, 122, 26], ⟨areaIndex (4, 8, 9), true, ((mkRat (13937) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [14, 22, 125], ⟨areaIndex (3, 4, 8), true, ((mkRat (32537) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [126, 6, 13, 124, 35], ⟨areaIndex (4, 6, 8), true, ((mkRat (62763) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 4, 8, true⟩, [40, 32, 21, 19, 126, 127, 26], ⟨areaIndex (4, 8, 9), true, ((mkRat (139373) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [14, 22, 128], ⟨areaIndex (3, 4, 8), true, ((mkRat (325373) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 7 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 124 (0, 4, 8) false, [((mkRat (-5616) 15625), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 20 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 129 (3, 4, 8) false, [((mkRat (-1325373) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 26 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 11 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 116 (3, 5, 7) false, [((mkRat (-41863) 125000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 17 (3, 6, 7) false, [((mkRat (-279) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 14 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 22 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 27 (5, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [4, 9]), (1, [5, 6]), (-1, [5, 8]), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 5 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 10 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 117 (0, 3, 5) true, [((mkRat (277591) 500000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 44 (0, 3, 6) true, [((mkRat (308737) 500000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 119 (0, 3, 9) true, [((mkRat (565097) 1000000), []), (1, [2, 12]), (-1, [13])]⟩,
    ⟨.endpoint 6 (0, 4, 6) false, [((mkRat (-279) 1000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 8 (0, 4, 9) false, [((mkRat (-347) 500), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 16 (3, 5, 8) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 1, true, ((mkRat (432987) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (25867) 250000))⟩,
    ⟨1, 8, true, ((mkRat (46187) 62500))⟩,
    ⟨2, 10, true, ((mkRat (226033) 500000))⟩,
    ⟨3, 3, true, ((mkRat (25867) 250000))⟩,
    ⟨4, 10, false, ((mkRat (880311) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (58299) 125000))⟩,
    ⟨6, 9, false, ((mkRat (176057) 200000))⟩,
    ⟨7, 0, false, ((mkRat (893213) 1000000))⟩,
    ⟨8, 0, true, ((mkRat (441157) 1000000))⟩,
    ⟨9, 9, true, ((mkRat (120483) 250000))⟩,
    ⟨10, 6, false, ((mkRat (640843) 1000000))⟩,
    ⟨10, 9, true, ((mkRat (511997) 1000000))⟩,
    ⟨11, 13, true, ((mkRat (342047) 1000000))⟩,
    ⟨12, 12, false, ((mkRat (864417) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (47339) 125000))⟩,
    ⟨14, 4, true, ((mkRat (115949) 1000000))⟩,
    ⟨15, 5, true, ((mkRat (224573) 1000000))⟩,
    ⟨16, 5, false, ((mkRat (300231) 500000))⟩,
    ⟨17, 7, false, ((mkRat (755119) 1000000))⟩,
    ⟨18, 13, false, ((mkRat (750763) 1000000))⟩,
    ⟨19, 6, true, ((mkRat (39773) 125000))⟩,
    ⟨20, 12, true, ((mkRat (72939) 100000))⟩,
    ⟨21, 2, false, ((mkRat (8539) 40000))⟩,
    ⟨21, 4, false, ((mkRat (209739) 1000000))⟩,
    ⟨21, 11, true, ((mkRat (452443) 500000))⟩,
    ⟨22, 1, false, ((mkRat (893213) 1000000))⟩,
    ⟨23, 3, false, ((mkRat (98861) 250000))⟩,
    ⟨0, 1, true, ((mkRat (6807) 15625))⟩,
    ⟨0, 2, true, ((mkRat (52059) 500000))⟩,
    ⟨1, 8, true, ((mkRat (29879) 40000))⟩,
    ⟨3, 3, true, ((mkRat (52059) 500000))⟩,
    ⟨4, 10, false, ((mkRat (880181) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (93461) 200000))⟩,
    ⟨6, 9, false, ((mkRat (176033) 200000))⟩,
    ⟨7, 0, false, ((mkRat (446463) 500000))⟩,
    ⟨8, 0, true, ((mkRat (27713) 62500))⟩,
    ⟨10, 6, false, ((mkRat (320243) 500000))⟩,
    ⟨10, 9, true, ((mkRat (513319) 1000000))⟩,
    ⟨11, 13, true, ((mkRat (343509) 1000000))⟩,
    ⟨12, 12, false, ((mkRat (34567) 40000))⟩,
    ⟨13, 7, true, ((mkRat (381879) 1000000))⟩,
    ⟨14, 4, true, ((mkRat (58191) 500000))⟩,
    ⟨15, 5, true, ((mkRat (56327) 250000))⟩,
    ⟨16, 5, false, ((mkRat (599957) 1000000))⟩,
    ⟨17, 7, false, ((mkRat (377101) 500000))⟩,
    ⟨18, 13, false, ((mkRat (749577) 1000000))⟩,
    ⟨19, 6, true, ((mkRat (7969) 25000))⟩,
    ⟨20, 12, true, ((mkRat (145953) 200000))⟩,
    ⟨21, 2, false, ((mkRat (13307) 62500))⟩,
    ⟨21, 4, false, ((mkRat (13071) 62500))⟩,
    ⟨21, 11, true, ((mkRat (452979) 500000))⟩,
    ⟨22, 1, false, ((mkRat (446463) 500000))⟩,
    ⟨23, 3, false, ((mkRat (197503) 500000))⟩,
    ⟨0, 1, true, ((mkRat (273) 625))⟩,
    ⟨0, 2, true, ((mkRat (104151) 1000000))⟩,
    ⟨1, 8, true, ((mkRat (149489) 200000))⟩,
    ⟨3, 3, true, ((mkRat (104151) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (880157) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (467351) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (446389) 500000))⟩,
    ⟨8, 0, true, ((mkRat (222343) 500000))⟩,
    ⟨10, 6, false, ((mkRat (640471) 1000000))⟩,
    ⟨10, 9, true, ((mkRat (256849) 500000))⟩,
    ⟨11, 13, true, ((mkRat (85947) 250000))⟩,
    ⟨12, 12, false, ((mkRat (864131) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (3063) 8000))⟩,
    ⟨14, 4, true, ((mkRat (58233) 500000))⟩,
    ⟨15, 5, true, ((mkRat (225543) 1000000))⟩,
    ⟨16, 5, false, ((mkRat (59971) 100000))⟩,
    ⟨17, 7, false, ((mkRat (376919) 500000))⟩,
    ⟨18, 13, false, ((mkRat (749081) 1000000))⟩,
    ⟨19, 6, true, ((mkRat (79719) 250000))⟩,
    ⟨20, 12, true, ((mkRat (145961) 200000))⟩,
    ⟨21, 2, false, ((mkRat (53197) 250000))⟩,
    ⟨21, 4, false, ((mkRat (209077) 1000000))⟩,
    ⟨21, 11, true, ((mkRat (453049) 500000))⟩,
    ⟨22, 1, false, ((mkRat (446389) 500000))⟩,
    ⟨23, 3, false, ((mkRat (394983) 1000000))⟩],
    [((mkRat (222343) 500000), (mkRat (446389) 500000)), ((mkRat (273) 625), (mkRat (446389) 500000)), ((mkRat (104151) 1000000), (mkRat (53197) 250000)), ((mkRat (104151) 1000000), (mkRat (394983) 1000000)), ((mkRat (58233) 500000), (mkRat (209077) 1000000)), ((mkRat (225543) 1000000), (mkRat (59971) 100000)), ((mkRat (79719) 250000), (mkRat (640471) 1000000)), ((mkRat (3063) 8000), (mkRat (376919) 500000)), ((mkRat (149489) 200000), 1), ((mkRat (256849) 500000), (mkRat (176033) 200000)), ((mkRat (467351) 1000000), (mkRat (880157) 1000000)), ((mkRat (453049) 500000), 1), ((mkRat (145961) 200000), (mkRat (864131) 1000000)), ((mkRat (85947) 250000), (mkRat (749081) 1000000))]⟩⟩

def bittt_node_rmmppmmmmStage0Input : Box := [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmmppmmmmStage0Facts0 : List SFact := (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmmppmmmmStage0SignData1 : List SignStep := (bittt_node_rmmppmmmmStage0.signs.drop 0).take 8
def bittt_node_rmmppmmmmStage0Facts1 : List SFact := bittt_node_rmmppmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmStage0Facts0
theorem bittt_node_rmmppmmmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts0 bittt_node_rmmppmmmmStage0SignData1 = some bittt_node_rmmppmmmmStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppmmmmStage0SignData2 : List SignStep := (bittt_node_rmmppmmmmStage0.signs.drop 8).take 8
def bittt_node_rmmppmmmmStage0Facts2 : List SFact := bittt_node_rmmppmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmStage0Facts1
theorem bittt_node_rmmppmmmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts1 bittt_node_rmmppmmmmStage0SignData2 = some bittt_node_rmmppmmmmStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppmmmmStage0SignData3 : List SignStep := (bittt_node_rmmppmmmmStage0.signs.drop 16).take 8
def bittt_node_rmmppmmmmStage0Facts3 : List SFact := bittt_node_rmmppmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmStage0Facts2
theorem bittt_node_rmmppmmmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts2 bittt_node_rmmppmmmmStage0SignData3 = some bittt_node_rmmppmmmmStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppmmmmStage0SignData4 : List SignStep := (bittt_node_rmmppmmmmStage0.signs.drop 24).take 8
def bittt_node_rmmppmmmmStage0Facts4 : List SFact := bittt_node_rmmppmmmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmStage0Facts3
theorem bittt_node_rmmppmmmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts3 bittt_node_rmmppmmmmStage0SignData4 = some bittt_node_rmmppmmmmStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppmmmmStage0SignData5 : List SignStep := (bittt_node_rmmppmmmmStage0.signs.drop 32).take 5
def bittt_node_rmmppmmmmStage0Facts5 : List SFact := bittt_node_rmmppmmmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmStage0Facts4
theorem bittt_node_rmmppmmmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts4 bittt_node_rmmppmmmmStage0SignData5 = some bittt_node_rmmppmmmmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts0 bittt_node_rmmppmmmmStage0.signs = some bittt_node_rmmppmmmmStage0Facts5 := by
  let chunks := bittt_node_rmmppmmmmStage0SignData1 ++ (bittt_node_rmmppmmmmStage0SignData2 ++ (bittt_node_rmmppmmmmStage0SignData3 ++ (bittt_node_rmmppmmmmStage0SignData4 ++ (bittt_node_rmmppmmmmStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppmmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts0 steps = some bittt_node_rmmppmmmmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppmmmmStage0Signs1_checked (replaySigns_compose bittt_node_rmmppmmmmStage0Signs2_checked (replaySigns_compose bittt_node_rmmppmmmmStage0Signs3_checked (replaySigns_compose bittt_node_rmmppmmmmStage0Signs4_checked (bittt_node_rmmppmmmmStage0Signs5_checked)))))

theorem bittt_node_rmmppmmmmStage0Seeds0_checked :
    (listSlice bittt_node_rmmppmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage0Seeds1_checked :
    (listSlice bittt_node_rmmppmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage0Seeds2_checked :
    (listSlice bittt_node_rmmppmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage0Seeds3_checked :
    (listSlice bittt_node_rmmppmmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage0Seeds4_checked :
    (listSlice bittt_node_rmmppmmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage0Seeds5_checked :
    (listSlice bittt_node_rmmppmmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage0Seeds6_checked :
    (listSlice bittt_node_rmmppmmmmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage0Seeds7_checked :
    (listSlice bittt_node_rmmppmmmmStage0.area.seeds (56,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage0Seeds_checked : bittt_node_rmmppmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmmmStage0Seeds0_checked, bittt_node_rmmppmmmmStage0Seeds1_checked, bittt_node_rmmppmmmmStage0Seeds2_checked, bittt_node_rmmppmmmmStage0Seeds3_checked, bittt_node_rmmppmmmmStage0Seeds4_checked, bittt_node_rmmppmmmmStage0Seeds5_checked, bittt_node_rmmppmmmmStage0Seeds6_checked, bittt_node_rmmppmmmmStage0Seeds7_checked]

def bittt_node_rmmppmmmmStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨38, true, ((mkRat (7039044363) 28343750000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨139, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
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
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨589, true, ((mkRat (279) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨49, false, ((mkRat (853009567) 1000000000))⟩,
    ⟨78, false, ((mkRat (839514031551) 1000000000000))⟩,
    ⟨345, false, ((mkRat (90743717747) 113375000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨358, false, ((mkRat (51141158089) 62500000000))⟩,
    ⟨478, false, ((mkRat (236506691761) 500000000000))⟩,
    ⟨589, false, ((mkRat (630031424701) 1000000000000))⟩,
    ⟨35, false, ((mkRat (619351) 1000000))⟩,
    ⟨36, false, ((mkRat (619351) 1000000))⟩,
    ⟨458, false, ((mkRat (160011) 250000))⟩,
    ⟨459, false, ((mkRat (66701) 100000))⟩,
    ⟨46, false, ((mkRat (66701) 100000))⟩,
    ⟨359, false, ((mkRat (446259) 1000000))⟩,
    ⟨58, false, ((mkRat (291457) 500000))⟩,
    ⟨57, true, ((mkRat (109729) 1000000))⟩,
    ⟨59, true, ((mkRat (109729) 1000000))⟩,
    ⟨359, true, ((mkRat (126423) 1000000))⟩,
    ⟨467, true, ((mkRat (1149) 8000))⟩,
    ⟨458, true, ((mkRat (73051) 500000))⟩,
    ⟨35, true, ((mkRat (141379) 1000000))⟩,
    ⟨356, true, ((mkRat (7569) 62500))⟩,
    ⟨678, true, ((mkRat (1057) 10000))⟩,
    ⟨489, true, ((mkRat (58143) 500000))⟩,
    ⟨67, true, ((mkRat (28509) 200000))⟩,
    ⟨69, true, ((mkRat (120933) 1000000))⟩,
    ⟨36, true, ((mkRat (46257) 250000))⟩,
    ⟨37, true, ((mkRat (154313) 1000000))⟩,
    ⟨46, false, ((mkRat (639077) 1000000))⟩,
    ⟨345, true, ((mkRat (9597) 31250))⟩,
    ⟨348, true, ((mkRat (151143) 500000))⟩,
    ⟨457, true, ((mkRat (2637) 8000))⟩,
    ⟨578, true, ((mkRat (2917) 10000))⟩,
    ⟨38, true, ((mkRat (37319) 125000))⟩,
    ⟨78, true, ((mkRat (62743) 500000))⟩,
    ⟨35, false, ((mkRat (591247) 1000000))⟩,
    ⟨35, true, ((mkRat (148881) 1000000))⟩,
    ⟨57, true, ((mkRat (15217) 125000))⟩,
    ⟨59, true, ((mkRat (11859) 100000))⟩,
    ⟨58, false, ((mkRat (225653) 500000))⟩,
    ⟨345, false, ((mkRat (45881) 62500))⟩,
    ⟨578, false, ((mkRat (140747) 200000))⟩,
    ⟨357, true, ((mkRat (4341) 31250))⟩,
    ⟨39, true, ((mkRat (147681) 1000000))⟩,
    ⟨49, false, ((mkRat (168213) 200000))⟩,
    ⟨359, true, ((mkRat (65037) 500000))⟩,
    ⟨459, false, ((mkRat (313247) 500000))⟩,
    ⟨589, false, ((mkRat (586641) 1000000))⟩,
    ⟨489, true, ((mkRat (4787) 40000))⟩,
    ⟨36, true, ((mkRat (125171) 500000))⟩,
    ⟨367, true, ((mkRat (63713) 500000))⟩,
    ⟨678, true, ((mkRat (1914) 15625))⟩,
    ⟨368, false, ((mkRat (5897) 10000))⟩,
    ⟨356, true, ((mkRat (1633) 12500))⟩,
    ⟨46, false, ((mkRat (156783) 250000))⟩,
    ⟨345, true, ((mkRat (1979) 6250))⟩,
    ⟨348, true, ((mkRat (12227) 40000))⟩,
    ⟨35, true, ((mkRat (161403) 1000000))⟩,
    ⟨59, true, ((mkRat (120849) 1000000))⟩,
    ⟨359, true, ((mkRat (131313) 1000000))⟩,
    ⟨458, true, ((mkRat (19871) 125000))⟩,
    ⟨356, true, ((mkRat (32709) 250000))⟩,
    ⟨489, true, ((mkRat (122293) 1000000))⟩,
    ⟨69, true, ((mkRat (66631) 500000))⟩,
    ⟨38, true, ((mkRat (404097) 1000000))⟩,
    ⟨46, false, ((mkRat (614803) 1000000))⟩,
    ⟨345, true, ((mkRat (79209) 250000))⟩,
    ⟨348, true, ((mkRat (308293) 1000000))⟩,
    ⟨35, false, ((mkRat (116303) 200000))⟩,
    ⟨58, false, ((mkRat (446639) 1000000))⟩,
    ⟨35, true, ((mkRat (164639) 1000000))⟩,
    ⟨59, true, ((mkRat (62569) 500000))⟩,
    ⟨357, true, ((mkRat (154421) 1000000))⟩,
    ⟨345, false, ((mkRat (45247) 62500))⟩,
    ⟨39, true, ((mkRat (80697) 500000))⟩,
    ⟨359, true, ((mkRat (131339) 1000000))⟩,
    ⟨459, false, ((mkRat (309493) 500000))⟩,
    ⟨589, false, ((mkRat (584969) 1000000))⟩,
    ⟨489, true, ((mkRat (24637) 200000))⟩,
    ⟨36, true, ((mkRat (263547) 1000000))⟩,
    ⟨367, true, ((mkRat (130173) 1000000))⟩,
    ⟨356, true, ((mkRat (65607) 500000))⟩,
    ⟨345, true, ((mkRat (158607) 500000))⟩,
    ⟨348, true, ((mkRat (61837) 200000))⟩,
    ⟨35, true, ((mkRat (166637) 1000000))⟩,
    ⟨359, true, ((mkRat (32847) 250000))⟩,
    ⟨458, true, ((mkRat (4043) 25000))⟩,
    ⟨356, true, ((mkRat (65611) 500000))⟩,
    ⟨489, true, ((mkRat (61901) 500000))⟩,
    ⟨69, true, ((mkRat (424) 3125))⟩,
    ⟨38, true, ((mkRat (206999) 500000))⟩,
    ⟨46, false, ((mkRat (122477) 200000))⟩,
    ⟨345, true, ((mkRat (158611) 500000))⟩,
    ⟨348, true, ((mkRat (154901) 500000))⟩,
    ⟨35, false, ((mkRat (581129) 1000000))⟩,
    ⟨58, false, ((mkRat (111347) 250000))⟩,
    ⟨35, true, ((mkRat (33459) 200000))⟩,
    ⟨59, true, ((mkRat (125999) 1000000))⟩,
    ⟨357, true, ((mkRat (3911) 25000))⟩,
    ⟨345, false, ((mkRat (722937) 1000000))⟩,
    ⟨39, true, ((mkRat (162681) 1000000))⟩,
    ⟨359, true, ((mkRat (131389) 1000000))⟩,
    ⟨459, false, ((mkRat (123647) 200000))⟩,
    ⟨589, false, ((mkRat (146153) 250000))⟩,
    ⟨39, false, ((mkRat (295553) 500000))⟩,
    ⟨489, true, ((mkRat (124013) 1000000))⟩,
    ⟨36, true, ((mkRat (26497) 100000))⟩,
    ⟨367, true, ((mkRat (65261) 500000))⟩,
    ⟨356, true, ((mkRat (65651) 500000))⟩,
    ⟨345, true, ((mkRat (158651) 500000))⟩,
    ⟨348, true, ((mkRat (310013) 1000000))⟩,
    ⟨35, true, ((mkRat (167511) 1000000))⟩,
    ⟨234, true, ((mkRat (29297) 200000))⟩,
    ⟨359, true, ((mkRat (131399) 1000000))⟩,
    ⟨134, true, ((mkRat (25851) 200000))⟩,
    ⟨458, true, ((mkRat (80921) 500000))⟩,
    ⟨356, true, ((mkRat (16413) 125000))⟩,
    ⟨489, true, ((mkRat (62049) 500000))⟩,
    ⟨135, true, ((mkRat (100211) 1000000))⟩,
    ⟨69, true, ((mkRat (135981) 1000000))⟩,
    ⟨38, true, ((mkRat (416123) 1000000))⟩,
    ⟨48, true, ((mkRat (173921) 500000))⟩,
    ⟨46, false, ((mkRat (153021) 250000))⟩,
    ⟨345, true, ((mkRat (39663) 125000))⟩,
    ⟨348, true, ((mkRat (155049) 500000))⟩,
    ⟨35, false, ((mkRat (581047) 1000000))⟩,
    ⟨58, false, ((mkRat (445121) 1000000))⟩,
    ⟨35, true, ((mkRat (167593) 1000000))⟩,
    ⟨59, true, ((mkRat (126107) 1000000))⟩,
    ⟨357, true, ((mkRat (19587) 125000))⟩,
    ⟨135, false, ((mkRat (354913) 500000))⟩,
    ⟨345, false, ((mkRat (72281) 100000))⟩,
    ⟨39, true, ((mkRat (162957) 1000000))⟩,
    ⟨359, true, ((mkRat (657) 5000))⟩,
    ⟨459, false, ((mkRat (618141) 1000000))⟩,
    ⟨589, false, ((mkRat (146149) 250000))⟩,
    ⟨39, false, ((mkRat (591097) 1000000))⟩,
    ⟨489, true, ((mkRat (124127) 1000000))⟩,
    ⟨36, true, ((mkRat (33153) 125000))⟩,
    ⟨367, true, ((mkRat (130567) 1000000))⟩,
    ⟨356, true, ((mkRat (32827) 250000))⟩,
    ⟨138, true, ((mkRat (312271) 1000000))⟩,
    ⟨345, true, ((mkRat (79327) 250000))⟩,
    ⟨348, true, ((mkRat (310127) 1000000))⟩,
    ⟨35, true, ((mkRat (10477) 62500))⟩,
    ⟨234, true, ((mkRat (146487) 1000000))⟩,
    ⟨458, true, ((mkRat (32373) 200000))⟩,
    ⟨489, true, ((mkRat (6207) 50000))⟩,
    ⟨158, true, ((mkRat (129561) 1000000))⟩,
    ⟨69, true, ((mkRat (136019) 1000000))⟩,
    ⟨35, false, ((mkRat (581043) 1000000))⟩,
    ⟨38, true, ((mkRat (416511) 1000000))⟩,
    ⟨46, false, ((mkRat (306023) 500000))⟩,
    ⟨348, true, ((mkRat (15507) 50000))⟩,
    ⟨58, false, ((mkRat (445081) 1000000))⟩,
    ⟨35, true, ((mkRat (83821) 500000))⟩,
    ⟨59, true, ((mkRat (3153) 25000))⟩,
    ⟨357, true, ((mkRat (156729) 1000000))⟩,
    ⟨345, false, ((mkRat (144559) 200000))⟩,
    ⟨39, true, ((mkRat (163007) 1000000))⟩,
    ⟨459, false, ((mkRat (61813) 100000))⟩,
    ⟨489, true, ((mkRat (7759) 62500))⟩,
    ⟨159, true, ((mkRat (99903) 1000000))⟩,
    ⟨36, true, ((mkRat (66317) 250000))⟩,
    ⟨367, true, ((mkRat (32643) 250000))⟩,
    ⟨348, true, ((mkRat (4846) 15625))⟩,
    ⟨35, true, ((mkRat (167649) 1000000))⟩,
    ⟨458, true, ((mkRat (80933) 500000))⟩,
    ⟨489, true, ((mkRat (62073) 500000))⟩,
    ⟨245, true, ((mkRat (102179) 1000000))⟩,
    ⟨69, true, ((mkRat (17003) 125000))⟩,
    ⟨24, true, ((mkRat (288179) 1000000))⟩,
    ⟨38, true, ((mkRat (52071) 125000))⟩,
    ⟨48, true, ((mkRat (173933) 500000))⟩,
    ⟨46, false, ((mkRat (612041) 1000000))⟩,
    ⟨348, true, ((mkRat (155073) 500000))⟩,
    ⟨58, false, ((mkRat (111269) 250000))⟩,
    ⟨468, true, ((mkRat (119919) 1000000))⟩,
    ⟨35, true, ((mkRat (3353) 20000))⟩,
    ⟨45, false, ((mkRat (426041) 1000000))⟩,
    ⟨59, true, ((mkRat (63061) 500000))⟩,
    ⟨357, true, ((mkRat (156733) 1000000))⟩,
    ⟨345, false, ((mkRat (90349) 125000))⟩,
    ⟨39, true, ((mkRat (32603) 200000))⟩,
    ⟨459, false, ((mkRat (38633) 62500))⟩,
    ⟨36, true, ((mkRat (10611) 40000))⟩,
    ⟨367, true, ((mkRat (130573) 1000000))⟩,
    ⟨19, true, ((mkRat (12761) 40000))⟩,
    ⟨35, true, ((mkRat (167651) 1000000))⟩,
    ⟨258, true, ((mkRat (57667) 250000))⟩,
    ⟨38, true, ((mkRat (16663) 40000))⟩,
    ⟨39, true, ((mkRat (20377) 125000))⟩,
    ⟨36, true, ((mkRat (66319) 250000))⟩,
    ⟨35, true, ((mkRat (41913) 250000))⟩,
    ⟨13, true, ((mkRat (360863) 1000000))⟩]
theorem bittt_node_rmmppmmmmStage0Records_eq : bittt_node_rmmppmmmmStage0Records = bittt_node_rmmppmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppmmmmStage0Area0_checked :
    bittt_node_rmmppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts5 bittt_node_rmmppmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage0Area1_checked :
    bittt_node_rmmppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts5 bittt_node_rmmppmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage0Area2_checked :
    bittt_node_rmmppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts5 bittt_node_rmmppmmmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage0Area3_checked :
    bittt_node_rmmppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts5 bittt_node_rmmppmmmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage0Area4_checked :
    bittt_node_rmmppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts5 bittt_node_rmmppmmmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage0Area5_checked :
    bittt_node_rmmppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts5 bittt_node_rmmppmmmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage0Area6_checked :
    bittt_node_rmmppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts5 bittt_node_rmmppmmmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage0Area7_checked :
    bittt_node_rmmppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts5 bittt_node_rmmppmmmmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage0Area8_checked :
    bittt_node_rmmppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts5 bittt_node_rmmppmmmmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage0Area9_checked :
    bittt_node_rmmppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts5 bittt_node_rmmppmmmmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage0Area10_checked :
    bittt_node_rmmppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts5 bittt_node_rmmppmmmmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage0Area11_checked :
    bittt_node_rmmppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts5 bittt_node_rmmppmmmmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage0Area12_checked :
    bittt_node_rmmppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts5 bittt_node_rmmppmmmmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage0Area13_checked :
    bittt_node_rmmppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts5 bittt_node_rmmppmmmmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage0Area14_checked :
    bittt_node_rmmppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts5 bittt_node_rmmppmmmmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage0Area15_checked :
    bittt_node_rmmppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts5 bittt_node_rmmppmmmmStage0Records (180,7) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage0Area_checked :
    bittt_node_rmmppmmmmStage0.area.check .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 7)] bittt_node_rmmppmmmmStage0Records_eq (by decide +kernel) bittt_node_rmmppmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmmmStage0Area0_checked, bittt_node_rmmppmmmmStage0Area1_checked, bittt_node_rmmppmmmmStage0Area2_checked, bittt_node_rmmppmmmmStage0Area3_checked, bittt_node_rmmppmmmmStage0Area4_checked, bittt_node_rmmppmmmmStage0Area5_checked, bittt_node_rmmppmmmmStage0Area6_checked, bittt_node_rmmppmmmmStage0Area7_checked, bittt_node_rmmppmmmmStage0Area8_checked, bittt_node_rmmppmmmmStage0Area9_checked, bittt_node_rmmppmmmmStage0Area10_checked, bittt_node_rmmppmmmmStage0Area11_checked, bittt_node_rmmppmmmmStage0Area12_checked, bittt_node_rmmppmmmmStage0Area13_checked, bittt_node_rmmppmmmmStage0Area14_checked, bittt_node_rmmppmmmmStage0Area15_checked]

theorem bittt_node_rmmppmmmmStage0Factors0_checked :
    (listSlice bittt_node_rmmppmmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts5 bittt_node_rmmppmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage0Factors1_checked :
    (listSlice bittt_node_rmmppmmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts5 bittt_node_rmmppmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage0Factors2_checked :
    (listSlice bittt_node_rmmppmmmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts5 bittt_node_rmmppmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage0Factors3_checked :
    (listSlice bittt_node_rmmppmmmmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts5 bittt_node_rmmppmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage0Factors4_checked :
    (listSlice bittt_node_rmmppmmmmStage0.coordinate.factors (32,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts5 bittt_node_rmmppmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage0Factors5_checked :
    (listSlice bittt_node_rmmppmmmmStage0.coordinate.factors (40,1)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts5 bittt_node_rmmppmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage0Factors_checked : bittt_node_rmmppmmmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts5 bittt_node_rmmppmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmmmStage0Factors0_checked, bittt_node_rmmppmmmmStage0Factors1_checked, bittt_node_rmmppmmmmStage0Factors2_checked, bittt_node_rmmppmmmmStage0Factors3_checked, bittt_node_rmmppmmmmStage0Factors4_checked, bittt_node_rmmppmmmmStage0Factors5_checked]

def bittt_node_rmmppmmmmStage0CutData1 : List Cut := (bittt_node_rmmppmmmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppmmmmStage0CutBox1 : Box := [((mkRat (360863) 1000000), 1), ((mkRat (288179) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (434947) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppmmmmStage0Cut1_checked : fastRefineBox (bittt_node_rmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0CutData1 = some bittt_node_rmmppmmmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppmmmmStage0CutData2 : List Cut := (bittt_node_rmmppmmmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppmmmmStage0CutBox2 : Box := [((mkRat (361643) 1000000), 1), ((mkRat (288179) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (417271) 500000)), ((mkRat (25237) 100000), (mkRat (426039) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (434947) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (7057) 20000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (168537) 200000))]
theorem bittt_node_rmmppmmmmStage0Cut2_checked : fastRefineBox (bittt_node_rmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage0CutBox1 bittt_node_rmmppmmmmStage0CutData2 = some bittt_node_rmmppmmmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppmmmmStage0CutData3 : List Cut := (bittt_node_rmmppmmmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppmmmmStage0CutBox3 : Box := [((mkRat (361643) 1000000), 1), ((mkRat (288179) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (105979) 1000000), (mkRat (188403) 250000)), ((mkRat (177907) 1000000), (mkRat (407) 500)), ((mkRat (30247) 100000), (mkRat (417271) 500000)), ((mkRat (25237) 100000), (mkRat (426039) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (434947) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (7057) 20000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (168537) 200000))]
theorem bittt_node_rmmppmmmmStage0Cut3_checked : fastRefineBox (bittt_node_rmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage0CutBox2 bittt_node_rmmppmmmmStage0CutData3 = some bittt_node_rmmppmmmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppmmmmStage0CutData4 : List Cut := (bittt_node_rmmppmmmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppmmmmStage0CutBox4 : Box := [((mkRat (361643) 1000000), 1), ((mkRat (288179) 1000000), 1), ((mkRat (93) 1000), (mkRat (75611) 250000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (105979) 1000000), (mkRat (223809) 1000000)), ((mkRat (177907) 1000000), (mkRat (407) 500)), ((mkRat (30247) 100000), (mkRat (417271) 500000)), ((mkRat (25237) 100000), (mkRat (426039) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (434947) 1000000), (mkRat (441077) 500000)), ((mkRat (44023) 50000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (168537) 200000))]
theorem bittt_node_rmmppmmmmStage0Cut4_checked : fastRefineBox (bittt_node_rmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage0CutBox3 bittt_node_rmmppmmmmStage0CutData4 = some bittt_node_rmmppmmmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppmmmmStage0CutData5 : List Cut := (bittt_node_rmmppmmmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppmmmmStage0CutBox5 : Box := [((mkRat (361643) 1000000), 1), ((mkRat (288179) 1000000), 1), ((mkRat (93) 1000), (mkRat (75611) 250000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (105979) 1000000), (mkRat (223809) 1000000)), ((mkRat (177907) 1000000), (mkRat (648733) 1000000)), ((mkRat (30247) 100000), (mkRat (335843) 500000)), ((mkRat (58681) 200000), (mkRat (822499) 1000000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (434947) 1000000), (mkRat (441077) 500000)), ((mkRat (44023) 50000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (168537) 200000))]
theorem bittt_node_rmmppmmmmStage0Cut5_checked : fastRefineBox (bittt_node_rmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage0CutBox4 bittt_node_rmmppmmmmStage0CutData5 = some bittt_node_rmmppmmmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppmmmmStage0CutData6 : List Cut := (bittt_node_rmmppmmmmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppmmmmStage0CutBox6 : Box := [((mkRat (103883) 250000), (mkRat (453209) 500000)), ((mkRat (153747) 500000), (mkRat (122473) 125000)), ((mkRat (93) 1000), (mkRat (75611) 250000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (105979) 1000000), (mkRat (223809) 1000000)), ((mkRat (180619) 1000000), (mkRat (648733) 1000000)), ((mkRat (30247) 100000), (mkRat (335843) 500000)), ((mkRat (58681) 200000), (mkRat (822499) 1000000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (434947) 1000000), (mkRat (441077) 500000)), ((mkRat (44023) 50000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (168537) 200000))]
theorem bittt_node_rmmppmmmmStage0Cut6_checked : fastRefineBox (bittt_node_rmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage0CutBox5 bittt_node_rmmppmmmmStage0CutData6 = some bittt_node_rmmppmmmmStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmppmmmmStage0CutData7 : List Cut := (bittt_node_rmmppmmmmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmppmmmmStage0CutBox7 : Box := [((mkRat (103883) 250000), (mkRat (453209) 500000)), ((mkRat (153747) 500000), (mkRat (122473) 125000)), ((mkRat (93) 1000), (mkRat (75611) 250000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (105979) 1000000), (mkRat (223809) 1000000)), ((mkRat (184751) 1000000), (mkRat (648733) 1000000)), ((mkRat (61561) 200000), (mkRat (335843) 500000)), ((mkRat (58681) 200000), (mkRat (822499) 1000000)), ((mkRat (91407) 125000), 1), ((mkRat (214457) 500000), (mkRat (11027) 12500)), ((mkRat (434947) 1000000), (mkRat (441077) 500000)), ((mkRat (44023) 50000), 1), ((mkRat (90393) 125000), (mkRat (868831) 1000000)), ((mkRat (313381) 1000000), (mkRat (163119) 200000))]
theorem bittt_node_rmmppmmmmStage0Cut7_checked : fastRefineBox (bittt_node_rmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage0CutBox6 bittt_node_rmmppmmmmStage0CutData7 = some bittt_node_rmmppmmmmStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmppmmmmStage0CutData8 : List Cut := (bittt_node_rmmppmmmmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmppmmmmStage0CutBox8 : Box := [((mkRat (103883) 250000), (mkRat (453209) 500000)), ((mkRat (153747) 500000), (mkRat (122473) 125000)), ((mkRat (93) 1000), (mkRat (75611) 250000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (110181) 1000000), (mkRat (223809) 1000000)), ((mkRat (215393) 1000000), (mkRat (648733) 1000000)), ((mkRat (77671) 250000), (mkRat (335843) 500000)), ((mkRat (340693) 1000000), (mkRat (822499) 1000000)), ((mkRat (91407) 125000), 1), ((mkRat (214457) 500000), (mkRat (11027) 12500)), ((mkRat (434947) 1000000), (mkRat (441077) 500000)), ((mkRat (44023) 50000), 1), ((mkRat (90393) 125000), (mkRat (868831) 1000000)), ((mkRat (313381) 1000000), (mkRat (163119) 200000))]
theorem bittt_node_rmmppmmmmStage0Cut8_checked : fastRefineBox (bittt_node_rmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage0CutBox7 bittt_node_rmmppmmmmStage0CutData8 = some bittt_node_rmmppmmmmStage0CutBox8 := by
  decide +kernel

def bittt_node_rmmppmmmmStage0CutData9 : List Cut := (bittt_node_rmmppmmmmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmmppmmmmStage0CutBox9 : Box := [((mkRat (103883) 250000), (mkRat (453209) 500000)), ((mkRat (153747) 500000), (mkRat (122473) 125000)), ((mkRat (93) 1000), (mkRat (228197) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (110181) 1000000), (mkRat (109469) 500000)), ((mkRat (215393) 1000000), (mkRat (157751) 250000)), ((mkRat (77671) 250000), (mkRat (66021) 100000)), ((mkRat (340693) 1000000), (mkRat (822499) 1000000)), ((mkRat (91407) 125000), 1), ((mkRat (214457) 500000), (mkRat (11027) 12500)), ((mkRat (434947) 1000000), (mkRat (441077) 500000)), ((mkRat (889143) 1000000), 1), ((mkRat (90393) 125000), (mkRat (868831) 1000000)), ((mkRat (313381) 1000000), (mkRat (163119) 200000))]
theorem bittt_node_rmmppmmmmStage0Cut9_checked : fastRefineBox (bittt_node_rmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage0CutBox8 bittt_node_rmmppmmmmStage0CutData9 = some bittt_node_rmmppmmmmStage0CutBox9 := by
  decide +kernel

def bittt_node_rmmppmmmmStage0CutData10 : List Cut := (bittt_node_rmmppmmmmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmmppmmmmStage0CutBox10 : Box := [((mkRat (103883) 250000), (mkRat (453209) 500000)), ((mkRat (203771) 500000), (mkRat (453209) 500000)), ((mkRat (102601) 1000000), (mkRat (228197) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (110181) 1000000), (mkRat (109469) 500000)), ((mkRat (215393) 1000000), (mkRat (157751) 250000)), ((mkRat (77671) 250000), (mkRat (66021) 100000)), ((mkRat (340693) 1000000), (mkRat (770009) 1000000)), ((mkRat (91407) 125000), 1), ((mkRat (214457) 500000), (mkRat (11027) 12500)), ((mkRat (6907) 15625), (mkRat (441077) 500000)), ((mkRat (889143) 1000000), 1), ((mkRat (90393) 125000), (mkRat (868831) 1000000)), ((mkRat (313381) 1000000), (mkRat (163119) 200000))]
theorem bittt_node_rmmppmmmmStage0Cut10_checked : fastRefineBox (bittt_node_rmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage0CutBox9 bittt_node_rmmppmmmmStage0CutData10 = some bittt_node_rmmppmmmmStage0CutBox10 := by
  decide +kernel

def bittt_node_rmmppmmmmStage0CutData11 : List Cut := (bittt_node_rmmppmmmmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmmppmmmmStage0CutBox11 : Box := [((mkRat (103883) 250000), (mkRat (453209) 500000)), ((mkRat (203771) 500000), (mkRat (453209) 500000)), ((mkRat (102601) 1000000), (mkRat (228197) 1000000)), ((mkRat (102601) 1000000), (mkRat (91249) 226750)), ((mkRat (110181) 1000000), (mkRat (109469) 500000)), ((mkRat (215393) 1000000), (mkRat (157751) 250000)), ((mkRat (77671) 250000), (mkRat (66021) 100000)), ((mkRat (340693) 1000000), (mkRat (770009) 1000000)), ((mkRat (733889) 1000000), 1), ((mkRat (214457) 500000), (mkRat (880479) 1000000)), ((mkRat (224103) 500000), (mkRat (440351) 500000)), ((mkRat (889143) 1000000), 1), ((mkRat (90393) 125000), (mkRat (868831) 1000000)), ((mkRat (313381) 1000000), (mkRat (163119) 200000))]
theorem bittt_node_rmmppmmmmStage0Cut11_checked : fastRefineBox (bittt_node_rmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage0CutBox10 bittt_node_rmmppmmmmStage0CutData11 = some bittt_node_rmmppmmmmStage0CutBox11 := by
  decide +kernel

def bittt_node_rmmppmmmmStage0CutData12 : List Cut := (bittt_node_rmmppmmmmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmmppmmmmStage0CutBox12 : Box := [((mkRat (424777) 1000000), (mkRat (224707) 250000)), ((mkRat (203771) 500000), (mkRat (453209) 500000)), ((mkRat (102601) 1000000), (mkRat (228197) 1000000)), ((mkRat (102601) 1000000), (mkRat (91249) 226750)), ((mkRat (110181) 1000000), (mkRat (109469) 500000)), ((mkRat (215393) 1000000), (mkRat (157751) 250000)), ((mkRat (77671) 250000), (mkRat (66021) 100000)), ((mkRat (340693) 1000000), (mkRat (770009) 1000000)), ((mkRat (733889) 1000000), 1), ((mkRat (87703) 200000), (mkRat (880479) 1000000)), ((mkRat (224103) 500000), (mkRat (440351) 500000)), ((mkRat (889143) 1000000), 1), ((mkRat (90393) 125000), (mkRat (868831) 1000000)), ((mkRat (168701) 500000), (mkRat (20343) 25000))]
theorem bittt_node_rmmppmmmmStage0Cut12_checked : fastRefineBox (bittt_node_rmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage0CutBox11 bittt_node_rmmppmmmmStage0CutData12 = some bittt_node_rmmppmmmmStage0CutBox12 := by
  decide +kernel

def bittt_node_rmmppmmmmStage0CutData13 : List Cut := (bittt_node_rmmppmmmmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmmppmmmmStage0CutBox13 : Box := [((mkRat (424777) 1000000), (mkRat (224707) 250000)), ((mkRat (203771) 500000), (mkRat (453209) 500000)), ((mkRat (102601) 1000000), (mkRat (228197) 1000000)), ((mkRat (102601) 1000000), (mkRat (91249) 226750)), ((mkRat (115099) 1000000), (mkRat (109469) 500000)), ((mkRat (221799) 1000000), (mkRat (157751) 250000)), ((mkRat (77671) 250000), (mkRat (66021) 100000)), ((mkRat (185489) 500000), (mkRat (770009) 1000000)), ((mkRat (733889) 1000000), 1), ((mkRat (87703) 200000), (mkRat (880479) 1000000)), ((mkRat (224103) 500000), (mkRat (440351) 500000)), ((mkRat (889143) 1000000), 1), ((mkRat (90393) 125000), (mkRat (432577) 500000)), ((mkRat (168701) 500000), (mkRat (20343) 25000))]
theorem bittt_node_rmmppmmmmStage0Cut13_checked : fastRefineBox (bittt_node_rmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage0CutBox12 bittt_node_rmmppmmmmStage0CutData13 = some bittt_node_rmmppmmmmStage0CutBox13 := by
  decide +kernel

def bittt_node_rmmppmmmmStage0CutData14 : List Cut := (bittt_node_rmmppmmmmStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmmppmmmmStage0CutBox14 : Box := [((mkRat (424777) 1000000), (mkRat (224707) 250000)), ((mkRat (203771) 500000), (mkRat (453209) 500000)), ((mkRat (102601) 1000000), (mkRat (214787) 1000000)), ((mkRat (102601) 1000000), (mkRat (91249) 226750)), ((mkRat (115099) 1000000), (mkRat (210809) 1000000)), ((mkRat (221799) 1000000), (mkRat (157751) 250000)), ((mkRat (158531) 500000), (mkRat (66021) 100000)), ((mkRat (185489) 500000), (mkRat (770009) 1000000)), ((mkRat (733889) 1000000), 1), ((mkRat (87703) 200000), (mkRat (880479) 1000000)), ((mkRat (224103) 500000), (mkRat (440351) 500000)), ((mkRat (889143) 1000000), 1), ((mkRat (728617) 1000000), (mkRat (432577) 500000)), ((mkRat (168701) 500000), (mkRat (788523) 1000000))]
theorem bittt_node_rmmppmmmmStage0Cut14_checked : fastRefineBox (bittt_node_rmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage0CutBox13 bittt_node_rmmppmmmmStage0CutData14 = some bittt_node_rmmppmmmmStage0CutBox14 := by
  decide +kernel

def bittt_node_rmmppmmmmStage0CutData15 : List Cut := (bittt_node_rmmppmmmmStage0.coordinate.updates.drop 70).take 5
def bittt_node_rmmppmmmmStage0CutBox15 : Box := [((mkRat (424777) 1000000), (mkRat (224707) 250000)), ((mkRat (203771) 500000), (mkRat (224707) 250000)), ((mkRat (102601) 1000000), (mkRat (214787) 1000000)), ((mkRat (102601) 1000000), (mkRat (91249) 226750)), ((mkRat (115099) 1000000), (mkRat (210809) 1000000)), ((mkRat (221799) 1000000), (mkRat (626323) 1000000)), ((mkRat (158531) 500000), (mkRat (26137) 40000)), ((mkRat (185489) 500000), (mkRat (759699) 1000000)), ((mkRat (733889) 1000000), 1), ((mkRat (87703) 200000), (mkRat (880479) 1000000)), ((mkRat (224103) 500000), (mkRat (440351) 500000)), ((mkRat (902939) 1000000), 1), ((mkRat (728617) 1000000), (mkRat (432577) 500000)), ((mkRat (168701) 500000), (mkRat (788523) 1000000))]
theorem bittt_node_rmmppmmmmStage0Cut15_checked : fastRefineBox (bittt_node_rmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage0CutBox14 bittt_node_rmmppmmmmStage0CutData15 = some bittt_node_rmmppmmmmStage0CutBox15 := by
  decide +kernel

def bittt_node_rmmppmmmmStage0CutData16 : List Cut := (bittt_node_rmmppmmmmStage0.coordinate.updates.drop 75).take 2
def bittt_node_rmmppmmmmStage0CutBox16 : Box := [((mkRat (424777) 1000000), (mkRat (224707) 250000)), ((mkRat (203771) 500000), (mkRat (224707) 250000)), ((mkRat (102601) 1000000), (mkRat (214787) 1000000)), ((mkRat (102601) 1000000), (mkRat (99007) 250000)), ((mkRat (115099) 1000000), (mkRat (210809) 1000000)), ((mkRat (221799) 1000000), (mkRat (626323) 1000000)), ((mkRat (158531) 500000), (mkRat (26137) 40000)), ((mkRat (185489) 500000), (mkRat (759699) 1000000)), ((mkRat (733889) 1000000), 1), ((mkRat (87703) 200000), (mkRat (880479) 1000000)), ((mkRat (449421) 1000000), (mkRat (440351) 500000)), ((mkRat (902939) 1000000), 1), ((mkRat (728617) 1000000), (mkRat (432577) 500000)), ((mkRat (168701) 500000), (mkRat (788523) 1000000))]
theorem bittt_node_rmmppmmmmStage0Cut16_checked : fastRefineBox (bittt_node_rmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage0CutBox15 bittt_node_rmmppmmmmStage0CutData16 = some bittt_node_rmmppmmmmStage0CutBox16 := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0.coordinate.updates = some bittt_node_rmmppmmmmStage0.coordinate.final := by
  let chunks := bittt_node_rmmppmmmmStage0CutData1 ++ (bittt_node_rmmppmmmmStage0CutData2 ++ (bittt_node_rmmppmmmmStage0CutData3 ++ (bittt_node_rmmppmmmmStage0CutData4 ++ (bittt_node_rmmppmmmmStage0CutData5 ++ (bittt_node_rmmppmmmmStage0CutData6 ++ (bittt_node_rmmppmmmmStage0CutData7 ++ (bittt_node_rmmppmmmmStage0CutData8 ++ (bittt_node_rmmppmmmmStage0CutData9 ++ (bittt_node_rmmppmmmmStage0CutData10 ++ (bittt_node_rmmppmmmmStage0CutData11 ++ (bittt_node_rmmppmmmmStage0CutData12 ++ (bittt_node_rmmppmmmmStage0CutData13 ++ (bittt_node_rmmppmmmmStage0CutData14 ++ (bittt_node_rmmppmmmmStage0CutData15 ++ (bittt_node_rmmppmmmmStage0CutData16)))))))))))))))
  have hUpdates : chunks = bittt_node_rmmppmmmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppmmmmStage0CutBox16 = bittt_node_rmmppmmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage0Input updates = some bittt_node_rmmppmmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppmmmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppmmmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppmmmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppmmmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppmmmmStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmppmmmmStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmppmmmmStage0Cut7_checked (fastRefineBox_compose bittt_node_rmmppmmmmStage0Cut8_checked (fastRefineBox_compose bittt_node_rmmppmmmmStage0Cut9_checked (fastRefineBox_compose bittt_node_rmmppmmmmStage0Cut10_checked (fastRefineBox_compose bittt_node_rmmppmmmmStage0Cut11_checked (fastRefineBox_compose bittt_node_rmmppmmmmStage0Cut12_checked (fastRefineBox_compose bittt_node_rmmppmmmmStage0Cut13_checked (fastRefineBox_compose bittt_node_rmmppmmmmStage0Cut14_checked (fastRefineBox_compose bittt_node_rmmppmmmmStage0Cut15_checked (bittt_node_rmmppmmmmStage0Cut16_checked)))))))))))))))))

theorem bittt_node_rmmppmmmmStage0Coordinate_checked :
    bittt_node_rmmppmmmmStage0.coordinate.check .bittt bittt_node_rmmppmmmmStage0Input bittt_node_rmmppmmmmStage0Facts5 bittt_node_rmmppmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppmmmmStage0Factors_checked bittt_node_rmmppmmmmStage0Cuts_checked

theorem bittt_node_rmmppmmmmStage0_checked : bittt_node_rmmppmmmmStage0.check .bittt bittt_node_rmmppmmmmStage0Input (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppmmmmStage0Signs_checked bittt_node_rmmppmmmmStage0Area_checked (bittt_node_rmmppmmmmStage0Records_eq ▸ bittt_node_rmmppmmmmStage0Coordinate_checked)

def bittt_node_rmmppmmmmStage1Input : Box := [((mkRat (424777) 1000000), (mkRat (224707) 250000)), ((mkRat (203771) 500000), (mkRat (224707) 250000)), ((mkRat (102601) 1000000), (mkRat (214787) 1000000)), ((mkRat (102601) 1000000), (mkRat (99007) 250000)), ((mkRat (115099) 1000000), (mkRat (210809) 1000000)), ((mkRat (221799) 1000000), (mkRat (626323) 1000000)), ((mkRat (158531) 500000), (mkRat (26137) 40000)), ((mkRat (185489) 500000), (mkRat (759699) 1000000)), ((mkRat (733889) 1000000), 1), ((mkRat (87703) 200000), (mkRat (880479) 1000000)), ((mkRat (449421) 1000000), (mkRat (440351) 500000)), ((mkRat (902939) 1000000), 1), ((mkRat (728617) 1000000), (mkRat (432577) 500000)), ((mkRat (168701) 500000), (mkRat (788523) 1000000))]

def bittt_node_rmmppmmmmStage1Facts0 : List SFact := (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmmppmmmmStage1SignData1 : List SignStep := (bittt_node_rmmppmmmmStage1.signs.drop 0).take 8
def bittt_node_rmmppmmmmStage1Facts1 : List SFact := bittt_node_rmmppmmmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmStage1Facts0
theorem bittt_node_rmmppmmmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppmmmmStage1Input bittt_node_rmmppmmmmStage1Facts0 bittt_node_rmmppmmmmStage1SignData1 = some bittt_node_rmmppmmmmStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppmmmmStage1SignData2 : List SignStep := (bittt_node_rmmppmmmmStage1.signs.drop 8).take 8
def bittt_node_rmmppmmmmStage1Facts2 : List SFact := bittt_node_rmmppmmmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmStage1Facts1
theorem bittt_node_rmmppmmmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppmmmmStage1Input bittt_node_rmmppmmmmStage1Facts1 bittt_node_rmmppmmmmStage1SignData2 = some bittt_node_rmmppmmmmStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppmmmmStage1SignData3 : List SignStep := (bittt_node_rmmppmmmmStage1.signs.drop 16).take 8
def bittt_node_rmmppmmmmStage1Facts3 : List SFact := bittt_node_rmmppmmmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmStage1Facts2
theorem bittt_node_rmmppmmmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppmmmmStage1Input bittt_node_rmmppmmmmStage1Facts2 bittt_node_rmmppmmmmStage1SignData3 = some bittt_node_rmmppmmmmStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppmmmmStage1SignData4 : List SignStep := (bittt_node_rmmppmmmmStage1.signs.drop 24).take 8
def bittt_node_rmmppmmmmStage1Facts4 : List SFact := bittt_node_rmmppmmmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmStage1Facts3
theorem bittt_node_rmmppmmmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppmmmmStage1Input bittt_node_rmmppmmmmStage1Facts3 bittt_node_rmmppmmmmStage1SignData4 = some bittt_node_rmmppmmmmStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppmmmmStage1SignData5 : List SignStep := (bittt_node_rmmppmmmmStage1.signs.drop 32).take 8
def bittt_node_rmmppmmmmStage1Facts5 : List SFact := bittt_node_rmmppmmmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmStage1Facts4
theorem bittt_node_rmmppmmmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppmmmmStage1Input bittt_node_rmmppmmmmStage1Facts4 bittt_node_rmmppmmmmStage1SignData5 = some bittt_node_rmmppmmmmStage1Facts5 := by
  decide +kernel

def bittt_node_rmmppmmmmStage1SignData6 : List SignStep := (bittt_node_rmmppmmmmStage1.signs.drop 40).take 1
def bittt_node_rmmppmmmmStage1Facts6 : List SFact := bittt_node_rmmppmmmmStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmStage1Facts5
theorem bittt_node_rmmppmmmmStage1Signs6_checked :
    replaySigns .bittt bittt_node_rmmppmmmmStage1Input bittt_node_rmmppmmmmStage1Facts5 bittt_node_rmmppmmmmStage1SignData6 = some bittt_node_rmmppmmmmStage1Facts6 := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppmmmmStage1Input bittt_node_rmmppmmmmStage1Facts0 bittt_node_rmmppmmmmStage1.signs = some bittt_node_rmmppmmmmStage1Facts6 := by
  let chunks := bittt_node_rmmppmmmmStage1SignData1 ++ (bittt_node_rmmppmmmmStage1SignData2 ++ (bittt_node_rmmppmmmmStage1SignData3 ++ (bittt_node_rmmppmmmmStage1SignData4 ++ (bittt_node_rmmppmmmmStage1SignData5 ++ (bittt_node_rmmppmmmmStage1SignData6)))))
  have hSteps : chunks = bittt_node_rmmppmmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppmmmmStage1Input bittt_node_rmmppmmmmStage1Facts0 steps = some bittt_node_rmmppmmmmStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rmmppmmmmStage1Signs1_checked (replaySigns_compose bittt_node_rmmppmmmmStage1Signs2_checked (replaySigns_compose bittt_node_rmmppmmmmStage1Signs3_checked (replaySigns_compose bittt_node_rmmppmmmmStage1Signs4_checked (replaySigns_compose bittt_node_rmmppmmmmStage1Signs5_checked (bittt_node_rmmppmmmmStage1Signs6_checked))))))

theorem bittt_node_rmmppmmmmStage1Seeds0_checked :
    (listSlice bittt_node_rmmppmmmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmStage1Input bittt_node_rmmppmmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage1Seeds1_checked :
    (listSlice bittt_node_rmmppmmmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmStage1Input bittt_node_rmmppmmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage1Seeds2_checked :
    (listSlice bittt_node_rmmppmmmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmStage1Input bittt_node_rmmppmmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage1Seeds3_checked :
    (listSlice bittt_node_rmmppmmmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmStage1Input bittt_node_rmmppmmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage1Seeds4_checked :
    (listSlice bittt_node_rmmppmmmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmStage1Input bittt_node_rmmppmmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage1Seeds5_checked :
    (listSlice bittt_node_rmmppmmmmStage1.area.seeds (40,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmStage1Input bittt_node_rmmppmmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage1Seeds_checked : bittt_node_rmmppmmmmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmStage1Input bittt_node_rmmppmmmmStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmmmStage1Seeds0_checked, bittt_node_rmmppmmmmStage1Seeds1_checked, bittt_node_rmmppmmmmStage1Seeds2_checked, bittt_node_rmmppmmmmStage1Seeds3_checked, bittt_node_rmmppmmmmStage1Seeds4_checked, bittt_node_rmmppmmmmStage1Seeds5_checked]

def bittt_node_rmmppmmmmStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (228734583491) 250000000000))⟩,
    ⟨38, true, ((mkRat (356887829763) 500000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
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
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (279) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (989473034799) 1000000000000))⟩,
    ⟨38, false, ((mkRat (953888955979) 1000000000000))⟩,
    ⟨48, false, ((mkRat (788059555661) 1000000000000))⟩,
    ⟨348, false, ((mkRat (698267059299) 1000000000000))⟩,
    ⟨358, false, ((mkRat (155977837899) 200000000000))⟩,
    ⟨367, false, ((mkRat (132810611391) 250000000000))⟩,
    ⟨389, false, ((mkRat (215527543119) 1000000000000))⟩,
    ⟨459, false, ((mkRat (590776467607) 1000000000000))⟩,
    ⟨578, false, ((mkRat (616177916549) 1000000000000))⟩,
    ⟨36, false, ((mkRat (308737) 500000))⟩,
    ⟨356, false, ((mkRat (40789) 100000))⟩,
    ⟨359, false, ((mkRat (40789) 100000))⟩,
    ⟨35, true, ((mkRat (96103) 500000))⟩,
    ⟨39, true, ((mkRat (216923) 1000000))⟩,
    ⟨359, true, ((mkRat (12959) 100000))⟩,
    ⟨356, true, ((mkRat (29371) 200000))⟩,
    ⟨678, true, ((mkRat (5089) 40000))⟩,
    ⟨489, true, ((mkRat (5089) 40000))⟩,
    ⟨345, true, ((mkRat (66571) 200000))⟩,
    ⟨368, false, ((mkRat (108007) 200000))⟩,
    ⟨357, true, ((mkRat (31559) 100000))⟩,
    ⟨578, true, ((mkRat (12529) 40000))⟩,
    ⟨35, false, ((mkRat (563619) 1000000))⟩,
    ⟨58, false, ((mkRat (381803) 1000000))⟩,
    ⟨359, true, ((mkRat (136763) 1000000))⟩,
    ⟨39, false, ((mkRat (566103) 1000000))⟩,
    ⟨359, true, ((mkRat (36201) 250000))⟩,
    ⟨36, true, ((mkRat (309869) 1000000))⟩,
    ⟨678, true, ((mkRat (127667) 1000000))⟩,
    ⟨356, true, ((mkRat (152377) 1000000))⟩,
    ⟨368, false, ((mkRat (106087) 200000))⟩,
    ⟨46, false, ((mkRat (117321) 200000))⟩,
    ⟨345, true, ((mkRat (338377) 1000000))⟩,
    ⟨357, true, ((mkRat (82701) 250000))⟩,
    ⟨578, true, ((mkRat (313667) 1000000))⟩,
    ⟨35, true, ((mkRat (9709) 50000))⟩,
    ⟨359, true, ((mkRat (148393) 1000000))⟩,
    ⟨458, true, ((mkRat (170347) 1000000))⟩,
    ⟨356, true, ((mkRat (77337) 500000))⟩,
    ⟨89, true, ((mkRat (74917) 500000))⟩,
    ⟨489, true, ((mkRat (1109) 8000))⟩,
    ⟨48, true, ((mkRat (356347) 1000000))⟩,
    ⟨345, true, ((mkRat (170337) 500000))⟩,
    ⟨348, true, ((mkRat (2597) 8000))⟩,
    ⟨357, true, ((mkRat (334393) 1000000))⟩,
    ⟨35, false, ((mkRat (2779) 5000))⟩,
    ⟨468, true, ((mkRat (62513) 500000))⟩,
    ⟨489, true, ((mkRat (27831) 200000))⟩,
    ⟨359, true, ((mkRat (37199) 250000))⟩,
    ⟨36, true, ((mkRat (311221) 1000000))⟩,
    ⟨678, true, ((mkRat (127737) 1000000))⟩,
    ⟨356, true, ((mkRat (31043) 200000))⟩,
    ⟨46, false, ((mkRat (585253) 1000000))⟩,
    ⟨345, true, ((mkRat (68243) 200000))⟩,
    ⟨348, true, ((mkRat (65031) 200000))⟩,
    ⟨357, true, ((mkRat (83699) 250000))⟩,
    ⟨578, true, ((mkRat (313737) 1000000))⟩,
    ⟨35, true, ((mkRat (194843) 1000000))⟩,
    ⟨359, true, ((mkRat (14889) 100000))⟩,
    ⟨458, true, ((mkRat (86609) 500000))⟩,
    ⟨356, true, ((mkRat (38819) 250000))⟩,
    ⟨48, true, ((mkRat (179609) 500000))⟩,
    ⟨345, true, ((mkRat (85319) 250000))⟩,
    ⟨357, true, ((mkRat (33489) 100000))⟩,
    ⟨35, false, ((mkRat (277599) 500000))⟩,
    ⟨468, true, ((mkRat (62723) 500000))⟩,
    ⟨489, true, ((mkRat (139321) 1000000))⟩,
    ⟨359, true, ((mkRat (148901) 1000000))⟩,
    ⟨36, true, ((mkRat (77919) 250000))⟩,
    ⟨678, true, ((mkRat (31937) 250000))⟩,
    ⟨356, true, ((mkRat (15529) 100000))⟩,
    ⟨46, false, ((mkRat (292399) 500000))⟩,
    ⟨345, true, ((mkRat (34129) 100000))⟩,
    ⟨348, true, ((mkRat (325321) 1000000))⟩,
    ⟨357, true, ((mkRat (334901) 1000000))⟩,
    ⟨35, true, ((mkRat (195067) 1000000))⟩,
    ⟨359, true, ((mkRat (18613) 125000))⟩,
    ⟨458, true, ((mkRat (173419) 1000000))⟩,
    ⟨356, true, ((mkRat (38823) 250000))⟩,
    ⟨48, true, ((mkRat (359419) 1000000))⟩,
    ⟨345, true, ((mkRat (85323) 250000))⟩,
    ⟨357, true, ((mkRat (41863) 125000))⟩,
    ⟨35, false, ((mkRat (277591) 500000))⟩,
    ⟨468, true, ((mkRat (125511) 1000000))⟩,
    ⟨39, false, ((mkRat (565097) 1000000))⟩,
    ⟨489, true, ((mkRat (139361) 1000000))⟩,
    ⟨348, true, ((mkRat (325361) 1000000))⟩,
    ⟨468, true, ((mkRat (125523) 1000000))⟩,
    ⟨458, true, ((mkRat (10839) 62500))⟩,
    ⟨48, true, ((mkRat (5616) 15625))⟩,
    ⟨489, true, ((mkRat (13937) 100000))⟩,
    ⟨348, true, ((mkRat (32537) 100000))⟩,
    ⟨468, true, ((mkRat (62763) 500000))⟩,
    ⟨489, true, ((mkRat (139373) 1000000))⟩,
    ⟨348, true, ((mkRat (325373) 1000000))⟩]
theorem bittt_node_rmmppmmmmStage1Records_eq : bittt_node_rmmppmmmmStage1Records = bittt_node_rmmppmmmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppmmmmStage1Area0_checked :
    bittt_node_rmmppmmmmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmStage1Input bittt_node_rmmppmmmmStage1Facts6 bittt_node_rmmppmmmmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage1Area1_checked :
    bittt_node_rmmppmmmmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmStage1Input bittt_node_rmmppmmmmStage1Facts6 bittt_node_rmmppmmmmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage1Area2_checked :
    bittt_node_rmmppmmmmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmStage1Input bittt_node_rmmppmmmmStage1Facts6 bittt_node_rmmppmmmmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage1Area3_checked :
    bittt_node_rmmppmmmmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmStage1Input bittt_node_rmmppmmmmStage1Facts6 bittt_node_rmmppmmmmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage1Area4_checked :
    bittt_node_rmmppmmmmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmStage1Input bittt_node_rmmppmmmmStage1Facts6 bittt_node_rmmppmmmmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage1Area5_checked :
    bittt_node_rmmppmmmmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmStage1Input bittt_node_rmmppmmmmStage1Facts6 bittt_node_rmmppmmmmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage1Area6_checked :
    bittt_node_rmmppmmmmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmStage1Input bittt_node_rmmppmmmmStage1Facts6 bittt_node_rmmppmmmmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage1Area7_checked :
    bittt_node_rmmppmmmmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmStage1Input bittt_node_rmmppmmmmStage1Facts6 bittt_node_rmmppmmmmStage1Records (84,2) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage1Area_checked :
    bittt_node_rmmppmmmmStage1.area.check .bittt bittt_node_rmmppmmmmStage1Input bittt_node_rmmppmmmmStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppmmmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 2)] bittt_node_rmmppmmmmStage1Records_eq (by decide +kernel) bittt_node_rmmppmmmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmmmStage1Area0_checked, bittt_node_rmmppmmmmStage1Area1_checked, bittt_node_rmmppmmmmStage1Area2_checked, bittt_node_rmmppmmmmStage1Area3_checked, bittt_node_rmmppmmmmStage1Area4_checked, bittt_node_rmmppmmmmStage1Area5_checked, bittt_node_rmmppmmmmStage1Area6_checked, bittt_node_rmmppmmmmStage1Area7_checked]

theorem bittt_node_rmmppmmmmStage1Factors0_checked :
    (listSlice bittt_node_rmmppmmmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmStage1Input bittt_node_rmmppmmmmStage1Facts6 bittt_node_rmmppmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage1Factors1_checked :
    (listSlice bittt_node_rmmppmmmmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmStage1Input bittt_node_rmmppmmmmStage1Facts6 bittt_node_rmmppmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage1Factors2_checked :
    (listSlice bittt_node_rmmppmmmmStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmStage1Input bittt_node_rmmppmmmmStage1Facts6 bittt_node_rmmppmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage1Factors_checked : bittt_node_rmmppmmmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmStage1Input bittt_node_rmmppmmmmStage1Facts6 bittt_node_rmmppmmmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmmmStage1Factors0_checked, bittt_node_rmmppmmmmStage1Factors1_checked, bittt_node_rmmppmmmmStage1Factors2_checked]

def bittt_node_rmmppmmmmStage1CutData1 : List Cut := (bittt_node_rmmppmmmmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppmmmmStage1CutBox1 : Box := [((mkRat (424777) 1000000), (mkRat (224707) 250000)), ((mkRat (432987) 1000000), (mkRat (224707) 250000)), ((mkRat (25867) 250000), (mkRat (214787) 1000000)), ((mkRat (25867) 250000), (mkRat (99007) 250000)), ((mkRat (115099) 1000000), (mkRat (210809) 1000000)), ((mkRat (221799) 1000000), (mkRat (626323) 1000000)), ((mkRat (158531) 500000), (mkRat (26137) 40000)), ((mkRat (185489) 500000), (mkRat (759699) 1000000)), ((mkRat (46187) 62500), 1), ((mkRat (87703) 200000), (mkRat (880479) 1000000)), ((mkRat (226033) 500000), (mkRat (440351) 500000)), ((mkRat (902939) 1000000), 1), ((mkRat (728617) 1000000), (mkRat (432577) 500000)), ((mkRat (168701) 500000), (mkRat (788523) 1000000))]
theorem bittt_node_rmmppmmmmStage1Cut1_checked : fastRefineBox (bittt_node_rmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage1Input bittt_node_rmmppmmmmStage1CutData1 = some bittt_node_rmmppmmmmStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppmmmmStage1CutData2 : List Cut := (bittt_node_rmmppmmmmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmppmmmmStage1CutBox2 : Box := [((mkRat (441157) 1000000), (mkRat (893213) 1000000)), ((mkRat (432987) 1000000), (mkRat (224707) 250000)), ((mkRat (25867) 250000), (mkRat (214787) 1000000)), ((mkRat (25867) 250000), (mkRat (99007) 250000)), ((mkRat (115099) 1000000), (mkRat (210809) 1000000)), ((mkRat (221799) 1000000), (mkRat (626323) 1000000)), ((mkRat (158531) 500000), (mkRat (26137) 40000)), ((mkRat (185489) 500000), (mkRat (759699) 1000000)), ((mkRat (46187) 62500), 1), ((mkRat (87703) 200000), (mkRat (176057) 200000)), ((mkRat (58299) 125000), (mkRat (880311) 1000000)), ((mkRat (902939) 1000000), 1), ((mkRat (728617) 1000000), (mkRat (432577) 500000)), ((mkRat (168701) 500000), (mkRat (788523) 1000000))]
theorem bittt_node_rmmppmmmmStage1Cut2_checked : fastRefineBox (bittt_node_rmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage1CutBox1 bittt_node_rmmppmmmmStage1CutData2 = some bittt_node_rmmppmmmmStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmppmmmmStage1CutData3 : List Cut := (bittt_node_rmmppmmmmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmppmmmmStage1CutBox3 : Box := [((mkRat (441157) 1000000), (mkRat (893213) 1000000)), ((mkRat (432987) 1000000), (mkRat (224707) 250000)), ((mkRat (25867) 250000), (mkRat (214787) 1000000)), ((mkRat (25867) 250000), (mkRat (99007) 250000)), ((mkRat (115099) 1000000), (mkRat (210809) 1000000)), ((mkRat (221799) 1000000), (mkRat (626323) 1000000)), ((mkRat (158531) 500000), (mkRat (640843) 1000000)), ((mkRat (185489) 500000), (mkRat (759699) 1000000)), ((mkRat (46187) 62500), 1), ((mkRat (511997) 1000000), (mkRat (176057) 200000)), ((mkRat (58299) 125000), (mkRat (880311) 1000000)), ((mkRat (902939) 1000000), 1), ((mkRat (728617) 1000000), (mkRat (864417) 1000000)), ((mkRat (342047) 1000000), (mkRat (788523) 1000000))]
theorem bittt_node_rmmppmmmmStage1Cut3_checked : fastRefineBox (bittt_node_rmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage1CutBox2 bittt_node_rmmppmmmmStage1CutData3 = some bittt_node_rmmppmmmmStage1CutBox3 := by
  decide +kernel

def bittt_node_rmmppmmmmStage1CutData4 : List Cut := (bittt_node_rmmppmmmmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmmppmmmmStage1CutBox4 : Box := [((mkRat (441157) 1000000), (mkRat (893213) 1000000)), ((mkRat (432987) 1000000), (mkRat (224707) 250000)), ((mkRat (25867) 250000), (mkRat (214787) 1000000)), ((mkRat (25867) 250000), (mkRat (99007) 250000)), ((mkRat (115949) 1000000), (mkRat (210809) 1000000)), ((mkRat (224573) 1000000), (mkRat (300231) 500000)), ((mkRat (158531) 500000), (mkRat (640843) 1000000)), ((mkRat (47339) 125000), (mkRat (755119) 1000000)), ((mkRat (46187) 62500), 1), ((mkRat (511997) 1000000), (mkRat (176057) 200000)), ((mkRat (58299) 125000), (mkRat (880311) 1000000)), ((mkRat (902939) 1000000), 1), ((mkRat (728617) 1000000), (mkRat (864417) 1000000)), ((mkRat (342047) 1000000), (mkRat (788523) 1000000))]
theorem bittt_node_rmmppmmmmStage1Cut4_checked : fastRefineBox (bittt_node_rmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage1CutBox3 bittt_node_rmmppmmmmStage1CutData4 = some bittt_node_rmmppmmmmStage1CutBox4 := by
  decide +kernel

def bittt_node_rmmppmmmmStage1CutData5 : List Cut := (bittt_node_rmmppmmmmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmmppmmmmStage1CutBox5 : Box := [((mkRat (441157) 1000000), (mkRat (893213) 1000000)), ((mkRat (432987) 1000000), (mkRat (224707) 250000)), ((mkRat (25867) 250000), (mkRat (8539) 40000)), ((mkRat (25867) 250000), (mkRat (99007) 250000)), ((mkRat (115949) 1000000), (mkRat (209739) 1000000)), ((mkRat (224573) 1000000), (mkRat (300231) 500000)), ((mkRat (39773) 125000), (mkRat (640843) 1000000)), ((mkRat (47339) 125000), (mkRat (755119) 1000000)), ((mkRat (46187) 62500), 1), ((mkRat (511997) 1000000), (mkRat (176057) 200000)), ((mkRat (58299) 125000), (mkRat (880311) 1000000)), ((mkRat (902939) 1000000), 1), ((mkRat (72939) 100000), (mkRat (864417) 1000000)), ((mkRat (342047) 1000000), (mkRat (750763) 1000000))]
theorem bittt_node_rmmppmmmmStage1Cut5_checked : fastRefineBox (bittt_node_rmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage1CutBox4 bittt_node_rmmppmmmmStage1CutData5 = some bittt_node_rmmppmmmmStage1CutBox5 := by
  decide +kernel

def bittt_node_rmmppmmmmStage1CutData6 : List Cut := (bittt_node_rmmppmmmmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmmppmmmmStage1CutBox6 : Box := [((mkRat (441157) 1000000), (mkRat (893213) 1000000)), ((mkRat (6807) 15625), (mkRat (893213) 1000000)), ((mkRat (52059) 500000), (mkRat (8539) 40000)), ((mkRat (25867) 250000), (mkRat (98861) 250000)), ((mkRat (115949) 1000000), (mkRat (209739) 1000000)), ((mkRat (224573) 1000000), (mkRat (300231) 500000)), ((mkRat (39773) 125000), (mkRat (640843) 1000000)), ((mkRat (47339) 125000), (mkRat (755119) 1000000)), ((mkRat (46187) 62500), 1), ((mkRat (511997) 1000000), (mkRat (176057) 200000)), ((mkRat (58299) 125000), (mkRat (880311) 1000000)), ((mkRat (452443) 500000), 1), ((mkRat (72939) 100000), (mkRat (864417) 1000000)), ((mkRat (342047) 1000000), (mkRat (750763) 1000000))]
theorem bittt_node_rmmppmmmmStage1Cut6_checked : fastRefineBox (bittt_node_rmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage1CutBox5 bittt_node_rmmppmmmmStage1CutData6 = some bittt_node_rmmppmmmmStage1CutBox6 := by
  decide +kernel

def bittt_node_rmmppmmmmStage1CutData7 : List Cut := (bittt_node_rmmppmmmmStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmmppmmmmStage1CutBox7 : Box := [((mkRat (441157) 1000000), (mkRat (893213) 1000000)), ((mkRat (6807) 15625), (mkRat (893213) 1000000)), ((mkRat (52059) 500000), (mkRat (8539) 40000)), ((mkRat (52059) 500000), (mkRat (98861) 250000)), ((mkRat (115949) 1000000), (mkRat (209739) 1000000)), ((mkRat (224573) 1000000), (mkRat (300231) 500000)), ((mkRat (39773) 125000), (mkRat (640843) 1000000)), ((mkRat (47339) 125000), (mkRat (755119) 1000000)), ((mkRat (29879) 40000), 1), ((mkRat (511997) 1000000), (mkRat (176033) 200000)), ((mkRat (93461) 200000), (mkRat (880181) 1000000)), ((mkRat (452443) 500000), 1), ((mkRat (72939) 100000), (mkRat (864417) 1000000)), ((mkRat (342047) 1000000), (mkRat (750763) 1000000))]
theorem bittt_node_rmmppmmmmStage1Cut7_checked : fastRefineBox (bittt_node_rmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage1CutBox6 bittt_node_rmmppmmmmStage1CutData7 = some bittt_node_rmmppmmmmStage1CutBox7 := by
  decide +kernel

def bittt_node_rmmppmmmmStage1CutData8 : List Cut := (bittt_node_rmmppmmmmStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmmppmmmmStage1CutBox8 : Box := [((mkRat (27713) 62500), (mkRat (446463) 500000)), ((mkRat (6807) 15625), (mkRat (893213) 1000000)), ((mkRat (52059) 500000), (mkRat (8539) 40000)), ((mkRat (52059) 500000), (mkRat (98861) 250000)), ((mkRat (115949) 1000000), (mkRat (209739) 1000000)), ((mkRat (224573) 1000000), (mkRat (300231) 500000)), ((mkRat (39773) 125000), (mkRat (320243) 500000)), ((mkRat (47339) 125000), (mkRat (755119) 1000000)), ((mkRat (29879) 40000), 1), ((mkRat (513319) 1000000), (mkRat (176033) 200000)), ((mkRat (93461) 200000), (mkRat (880181) 1000000)), ((mkRat (452443) 500000), 1), ((mkRat (72939) 100000), (mkRat (864417) 1000000)), ((mkRat (343509) 1000000), (mkRat (750763) 1000000))]
theorem bittt_node_rmmppmmmmStage1Cut8_checked : fastRefineBox (bittt_node_rmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage1CutBox7 bittt_node_rmmppmmmmStage1CutData8 = some bittt_node_rmmppmmmmStage1CutBox8 := by
  decide +kernel

def bittt_node_rmmppmmmmStage1CutData9 : List Cut := (bittt_node_rmmppmmmmStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmmppmmmmStage1CutBox9 : Box := [((mkRat (27713) 62500), (mkRat (446463) 500000)), ((mkRat (6807) 15625), (mkRat (893213) 1000000)), ((mkRat (52059) 500000), (mkRat (8539) 40000)), ((mkRat (52059) 500000), (mkRat (98861) 250000)), ((mkRat (58191) 500000), (mkRat (209739) 1000000)), ((mkRat (56327) 250000), (mkRat (599957) 1000000)), ((mkRat (39773) 125000), (mkRat (320243) 500000)), ((mkRat (381879) 1000000), (mkRat (755119) 1000000)), ((mkRat (29879) 40000), 1), ((mkRat (513319) 1000000), (mkRat (176033) 200000)), ((mkRat (93461) 200000), (mkRat (880181) 1000000)), ((mkRat (452443) 500000), 1), ((mkRat (72939) 100000), (mkRat (34567) 40000)), ((mkRat (343509) 1000000), (mkRat (750763) 1000000))]
theorem bittt_node_rmmppmmmmStage1Cut9_checked : fastRefineBox (bittt_node_rmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage1CutBox8 bittt_node_rmmppmmmmStage1CutData9 = some bittt_node_rmmppmmmmStage1CutBox9 := by
  decide +kernel

def bittt_node_rmmppmmmmStage1CutData10 : List Cut := (bittt_node_rmmppmmmmStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmmppmmmmStage1CutBox10 : Box := [((mkRat (27713) 62500), (mkRat (446463) 500000)), ((mkRat (6807) 15625), (mkRat (893213) 1000000)), ((mkRat (52059) 500000), (mkRat (13307) 62500)), ((mkRat (52059) 500000), (mkRat (98861) 250000)), ((mkRat (58191) 500000), (mkRat (209739) 1000000)), ((mkRat (56327) 250000), (mkRat (599957) 1000000)), ((mkRat (7969) 25000), (mkRat (320243) 500000)), ((mkRat (381879) 1000000), (mkRat (377101) 500000)), ((mkRat (29879) 40000), 1), ((mkRat (513319) 1000000), (mkRat (176033) 200000)), ((mkRat (93461) 200000), (mkRat (880181) 1000000)), ((mkRat (452443) 500000), 1), ((mkRat (145953) 200000), (mkRat (34567) 40000)), ((mkRat (343509) 1000000), (mkRat (749577) 1000000))]
theorem bittt_node_rmmppmmmmStage1Cut10_checked : fastRefineBox (bittt_node_rmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage1CutBox9 bittt_node_rmmppmmmmStage1CutData10 = some bittt_node_rmmppmmmmStage1CutBox10 := by
  decide +kernel

def bittt_node_rmmppmmmmStage1CutData11 : List Cut := (bittt_node_rmmppmmmmStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmmppmmmmStage1CutBox11 : Box := [((mkRat (27713) 62500), (mkRat (446463) 500000)), ((mkRat (273) 625), (mkRat (446463) 500000)), ((mkRat (52059) 500000), (mkRat (13307) 62500)), ((mkRat (52059) 500000), (mkRat (197503) 500000)), ((mkRat (58191) 500000), (mkRat (13071) 62500)), ((mkRat (56327) 250000), (mkRat (599957) 1000000)), ((mkRat (7969) 25000), (mkRat (320243) 500000)), ((mkRat (381879) 1000000), (mkRat (377101) 500000)), ((mkRat (29879) 40000), 1), ((mkRat (513319) 1000000), (mkRat (176033) 200000)), ((mkRat (93461) 200000), (mkRat (880181) 1000000)), ((mkRat (452979) 500000), 1), ((mkRat (145953) 200000), (mkRat (34567) 40000)), ((mkRat (343509) 1000000), (mkRat (749577) 1000000))]
theorem bittt_node_rmmppmmmmStage1Cut11_checked : fastRefineBox (bittt_node_rmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage1CutBox10 bittt_node_rmmppmmmmStage1CutData11 = some bittt_node_rmmppmmmmStage1CutBox11 := by
  decide +kernel

def bittt_node_rmmppmmmmStage1CutData12 : List Cut := (bittt_node_rmmppmmmmStage1.coordinate.updates.drop 55).take 5
def bittt_node_rmmppmmmmStage1CutBox12 : Box := [((mkRat (27713) 62500), (mkRat (446463) 500000)), ((mkRat (273) 625), (mkRat (446463) 500000)), ((mkRat (104151) 1000000), (mkRat (13307) 62500)), ((mkRat (104151) 1000000), (mkRat (197503) 500000)), ((mkRat (58191) 500000), (mkRat (13071) 62500)), ((mkRat (56327) 250000), (mkRat (599957) 1000000)), ((mkRat (7969) 25000), (mkRat (320243) 500000)), ((mkRat (381879) 1000000), (mkRat (377101) 500000)), ((mkRat (149489) 200000), 1), ((mkRat (513319) 1000000), (mkRat (176033) 200000)), ((mkRat (467351) 1000000), (mkRat (880157) 1000000)), ((mkRat (452979) 500000), 1), ((mkRat (145953) 200000), (mkRat (34567) 40000)), ((mkRat (343509) 1000000), (mkRat (749577) 1000000))]
theorem bittt_node_rmmppmmmmStage1Cut12_checked : fastRefineBox (bittt_node_rmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage1CutBox11 bittt_node_rmmppmmmmStage1CutData12 = some bittt_node_rmmppmmmmStage1CutBox12 := by
  decide +kernel

def bittt_node_rmmppmmmmStage1CutData13 : List Cut := (bittt_node_rmmppmmmmStage1.coordinate.updates.drop 60).take 5
def bittt_node_rmmppmmmmStage1CutBox13 : Box := [((mkRat (222343) 500000), (mkRat (446389) 500000)), ((mkRat (273) 625), (mkRat (446463) 500000)), ((mkRat (104151) 1000000), (mkRat (13307) 62500)), ((mkRat (104151) 1000000), (mkRat (197503) 500000)), ((mkRat (58191) 500000), (mkRat (13071) 62500)), ((mkRat (56327) 250000), (mkRat (599957) 1000000)), ((mkRat (7969) 25000), (mkRat (640471) 1000000)), ((mkRat (381879) 1000000), (mkRat (377101) 500000)), ((mkRat (149489) 200000), 1), ((mkRat (256849) 500000), (mkRat (176033) 200000)), ((mkRat (467351) 1000000), (mkRat (880157) 1000000)), ((mkRat (452979) 500000), 1), ((mkRat (145953) 200000), (mkRat (34567) 40000)), ((mkRat (85947) 250000), (mkRat (749577) 1000000))]
theorem bittt_node_rmmppmmmmStage1Cut13_checked : fastRefineBox (bittt_node_rmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage1CutBox12 bittt_node_rmmppmmmmStage1CutData13 = some bittt_node_rmmppmmmmStage1CutBox13 := by
  decide +kernel

def bittt_node_rmmppmmmmStage1CutData14 : List Cut := (bittt_node_rmmppmmmmStage1.coordinate.updates.drop 65).take 5
def bittt_node_rmmppmmmmStage1CutBox14 : Box := [((mkRat (222343) 500000), (mkRat (446389) 500000)), ((mkRat (273) 625), (mkRat (446463) 500000)), ((mkRat (104151) 1000000), (mkRat (13307) 62500)), ((mkRat (104151) 1000000), (mkRat (197503) 500000)), ((mkRat (58233) 500000), (mkRat (13071) 62500)), ((mkRat (225543) 1000000), (mkRat (59971) 100000)), ((mkRat (7969) 25000), (mkRat (640471) 1000000)), ((mkRat (3063) 8000), (mkRat (377101) 500000)), ((mkRat (149489) 200000), 1), ((mkRat (256849) 500000), (mkRat (176033) 200000)), ((mkRat (467351) 1000000), (mkRat (880157) 1000000)), ((mkRat (452979) 500000), 1), ((mkRat (145953) 200000), (mkRat (864131) 1000000)), ((mkRat (85947) 250000), (mkRat (749577) 1000000))]
theorem bittt_node_rmmppmmmmStage1Cut14_checked : fastRefineBox (bittt_node_rmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage1CutBox13 bittt_node_rmmppmmmmStage1CutData14 = some bittt_node_rmmppmmmmStage1CutBox14 := by
  decide +kernel

def bittt_node_rmmppmmmmStage1CutData15 : List Cut := (bittt_node_rmmppmmmmStage1.coordinate.updates.drop 70).take 5
def bittt_node_rmmppmmmmStage1CutBox15 : Box := [((mkRat (222343) 500000), (mkRat (446389) 500000)), ((mkRat (273) 625), (mkRat (446463) 500000)), ((mkRat (104151) 1000000), (mkRat (53197) 250000)), ((mkRat (104151) 1000000), (mkRat (197503) 500000)), ((mkRat (58233) 500000), (mkRat (13071) 62500)), ((mkRat (225543) 1000000), (mkRat (59971) 100000)), ((mkRat (79719) 250000), (mkRat (640471) 1000000)), ((mkRat (3063) 8000), (mkRat (376919) 500000)), ((mkRat (149489) 200000), 1), ((mkRat (256849) 500000), (mkRat (176033) 200000)), ((mkRat (467351) 1000000), (mkRat (880157) 1000000)), ((mkRat (452979) 500000), 1), ((mkRat (145961) 200000), (mkRat (864131) 1000000)), ((mkRat (85947) 250000), (mkRat (749081) 1000000))]
theorem bittt_node_rmmppmmmmStage1Cut15_checked : fastRefineBox (bittt_node_rmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage1CutBox14 bittt_node_rmmppmmmmStage1CutData15 = some bittt_node_rmmppmmmmStage1CutBox15 := by
  decide +kernel

def bittt_node_rmmppmmmmStage1CutData16 : List Cut := (bittt_node_rmmppmmmmStage1.coordinate.updates.drop 75).take 4
def bittt_node_rmmppmmmmStage1CutBox16 : Box := [((mkRat (222343) 500000), (mkRat (446389) 500000)), ((mkRat (273) 625), (mkRat (446389) 500000)), ((mkRat (104151) 1000000), (mkRat (53197) 250000)), ((mkRat (104151) 1000000), (mkRat (394983) 1000000)), ((mkRat (58233) 500000), (mkRat (209077) 1000000)), ((mkRat (225543) 1000000), (mkRat (59971) 100000)), ((mkRat (79719) 250000), (mkRat (640471) 1000000)), ((mkRat (3063) 8000), (mkRat (376919) 500000)), ((mkRat (149489) 200000), 1), ((mkRat (256849) 500000), (mkRat (176033) 200000)), ((mkRat (467351) 1000000), (mkRat (880157) 1000000)), ((mkRat (453049) 500000), 1), ((mkRat (145961) 200000), (mkRat (864131) 1000000)), ((mkRat (85947) 250000), (mkRat (749081) 1000000))]
theorem bittt_node_rmmppmmmmStage1Cut16_checked : fastRefineBox (bittt_node_rmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage1CutBox15 bittt_node_rmmppmmmmStage1CutData16 = some bittt_node_rmmppmmmmStage1CutBox16 := by
  decide +kernel

theorem bittt_node_rmmppmmmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage1Input bittt_node_rmmppmmmmStage1.coordinate.updates = some bittt_node_rmmppmmmmStage1.coordinate.final := by
  let chunks := bittt_node_rmmppmmmmStage1CutData1 ++ (bittt_node_rmmppmmmmStage1CutData2 ++ (bittt_node_rmmppmmmmStage1CutData3 ++ (bittt_node_rmmppmmmmStage1CutData4 ++ (bittt_node_rmmppmmmmStage1CutData5 ++ (bittt_node_rmmppmmmmStage1CutData6 ++ (bittt_node_rmmppmmmmStage1CutData7 ++ (bittt_node_rmmppmmmmStage1CutData8 ++ (bittt_node_rmmppmmmmStage1CutData9 ++ (bittt_node_rmmppmmmmStage1CutData10 ++ (bittt_node_rmmppmmmmStage1CutData11 ++ (bittt_node_rmmppmmmmStage1CutData12 ++ (bittt_node_rmmppmmmmStage1CutData13 ++ (bittt_node_rmmppmmmmStage1CutData14 ++ (bittt_node_rmmppmmmmStage1CutData15 ++ (bittt_node_rmmppmmmmStage1CutData16)))))))))))))))
  have hUpdates : chunks = bittt_node_rmmppmmmmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppmmmmStage1CutBox16 = bittt_node_rmmppmmmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage1Input updates = some bittt_node_rmmppmmmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppmmmmStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmppmmmmStage1Cut2_checked (fastRefineBox_compose bittt_node_rmmppmmmmStage1Cut3_checked (fastRefineBox_compose bittt_node_rmmppmmmmStage1Cut4_checked (fastRefineBox_compose bittt_node_rmmppmmmmStage1Cut5_checked (fastRefineBox_compose bittt_node_rmmppmmmmStage1Cut6_checked (fastRefineBox_compose bittt_node_rmmppmmmmStage1Cut7_checked (fastRefineBox_compose bittt_node_rmmppmmmmStage1Cut8_checked (fastRefineBox_compose bittt_node_rmmppmmmmStage1Cut9_checked (fastRefineBox_compose bittt_node_rmmppmmmmStage1Cut10_checked (fastRefineBox_compose bittt_node_rmmppmmmmStage1Cut11_checked (fastRefineBox_compose bittt_node_rmmppmmmmStage1Cut12_checked (fastRefineBox_compose bittt_node_rmmppmmmmStage1Cut13_checked (fastRefineBox_compose bittt_node_rmmppmmmmStage1Cut14_checked (fastRefineBox_compose bittt_node_rmmppmmmmStage1Cut15_checked (bittt_node_rmmppmmmmStage1Cut16_checked)))))))))))))))))

theorem bittt_node_rmmppmmmmStage1Coordinate_checked :
    bittt_node_rmmppmmmmStage1.coordinate.check .bittt bittt_node_rmmppmmmmStage1Input bittt_node_rmmppmmmmStage1Facts6 bittt_node_rmmppmmmmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppmmmmStage1Factors_checked bittt_node_rmmppmmmmStage1Cuts_checked

theorem bittt_node_rmmppmmmmStage1_checked : bittt_node_rmmppmmmmStage1.check .bittt bittt_node_rmmppmmmmStage1Input (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppmmmmStage1Signs_checked bittt_node_rmmppmmmmStage1Area_checked (bittt_node_rmmppmmmmStage1Records_eq ▸ bittt_node_rmmppmmmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
