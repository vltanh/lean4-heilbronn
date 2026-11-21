module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmpppmpp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmpppmppEnd : AreaLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (14435182251) 226750000000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 4, ((2, 4, 5), true)⟩ 8 4 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 4, 5), [], 0, ((0, 3, 5), true)⟩ 0 2 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(4, 5, 7), [], 0, ((0, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 0, ((0, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨0, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨3, 0, 2, 5, 6⟩ ((0, 3, 6), true),
    .plucker ⟨5, 0, 6, 7, 9⟩ ((5, 7, 9), false),
    .plucker ⟨5, 0, 6, 8, 9⟩ ((5, 8, 9), false),
    .plucker ⟨6, 0, 3, 5, 9⟩ ((0, 6, 9), false),
    .plucker ⟨6, 0, 3, 7, 9⟩ ((6, 7, 9), false),
    .plucker ⟨6, 0, 3, 8, 9⟩ ((6, 8, 9), false),
    .plucker ⟨6, 2, 3, 5, 9⟩ ((2, 6, 9), false),
    .plucker ⟨7, 0, 3, 6, 9⟩ ((0, 7, 9), false),
    .plucker ⟨7, 1, 3, 5, 9⟩ ((1, 7, 9), false),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((0, 8, 9), false),
    .plucker ⟨8, 1, 3, 5, 9⟩ ((1, 8, 9), false)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (307607) 1000000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (5631180741) 22675000000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 6, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) false [6], ((mkRat (279) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (805351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (176582786893) 226750000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (19729) 25000))),
    (.cap (3, 4, 5) true .box, ((mkRat (183395967079) 226750000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (409959195167) 500000000000))),
    (.cap (5, 7, 9) false .box, ((mkRat (12696254241) 25000000000)))], #[⟨.relation (.fan (0, 1, 4) 5), [39, 8, 2], ⟨areaIndex (1, 4, 5), false, ((mkRat (108211) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [43, 25, 11], ⟨areaIndex (0, 3, 6), false, ((mkRat (9081) 20000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [43, 28, 12], ⟨areaIndex (0, 3, 9), false, ((mkRat (9081) 20000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [50, 22, 34], ⟨areaIndex (3, 6, 7), false, ((mkRat (529769) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [50, 28, 37], ⟨areaIndex (3, 5, 9), false, ((mkRat (343769) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [5, 2, 8, 0, 39], ⟨areaIndex (0, 3, 5), true, ((mkRat (66191) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [6, 8, 58, 9, 41], ⟨areaIndex (0, 5, 7), true, ((mkRat (131431) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [20, 5, 21, 4, 55], ⟨areaIndex (2, 3, 4), true, ((mkRat (95351) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [21, 6, 28, 5, 55], ⟨areaIndex (3, 4, 7), true, ((mkRat (1569) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [21, 7, 29, 5, 55], ⟨areaIndex (3, 4, 8), true, ((mkRat (1569) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [21, 7, 29, 5, 49], ⟨areaIndex (0, 3, 9), true, ((mkRat (99531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 7, 8⟩), [27, 58, 24, 6, 50], ⟨areaIndex (0, 3, 8), true, ((mkRat (353647) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 7, 9⟩), [28, 22, 23, 26, 56], ⟨areaIndex (3, 5, 9), true, ((mkRat (34539) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 7, 8, 9⟩), [27, 65, 29, 23, 51], ⟨areaIndex (3, 7, 9), true, ((mkRat (23597) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [62, 1, 17, 5, 45], ⟨areaIndex (0, 4, 8), true, ((mkRat (42501) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 7⟩), [23, 2, 14, 59, 42], ⟨areaIndex (1, 5, 7), true, ((mkRat (47659) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 9⟩), [31, 2, 19, 8, 53], ⟨areaIndex (0, 5, 9), true, ((mkRat (79927) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [24, 8, 30, 58, 47], ⟨areaIndex (0, 5, 8), true, ((mkRat (110243) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 7, 8, 9⟩), [24, 37, 65, 36, 50], ⟨areaIndex (5, 8, 9), true, ((mkRat (57693) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 5, 9⟩), [43, 52, 66, 59, 23], ⟨areaIndex (0, 7, 9), false, ((mkRat (117321) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 5⟩), [61, 68, 23, 16, 46], ⟨areaIndex (4, 5, 7), true, ((mkRat (119687) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 3, 4, 5, 8⟩), [27, 73, 23, 33, 48], ⟨areaIndex (5, 7, 8), true, ((mkRat (52861) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 5, 6, 7⟩), [66, 35, 26, 37, 57], ⟨areaIndex (6, 7, 9), true, ((mkRat (25253) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 5, 6, 8⟩), [29, 35, 26, 71, 57], ⟨areaIndex (6, 8, 9), true, ((mkRat (103197) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 3 5 7 8), [23, 67, 74, 5, 27, 8, 51], ⟨areaIndex (0, 4, 7), true, ((mkRat (298479) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 5 7 9), [52, 54, 66, 10, 65, 11, 23], ⟨areaIndex (0, 6, 9), false, ((mkRat (3011) 10000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 9), [35, 6, 26, 59, 65, 11, 72], ⟨areaIndex (3, 5, 6), true, ((mkRat (76383) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 15, 60, 2, 5, 13, 40], ⟨areaIndex (1, 3, 5), true, ((mkRat (104323) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [61, 2, 77, 80, 6, 15, 41], ⟨areaIndex (1, 5, 7), true, ((mkRat (1968) 15625))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [62, 2, 67, 80, 64, 15, 41], ⟨areaIndex (1, 5, 8), true, ((mkRat (14769) 125000))⟩⟩,
    ⟨.relation (.six 5 9 0 3 6 7), [25, 69, 11, 65, 6, 35, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (15013) 62500))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 5), [5, 35, 8, 26, 58, 32, 78], ⟨areaIndex (3, 4, 5), true, ((mkRat (7387) 20000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 5 7), [58, 75, 59, 26, 6, 35, 50], ⟨areaIndex (0, 6, 9), true, ((mkRat (144613) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 38, 62, 12, 67, 66, 44], ⟨areaIndex (4, 7, 9), true, ((mkRat (192727) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [80, 58, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (462087) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [81, 2, 59], ⟨areaIndex (0, 1, 7), true, ((mkRat (350383) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [82, 2, 70], ⟨areaIndex (0, 1, 8), true, ((mkRat (64279) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [61, 5, 43], ⟨areaIndex (0, 4, 7), true, ((mkRat (20363) 62500))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [11, 85, 75], ⟨areaIndex (0, 7, 9), true, ((mkRat (2709) 8000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [21, 66, 86], ⟨areaIndex (3, 4, 7), true, ((mkRat (76023) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [66, 26, 75], ⟨areaIndex (3, 6, 7), true, ((mkRat (721) 2500))⟩⟩,
    ⟨.support (.relation (.supportQuad (5, 3, 7, 8) [6, 9] true 2)) ⟨areaIndex (3, 5, 8), areaIndex (3, 5, 7), areaIndex (5, 7, 8), (mkRat (897) 1000)⟩, [24, 50], ⟨areaIndex (5, 7, 8), true, ((mkRat (140217) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [3, 39], ⟨areaIndex (0, 4, 6), true, ((mkRat (5289) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [39, 15, 8, 2, 87, 5], ⟨areaIndex (0, 3, 5), true, ((mkRat (18779) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [39, 15, 8, 2, 3, 95], ⟨areaIndex (0, 5, 6), true, ((mkRat (10359) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 7, false⟩, [39, 15, 8, 2, 88, 90], ⟨areaIndex (0, 5, 7), true, ((mkRat (39067) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 8, false⟩, [39, 15, 8, 2, 89, 67], ⟨areaIndex (0, 5, 8), true, ((mkRat (15423) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [43, 93, 11, 83, 43], ⟨areaIndex (0, 3, 6), false, ((mkRat (8893) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [43, 93, 11, 83, 5, 90], ⟨areaIndex (0, 4, 6), true, ((mkRat (94547) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 3, 5, false⟩, [43, 93, 11, 83, 96, 50], ⟨areaIndex (3, 5, 6), false, ((mkRat (140193) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 7, true⟩, [43, 93, 11, 83, 98, 23], ⟨areaIndex (5, 6, 7), true, ((mkRat (132691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [43, 66, 91, 63, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (393037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 7, true⟩, [43, 66, 91, 63, 90, 92], ⟨areaIndex (4, 7, 9), true, ((mkRat (3861) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 5, 8, true⟩, [43, 66, 91, 63, 99, 24, 94], ⟨areaIndex (5, 8, 9), true, ((mkRat (180677) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 5, true⟩, [48, 105, 66, 21, 84, 23], ⟨areaIndex (3, 5, 9), true, ((mkRat (138877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 3, false⟩, [50, 103, 93, 79, 96, 6], ⟨areaIndex (0, 3, 6), true, ((mkRat (4206) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 7, true⟩, [50, 103, 93, 79, 50], ⟨areaIndex (3, 6, 7), false, ((mkRat (53789) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 8, true⟩, [50, 103, 93, 79, 51, 27], ⟨areaIndex (3, 6, 8), false, ((mkRat (473077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 5, 7, false⟩, [50, 103, 93, 79, 50], ⟨areaIndex (5, 6, 7), false, ((mkRat (274603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 3, 7, false⟩, [51, 106, 29, 107, 23, 27], ⟨areaIndex (3, 7, 9), true, ((mkRat (94469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 0, 3, false⟩, [109, 75, 112, 26, 108, 6], ⟨areaIndex (0, 3, 9), true, ((mkRat (52271) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 3, 5, true⟩, [109, 75, 112, 26, 79, 23], ⟨areaIndex (3, 5, 9), true, ((mkRat (91763) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 5, 7, false⟩, [110, 76, 29, 26, 50, 111, 94], ⟨areaIndex (5, 7, 9), false, ((mkRat (14399) 31250))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 7), 6, 0, 3, false⟩, [115, 75, 35, 103, 96, 6, 113], ⟨areaIndex (0, 3, 6), true, ((mkRat (32699) 100000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 7), 6, 3, 5, true⟩, [115, 75, 35, 103, 23, 114], ⟨areaIndex (3, 5, 6), true, ((mkRat (96463) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 5, 4, 9, 3), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 5) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 5, 9) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 4, 9) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 3, 5) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (0, 5, 9) false .box), ((mkRat (688928923) 1000000000))⟩, ⟨.seed (.cost (0, 3, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (3, 5, 9) false .box), ((mkRat (356515580667) 500000000000))⟩⟩) ⟨areaIndex (0, 3, 5), areaIndex (0, 3, 9), areaIndex (0, 5, 9), (mkRat (20164) 15625)⟩, [96, 104], ⟨areaIndex (0, 5, 9), true, ((mkRat (208953) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [18, 2, 97], ⟨areaIndex (0, 1, 6), true, ((mkRat (28959) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [93, 116, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (70839) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [43, 112, 91], ⟨areaIndex (0, 3, 9), false, ((mkRat (98239) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [50, 117, 103], ⟨areaIndex (3, 6, 7), false, ((mkRat (48769) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [50, 112, 114], ⟨areaIndex (5, 7, 9), false, ((mkRat (218887) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [112, 26, 75], ⟨areaIndex (3, 6, 7), true, ((mkRat (288481) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [8, 119, 101, 2, 39], ⟨areaIndex (0, 5, 6), true, ((mkRat (3457) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [20, 5, 21, 4, 121], ⟨areaIndex (2, 3, 4), true, ((mkRat (220351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 6, 7, 9⟩), [112, 116, 26, 120, 122], ⟨areaIndex (0, 3, 9), true, ((mkRat (248033) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 7, 9⟩), [112, 117, 23, 26, 122], ⟨areaIndex (3, 5, 9), true, ((mkRat (212141) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 7, 8, 9⟩), [27, 128, 29, 23, 51], ⟨areaIndex (3, 7, 9), true, ((mkRat (102779) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 9⟩), [26, 125, 116, 35, 102], ⟨areaIndex (0, 6, 9), true, ((mkRat (2903) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 9⟩), [124, 35, 26, 103, 102], ⟨areaIndex (6, 7, 9), true, ((mkRat (8731) 62500))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 15, 126, 2, 5, 13, 40], ⟨areaIndex (1, 3, 5), true, ((mkRat (2677) 25000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 6 9), [26, 2, 130, 132, 127, 18, 100], ⟨areaIndex (1, 5, 9), true, ((mkRat (53141) 500000))⟩⟩,
    ⟨.relation (.six 5 9 0 3 6 7), [124, 118, 11, 128, 120, 35, 123], ⟨areaIndex (0, 3, 6), true, ((mkRat (1333) 4000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [133, 2, 118], ⟨areaIndex (0, 1, 9), true, ((mkRat (81647) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [21, 5, 121], ⟨areaIndex (0, 4, 9), true, ((mkRat (538101) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [129, 50, 128], ⟨areaIndex (5, 7, 9), false, ((mkRat (400849) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [129, 26, 131], ⟨areaIndex (3, 6, 7), true, ((mkRat (13419) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 9, false⟩, [39, 15, 8, 2, 135, 136], ⟨areaIndex (0, 5, 9), true, ((mkRat (218699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [43, 138, 11, 134, 139, 128, 137], ⟨areaIndex (5, 6, 9), false, ((mkRat (40113) 500000))⟩⟩]⟩, .interval 35 140⟩

def bittt_node_rmmpppmppEndInput : Box := [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (655111) 1000000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmmpppmppEndFacts0 : List SFact := (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmmpppmppEndSignData1 : List SignStep := (bittt_node_rmmpppmppEnd.signs.drop 0).take 8
def bittt_node_rmmpppmppEndFacts1 : List SFact := bittt_node_rmmpppmppEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppmppEndFacts0
theorem bittt_node_rmmpppmppEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmpppmppEndInput bittt_node_rmmpppmppEndFacts0 bittt_node_rmmpppmppEndSignData1 = some bittt_node_rmmpppmppEndFacts1 := by
  decide +kernel

def bittt_node_rmmpppmppEndSignData2 : List SignStep := (bittt_node_rmmpppmppEnd.signs.drop 8).take 8
def bittt_node_rmmpppmppEndFacts2 : List SFact := bittt_node_rmmpppmppEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppmppEndFacts1
theorem bittt_node_rmmpppmppEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmpppmppEndInput bittt_node_rmmpppmppEndFacts1 bittt_node_rmmpppmppEndSignData2 = some bittt_node_rmmpppmppEndFacts2 := by
  decide +kernel

def bittt_node_rmmpppmppEndSignData3 : List SignStep := (bittt_node_rmmpppmppEnd.signs.drop 16).take 8
def bittt_node_rmmpppmppEndFacts3 : List SFact := bittt_node_rmmpppmppEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppmppEndFacts2
theorem bittt_node_rmmpppmppEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmpppmppEndInput bittt_node_rmmpppmppEndFacts2 bittt_node_rmmpppmppEndSignData3 = some bittt_node_rmmpppmppEndFacts3 := by
  decide +kernel

def bittt_node_rmmpppmppEndSignData4 : List SignStep := (bittt_node_rmmpppmppEnd.signs.drop 24).take 8
def bittt_node_rmmpppmppEndFacts4 : List SFact := bittt_node_rmmpppmppEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppmppEndFacts3
theorem bittt_node_rmmpppmppEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmpppmppEndInput bittt_node_rmmpppmppEndFacts3 bittt_node_rmmpppmppEndSignData4 = some bittt_node_rmmpppmppEndFacts4 := by
  decide +kernel

def bittt_node_rmmpppmppEndSignData5 : List SignStep := (bittt_node_rmmpppmppEnd.signs.drop 32).take 8
def bittt_node_rmmpppmppEndFacts5 : List SFact := bittt_node_rmmpppmppEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppmppEndFacts4
theorem bittt_node_rmmpppmppEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmpppmppEndInput bittt_node_rmmpppmppEndFacts4 bittt_node_rmmpppmppEndSignData5 = some bittt_node_rmmpppmppEndFacts5 := by
  decide +kernel

def bittt_node_rmmpppmppEndSignData6 : List SignStep := (bittt_node_rmmpppmppEnd.signs.drop 40).take 3
def bittt_node_rmmpppmppEndFacts6 : List SFact := bittt_node_rmmpppmppEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppmppEndFacts5
theorem bittt_node_rmmpppmppEndSigns6_checked :
    replaySigns .bittt bittt_node_rmmpppmppEndInput bittt_node_rmmpppmppEndFacts5 bittt_node_rmmpppmppEndSignData6 = some bittt_node_rmmpppmppEndFacts6 := by
  decide +kernel

theorem bittt_node_rmmpppmppEndSigns_checked :
    replaySigns .bittt bittt_node_rmmpppmppEndInput bittt_node_rmmpppmppEndFacts0 bittt_node_rmmpppmppEnd.signs = some bittt_node_rmmpppmppEndFacts6 := by
  let chunks := bittt_node_rmmpppmppEndSignData1 ++ (bittt_node_rmmpppmppEndSignData2 ++ (bittt_node_rmmpppmppEndSignData3 ++ (bittt_node_rmmpppmppEndSignData4 ++ (bittt_node_rmmpppmppEndSignData5 ++ (bittt_node_rmmpppmppEndSignData6)))))
  have hSteps : chunks = bittt_node_rmmpppmppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmpppmppEndInput bittt_node_rmmpppmppEndFacts0 steps = some bittt_node_rmmpppmppEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmmpppmppEndSigns1_checked (replaySigns_compose bittt_node_rmmpppmppEndSigns2_checked (replaySigns_compose bittt_node_rmmpppmppEndSigns3_checked (replaySigns_compose bittt_node_rmmpppmppEndSigns4_checked (replaySigns_compose bittt_node_rmmpppmppEndSigns5_checked (bittt_node_rmmpppmppEndSigns6_checked))))))

theorem bittt_node_rmmpppmppEndSeeds0_checked :
    (listSlice bittt_node_rmmpppmppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppmppEndInput bittt_node_rmmpppmppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppmppEndSeeds1_checked :
    (listSlice bittt_node_rmmpppmppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppmppEndInput bittt_node_rmmpppmppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppmppEndSeeds2_checked :
    (listSlice bittt_node_rmmpppmppEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppmppEndInput bittt_node_rmmpppmppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppmppEndSeeds3_checked :
    (listSlice bittt_node_rmmpppmppEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppmppEndInput bittt_node_rmmpppmppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppmppEndSeeds4_checked :
    (listSlice bittt_node_rmmpppmppEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppmppEndInput bittt_node_rmmpppmppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppmppEndSeeds5_checked :
    (listSlice bittt_node_rmmpppmppEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppmppEndInput bittt_node_rmmpppmppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppmppEndSeeds6_checked :
    (listSlice bittt_node_rmmpppmppEnd.area.seeds (48,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppmppEndInput bittt_node_rmmpppmppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppmppEndSeeds_checked : bittt_node_rmmpppmppEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppmppEndInput bittt_node_rmmpppmppEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppmppEndSeeds0_checked, bittt_node_rmmpppmppEndSeeds1_checked, bittt_node_rmmpppmppEndSeeds2_checked, bittt_node_rmmpppmppEndSeeds3_checked, bittt_node_rmmpppmppEndSeeds4_checked, bittt_node_rmmpppmppEndSeeds5_checked, bittt_node_rmmpppmppEndSeeds6_checked]

def bittt_node_rmmpppmppEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (307607) 1000000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (5631180741) 22675000000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨135, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨159, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (347) 500))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨458, true, ((mkRat (93) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (279) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨35, false, ((mkRat (805351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨134, false, ((mkRat (176582786893) 226750000000))⟩,
    ⟨137, false, ((mkRat (19729) 25000))⟩,
    ⟨345, false, ((mkRat (183395967079) 226750000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨357, false, ((mkRat (17894203) 25000000))⟩,
    ⟨358, false, ((mkRat (409959195167) 500000000000))⟩,
    ⟨579, false, ((mkRat (12696254241) 25000000000))⟩,
    ⟨145, false, ((mkRat (108211) 500000))⟩,
    ⟨36, false, ((mkRat (9081) 20000))⟩,
    ⟨39, false, ((mkRat (9081) 20000))⟩,
    ⟨367, false, ((mkRat (529769) 1000000))⟩,
    ⟨359, false, ((mkRat (343769) 1000000))⟩,
    ⟨35, true, ((mkRat (66191) 250000))⟩,
    ⟨57, true, ((mkRat (131431) 1000000))⟩,
    ⟨234, true, ((mkRat (95351) 500000))⟩,
    ⟨347, true, ((mkRat (1569) 5000))⟩,
    ⟨348, true, ((mkRat (1569) 5000))⟩,
    ⟨39, true, ((mkRat (99531) 500000))⟩,
    ⟨38, true, ((mkRat (353647) 500000))⟩,
    ⟨359, true, ((mkRat (34539) 250000))⟩,
    ⟨379, true, ((mkRat (23597) 250000))⟩,
    ⟨48, true, ((mkRat (42501) 200000))⟩,
    ⟨157, true, ((mkRat (47659) 500000))⟩,
    ⟨59, true, ((mkRat (79927) 500000))⟩,
    ⟨58, true, ((mkRat (110243) 1000000))⟩,
    ⟨589, true, ((mkRat (57693) 200000))⟩,
    ⟨79, false, ((mkRat (117321) 200000))⟩,
    ⟨457, true, ((mkRat (119687) 1000000))⟩,
    ⟨578, true, ((mkRat (52861) 500000))⟩,
    ⟨679, true, ((mkRat (25253) 250000))⟩,
    ⟨689, true, ((mkRat (103197) 1000000))⟩,
    ⟨47, true, ((mkRat (298479) 1000000))⟩,
    ⟨69, false, ((mkRat (3011) 10000))⟩,
    ⟨356, true, ((mkRat (76383) 500000))⟩,
    ⟨135, true, ((mkRat (104323) 1000000))⟩,
    ⟨157, true, ((mkRat (1968) 15625))⟩,
    ⟨158, true, ((mkRat (14769) 125000))⟩,
    ⟨36, true, ((mkRat (15013) 62500))⟩,
    ⟨345, true, ((mkRat (7387) 20000))⟩,
    ⟨69, true, ((mkRat (144613) 1000000))⟩,
    ⟨479, true, ((mkRat (192727) 1000000))⟩,
    ⟨13, true, ((mkRat (462087) 1000000))⟩,
    ⟨17, true, ((mkRat (350383) 1000000))⟩,
    ⟨18, true, ((mkRat (64279) 200000))⟩,
    ⟨47, true, ((mkRat (20363) 62500))⟩,
    ⟨79, true, ((mkRat (2709) 8000))⟩,
    ⟨347, true, ((mkRat (76023) 200000))⟩,
    ⟨367, true, ((mkRat (721) 2500))⟩,
    ⟨578, true, ((mkRat (140217) 1000000))⟩,
    ⟨46, true, ((mkRat (5289) 31250))⟩,
    ⟨35, true, ((mkRat (18779) 62500))⟩,
    ⟨56, true, ((mkRat (10359) 100000))⟩,
    ⟨57, true, ((mkRat (39067) 250000))⟩,
    ⟨58, true, ((mkRat (15423) 125000))⟩,
    ⟨36, false, ((mkRat (8893) 20000))⟩,
    ⟨46, true, ((mkRat (94547) 500000))⟩,
    ⟨356, false, ((mkRat (140193) 500000))⟩,
    ⟨567, true, ((mkRat (132691) 1000000))⟩,
    ⟨39, false, ((mkRat (393037) 1000000))⟩,
    ⟨479, true, ((mkRat (3861) 20000))⟩,
    ⟨589, true, ((mkRat (180677) 500000))⟩,
    ⟨359, true, ((mkRat (138877) 1000000))⟩,
    ⟨36, true, ((mkRat (4206) 15625))⟩,
    ⟨367, false, ((mkRat (53789) 125000))⟩,
    ⟨368, false, ((mkRat (473077) 1000000))⟩,
    ⟨567, false, ((mkRat (274603) 1000000))⟩,
    ⟨379, true, ((mkRat (94469) 1000000))⟩,
    ⟨39, true, ((mkRat (52271) 250000))⟩,
    ⟨359, true, ((mkRat (91763) 500000))⟩,
    ⟨579, false, ((mkRat (14399) 31250))⟩,
    ⟨36, true, ((mkRat (32699) 100000))⟩,
    ⟨356, true, ((mkRat (96463) 500000))⟩,
    ⟨59, true, ((mkRat (208953) 1000000))⟩,
    ⟨16, true, ((mkRat (28959) 100000))⟩,
    ⟨37, true, ((mkRat (70839) 100000))⟩,
    ⟨39, false, ((mkRat (98239) 250000))⟩,
    ⟨367, false, ((mkRat (48769) 125000))⟩,
    ⟨579, false, ((mkRat (218887) 500000))⟩,
    ⟨367, true, ((mkRat (288481) 1000000))⟩,
    ⟨56, true, ((mkRat (3457) 31250))⟩,
    ⟨234, true, ((mkRat (220351) 1000000))⟩,
    ⟨39, true, ((mkRat (248033) 1000000))⟩,
    ⟨359, true, ((mkRat (212141) 1000000))⟩,
    ⟨379, true, ((mkRat (102779) 1000000))⟩,
    ⟨69, true, ((mkRat (2903) 20000))⟩,
    ⟨679, true, ((mkRat (8731) 62500))⟩,
    ⟨135, true, ((mkRat (2677) 25000))⟩,
    ⟨159, true, ((mkRat (53141) 500000))⟩,
    ⟨36, true, ((mkRat (1333) 4000))⟩,
    ⟨19, true, ((mkRat (81647) 200000))⟩,
    ⟨49, true, ((mkRat (538101) 1000000))⟩,
    ⟨579, false, ((mkRat (400849) 1000000))⟩,
    ⟨367, true, ((mkRat (13419) 40000))⟩,
    ⟨59, true, ((mkRat (218699) 1000000))⟩,
    ⟨569, false, ((mkRat (40113) 500000))⟩]
theorem bittt_node_rmmpppmppEndRecords_eq : bittt_node_rmmpppmppEndRecords = bittt_node_rmmpppmppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmpppmppEndArea0_checked :
    bittt_node_rmmpppmppEnd.area.checkSlice .bittt bittt_node_rmmpppmppEndInput bittt_node_rmmpppmppEndFacts6 bittt_node_rmmpppmppEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmppEndArea1_checked :
    bittt_node_rmmpppmppEnd.area.checkSlice .bittt bittt_node_rmmpppmppEndInput bittt_node_rmmpppmppEndFacts6 bittt_node_rmmpppmppEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmppEndArea2_checked :
    bittt_node_rmmpppmppEnd.area.checkSlice .bittt bittt_node_rmmpppmppEndInput bittt_node_rmmpppmppEndFacts6 bittt_node_rmmpppmppEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmppEndArea3_checked :
    bittt_node_rmmpppmppEnd.area.checkSlice .bittt bittt_node_rmmpppmppEndInput bittt_node_rmmpppmppEndFacts6 bittt_node_rmmpppmppEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmppEndArea4_checked :
    bittt_node_rmmpppmppEnd.area.checkSlice .bittt bittt_node_rmmpppmppEndInput bittt_node_rmmpppmppEndFacts6 bittt_node_rmmpppmppEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmppEndArea5_checked :
    bittt_node_rmmpppmppEnd.area.checkSlice .bittt bittt_node_rmmpppmppEndInput bittt_node_rmmpppmppEndFacts6 bittt_node_rmmpppmppEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmppEndArea6_checked :
    bittt_node_rmmpppmppEnd.area.checkSlice .bittt bittt_node_rmmpppmppEndInput bittt_node_rmmpppmppEndFacts6 bittt_node_rmmpppmppEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmppEndArea7_checked :
    bittt_node_rmmpppmppEnd.area.checkSlice .bittt bittt_node_rmmpppmppEndInput bittt_node_rmmpppmppEndFacts6 bittt_node_rmmpppmppEndRecords (84,4) = true := by
  decide +kernel

theorem bittt_node_rmmpppmppEndArea_checked :
    bittt_node_rmmpppmppEnd.area.check .bittt bittt_node_rmmpppmppEndInput bittt_node_rmmpppmppEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmpppmppEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 4)] bittt_node_rmmpppmppEndRecords_eq (by decide +kernel) bittt_node_rmmpppmppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppmppEndArea0_checked, bittt_node_rmmpppmppEndArea1_checked, bittt_node_rmmpppmppEndArea2_checked, bittt_node_rmmpppmppEndArea3_checked, bittt_node_rmmpppmppEndArea4_checked, bittt_node_rmmpppmppEndArea5_checked, bittt_node_rmmpppmppEndArea6_checked, bittt_node_rmmpppmppEndArea7_checked]

theorem bittt_node_rmmpppmppEnd_checked : bittt_node_rmmpppmppEnd.check .bittt bittt_node_rmmpppmppEndInput (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmmpppmppEndSigns_checked bittt_node_rmmpppmppEndArea_checked
  rw [← bittt_node_rmmpppmppEndRecords_eq]
  decide +kernel

def bittt_node_rmmpppmpp : Branch :=
  .area bittt_node_rmmpppmppEnd

theorem bittt_node_rmmpppmpp_checked : bittt_node_rmmpppmpp.check .bittt [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (655111) 1000000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))] (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  change bittt_node_rmmpppmppEnd.check .bittt bittt_node_rmmpppmppEndInput (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true
  rw [bittt_node_rmmpppmppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
