module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmppmppp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmppmpppStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (21499) 250000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 1, 5), [], 7, ((1, 5, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 5), [], 7, ((4, 5, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 7), [], 0, ((0, 4, 5), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨4, 0, 1, 5, 6⟩ ((0, 4, 6), false),
    .plucker ⟨5, 0, 1, 6, 9⟩ ((0, 5, 9), true),
    .plucker ⟨5, 0, 6, 7, 9⟩ ((5, 7, 9), true),
    .plucker ⟨6, 0, 3, 5, 8⟩ ((0, 6, 8), true),
    .plucker ⟨6, 0, 3, 5, 9⟩ ((0, 6, 9), true),
    .plucker ⟨6, 1, 4, 5, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 1, 4, 5, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 2, 3, 5, 7⟩ ((2, 6, 7), false),
    .plucker ⟨6, 3, 5, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨7, 2, 3, 5, 9⟩ ((2, 7, 9), true)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 4, 7) false, ((mkRat (5631180741) 22675000000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (426504237) 500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (839514031551) 1000000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (90743717747) 113375000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 7, 8) true .box, ((mkRat (11825424497) 25000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (2557058603) 3125000000))),
    (.cap (5, 7, 9) true .box, ((mkRat (12600604947) 20000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [46, 22, 5], ⟨areaIndex (0, 4, 5), false, ((mkRat (619351) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [46, 23, 6], ⟨areaIndex (0, 4, 6), false, ((mkRat (619351) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [47, 5, 11], ⟨areaIndex (3, 5, 7), false, ((mkRat (12801) 20000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [49, 5, 12], ⟨areaIndex (3, 5, 9), false, ((mkRat (667009) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [49, 28, 14], ⟨areaIndex (0, 3, 6), false, ((mkRat (667009) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [55, 35, 41], ⟨areaIndex (4, 5, 9), false, ((mkRat (446259) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [47, 57, 5, 9, 4], ⟨areaIndex (0, 5, 7), false, ((mkRat (291459) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 8⟩), [7, 10, 5, 13, 61], ⟨areaIndex (0, 5, 8), true, ((mkRat (10973) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [8, 10, 5, 14, 61], ⟨areaIndex (0, 5, 9), true, ((mkRat (10973) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [24, 6, 23, 7, 46], ⟨areaIndex (3, 6, 8), true, ((mkRat (1149) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [25, 31, 22, 35, 53], ⟨areaIndex (4, 5, 9), true, ((mkRat (63211) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [22, 11, 31, 5, 57], ⟨areaIndex (3, 5, 7), true, ((mkRat (73051) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [22, 11, 31, 5, 59], ⟨areaIndex (0, 4, 5), true, ((mkRat (70689) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 9⟩), [31, 39, 67, 37, 56], ⟨areaIndex (4, 5, 6), true, ((mkRat (7569) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 4, 5, 6, 8⟩), [34, 37, 32, 40, 55], ⟨areaIndex (6, 7, 8), true, ((mkRat (1057) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 5, 7⟩), [25, 41, 27, 35, 62], ⟨areaIndex (3, 7, 9), true, ((mkRat (58143) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [10, 24, 38, 4, 64, 23, 52], ⟨areaIndex (0, 6, 8), true, ((mkRat (28509) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 9), [10, 25, 39, 4, 65, 23, 52], ⟨areaIndex (0, 6, 9), true, ((mkRat (120933) 1000000))⟩⟩,
    ⟨.relation (.six 5 9 0 3 4 6), [4, 39, 23, 65, 6, 67, 60], ⟨areaIndex (0, 4, 6), true, ((mkRat (46257) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [24, 4, 48], ⟨areaIndex (0, 4, 8), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [28, 49, 74], ⟨areaIndex (0, 3, 6), false, ((mkRat (159769) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 26, 70], ⟨areaIndex (3, 4, 5), true, ((mkRat (9597) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 72, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (151143) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [26, 66, 38], ⟨areaIndex (3, 5, 8), true, ((mkRat (2637) 8000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [37, 38, 71], ⟨areaIndex (5, 7, 8), true, ((mkRat (2917) 10000))⟩⟩,
    ⟨.support (.relation (.supportPent (7, 4, 1, 0, 5) true)) ⟨areaIndex (4, 5, 7), areaIndex (0, 5, 7), areaIndex (0, 4, 7), (mkRat (1023) 1000)⟩, [31, 63], ⟨areaIndex (0, 4, 7), true, ((mkRat (5971) 20000))⟩⟩,
    ⟨.support (.relation (.supportPent (7, 8, 1, 0, 5) true)) ⟨areaIndex (5, 7, 8), areaIndex (0, 5, 7), areaIndex (0, 7, 8), (mkRat (1023) 1000)⟩, [81, 63], ⟨areaIndex (0, 7, 8), true, ((mkRat (25097) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [46, 78, 69, 5, 46], ⟨areaIndex (0, 4, 5), false, ((mkRat (591247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [77, 26, 10, 5, 4, 75], ⟨areaIndex (0, 4, 5), true, ((mkRat (74441) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 8, true⟩, [77, 26, 10, 5, 7, 73], ⟨areaIndex (0, 5, 8), true, ((mkRat (15217) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 9, true⟩, [77, 26, 10, 5, 8, 74], ⟨areaIndex (0, 5, 9), true, ((mkRat (118591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [47, 68, 11, 5, 46, 79], ⟨areaIndex (3, 4, 5), false, ((mkRat (367049) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 7, 8, true⟩, [47, 68, 11, 5, 51, 54], ⟨areaIndex (5, 7, 8), false, ((mkRat (703737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 7, false⟩, [48, 80, 86, 5, 47, 83], ⟨areaIndex (0, 5, 7), false, ((mkRat (451309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 4, 8, true⟩, [49, 27, 87, 5, 76, 24, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (138913) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [53, 35, 72, 25, 46, 47], ⟨areaIndex (0, 3, 9), false, ((mkRat (841067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [53, 35, 72, 25, 4, 82], ⟨areaIndex (0, 4, 9), true, ((mkRat (147679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 5, false⟩, [53, 35, 72, 25, 88, 59], ⟨areaIndex (3, 5, 9), false, ((mkRat (626497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 5, false⟩, [53, 35, 72, 25, 78, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (130073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 5, 7, true⟩, [53, 35, 72, 25, 68, 55], ⟨areaIndex (5, 7, 9), false, ((mkRat (586643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [94, 39, 28, 26, 4, 85, 93], ⟨areaIndex (0, 4, 6), true, ((mkRat (12517) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 4, 8, true⟩, [94, 39, 28, 26, 24, 91, 36], ⟨areaIndex (4, 6, 8), true, ((mkRat (63713) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 7, 8, false⟩, [94, 39, 28, 26, 29, 81, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (24499) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 7, false⟩, [55, 41, 35, 95, 79, 68], ⟨areaIndex (3, 7, 9), true, ((mkRat (4787) 40000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [89, 99, 38, 37, 55, 34], ⟨areaIndex (4, 6, 7), false, ((mkRat (589701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 9), 6, 4, 5, false⟩, [96, 42, 39, 37, 31, 95], ⟨areaIndex (4, 5, 6), true, ((mkRat (130639) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [92, 28, 74], ⟨areaIndex (0, 3, 6), false, ((mkRat (313567) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [23, 26, 102], ⟨areaIndex (3, 4, 5), true, ((mkRat (316639) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [25, 100, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (12227) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 5, 97, 103], ⟨areaIndex (0, 4, 5), true, ((mkRat (80701) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [8, 10, 5, 74, 103], ⟨areaIndex (0, 5, 9), true, ((mkRat (120849) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [25, 31, 104, 35, 53], ⟨areaIndex (4, 5, 9), true, ((mkRat (8207) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [104, 11, 31, 5, 84], ⟨areaIndex (3, 5, 7), true, ((mkRat (19871) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 9⟩), [31, 39, 108, 37, 96], ⟨areaIndex (4, 5, 6), true, ((mkRat (26167) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 3, 4, 5, 9⟩), [105, 41, 109, 35, 55], ⟨areaIndex (3, 7, 9), true, ((mkRat (122293) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 9), [10, 25, 39, 4, 107, 23, 88], ⟨areaIndex (0, 6, 9), true, ((mkRat (133261) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [28, 92, 112], ⟨areaIndex (0, 3, 6), false, ((mkRat (307403) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [31, 106, 90], ⟨areaIndex (0, 4, 7), true, ((mkRat (404093) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 26, 110], ⟨areaIndex (3, 4, 5), true, ((mkRat (63367) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 111, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (308293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [46, 115, 106, 5, 46], ⟨areaIndex (0, 4, 5), false, ((mkRat (145379) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, false⟩, [46, 115, 106, 5, 47, 114], ⟨areaIndex (0, 5, 7), false, ((mkRat (111661) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [113, 26, 10, 5, 4, 97], ⟨areaIndex (0, 4, 5), true, ((mkRat (82319) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 9, true⟩, [113, 26, 10, 5, 8, 112], ⟨areaIndex (0, 5, 9), true, ((mkRat (125137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 8, true⟩, [113, 26, 10, 5, 76, 24, 98], ⟨areaIndex (4, 5, 8), true, ((mkRat (154421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [92, 27, 120, 5, 46, 25], ⟨areaIndex (3, 4, 5), false, ((mkRat (361977) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [53, 35, 111, 25, 4, 114], ⟨areaIndex (0, 4, 9), true, ((mkRat (161393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 5, false⟩, [53, 35, 111, 25, 122, 59], ⟨areaIndex (3, 5, 9), false, ((mkRat (618989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 5, false⟩, [53, 35, 111, 25, 115, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (65669) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 5, 7, true⟩, [53, 35, 111, 25, 109, 55], ⟨areaIndex (5, 7, 9), false, ((mkRat (584971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [124, 39, 28, 26, 4, 119, 123], ⟨areaIndex (0, 4, 6), true, ((mkRat (52709) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 4, 8, true⟩, [124, 39, 28, 26, 24, 121, 36], ⟨areaIndex (4, 6, 8), true, ((mkRat (130173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 7, false⟩, [55, 41, 35, 125, 116, 109], ⟨areaIndex (3, 7, 9), true, ((mkRat (24637) 200000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 9), 6, 4, 5, false⟩, [126, 42, 39, 37, 31, 125], ⟨areaIndex (4, 5, 6), true, ((mkRat (65607) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [23, 26, 130], ⟨areaIndex (3, 4, 5), true, ((mkRat (158607) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [25, 129, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (61837) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 5, 127, 113], ⟨areaIndex (0, 4, 5), true, ((mkRat (41659) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [25, 31, 131, 35, 53], ⟨areaIndex (4, 5, 9), true, ((mkRat (131387) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [131, 11, 31, 5, 117], ⟨areaIndex (3, 5, 7), true, ((mkRat (4043) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 9⟩), [31, 39, 134, 37, 126], ⟨areaIndex (4, 5, 6), true, ((mkRat (131221) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 3, 4, 5, 9⟩), [132, 41, 135, 35, 55], ⟨areaIndex (3, 7, 9), true, ((mkRat (61901) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 9), [10, 25, 39, 4, 120, 23, 122], ⟨areaIndex (0, 6, 9), true, ((mkRat (135679) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [28, 92, 138], ⟨areaIndex (0, 3, 6), false, ((mkRat (153097) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [31, 133, 118], ⟨areaIndex (0, 4, 7), true, ((mkRat (51749) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 26, 136], ⟨areaIndex (3, 4, 5), true, ((mkRat (317221) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 137, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (154901) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [46, 141, 133, 5, 46], ⟨areaIndex (0, 4, 5), false, ((mkRat (58113) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, false⟩, [46, 141, 133, 5, 47, 140], ⟨areaIndex (0, 5, 7), false, ((mkRat (445393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [139, 26, 10, 5, 4, 127], ⟨areaIndex (0, 4, 5), true, ((mkRat (83647) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 9, true⟩, [139, 26, 10, 5, 8, 138], ⟨areaIndex (0, 5, 9), true, ((mkRat (62999) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 8, true⟩, [139, 26, 10, 5, 76, 24, 128], ⟨areaIndex (4, 5, 8), true, ((mkRat (3911) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [92, 27, 146, 5, 46, 25], ⟨areaIndex (3, 4, 5), false, ((mkRat (722939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [53, 35, 137, 25, 4, 140], ⟨areaIndex (0, 4, 9), true, ((mkRat (162679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 5, false⟩, [53, 35, 137, 25, 148, 59], ⟨areaIndex (3, 5, 9), false, ((mkRat (309119) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 5, false⟩, [53, 35, 137, 25, 141, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (32847) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 5, 7, true⟩, [53, 35, 137, 25, 135, 55], ⟨areaIndex (5, 7, 9), false, ((mkRat (292307) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [150, 39, 28, 26, 4, 145, 149], ⟨areaIndex (0, 4, 6), true, ((mkRat (33121) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 4, 8, true⟩, [150, 39, 28, 26, 24, 147, 36], ⟨areaIndex (4, 6, 8), true, ((mkRat (65261) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 4, false⟩, [55, 41, 35, 151, 143, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (591107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 7, false⟩, [55, 41, 35, 151, 142, 135], ⟨areaIndex (3, 7, 9), true, ((mkRat (31003) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 9), 6, 4, 5, false⟩, [152, 42, 39, 37, 31, 151], ⟨areaIndex (4, 5, 6), true, ((mkRat (65651) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [23, 26, 157], ⟨areaIndex (3, 4, 5), true, ((mkRat (158651) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [25, 156, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (77503) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 5, 153, 139], ⟨areaIndex (0, 4, 5), true, ((mkRat (16751) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 4, 159, 1, 47], ⟨areaIndex (2, 3, 4), true, ((mkRat (64627) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 0, 17, 4, 155], ⟨areaIndex (1, 3, 4), true, ((mkRat (29297) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [25, 31, 158, 35, 53], ⟨areaIndex (4, 5, 9), true, ((mkRat (65699) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [158, 11, 31, 5, 143], ⟨areaIndex (3, 5, 7), true, ((mkRat (161841) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 9⟩), [31, 39, 163, 37, 152], ⟨areaIndex (4, 5, 6), true, ((mkRat (131303) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 3, 4, 5, 9⟩), [159, 41, 164, 35, 55], ⟨areaIndex (3, 7, 9), true, ((mkRat (62049) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [162, 2, 4, 15, 0, 18, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (100211) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 9), [10, 25, 39, 4, 146, 23, 148], ⟨areaIndex (0, 6, 9), true, ((mkRat (135981) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [164, 5, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (347841) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [28, 92, 168], ⟨areaIndex (0, 3, 6), false, ((mkRat (306043) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [31, 160, 144], ⟨areaIndex (0, 4, 7), true, ((mkRat (416117) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 26, 165], ⟨areaIndex (3, 4, 5), true, ((mkRat (317303) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 166, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (155049) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [46, 172, 160, 5, 46], ⟨areaIndex (0, 4, 5), false, ((mkRat (72631) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, false⟩, [46, 172, 160, 5, 47, 171], ⟨areaIndex (0, 5, 7), false, ((mkRat (222563) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [170, 26, 10, 5, 4, 153], ⟨areaIndex (0, 4, 5), true, ((mkRat (167593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 9, true⟩, [170, 26, 10, 5, 8, 168], ⟨areaIndex (0, 5, 9), true, ((mkRat (63053) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 8, true⟩, [170, 26, 10, 5, 76, 24, 154], ⟨areaIndex (4, 5, 8), true, ((mkRat (19587) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 2, 4, true⟩, [92, 27, 177, 5, 45, 161, 20], ⟨areaIndex (2, 4, 5), false, ((mkRat (177457) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [92, 27, 177, 5, 46, 25], ⟨areaIndex (3, 4, 5), false, ((mkRat (180703) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [53, 35, 166, 25, 4, 171], ⟨areaIndex (0, 4, 9), true, ((mkRat (32591) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 5, false⟩, [53, 35, 166, 25, 180, 59], ⟨areaIndex (3, 5, 9), false, ((mkRat (19317) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 5, 7, true⟩, [53, 35, 166, 25, 164, 55], ⟨areaIndex (5, 7, 9), false, ((mkRat (292299) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [182, 39, 28, 26, 4, 176, 181], ⟨areaIndex (0, 4, 6), true, ((mkRat (132611) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 4, 8, true⟩, [182, 39, 28, 26, 24, 178, 36], ⟨areaIndex (4, 6, 8), true, ((mkRat (65283) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 4, false⟩, [55, 41, 35, 163, 174, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (591097) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 7, false⟩, [55, 41, 35, 163, 173, 164], ⟨areaIndex (3, 7, 9), true, ((mkRat (124127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 9), 6, 4, 5, false⟩, [183, 42, 39, 37, 31, 163], ⟨areaIndex (4, 5, 6), true, ((mkRat (131307) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(4, 7, 3, 2, 5), false, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (2, 3, 5) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 5, 7) true [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (2, 4, 7) false .box), ((mkRat (11021383889) 12500000000))⟩, ⟨.seed (.cost (2, 4, 5) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 5, 7) false .box), ((mkRat (599416693) 781250000))⟩⟩) ⟨areaIndex (4, 5, 7), areaIndex (2, 4, 5), areaIndex (2, 4, 7), (mkRat (20164) 15625)⟩, [31, 179], ⟨areaIndex (2, 4, 7), true, ((mkRat (31227) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [23, 26, 188], ⟨areaIndex (3, 4, 5), true, ((mkRat (317307) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [25, 187, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (310127) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 5, 184, 170], ⟨areaIndex (0, 4, 5), true, ((mkRat (167631) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 4, 191, 1, 47], ⟨areaIndex (2, 3, 4), true, ((mkRat (129267) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 0, 17, 4, 186], ⟨areaIndex (1, 3, 4), true, ((mkRat (146487) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [25, 31, 190, 35, 53], ⟨areaIndex (4, 5, 9), true, ((mkRat (131399) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [190, 11, 31, 5, 174], ⟨areaIndex (3, 5, 7), true, ((mkRat (32373) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 3, 4, 5, 9⟩), [191, 41, 196, 35, 55], ⟨areaIndex (3, 7, 9), true, ((mkRat (6207) 50000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 7), [167, 169, 31, 1, 189, 5, 46], ⟨areaIndex (2, 5, 7), true, ((mkRat (129561) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 9), [10, 25, 39, 4, 177, 23, 180], ⟨areaIndex (0, 6, 9), true, ((mkRat (136019) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [190, 46, 5], ⟨areaIndex (0, 4, 5), false, ((mkRat (145261) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [196, 5, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (69573) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [28, 92, 199], ⟨areaIndex (0, 3, 6), false, ((mkRat (38253) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [31, 192, 175], ⟨areaIndex (0, 4, 7), true, ((mkRat (83301) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 197, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (15507) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, false⟩, [46, 190, 192, 5, 47, 203], ⟨areaIndex (0, 5, 7), false, ((mkRat (222543) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [202, 26, 10, 5, 4, 184], ⟨areaIndex (0, 4, 5), true, ((mkRat (83821) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 9, true⟩, [202, 26, 10, 5, 8, 199], ⟨areaIndex (0, 5, 9), true, ((mkRat (3153) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 8, true⟩, [202, 26, 10, 5, 76, 24, 185], ⟨areaIndex (4, 5, 8), true, ((mkRat (19591) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 2, 4, true⟩, [92, 27, 207, 5, 45, 193, 20], ⟨areaIndex (2, 4, 5), false, ((mkRat (709807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [92, 27, 207, 5, 46, 25], ⟨areaIndex (3, 4, 5), false, ((mkRat (144559) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [53, 35, 197, 25, 4, 203], ⟨areaIndex (0, 4, 9), true, ((mkRat (32601) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 5, false⟩, [53, 35, 197, 25, 210, 59], ⟨areaIndex (3, 5, 9), false, ((mkRat (618131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 5, 7, true⟩, [53, 35, 197, 25, 196, 55], ⟨areaIndex (5, 7, 9), false, ((mkRat (116919) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [212, 39, 28, 26, 4, 206, 211], ⟨areaIndex (0, 4, 6), true, ((mkRat (132633) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 4, 8, true⟩, [212, 39, 28, 26, 24, 208, 36], ⟨areaIndex (4, 6, 8), true, ((mkRat (32643) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 7, false⟩, [55, 41, 35, 195, 204, 196], ⟨areaIndex (3, 7, 9), true, ((mkRat (7759) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 5, true⟩, [101, 42, 35, 33, 167, 21, 198], ⟨areaIndex (2, 5, 9), true, ((mkRat (99903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 9), 6, 4, 5, false⟩, [213, 42, 39, 37, 31, 195], ⟨areaIndex (4, 5, 6), true, ((mkRat (32827) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(4, 7, 3, 2, 5), false, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (2, 3, 5) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 5, 7) true [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (2, 4, 7) false .box), ((mkRat (11021383889) 12500000000))⟩, ⟨.seed (.cost (2, 4, 5) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 5, 7) false .box), ((mkRat (599416693) 781250000))⟩⟩) ⟨areaIndex (4, 5, 7), areaIndex (2, 4, 5), areaIndex (2, 4, 7), (mkRat (20164) 15625)⟩, [31, 209], ⟨areaIndex (2, 4, 7), true, ((mkRat (312281) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [23, 26, 218], ⟨areaIndex (3, 4, 5), true, ((mkRat (79327) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [25, 216, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (4846) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 5, 214, 202], ⟨areaIndex (0, 4, 5), true, ((mkRat (5239) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [220, 11, 31, 5, 200], ⟨areaIndex (3, 5, 7), true, ((mkRat (80933) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 3, 4, 5, 9⟩), [221, 41, 223, 35, 55], ⟨areaIndex (3, 7, 9), true, ((mkRat (62073) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 7), [167, 201, 31, 1, 219, 5, 46], ⟨areaIndex (2, 5, 7), true, ((mkRat (32391) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 9), [10, 25, 39, 4, 207, 23, 210], ⟨areaIndex (0, 6, 9), true, ((mkRat (17003) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [225, 2, 11], ⟨areaIndex (0, 2, 7), true, ((mkRat (78891) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [220, 46, 5], ⟨areaIndex (0, 4, 5), false, ((mkRat (581043) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [223, 5, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (173933) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [28, 92, 226], ⟨areaIndex (0, 3, 6), false, ((mkRat (612043) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [31, 222, 205], ⟨areaIndex (0, 4, 7), true, ((mkRat (208281) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 224, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (155073) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, false⟩, [46, 220, 222, 5, 47, 231], ⟨areaIndex (0, 5, 7), false, ((mkRat (11127) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [46, 23, 214, 6, 229, 232], ⟨areaIndex (3, 6, 7), true, ((mkRat (119919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 3, true⟩, [230, 26, 10, 5, 230], ⟨areaIndex (0, 3, 5), false, ((mkRat (426043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [230, 26, 10, 5, 4, 214], ⟨areaIndex (0, 4, 5), true, ((mkRat (3353) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 9, true⟩, [230, 26, 10, 5, 8, 226], ⟨areaIndex (0, 5, 9), true, ((mkRat (63061) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 8, true⟩, [230, 26, 10, 5, 76, 24, 215], ⟨areaIndex (4, 5, 8), true, ((mkRat (156733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [92, 27, 237, 5, 46, 25], ⟨areaIndex (3, 4, 5), false, ((mkRat (722793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [53, 35, 224, 25, 4, 231], ⟨areaIndex (0, 4, 9), true, ((mkRat (163013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 5, false⟩, [53, 35, 224, 25, 239, 59], ⟨areaIndex (3, 5, 9), false, ((mkRat (61813) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [241, 39, 28, 26, 4, 236, 240], ⟨areaIndex (0, 4, 6), true, ((mkRat (265273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 4, 8, true⟩, [241, 39, 28, 26, 24, 238, 36], ⟨areaIndex (4, 6, 8), true, ((mkRat (130573) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 5), [217, 2, 237], ⟨areaIndex (0, 2, 9), true, ((mkRat (12761) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 5, 242, 230], ⟨areaIndex (0, 4, 5), true, ((mkRat (167651) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [167, 2, 245], ⟨areaIndex (0, 2, 4), true, ((mkRat (180431) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [31, 245, 233], ⟨areaIndex (0, 4, 7), true, ((mkRat (416571) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [246], ⟨areaIndex (0, 1, 3), true, ((mkRat (180431) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [53, 35, 224, 25, 4, 247], ⟨areaIndex (0, 4, 9), true, ((mkRat (81507) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [241, 39, 28, 26, 4, 245, 249], ⟨areaIndex (0, 4, 6), true, ((mkRat (132637) 500000))⟩⟩,
    ⟨.relation (.six 5 7 0 1 3 4), [248, 31, 194, 11, 0, 223, 46], ⟨areaIndex (1, 5, 7), true, ((mkRat (5631) 20000))⟩⟩]⟩,
   ⟨[⟨.endpoint 227 (0, 2, 7) true, [((mkRat (-78891) 250000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 246 (0, 2, 4) true, [((mkRat (-180431) 500000), []), (1, [1])]⟩,
    ⟨.endpoint 229 (0, 3, 7) true, [((mkRat (-173933) 500000), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 7 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 248 (0, 1, 3) false, [((mkRat (-180431) 500000), []), (1, [0])]⟩,
    ⟨.endpoint 232 (3, 4, 7) false, [((mkRat (-655073) 500000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 234 (3, 6, 7) false, [((mkRat (-119919) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 243 (4, 6, 8) true, [((mkRat (-130573) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 224 (3, 7, 9) true, [((mkRat (-62073) 500000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 25 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 244 (0, 2, 9) true, [((mkRat (-12761) 40000), []), (1, [1, 13])]⟩,
    ⟨.endpoint 10 (0, 5, 6) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.endpoint 5 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 235 (0, 3, 5) true, [((mkRat (426043) 1000000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 11 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 6 (0, 3, 6) true, [((mkRat (-279) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 8 (0, 3, 9) true, [((mkRat (-347) 500), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 251 (1, 5, 7) true, [((mkRat (-5631) 20000), []), (-1, [0, 4]), (1, [0, 8]), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 31 (4, 5, 7) true, [((mkRat (-347) 500), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 32 (4, 6, 7) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 228 (0, 4, 5) false, [((mkRat (581043) 1000000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 250 (0, 4, 6) false, [((mkRat (-132637) 500000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 58 (0, 4, 6) false, [((mkRat (619351) 1000000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 237 (0, 5, 9) true, [((mkRat (-63061) 500000), []), (1, [4, 13]), (-1, [5, 12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.endpoint 19 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 16 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 2, 5) true, [((mkRat (-93) 1000), []), (1, [1, 5])]⟩,
    ⟨.endpoint 3 (0, 2, 6) true, [((mkRat (-279) 1000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 36 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 35 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 30 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 38 (5, 6, 8) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [4, 11]), (-1, [5, 6]), (1, [5, 10]), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 39 (5, 6, 9) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [4, 13]), (-1, [5, 6]), (1, [5, 12]), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.relation (.quad (0, 2, 3, 7) [5] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 1 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 29 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 34 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 186 (0, 4, 9) false, [((mkRat (591097) 1000000), []), (1, [3, 13]), (-1, [12])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 1, true, ((mkRat (357717) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (180431) 500000))⟩,
    ⟨2, 9, true, ((mkRat (50497) 125000))⟩,
    ⟨3, 11, true, ((mkRat (91407) 125000))⟩,
    ⟨4, 0, true, ((mkRat (180431) 500000))⟩,
    ⟨5, 9, true, ((mkRat (434947) 1000000))⟩,
    ⟨6, 6, false, ((mkRat (10651) 12500))⟩,
    ⟨7, 7, false, ((mkRat (834541) 1000000))⟩,
    ⟨8, 12, false, ((mkRat (421343) 500000))⟩,
    ⟨9, 13, true, ((mkRat (352849) 1000000))⟩,
    ⟨10, 1, true, ((mkRat (361643) 1000000))⟩,
    ⟨11, 4, true, ((mkRat (69781) 500000))⟩,
    ⟨12, 5, true, ((mkRat (105979) 1000000))⟩,
    ⟨13, 5, false, ((mkRat (376807) 500000))⟩,
    ⟨14, 4, true, ((mkRat (88953) 500000))⟩,
    ⟨15, 7, true, ((mkRat (30247) 100000))⟩,
    ⟨16, 13, true, ((mkRat (90393) 125000))⟩,
    ⟨17, 5, false, ((mkRat (348743) 500000))⟩,
    ⟨18, 3, false, ((mkRat (60489) 200000))⟩,
    ⟨18, 5, false, ((mkRat (223809) 1000000))⟩,
    ⟨18, 8, true, ((mkRat (880459) 1000000))⟩,
    ⟨19, 7, false, ((mkRat (671687) 1000000))⟩,
    ⟨20, 4, false, ((mkRat (648733) 1000000))⟩,
    ⟨21, 6, true, ((mkRat (293403) 1000000))⟩,
    ⟨22, 6, false, ((mkRat (329) 400))⟩,
    ⟨23, 4, true, ((mkRat (180619) 1000000))⟩,
    ⟨24, 0, true, ((mkRat (361643) 1000000))⟩,
    ⟨25, 1, false, ((mkRat (45321) 50000))⟩,
    ⟨26, 0, false, ((mkRat (122473) 125000))⟩,
    ⟨27, 1, true, ((mkRat (103883) 250000))⟩,
    ⟨28, 7, true, ((mkRat (76951) 250000))⟩,
    ⟨29, 10, true, ((mkRat (214457) 500000))⟩,
    ⟨30, 13, false, ((mkRat (27151) 31250))⟩,
    ⟨31, 12, false, ((mkRat (81559) 100000))⟩,
    ⟨11, 4, true, ((mkRat (739) 4000))⟩,
    ⟨32, 6, true, ((mkRat (330987) 1000000))⟩,
    ⟨33, 6, true, ((mkRat (85173) 250000))⟩,
    ⟨12, 5, true, ((mkRat (110181) 1000000))⟩,
    ⟨14, 4, true, ((mkRat (215391) 1000000))⟩,
    ⟨15, 7, true, ((mkRat (77671) 250000))⟩,
    ⟨18, 3, false, ((mkRat (228201) 1000000))⟩,
    ⟨18, 5, false, ((mkRat (218939) 1000000))⟩,
    ⟨18, 8, true, ((mkRat (444571) 500000))⟩,
    ⟨19, 7, false, ((mkRat (165053) 250000))⟩,
    ⟨20, 4, false, ((mkRat (315503) 500000))⟩,
    ⟨22, 6, false, ((mkRat (770013) 1000000))⟩,
    ⟨24, 0, true, ((mkRat (103883) 250000))⟩,
    ⟨34, 9, true, ((mkRat (221023) 500000))⟩,
    ⟨35, 2, true, ((mkRat (102601) 1000000))⟩,
    ⟨3, 11, true, ((mkRat (738007) 1000000))⟩,
    ⟨36, 3, true, ((mkRat (47459) 500000))⟩,
    ⟨25, 1, false, ((mkRat (14049) 15625))⟩,
    ⟨37, 10, false, ((mkRat (440351) 500000))⟩,
    ⟨5, 9, true, ((mkRat (55659) 125000))⟩,
    ⟨38, 9, false, ((mkRat (881647) 1000000))⟩,
    ⟨26, 0, false, ((mkRat (9491) 10000))⟩,
    ⟨27, 1, true, ((mkRat (16991) 40000))⟩,
    ⟨29, 10, true, ((mkRat (26927) 62500))⟩,
    ⟨9, 12, true, ((mkRat (330841) 1000000))⟩,
    ⟨30, 13, false, ((mkRat (866397) 1000000))⟩,
    ⟨31, 12, false, ((mkRat (406937) 500000))⟩,
    ⟨32, 6, true, ((mkRat (71953) 200000))⟩,
    ⟨33, 6, true, ((mkRat (184491) 500000))⟩,
    ⟨12, 5, true, ((mkRat (115099) 1000000))⟩,
    ⟨14, 4, true, ((mkRat (221561) 1000000))⟩,
    ⟨15, 7, true, ((mkRat (316857) 1000000))⟩,
    ⟨16, 13, true, ((mkRat (90993) 125000))⟩,
    ⟨39, 12, false, ((mkRat (78881) 100000))⟩,
    ⟨18, 3, false, ((mkRat (13427) 62500))⟩,
    ⟨18, 5, false, ((mkRat (216659) 1000000))⟩,
    ⟨18, 8, true, ((mkRat (224031) 250000))⟩,
    ⟨19, 7, false, ((mkRat (655903) 1000000))⟩,
    ⟨20, 4, false, ((mkRat (627589) 1000000))⟩,
    ⟨22, 6, false, ((mkRat (38013) 50000))⟩,
    ⟨24, 0, true, ((mkRat (16991) 40000))⟩,
    ⟨40, 2, false, ((mkRat (80231) 200000))⟩,
    ⟨34, 9, true, ((mkRat (447791) 1000000))⟩],
    [((mkRat (16991) 40000), (mkRat (9491) 10000)), ((mkRat (16991) 40000), (mkRat (14049) 15625)), ((mkRat (102601) 1000000), (mkRat (80231) 200000)), ((mkRat (47459) 500000), (mkRat (13427) 62500)), ((mkRat (221561) 1000000), (mkRat (627589) 1000000)), ((mkRat (115099) 1000000), (mkRat (216659) 1000000)), ((mkRat (184491) 500000), (mkRat (38013) 50000)), ((mkRat (316857) 1000000), (mkRat (655903) 1000000)), ((mkRat (224031) 250000), 1), ((mkRat (447791) 1000000), (mkRat (881647) 1000000)), ((mkRat (26927) 62500), (mkRat (440351) 500000)), ((mkRat (738007) 1000000), 1), ((mkRat (330841) 1000000), (mkRat (78881) 100000)), ((mkRat (90993) 125000), (mkRat (866397) 1000000))]⟩⟩

def bittt_node_rpmppmpppStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-118748997) 10000000000)),
    .box (0, 3, 9) true ((mkRat (-8230178489) 20000000000)),
    .box (0, 4, 5) false ((mkRat (-10938482107) 62500000000)),
    .box (0, 4, 6) false ((mkRat (-14254565419) 62500000000)),
    .box (0, 4, 9) false ((mkRat (-9044449981) 62500000000)),
    .box (0, 5, 8) true ((mkRat (27298445691) 1000000000000)),
    .box (0, 5, 9) true ((mkRat (4809392603) 500000000000)),
    .box (0, 7, 9) true ((mkRat (21561940507) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-28787967971) 250000000000)),
    .box (1, 3, 5) false ((mkRat (-2961570757) 500000000000)),
    .box (1, 3, 9) true ((mkRat (7974665651) 200000000000)),
    .box (1, 5, 7) true ((mkRat (-4789929759) 25000000000)),
    .box (1, 5, 8) true ((mkRat (-9941439229) 62500000000)),
    .box (1, 5, 9) true ((mkRat (-103526439997) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (5498620127) 62500000000)),
    .box (1, 6, 9) true ((mkRat (71134471883) 1000000000000)),
    .box (2, 4, 9) false ((mkRat (1096250141) 15625000000)),
    .box (2, 7, 9) true ((mkRat (-22165310811) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-230969416233) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-7372869699) 50000000000)),
    .box (3, 5, 9) false ((mkRat (-156561674751) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-305755826359) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (21418412323) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (11464407437) 125000000000)),
    .box (5, 7, 9) true ((mkRat (32319834557) 1000000000000)),
    .box (6, 7, 9) true ((mkRat (9947433563) 125000000000)),
    .support ⟨(0, 5, 6), [], 8, ((0, 6, 8), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(5, 7, 8), [6], 9, ((5, 8, 9), true)⟩ true ((mkRat (619218662007) 1000000000000)),
    .plucker ⟨6, 0, 1, 5, 9⟩ ((0, 6, 9), true),
    .plucker ⟨6, 2, 3, 5, 7⟩ ((2, 6, 7), false),
    .plucker ⟨8, 2, 3, 5, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 3, 5, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (11422738363) 12500000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 4, 7) false, ((mkRat (44169875731) 62500000000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 5, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (5, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (495130659141) 500000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (197425945369) 250000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (478748286931) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (176275127943) 250000000000))),
    (.cap (3, 5, 9) false .box, ((mkRat (9248892841) 15625000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (785919387903) 1000000000000))),
    (.cap (4, 6, 8) true .box, ((mkRat (67100354889) 125000000000))),
    (.cap (4, 7, 9) false .box, ((mkRat (218310793773) 1000000000000))),
    (.cap (5, 7, 8) true .box, ((mkRat (619218662007) 1000000000000)))], #[⟨.relation (.fan (0, 3, 4) 6), [37, 15, 5], ⟨areaIndex (0, 4, 6), false, ((mkRat (309131) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [42, 23, 29], ⟨areaIndex (4, 5, 6), false, ((mkRat (2587) 6250))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [42, 27, 32], ⟨areaIndex (4, 5, 9), false, ((mkRat (2587) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [3, 10, 4, 8, 38], ⟨areaIndex (0, 4, 5), true, ((mkRat (190843) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [16, 8, 27, 3, 40], ⟨areaIndex (0, 4, 9), true, ((mkRat (106871) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [16, 21, 14, 27, 40], ⟨areaIndex (4, 5, 9), true, ((mkRat (64167) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 8⟩), [21, 30, 22, 29, 45], ⟨areaIndex (4, 5, 6), true, ((mkRat (73067) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [23, 30, 24, 29, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (31343) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 5, 7⟩), [16, 32, 18, 27, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (31343) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [15, 17, 52], ⟨areaIndex (3, 4, 5), true, ((mkRat (166067) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [42, 52, 29], ⟨areaIndex (4, 6, 7), false, ((mkRat (273393) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [28, 51, 33], ⟨areaIndex (4, 5, 8), true, ((mkRat (157167) 500000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [29, 30, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (77843) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [37, 55, 49, 4, 37], ⟨areaIndex (0, 4, 5), false, ((mkRat (70641) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, false⟩, [37, 55, 49, 4, 38, 8], ⟨areaIndex (0, 5, 7), false, ((mkRat (384301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 5, false⟩, [40, 27, 54, 16, 55, 21], ⟨areaIndex (4, 5, 9), true, ((mkRat (135343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [41, 31, 19, 17, 3, 49, 50], ⟨areaIndex (0, 4, 6), true, ((mkRat (308029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 7, 8, false⟩, [41, 31, 19, 17, 20, 58, 36], ⟨areaIndex (6, 7, 8), true, ((mkRat (127309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 4, false⟩, [42, 32, 27, 61, 59, 39], ⟨areaIndex (0, 4, 9), false, ((mkRat (571157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [56, 34, 27, 25, 52, 21], ⟨areaIndex (4, 5, 9), true, ((mkRat (71447) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [45, 63, 30, 29, 21, 57], ⟨areaIndex (4, 5, 6), true, ((mkRat (1893) 12500))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [45, 63, 30, 29, 42, 26], ⟨areaIndex (4, 6, 7), false, ((mkRat (535879) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [37, 15, 62], ⟨areaIndex (0, 3, 6), false, ((mkRat (589233) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [15, 17, 66], ⟨areaIndex (3, 4, 5), true, ((mkRat (2109) 6250))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [28, 65, 33], ⟨areaIndex (4, 5, 8), true, ((mkRat (164447) 500000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 6), [29, 30, 63], ⟨areaIndex (5, 7, 8), true, ((mkRat (313309) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 9, 4, 62, 68], ⟨areaIndex (0, 4, 5), true, ((mkRat (192847) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [27, 66, 21, 25, 67], ⟨areaIndex (4, 5, 9), true, ((mkRat (146723) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [69, 10, 21, 4, 59], ⟨areaIndex (3, 5, 7), true, ((mkRat (84869) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 8⟩), [21, 30, 70, 29, 45], ⟨areaIndex (4, 5, 6), true, ((mkRat (153627) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 5, 9⟩), [8, 32, 44, 60, 42], ⟨areaIndex (0, 7, 9), true, ((mkRat (144133) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [16, 76, 27, 7, 64], ⟨areaIndex (3, 7, 9), true, ((mkRat (136471) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [74, 4, 10], ⟨areaIndex (0, 3, 7), true, ((mkRat (177869) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [15, 17, 75], ⟨areaIndex (3, 4, 5), true, ((mkRat (339627) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [16, 77, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (322471) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [28, 73, 33], ⟨areaIndex (4, 5, 8), true, ((mkRat (332723) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [37, 79, 72, 4, 37], ⟨areaIndex (0, 4, 5), false, ((mkRat (111527) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [37, 15, 62, 5, 78, 80], ⟨areaIndex (3, 6, 7), true, ((mkRat (124263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [41, 31, 19, 17, 3, 72, 50], ⟨areaIndex (0, 4, 6), true, ((mkRat (77351) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 7, 8, false⟩, [41, 31, 19, 17, 20, 71, 36], ⟨areaIndex (6, 7, 8), true, ((mkRat (127613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [67, 34, 27, 25, 75, 21], ⟨areaIndex (4, 5, 9), true, ((mkRat (73551) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 3, 7, false⟩, [43, 35, 28, 25, 80, 83, 20], ⟨areaIndex (3, 7, 9), true, ((mkRat (138171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [45, 85, 30, 29, 21, 81], ⟨areaIndex (4, 5, 6), true, ((mkRat (77101) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [37, 15, 84], ⟨areaIndex (0, 3, 6), false, ((mkRat (293929) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [15, 17, 88], ⟨areaIndex (3, 4, 5), true, ((mkRat (170101) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [16, 87, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (324171) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [28, 86, 33], ⟨areaIndex (4, 5, 8), true, ((mkRat (166551) 500000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 6), [29, 30, 85], ⟨areaIndex (5, 7, 8), true, ((mkRat (313613) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 9, 4, 84, 89], ⟨areaIndex (0, 4, 5), true, ((mkRat (38703) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [27, 88, 21, 25, 67], ⟨areaIndex (4, 5, 9), true, ((mkRat (73601) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [90, 10, 21, 4, 82], ⟨areaIndex (3, 5, 7), true, ((mkRat (172479) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 8⟩), [21, 30, 92, 29, 45], ⟨areaIndex (4, 5, 6), true, ((mkRat (154259) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [96, 4, 10], ⟨areaIndex (0, 3, 7), true, ((mkRat (358479) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [15, 17, 97], ⟨areaIndex (3, 4, 5), true, ((mkRat (340259) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [28, 95, 33], ⟨areaIndex (4, 5, 8), true, ((mkRat (166601) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [37, 99, 94, 4, 37], ⟨areaIndex (0, 4, 5), false, ((mkRat (557003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [37, 15, 84, 5, 98, 91], ⟨areaIndex (3, 6, 7), true, ((mkRat (124999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [41, 31, 19, 17, 3, 94, 50], ⟨areaIndex (0, 4, 6), true, ((mkRat (154931) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 7, 8, false⟩, [41, 31, 19, 17, 20, 93, 36], ⟨areaIndex (6, 7, 8), true, ((mkRat (127661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [67, 34, 27, 25, 97, 21], ⟨areaIndex (4, 5, 9), true, ((mkRat (36803) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 3, 7, false⟩, [43, 35, 28, 25, 91, 102, 20], ⟨areaIndex (3, 7, 9), true, ((mkRat (138593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [45, 104, 30, 29, 21, 100], ⟨areaIndex (4, 5, 6), true, ((mkRat (77137) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [37, 15, 103], ⟨areaIndex (0, 3, 6), false, ((mkRat (2937) 5000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [15, 17, 107], ⟨areaIndex (3, 4, 5), true, ((mkRat (170137) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [16, 106, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (324593) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [28, 105, 33], ⟨areaIndex (4, 5, 8), true, ((mkRat (83303) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 9, 4, 103, 108], ⟨areaIndex (0, 4, 5), true, ((mkRat (193739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [27, 107, 21, 25, 67], ⟨areaIndex (4, 5, 9), true, ((mkRat (29443) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [109, 10, 21, 4, 101], ⟨areaIndex (3, 5, 7), true, ((mkRat (172687) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 8⟩), [21, 30, 111, 29, 45], ⟨areaIndex (4, 5, 6), true, ((mkRat (38569) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [114, 4, 10], ⟨areaIndex (0, 3, 7), true, ((mkRat (358687) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [15, 17, 115], ⟨areaIndex (3, 4, 5), true, ((mkRat (85069) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [28, 113, 33], ⟨areaIndex (4, 5, 8), true, ((mkRat (66643) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [37, 117, 112, 4, 37], ⟨areaIndex (0, 4, 5), false, ((mkRat (278493) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [37, 15, 103, 5, 116, 110], ⟨areaIndex (3, 6, 7), true, ((mkRat (62569) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 4, false⟩, [42, 32, 27, 113, 119, 39], ⟨areaIndex (0, 4, 9), false, ((mkRat (285097) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 3, 7, false⟩, [43, 35, 28, 25, 110, 120, 20], ⟨areaIndex (3, 7, 9), true, ((mkRat (13869) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [16, 122, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (32469) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [123, 5, 15, 116, 37], ⟨areaIndex (3, 6, 7), true, ((mkRat (25033) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [117, 10, 21, 4, 119], ⟨areaIndex (3, 5, 7), true, ((mkRat (172693) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [125, 4, 10], ⟨areaIndex (0, 3, 7), true, ((mkRat (358693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 3, 7, false⟩, [43, 35, 28, 25, 123, 124, 20], ⟨areaIndex (3, 7, 9), true, ((mkRat (17339) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [16, 127, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (40589) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [128, 5, 15, 126, 37], ⟨areaIndex (3, 6, 7), true, ((mkRat (31293) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 3, 7, false⟩, [43, 35, 28, 25, 128, 129, 20], ⟨areaIndex (3, 7, 9), true, ((mkRat (138717) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [16, 130, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (324717) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [131, 5, 15, 126, 37], ⟨areaIndex (3, 6, 7), true, ((mkRat (125173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 3, 7, false⟩, [43, 35, 28, 25, 131, 132, 20], ⟨areaIndex (3, 7, 9), true, ((mkRat (69359) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [16, 133, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (162359) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 1 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 126 (0, 3, 7) true, [((mkRat (-358693) 1000000), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 6 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 13 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 20 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 134 (3, 4, 7) false, [((mkRat (-662359) 500000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 26 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 11 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 2, 5) true, [((mkRat (-93) 1000), []), (1, [1, 5])]⟩,
    ⟨.endpoint 118 (4, 5, 8) true, [((mkRat (-66643) 200000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 24 (4, 6, 8) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 16 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 12 (1, 4, 9) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 12]), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 27 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 30 (5, 6, 8) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [4, 11]), (-1, [5, 6]), (1, [5, 10]), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 4 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 10 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 5 (0, 3, 6) true, [((mkRat (-279) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 7 (0, 3, 9) true, [((mkRat (-347) 500), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 119 (0, 4, 5) false, [((mkRat (278493) 500000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 46 (0, 4, 6) false, [((mkRat (309131) 500000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 121 (0, 4, 9) false, [((mkRat (285097) 500000), []), (1, [3, 13]), (-1, [12])]⟩,
    ⟨.endpoint 21 (4, 5, 7) true, [((mkRat (-347) 500), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩],
    [⟨0, 2, true, ((mkRat (12929) 125000))⟩,
    ⟨1, 9, true, ((mkRat (22569) 50000))⟩,
    ⟨2, 11, true, ((mkRat (738561) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (6764) 15625))⟩,
    ⟨3, 3, true, ((mkRat (97987) 1000000))⟩,
    ⟨4, 1, false, ((mkRat (447151) 500000))⟩,
    ⟨5, 10, false, ((mkRat (55031) 62500))⟩,
    ⟨6, 9, true, ((mkRat (7241) 15625))⟩,
    ⟨7, 9, false, ((mkRat (13768) 15625))⟩,
    ⟨8, 0, false, ((mkRat (188933) 200000))⟩,
    ⟨9, 1, true, ((mkRat (85849) 200000))⟩,
    ⟨10, 10, true, ((mkRat (474543) 1000000))⟩,
    ⟨11, 7, false, ((mkRat (128691) 200000))⟩,
    ⟨11, 10, true, ((mkRat (506393) 1000000))⟩,
    ⟨12, 12, true, ((mkRat (33613) 100000))⟩,
    ⟨13, 0, false, ((mkRat (4699) 5000))⟩,
    ⟨14, 13, false, ((mkRat (10819) 12500))⟩,
    ⟨15, 6, true, ((mkRat (94179) 250000))⟩,
    ⟨16, 5, true, ((mkRat (28979) 250000))⟩,
    ⟨17, 4, true, ((mkRat (223429) 1000000))⟩,
    ⟨18, 7, true, ((mkRat (79491) 250000))⟩,
    ⟨19, 13, true, ((mkRat (364383) 500000))⟩,
    ⟨20, 4, false, ((mkRat (150883) 250000))⟩,
    ⟨21, 6, false, ((mkRat (756497) 1000000))⟩,
    ⟨22, 12, false, ((mkRat (94517) 125000))⟩,
    ⟨23, 3, false, ((mkRat (213699) 1000000))⟩,
    ⟨23, 5, false, ((mkRat (107041) 500000))⟩,
    ⟨23, 8, true, ((mkRat (899843) 1000000))⟩,
    ⟨24, 2, false, ((mkRat (199559) 500000))⟩,
    ⟨0, 2, true, ((mkRat (103991) 1000000))⟩,
    ⟨2, 11, true, ((mkRat (37333) 50000))⟩,
    ⟨3, 0, true, ((mkRat (435191) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (98957) 1000000))⟩,
    ⟨4, 1, false, ((mkRat (111717) 125000))⟩,
    ⟨5, 10, false, ((mkRat (440167) 500000))⟩,
    ⟨6, 9, true, ((mkRat (464371) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (44049) 50000))⟩,
    ⟨9, 1, true, ((mkRat (108603) 250000))⟩,
    ⟨11, 7, false, ((mkRat (642939) 1000000))⟩,
    ⟨11, 10, true, ((mkRat (254013) 500000))⟩,
    ⟨12, 12, true, ((mkRat (168993) 500000))⟩,
    ⟨13, 0, false, ((mkRat (58463) 62500))⟩,
    ⟨14, 13, false, ((mkRat (865213) 1000000))⟩,
    ⟨15, 6, true, ((mkRat (379379) 1000000))⟩,
    ⟨16, 5, true, ((mkRat (58117) 500000))⟩,
    ⟨17, 4, true, ((mkRat (112143) 500000))⟩,
    ⟨18, 7, true, ((mkRat (79613) 250000))⟩,
    ⟨19, 13, true, ((mkRat (729147) 1000000))⟩,
    ⟨20, 4, false, ((mkRat (37671) 62500))⟩,
    ⟨21, 6, false, ((mkRat (377829) 500000))⟩,
    ⟨22, 12, false, ((mkRat (75509) 100000))⟩,
    ⟨23, 3, false, ((mkRat (213237) 1000000))⟩,
    ⟨23, 5, false, ((mkRat (213227) 1000000))⟩,
    ⟨23, 8, true, ((mkRat (901111) 1000000))⟩,
    ⟨24, 2, false, ((mkRat (398471) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (104057) 1000000))⟩,
    ⟨2, 11, true, ((mkRat (746863) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (218067) 500000))⟩,
    ⟨3, 3, true, ((mkRat (99421) 1000000))⟩,
    ⟨4, 1, false, ((mkRat (446771) 500000))⟩,
    ⟨5, 10, false, ((mkRat (440149) 500000))⟩,
    ⟨6, 9, true, ((mkRat (232311) 500000))⟩,
    ⟨7, 9, false, ((mkRat (110113) 125000))⟩,
    ⟨9, 1, true, ((mkRat (218077) 500000))⟩,
    ⟨11, 7, false, ((mkRat (64271) 100000))⟩,
    ⟨11, 10, true, ((mkRat (508783) 1000000))⟩,
    ⟨12, 12, true, ((mkRat (169353) 500000))⟩,
    ⟨13, 0, false, ((mkRat (934957) 1000000))⟩,
    ⟨14, 13, false, ((mkRat (86509) 100000))⟩,
    ⟨15, 6, true, ((mkRat (380539) 1000000))⟩,
    ⟨16, 5, true, ((mkRat (58169) 500000))⟩,
    ⟨17, 4, true, ((mkRat (11229) 50000))⟩,
    ⟨18, 7, true, ((mkRat (318597) 1000000))⟩,
    ⟨19, 13, true, ((mkRat (182311) 250000))⟩,
    ⟨20, 4, false, ((mkRat (301227) 500000))⟩,
    ⟨21, 6, false, ((mkRat (47207) 62500))⟩,
    ⟨22, 12, false, ((mkRat (94333) 125000))⟩,
    ⟨23, 3, false, ((mkRat (213083) 1000000))⟩,
    ⟨23, 5, false, ((mkRat (106417) 500000))⟩,
    ⟨23, 8, true, ((mkRat (901657) 1000000))⟩,
    ⟨25, 0, true, ((mkRat (218077) 500000))⟩,
    ⟨24, 2, false, ((mkRat (398161) 1000000))⟩],
    [((mkRat (218077) 500000), (mkRat (934957) 1000000)), ((mkRat (218077) 500000), (mkRat (446771) 500000)), ((mkRat (104057) 1000000), (mkRat (398161) 1000000)), ((mkRat (99421) 1000000), (mkRat (213083) 1000000)), ((mkRat (11229) 50000), (mkRat (301227) 500000)), ((mkRat (58169) 500000), (mkRat (106417) 500000)), ((mkRat (380539) 1000000), (mkRat (47207) 62500)), ((mkRat (318597) 1000000), (mkRat (64271) 100000)), ((mkRat (901657) 1000000), 1), ((mkRat (232311) 500000), (mkRat (110113) 125000)), ((mkRat (508783) 1000000), (mkRat (440149) 500000)), ((mkRat (746863) 1000000), 1), ((mkRat (169353) 500000), (mkRat (94333) 125000)), ((mkRat (182311) 250000), (mkRat (86509) 100000))]⟩⟩

def bittt_node_rpmppmpppStage0Input : Box := [((mkRat (307607) 1000000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rpmppmpppStage0Facts0 : List SFact := (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmppmpppStage0SignData1 : List SignStep := (bittt_node_rpmppmpppStage0.signs.drop 0).take 8
def bittt_node_rpmppmpppStage0Facts1 : List SFact := bittt_node_rpmppmpppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppStage0Facts0
theorem bittt_node_rpmppmpppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts0 bittt_node_rpmppmpppStage0SignData1 = some bittt_node_rpmppmpppStage0Facts1 := by
  decide +kernel

def bittt_node_rpmppmpppStage0SignData2 : List SignStep := (bittt_node_rpmppmpppStage0.signs.drop 8).take 8
def bittt_node_rpmppmpppStage0Facts2 : List SFact := bittt_node_rpmppmpppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppStage0Facts1
theorem bittt_node_rpmppmpppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts1 bittt_node_rpmppmpppStage0SignData2 = some bittt_node_rpmppmpppStage0Facts2 := by
  decide +kernel

def bittt_node_rpmppmpppStage0SignData3 : List SignStep := (bittt_node_rpmppmpppStage0.signs.drop 16).take 8
def bittt_node_rpmppmpppStage0Facts3 : List SFact := bittt_node_rpmppmpppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppStage0Facts2
theorem bittt_node_rpmppmpppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts2 bittt_node_rpmppmpppStage0SignData3 = some bittt_node_rpmppmpppStage0Facts3 := by
  decide +kernel

def bittt_node_rpmppmpppStage0SignData4 : List SignStep := (bittt_node_rpmppmpppStage0.signs.drop 24).take 8
def bittt_node_rpmppmpppStage0Facts4 : List SFact := bittt_node_rpmppmpppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppStage0Facts3
theorem bittt_node_rpmppmpppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts3 bittt_node_rpmppmpppStage0SignData4 = some bittt_node_rpmppmpppStage0Facts4 := by
  decide +kernel

def bittt_node_rpmppmpppStage0SignData5 : List SignStep := (bittt_node_rpmppmpppStage0.signs.drop 32).take 5
def bittt_node_rpmppmpppStage0Facts5 : List SFact := bittt_node_rpmppmpppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppStage0Facts4
theorem bittt_node_rpmppmpppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts4 bittt_node_rpmppmpppStage0SignData5 = some bittt_node_rpmppmpppStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmppmpppStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts0 bittt_node_rpmppmpppStage0.signs = some bittt_node_rpmppmpppStage0Facts5 := by
  let chunks := bittt_node_rpmppmpppStage0SignData1 ++ (bittt_node_rpmppmpppStage0SignData2 ++ (bittt_node_rpmppmpppStage0SignData3 ++ (bittt_node_rpmppmpppStage0SignData4 ++ (bittt_node_rpmppmpppStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmppmpppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts0 steps = some bittt_node_rpmppmpppStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmppmpppStage0Signs1_checked (replaySigns_compose bittt_node_rpmppmpppStage0Signs2_checked (replaySigns_compose bittt_node_rpmppmpppStage0Signs3_checked (replaySigns_compose bittt_node_rpmppmpppStage0Signs4_checked (bittt_node_rpmppmpppStage0Signs5_checked)))))

theorem bittt_node_rpmppmpppStage0Seeds0_checked :
    (listSlice bittt_node_rpmppmpppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage0Seeds1_checked :
    (listSlice bittt_node_rpmppmpppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage0Seeds2_checked :
    (listSlice bittt_node_rpmppmpppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage0Seeds3_checked :
    (listSlice bittt_node_rpmppmpppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage0Seeds4_checked :
    (listSlice bittt_node_rpmppmpppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage0Seeds5_checked :
    (listSlice bittt_node_rpmppmpppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage0Seeds6_checked :
    (listSlice bittt_node_rpmppmpppStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage0Seeds7_checked :
    (listSlice bittt_node_rpmppmpppStage0.area.seeds (56,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage0Seeds_checked : bittt_node_rpmppmpppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmpppStage0Seeds0_checked, bittt_node_rpmppmpppStage0Seeds1_checked, bittt_node_rpmppmpppStage0Seeds2_checked, bittt_node_rpmppmpppStage0Seeds3_checked, bittt_node_rpmppmpppStage0Seeds4_checked, bittt_node_rpmppmpppStage0Seeds5_checked, bittt_node_rpmppmpppStage0Seeds6_checked, bittt_node_rpmppmpppStage0Seeds7_checked]

def bittt_node_rpmppmpppStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (5631180741) 22675000000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨249, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (279) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨39, false, ((mkRat (426504237) 500000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨78, false, ((mkRat (839514031551) 1000000000000))⟩,
    ⟨345, false, ((mkRat (90743717747) 113375000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨378, false, ((mkRat (11825424497) 25000000000))⟩,
    ⟨457, false, ((mkRat (2557058603) 3125000000))⟩,
    ⟨579, false, ((mkRat (12600604947) 20000000000))⟩,
    ⟨45, false, ((mkRat (619351) 1000000))⟩,
    ⟨46, false, ((mkRat (619351) 1000000))⟩,
    ⟨357, false, ((mkRat (12801) 20000))⟩,
    ⟨359, false, ((mkRat (667009) 1000000))⟩,
    ⟨36, false, ((mkRat (667009) 1000000))⟩,
    ⟨459, false, ((mkRat (446259) 1000000))⟩,
    ⟨57, false, ((mkRat (291459) 500000))⟩,
    ⟨58, true, ((mkRat (10973) 100000))⟩,
    ⟨59, true, ((mkRat (10973) 100000))⟩,
    ⟨368, true, ((mkRat (1149) 8000))⟩,
    ⟨459, true, ((mkRat (63211) 500000))⟩,
    ⟨357, true, ((mkRat (73051) 500000))⟩,
    ⟨45, true, ((mkRat (70689) 500000))⟩,
    ⟨456, true, ((mkRat (7569) 62500))⟩,
    ⟨678, true, ((mkRat (1057) 10000))⟩,
    ⟨379, true, ((mkRat (58143) 500000))⟩,
    ⟨68, true, ((mkRat (28509) 200000))⟩,
    ⟨69, true, ((mkRat (120933) 1000000))⟩,
    ⟨46, true, ((mkRat (46257) 250000))⟩,
    ⟨48, true, ((mkRat (154313) 1000000))⟩,
    ⟨36, false, ((mkRat (159769) 250000))⟩,
    ⟨345, true, ((mkRat (9597) 31250))⟩,
    ⟨347, true, ((mkRat (151143) 500000))⟩,
    ⟨358, true, ((mkRat (2637) 8000))⟩,
    ⟨578, true, ((mkRat (2917) 10000))⟩,
    ⟨47, true, ((mkRat (5971) 20000))⟩,
    ⟨78, true, ((mkRat (25097) 200000))⟩,
    ⟨45, false, ((mkRat (591247) 1000000))⟩,
    ⟨45, true, ((mkRat (74441) 500000))⟩,
    ⟨58, true, ((mkRat (15217) 125000))⟩,
    ⟨59, true, ((mkRat (118591) 1000000))⟩,
    ⟨345, false, ((mkRat (367049) 500000))⟩,
    ⟨578, false, ((mkRat (703737) 1000000))⟩,
    ⟨57, false, ((mkRat (451309) 1000000))⟩,
    ⟨458, true, ((mkRat (138913) 1000000))⟩,
    ⟨39, false, ((mkRat (841067) 1000000))⟩,
    ⟨49, true, ((mkRat (147679) 1000000))⟩,
    ⟨359, false, ((mkRat (626497) 1000000))⟩,
    ⟨459, true, ((mkRat (130073) 1000000))⟩,
    ⟨579, false, ((mkRat (586643) 1000000))⟩,
    ⟨46, true, ((mkRat (12517) 50000))⟩,
    ⟨468, true, ((mkRat (63713) 500000))⟩,
    ⟨678, true, ((mkRat (24499) 200000))⟩,
    ⟨379, true, ((mkRat (4787) 40000))⟩,
    ⟨467, false, ((mkRat (589701) 1000000))⟩,
    ⟨456, true, ((mkRat (130639) 1000000))⟩,
    ⟨36, false, ((mkRat (313567) 500000))⟩,
    ⟨345, true, ((mkRat (316639) 1000000))⟩,
    ⟨347, true, ((mkRat (12227) 40000))⟩,
    ⟨45, true, ((mkRat (80701) 500000))⟩,
    ⟨59, true, ((mkRat (120849) 1000000))⟩,
    ⟨459, true, ((mkRat (8207) 62500))⟩,
    ⟨357, true, ((mkRat (19871) 125000))⟩,
    ⟨456, true, ((mkRat (26167) 200000))⟩,
    ⟨379, true, ((mkRat (122293) 1000000))⟩,
    ⟨69, true, ((mkRat (133261) 1000000))⟩,
    ⟨36, false, ((mkRat (307403) 500000))⟩,
    ⟨47, true, ((mkRat (404093) 1000000))⟩,
    ⟨345, true, ((mkRat (63367) 200000))⟩,
    ⟨347, true, ((mkRat (308293) 1000000))⟩,
    ⟨45, false, ((mkRat (145379) 250000))⟩,
    ⟨57, false, ((mkRat (111661) 250000))⟩,
    ⟨45, true, ((mkRat (82319) 500000))⟩,
    ⟨59, true, ((mkRat (125137) 1000000))⟩,
    ⟨458, true, ((mkRat (154421) 1000000))⟩,
    ⟨345, false, ((mkRat (361977) 500000))⟩,
    ⟨49, true, ((mkRat (161393) 1000000))⟩,
    ⟨359, false, ((mkRat (618989) 1000000))⟩,
    ⟨459, true, ((mkRat (65669) 500000))⟩,
    ⟨579, false, ((mkRat (584971) 1000000))⟩,
    ⟨46, true, ((mkRat (52709) 200000))⟩,
    ⟨468, true, ((mkRat (130173) 1000000))⟩,
    ⟨379, true, ((mkRat (24637) 200000))⟩,
    ⟨456, true, ((mkRat (65607) 500000))⟩,
    ⟨345, true, ((mkRat (158607) 500000))⟩,
    ⟨347, true, ((mkRat (61837) 200000))⟩,
    ⟨45, true, ((mkRat (41659) 250000))⟩,
    ⟨459, true, ((mkRat (131387) 1000000))⟩,
    ⟨357, true, ((mkRat (4043) 25000))⟩,
    ⟨456, true, ((mkRat (131221) 1000000))⟩,
    ⟨379, true, ((mkRat (61901) 500000))⟩,
    ⟨69, true, ((mkRat (135679) 1000000))⟩,
    ⟨36, false, ((mkRat (153097) 250000))⟩,
    ⟨47, true, ((mkRat (51749) 125000))⟩,
    ⟨345, true, ((mkRat (317221) 1000000))⟩,
    ⟨347, true, ((mkRat (154901) 500000))⟩,
    ⟨45, false, ((mkRat (58113) 100000))⟩,
    ⟨57, false, ((mkRat (445393) 1000000))⟩,
    ⟨45, true, ((mkRat (83647) 500000))⟩,
    ⟨59, true, ((mkRat (62999) 500000))⟩,
    ⟨458, true, ((mkRat (3911) 25000))⟩,
    ⟨345, false, ((mkRat (722939) 1000000))⟩,
    ⟨49, true, ((mkRat (162679) 1000000))⟩,
    ⟨359, false, ((mkRat (309119) 500000))⟩,
    ⟨459, true, ((mkRat (32847) 250000))⟩,
    ⟨579, false, ((mkRat (292307) 500000))⟩,
    ⟨46, true, ((mkRat (33121) 125000))⟩,
    ⟨468, true, ((mkRat (65261) 500000))⟩,
    ⟨49, false, ((mkRat (591107) 1000000))⟩,
    ⟨379, true, ((mkRat (31003) 250000))⟩,
    ⟨456, true, ((mkRat (65651) 500000))⟩,
    ⟨345, true, ((mkRat (158651) 500000))⟩,
    ⟨347, true, ((mkRat (77503) 250000))⟩,
    ⟨45, true, ((mkRat (16751) 100000))⟩,
    ⟨234, true, ((mkRat (64627) 500000))⟩,
    ⟨134, true, ((mkRat (29297) 200000))⟩,
    ⟨459, true, ((mkRat (65699) 500000))⟩,
    ⟨357, true, ((mkRat (161841) 1000000))⟩,
    ⟨456, true, ((mkRat (131303) 1000000))⟩,
    ⟨379, true, ((mkRat (62049) 500000))⟩,
    ⟨245, true, ((mkRat (100211) 1000000))⟩,
    ⟨69, true, ((mkRat (135981) 1000000))⟩,
    ⟨37, true, ((mkRat (347841) 1000000))⟩,
    ⟨36, false, ((mkRat (306043) 500000))⟩,
    ⟨47, true, ((mkRat (416117) 1000000))⟩,
    ⟨345, true, ((mkRat (317303) 1000000))⟩,
    ⟨347, true, ((mkRat (155049) 500000))⟩,
    ⟨45, false, ((mkRat (72631) 125000))⟩,
    ⟨57, false, ((mkRat (222563) 500000))⟩,
    ⟨45, true, ((mkRat (167593) 1000000))⟩,
    ⟨59, true, ((mkRat (63053) 500000))⟩,
    ⟨458, true, ((mkRat (19587) 125000))⟩,
    ⟨245, false, ((mkRat (177457) 250000))⟩,
    ⟨345, false, ((mkRat (180703) 250000))⟩,
    ⟨49, true, ((mkRat (32591) 200000))⟩,
    ⟨359, false, ((mkRat (19317) 31250))⟩,
    ⟨579, false, ((mkRat (292299) 500000))⟩,
    ⟨46, true, ((mkRat (132611) 500000))⟩,
    ⟨468, true, ((mkRat (65283) 500000))⟩,
    ⟨49, false, ((mkRat (591097) 1000000))⟩,
    ⟨379, true, ((mkRat (124127) 1000000))⟩,
    ⟨456, true, ((mkRat (131307) 1000000))⟩,
    ⟨247, true, ((mkRat (31227) 100000))⟩,
    ⟨345, true, ((mkRat (317307) 1000000))⟩,
    ⟨347, true, ((mkRat (310127) 1000000))⟩,
    ⟨45, true, ((mkRat (167631) 1000000))⟩,
    ⟨234, true, ((mkRat (129267) 1000000))⟩,
    ⟨134, true, ((mkRat (146487) 1000000))⟩,
    ⟨459, true, ((mkRat (131399) 1000000))⟩,
    ⟨357, true, ((mkRat (32373) 200000))⟩,
    ⟨379, true, ((mkRat (6207) 50000))⟩,
    ⟨257, true, ((mkRat (129561) 1000000))⟩,
    ⟨69, true, ((mkRat (136019) 1000000))⟩,
    ⟨45, false, ((mkRat (145261) 250000))⟩,
    ⟨37, true, ((mkRat (69573) 200000))⟩,
    ⟨36, false, ((mkRat (38253) 62500))⟩,
    ⟨47, true, ((mkRat (83301) 200000))⟩,
    ⟨347, true, ((mkRat (15507) 50000))⟩,
    ⟨57, false, ((mkRat (222543) 500000))⟩,
    ⟨45, true, ((mkRat (83821) 500000))⟩,
    ⟨59, true, ((mkRat (3153) 25000))⟩,
    ⟨458, true, ((mkRat (19591) 125000))⟩,
    ⟨245, false, ((mkRat (709807) 1000000))⟩,
    ⟨345, false, ((mkRat (144559) 200000))⟩,
    ⟨49, true, ((mkRat (32601) 200000))⟩,
    ⟨359, false, ((mkRat (618131) 1000000))⟩,
    ⟨579, false, ((mkRat (116919) 200000))⟩,
    ⟨46, true, ((mkRat (132633) 500000))⟩,
    ⟨468, true, ((mkRat (32643) 250000))⟩,
    ⟨379, true, ((mkRat (7759) 62500))⟩,
    ⟨259, true, ((mkRat (99903) 1000000))⟩,
    ⟨456, true, ((mkRat (32827) 250000))⟩,
    ⟨247, true, ((mkRat (312281) 1000000))⟩,
    ⟨345, true, ((mkRat (79327) 250000))⟩,
    ⟨347, true, ((mkRat (4846) 15625))⟩,
    ⟨45, true, ((mkRat (5239) 31250))⟩,
    ⟨357, true, ((mkRat (80933) 500000))⟩,
    ⟨379, true, ((mkRat (62073) 500000))⟩,
    ⟨257, true, ((mkRat (32391) 250000))⟩,
    ⟨69, true, ((mkRat (17003) 125000))⟩,
    ⟨27, true, ((mkRat (78891) 250000))⟩,
    ⟨45, false, ((mkRat (581043) 1000000))⟩,
    ⟨37, true, ((mkRat (173933) 500000))⟩,
    ⟨36, false, ((mkRat (612043) 1000000))⟩,
    ⟨47, true, ((mkRat (208281) 500000))⟩,
    ⟨347, true, ((mkRat (155073) 500000))⟩,
    ⟨57, false, ((mkRat (11127) 25000))⟩,
    ⟨367, true, ((mkRat (119919) 1000000))⟩,
    ⟨35, false, ((mkRat (426043) 1000000))⟩,
    ⟨45, true, ((mkRat (3353) 20000))⟩,
    ⟨59, true, ((mkRat (63061) 500000))⟩,
    ⟨458, true, ((mkRat (156733) 1000000))⟩,
    ⟨345, false, ((mkRat (722793) 1000000))⟩,
    ⟨49, true, ((mkRat (163013) 1000000))⟩,
    ⟨359, false, ((mkRat (61813) 100000))⟩,
    ⟨46, true, ((mkRat (265273) 1000000))⟩,
    ⟨468, true, ((mkRat (130573) 1000000))⟩,
    ⟨29, true, ((mkRat (12761) 40000))⟩,
    ⟨45, true, ((mkRat (167651) 1000000))⟩,
    ⟨24, true, ((mkRat (180431) 500000))⟩,
    ⟨47, true, ((mkRat (416571) 1000000))⟩,
    ⟨13, true, ((mkRat (180431) 500000))⟩,
    ⟨49, true, ((mkRat (81507) 500000))⟩,
    ⟨46, true, ((mkRat (132637) 500000))⟩,
    ⟨157, true, ((mkRat (5631) 20000))⟩]
theorem bittt_node_rpmppmpppStage0Records_eq : bittt_node_rpmppmpppStage0Records = bittt_node_rpmppmpppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmppmpppStage0Area0_checked :
    bittt_node_rpmppmpppStage0.area.checkSlice .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 bittt_node_rpmppmpppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage0Area1_checked :
    bittt_node_rpmppmpppStage0.area.checkSlice .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 bittt_node_rpmppmpppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage0Area2_checked :
    bittt_node_rpmppmpppStage0.area.checkSlice .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 bittt_node_rpmppmpppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage0Area3_checked :
    bittt_node_rpmppmpppStage0.area.checkSlice .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 bittt_node_rpmppmpppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage0Area4_checked :
    bittt_node_rpmppmpppStage0.area.checkSlice .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 bittt_node_rpmppmpppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage0Area5_checked :
    bittt_node_rpmppmpppStage0.area.checkSlice .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 bittt_node_rpmppmpppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage0Area6_checked :
    bittt_node_rpmppmpppStage0.area.checkSlice .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 bittt_node_rpmppmpppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage0Area7_checked :
    bittt_node_rpmppmpppStage0.area.checkSlice .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 bittt_node_rpmppmpppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage0Area8_checked :
    bittt_node_rpmppmpppStage0.area.checkSlice .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 bittt_node_rpmppmpppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage0Area9_checked :
    bittt_node_rpmppmpppStage0.area.checkSlice .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 bittt_node_rpmppmpppStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage0Area10_checked :
    bittt_node_rpmppmpppStage0.area.checkSlice .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 bittt_node_rpmppmpppStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage0Area11_checked :
    bittt_node_rpmppmpppStage0.area.checkSlice .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 bittt_node_rpmppmpppStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage0Area12_checked :
    bittt_node_rpmppmpppStage0.area.checkSlice .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 bittt_node_rpmppmpppStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage0Area13_checked :
    bittt_node_rpmppmpppStage0.area.checkSlice .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 bittt_node_rpmppmpppStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage0Area14_checked :
    bittt_node_rpmppmpppStage0.area.checkSlice .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 bittt_node_rpmppmpppStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage0Area15_checked :
    bittt_node_rpmppmpppStage0.area.checkSlice .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 bittt_node_rpmppmpppStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage0Area16_checked :
    bittt_node_rpmppmpppStage0.area.checkSlice .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 bittt_node_rpmppmpppStage0Records (192,3) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage0Area_checked :
    bittt_node_rpmppmpppStage0.area.check .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmppmpppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 3)] bittt_node_rpmppmpppStage0Records_eq (by decide +kernel) bittt_node_rpmppmpppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmpppStage0Area0_checked, bittt_node_rpmppmpppStage0Area1_checked, bittt_node_rpmppmpppStage0Area2_checked, bittt_node_rpmppmpppStage0Area3_checked, bittt_node_rpmppmpppStage0Area4_checked, bittt_node_rpmppmpppStage0Area5_checked, bittt_node_rpmppmpppStage0Area6_checked, bittt_node_rpmppmpppStage0Area7_checked, bittt_node_rpmppmpppStage0Area8_checked, bittt_node_rpmppmpppStage0Area9_checked, bittt_node_rpmppmpppStage0Area10_checked, bittt_node_rpmppmpppStage0Area11_checked, bittt_node_rpmppmpppStage0Area12_checked, bittt_node_rpmppmpppStage0Area13_checked, bittt_node_rpmppmpppStage0Area14_checked, bittt_node_rpmppmpppStage0Area15_checked, bittt_node_rpmppmpppStage0Area16_checked]

theorem bittt_node_rpmppmpppStage0Factors0_checked :
    (listSlice bittt_node_rpmppmpppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 bittt_node_rpmppmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage0Factors1_checked :
    (listSlice bittt_node_rpmppmpppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 bittt_node_rpmppmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage0Factors2_checked :
    (listSlice bittt_node_rpmppmpppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 bittt_node_rpmppmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage0Factors3_checked :
    (listSlice bittt_node_rpmppmpppStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 bittt_node_rpmppmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage0Factors4_checked :
    (listSlice bittt_node_rpmppmpppStage0.coordinate.factors (32,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 bittt_node_rpmppmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage0Factors5_checked :
    (listSlice bittt_node_rpmppmpppStage0.coordinate.factors (40,1)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 bittt_node_rpmppmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage0Factors_checked : bittt_node_rpmppmpppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 bittt_node_rpmppmpppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmpppStage0Factors0_checked, bittt_node_rpmppmpppStage0Factors1_checked, bittt_node_rpmppmpppStage0Factors2_checked, bittt_node_rpmppmpppStage0Factors3_checked, bittt_node_rpmppmpppStage0Factors4_checked, bittt_node_rpmppmpppStage0Factors5_checked]

def bittt_node_rpmppmpppStage0CutData1 : List Cut := (bittt_node_rpmppmpppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmppmpppStage0CutBox1 : Box := [((mkRat (180431) 500000), 1), ((mkRat (180431) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (50497) 125000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmppmpppStage0Cut1_checked : fastRefineBox (bittt_node_rpmppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0CutData1 = some bittt_node_rpmppmpppStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmppmpppStage0CutData2 : List Cut := (bittt_node_rpmppmpppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmppmpppStage0CutBox2 : Box := [((mkRat (180431) 500000), 1), ((mkRat (180431) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (25237) 100000), (mkRat (10651) 12500)), ((mkRat (279) 1000), (mkRat (834541) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (434947) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (421343) 500000)), ((mkRat (352849) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmppmpppStage0Cut2_checked : fastRefineBox (bittt_node_rpmppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage0CutBox1 bittt_node_rpmppmpppStage0CutData2 = some bittt_node_rpmppmpppStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmppmpppStage0CutData3 : List Cut := (bittt_node_rpmppmpppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmppmpppStage0CutBox3 : Box := [((mkRat (180431) 500000), 1), ((mkRat (361643) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (88953) 500000), (mkRat (407) 500)), ((mkRat (105979) 1000000), (mkRat (376807) 500000)), ((mkRat (25237) 100000), (mkRat (10651) 12500)), ((mkRat (279) 1000), (mkRat (834541) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (434947) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (421343) 500000)), ((mkRat (352849) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmppmpppStage0Cut3_checked : fastRefineBox (bittt_node_rpmppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage0CutBox2 bittt_node_rpmppmpppStage0CutData3 = some bittt_node_rpmppmpppStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmppmpppStage0CutData4 : List Cut := (bittt_node_rpmppmpppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmppmpppStage0CutBox4 : Box := [((mkRat (180431) 500000), 1), ((mkRat (361643) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (60489) 200000)), ((mkRat (88953) 500000), (mkRat (407) 500)), ((mkRat (105979) 1000000), (mkRat (223809) 1000000)), ((mkRat (25237) 100000), (mkRat (10651) 12500)), ((mkRat (30247) 100000), (mkRat (834541) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (434947) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (421343) 500000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmppmpppStage0Cut4_checked : fastRefineBox (bittt_node_rpmppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage0CutBox3 bittt_node_rpmppmpppStage0CutData4 = some bittt_node_rpmppmpppStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmppmpppStage0CutData5 : List Cut := (bittt_node_rpmppmpppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmppmpppStage0CutBox5 : Box := [((mkRat (180431) 500000), 1), ((mkRat (361643) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (60489) 200000)), ((mkRat (88953) 500000), (mkRat (648733) 1000000)), ((mkRat (105979) 1000000), (mkRat (223809) 1000000)), ((mkRat (293403) 1000000), (mkRat (329) 400)), ((mkRat (30247) 100000), (mkRat (671687) 1000000)), ((mkRat (880459) 1000000), 1), ((mkRat (434947) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (421343) 500000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmppmpppStage0Cut5_checked : fastRefineBox (bittt_node_rpmppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage0CutBox4 bittt_node_rpmppmpppStage0CutData5 = some bittt_node_rpmppmpppStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmppmpppStage0CutData6 : List Cut := (bittt_node_rpmppmpppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmppmpppStage0CutBox6 : Box := [((mkRat (361643) 1000000), (mkRat (122473) 125000)), ((mkRat (103883) 250000), (mkRat (45321) 50000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (60489) 200000)), ((mkRat (180619) 1000000), (mkRat (648733) 1000000)), ((mkRat (105979) 1000000), (mkRat (223809) 1000000)), ((mkRat (293403) 1000000), (mkRat (329) 400)), ((mkRat (30247) 100000), (mkRat (671687) 1000000)), ((mkRat (880459) 1000000), 1), ((mkRat (434947) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (421343) 500000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmppmpppStage0Cut6_checked : fastRefineBox (bittt_node_rpmppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage0CutBox5 bittt_node_rpmppmpppStage0CutData6 = some bittt_node_rpmppmpppStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmppmpppStage0CutData7 : List Cut := (bittt_node_rpmppmpppStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmppmpppStage0CutBox7 : Box := [((mkRat (361643) 1000000), (mkRat (122473) 125000)), ((mkRat (103883) 250000), (mkRat (45321) 50000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (60489) 200000)), ((mkRat (739) 4000), (mkRat (648733) 1000000)), ((mkRat (105979) 1000000), (mkRat (223809) 1000000)), ((mkRat (293403) 1000000), (mkRat (329) 400)), ((mkRat (76951) 250000), (mkRat (671687) 1000000)), ((mkRat (880459) 1000000), 1), ((mkRat (434947) 1000000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (81559) 100000)), ((mkRat (90393) 125000), (mkRat (27151) 31250))]
theorem bittt_node_rpmppmpppStage0Cut7_checked : fastRefineBox (bittt_node_rpmppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage0CutBox6 bittt_node_rpmppmpppStage0CutData7 = some bittt_node_rpmppmpppStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmppmpppStage0CutData8 : List Cut := (bittt_node_rpmppmpppStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmppmpppStage0CutBox8 : Box := [((mkRat (361643) 1000000), (mkRat (122473) 125000)), ((mkRat (103883) 250000), (mkRat (45321) 50000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (60489) 200000)), ((mkRat (215391) 1000000), (mkRat (648733) 1000000)), ((mkRat (110181) 1000000), (mkRat (223809) 1000000)), ((mkRat (85173) 250000), (mkRat (329) 400)), ((mkRat (77671) 250000), (mkRat (671687) 1000000)), ((mkRat (880459) 1000000), 1), ((mkRat (434947) 1000000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (81559) 100000)), ((mkRat (90393) 125000), (mkRat (27151) 31250))]
theorem bittt_node_rpmppmpppStage0Cut8_checked : fastRefineBox (bittt_node_rpmppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage0CutBox7 bittt_node_rpmppmpppStage0CutData8 = some bittt_node_rpmppmpppStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmppmpppStage0CutData9 : List Cut := (bittt_node_rpmppmpppStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmppmpppStage0CutBox9 : Box := [((mkRat (361643) 1000000), (mkRat (122473) 125000)), ((mkRat (103883) 250000), (mkRat (45321) 50000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (228201) 1000000)), ((mkRat (215391) 1000000), (mkRat (315503) 500000)), ((mkRat (110181) 1000000), (mkRat (218939) 1000000)), ((mkRat (85173) 250000), (mkRat (329) 400)), ((mkRat (77671) 250000), (mkRat (165053) 250000)), ((mkRat (444571) 500000), 1), ((mkRat (434947) 1000000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (81559) 100000)), ((mkRat (90393) 125000), (mkRat (27151) 31250))]
theorem bittt_node_rpmppmpppStage0Cut9_checked : fastRefineBox (bittt_node_rpmppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage0CutBox8 bittt_node_rpmppmpppStage0CutData9 = some bittt_node_rpmppmpppStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmppmpppStage0CutData10 : List Cut := (bittt_node_rpmppmpppStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmppmpppStage0CutBox10 : Box := [((mkRat (103883) 250000), (mkRat (122473) 125000)), ((mkRat (103883) 250000), (mkRat (45321) 50000)), ((mkRat (102601) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (228201) 1000000)), ((mkRat (215391) 1000000), (mkRat (315503) 500000)), ((mkRat (110181) 1000000), (mkRat (218939) 1000000)), ((mkRat (85173) 250000), (mkRat (770013) 1000000)), ((mkRat (77671) 250000), (mkRat (165053) 250000)), ((mkRat (444571) 500000), 1), ((mkRat (221023) 500000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (738007) 1000000), 1), ((mkRat (156691) 500000), (mkRat (81559) 100000)), ((mkRat (90393) 125000), (mkRat (27151) 31250))]
theorem bittt_node_rpmppmpppStage0Cut10_checked : fastRefineBox (bittt_node_rpmppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage0CutBox9 bittt_node_rpmppmpppStage0CutData10 = some bittt_node_rpmppmpppStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmppmpppStage0CutData11 : List Cut := (bittt_node_rpmppmpppStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmppmpppStage0CutBox11 : Box := [((mkRat (103883) 250000), (mkRat (122473) 125000)), ((mkRat (103883) 250000), (mkRat (14049) 15625)), ((mkRat (102601) 1000000), (mkRat (91249) 226750)), ((mkRat (47459) 500000), (mkRat (228201) 1000000)), ((mkRat (215391) 1000000), (mkRat (315503) 500000)), ((mkRat (110181) 1000000), (mkRat (218939) 1000000)), ((mkRat (85173) 250000), (mkRat (770013) 1000000)), ((mkRat (77671) 250000), (mkRat (165053) 250000)), ((mkRat (444571) 500000), 1), ((mkRat (55659) 125000), (mkRat (881647) 1000000)), ((mkRat (214457) 500000), (mkRat (440351) 500000)), ((mkRat (738007) 1000000), 1), ((mkRat (156691) 500000), (mkRat (81559) 100000)), ((mkRat (90393) 125000), (mkRat (27151) 31250))]
theorem bittt_node_rpmppmpppStage0Cut11_checked : fastRefineBox (bittt_node_rpmppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage0CutBox10 bittt_node_rpmppmpppStage0CutData11 = some bittt_node_rpmppmpppStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmppmpppStage0CutData12 : List Cut := (bittt_node_rpmppmpppStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmppmpppStage0CutBox12 : Box := [((mkRat (103883) 250000), (mkRat (9491) 10000)), ((mkRat (16991) 40000), (mkRat (14049) 15625)), ((mkRat (102601) 1000000), (mkRat (91249) 226750)), ((mkRat (47459) 500000), (mkRat (228201) 1000000)), ((mkRat (215391) 1000000), (mkRat (315503) 500000)), ((mkRat (110181) 1000000), (mkRat (218939) 1000000)), ((mkRat (85173) 250000), (mkRat (770013) 1000000)), ((mkRat (77671) 250000), (mkRat (165053) 250000)), ((mkRat (444571) 500000), 1), ((mkRat (55659) 125000), (mkRat (881647) 1000000)), ((mkRat (26927) 62500), (mkRat (440351) 500000)), ((mkRat (738007) 1000000), 1), ((mkRat (330841) 1000000), (mkRat (81559) 100000)), ((mkRat (90393) 125000), (mkRat (866397) 1000000))]
theorem bittt_node_rpmppmpppStage0Cut12_checked : fastRefineBox (bittt_node_rpmppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage0CutBox11 bittt_node_rpmppmpppStage0CutData12 = some bittt_node_rpmppmpppStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmppmpppStage0CutData13 : List Cut := (bittt_node_rpmppmpppStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmppmpppStage0CutBox13 : Box := [((mkRat (103883) 250000), (mkRat (9491) 10000)), ((mkRat (16991) 40000), (mkRat (14049) 15625)), ((mkRat (102601) 1000000), (mkRat (91249) 226750)), ((mkRat (47459) 500000), (mkRat (228201) 1000000)), ((mkRat (221561) 1000000), (mkRat (315503) 500000)), ((mkRat (115099) 1000000), (mkRat (218939) 1000000)), ((mkRat (184491) 500000), (mkRat (770013) 1000000)), ((mkRat (77671) 250000), (mkRat (165053) 250000)), ((mkRat (444571) 500000), 1), ((mkRat (55659) 125000), (mkRat (881647) 1000000)), ((mkRat (26927) 62500), (mkRat (440351) 500000)), ((mkRat (738007) 1000000), 1), ((mkRat (330841) 1000000), (mkRat (406937) 500000)), ((mkRat (90393) 125000), (mkRat (866397) 1000000))]
theorem bittt_node_rpmppmpppStage0Cut13_checked : fastRefineBox (bittt_node_rpmppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage0CutBox12 bittt_node_rpmppmpppStage0CutData13 = some bittt_node_rpmppmpppStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmppmpppStage0CutData14 : List Cut := (bittt_node_rpmppmpppStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmppmpppStage0CutBox14 : Box := [((mkRat (103883) 250000), (mkRat (9491) 10000)), ((mkRat (16991) 40000), (mkRat (14049) 15625)), ((mkRat (102601) 1000000), (mkRat (91249) 226750)), ((mkRat (47459) 500000), (mkRat (13427) 62500)), ((mkRat (221561) 1000000), (mkRat (315503) 500000)), ((mkRat (115099) 1000000), (mkRat (216659) 1000000)), ((mkRat (184491) 500000), (mkRat (770013) 1000000)), ((mkRat (316857) 1000000), (mkRat (165053) 250000)), ((mkRat (444571) 500000), 1), ((mkRat (55659) 125000), (mkRat (881647) 1000000)), ((mkRat (26927) 62500), (mkRat (440351) 500000)), ((mkRat (738007) 1000000), 1), ((mkRat (330841) 1000000), (mkRat (78881) 100000)), ((mkRat (90993) 125000), (mkRat (866397) 1000000))]
theorem bittt_node_rpmppmpppStage0Cut14_checked : fastRefineBox (bittt_node_rpmppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage0CutBox13 bittt_node_rpmppmpppStage0CutData14 = some bittt_node_rpmppmpppStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmppmpppStage0CutData15 : List Cut := (bittt_node_rpmppmpppStage0.coordinate.updates.drop 70).take 5
def bittt_node_rpmppmpppStage0CutBox15 : Box := [((mkRat (16991) 40000), (mkRat (9491) 10000)), ((mkRat (16991) 40000), (mkRat (14049) 15625)), ((mkRat (102601) 1000000), (mkRat (91249) 226750)), ((mkRat (47459) 500000), (mkRat (13427) 62500)), ((mkRat (221561) 1000000), (mkRat (627589) 1000000)), ((mkRat (115099) 1000000), (mkRat (216659) 1000000)), ((mkRat (184491) 500000), (mkRat (38013) 50000)), ((mkRat (316857) 1000000), (mkRat (655903) 1000000)), ((mkRat (224031) 250000), 1), ((mkRat (55659) 125000), (mkRat (881647) 1000000)), ((mkRat (26927) 62500), (mkRat (440351) 500000)), ((mkRat (738007) 1000000), 1), ((mkRat (330841) 1000000), (mkRat (78881) 100000)), ((mkRat (90993) 125000), (mkRat (866397) 1000000))]
theorem bittt_node_rpmppmpppStage0Cut15_checked : fastRefineBox (bittt_node_rpmppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage0CutBox14 bittt_node_rpmppmpppStage0CutData15 = some bittt_node_rpmppmpppStage0CutBox15 := by
  decide +kernel

def bittt_node_rpmppmpppStage0CutData16 : List Cut := (bittt_node_rpmppmpppStage0.coordinate.updates.drop 75).take 2
def bittt_node_rpmppmpppStage0CutBox16 : Box := [((mkRat (16991) 40000), (mkRat (9491) 10000)), ((mkRat (16991) 40000), (mkRat (14049) 15625)), ((mkRat (102601) 1000000), (mkRat (80231) 200000)), ((mkRat (47459) 500000), (mkRat (13427) 62500)), ((mkRat (221561) 1000000), (mkRat (627589) 1000000)), ((mkRat (115099) 1000000), (mkRat (216659) 1000000)), ((mkRat (184491) 500000), (mkRat (38013) 50000)), ((mkRat (316857) 1000000), (mkRat (655903) 1000000)), ((mkRat (224031) 250000), 1), ((mkRat (447791) 1000000), (mkRat (881647) 1000000)), ((mkRat (26927) 62500), (mkRat (440351) 500000)), ((mkRat (738007) 1000000), 1), ((mkRat (330841) 1000000), (mkRat (78881) 100000)), ((mkRat (90993) 125000), (mkRat (866397) 1000000))]
theorem bittt_node_rpmppmpppStage0Cut16_checked : fastRefineBox (bittt_node_rpmppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage0CutBox15 bittt_node_rpmppmpppStage0CutData16 = some bittt_node_rpmppmpppStage0CutBox16 := by
  decide +kernel

theorem bittt_node_rpmppmpppStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0.coordinate.updates = some bittt_node_rpmppmpppStage0.coordinate.final := by
  let chunks := bittt_node_rpmppmpppStage0CutData1 ++ (bittt_node_rpmppmpppStage0CutData2 ++ (bittt_node_rpmppmpppStage0CutData3 ++ (bittt_node_rpmppmpppStage0CutData4 ++ (bittt_node_rpmppmpppStage0CutData5 ++ (bittt_node_rpmppmpppStage0CutData6 ++ (bittt_node_rpmppmpppStage0CutData7 ++ (bittt_node_rpmppmpppStage0CutData8 ++ (bittt_node_rpmppmpppStage0CutData9 ++ (bittt_node_rpmppmpppStage0CutData10 ++ (bittt_node_rpmppmpppStage0CutData11 ++ (bittt_node_rpmppmpppStage0CutData12 ++ (bittt_node_rpmppmpppStage0CutData13 ++ (bittt_node_rpmppmpppStage0CutData14 ++ (bittt_node_rpmppmpppStage0CutData15 ++ (bittt_node_rpmppmpppStage0CutData16)))))))))))))))
  have hUpdates : chunks = bittt_node_rpmppmpppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmppmpppStage0CutBox16 = bittt_node_rpmppmpppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage0Input updates = some bittt_node_rpmppmpppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmppmpppStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmppmpppStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmppmpppStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmppmpppStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmppmpppStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmppmpppStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmppmpppStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmppmpppStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmppmpppStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmppmpppStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmppmpppStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmppmpppStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmppmpppStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmppmpppStage0Cut14_checked (fastRefineBox_compose bittt_node_rpmppmpppStage0Cut15_checked (bittt_node_rpmppmpppStage0Cut16_checked)))))))))))))))))

theorem bittt_node_rpmppmpppStage0Coordinate_checked :
    bittt_node_rpmppmpppStage0.coordinate.check .bittt bittt_node_rpmppmpppStage0Input bittt_node_rpmppmpppStage0Facts5 bittt_node_rpmppmpppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmppmpppStage0Factors_checked bittt_node_rpmppmpppStage0Cuts_checked

theorem bittt_node_rpmppmpppStage0_checked : bittt_node_rpmppmpppStage0.check .bittt bittt_node_rpmppmpppStage0Input (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmppmpppStage0Signs_checked bittt_node_rpmppmpppStage0Area_checked (bittt_node_rpmppmpppStage0Records_eq ▸ bittt_node_rpmppmpppStage0Coordinate_checked)

def bittt_node_rpmppmpppStage1Input : Box := [((mkRat (16991) 40000), (mkRat (9491) 10000)), ((mkRat (16991) 40000), (mkRat (14049) 15625)), ((mkRat (102601) 1000000), (mkRat (80231) 200000)), ((mkRat (47459) 500000), (mkRat (13427) 62500)), ((mkRat (221561) 1000000), (mkRat (627589) 1000000)), ((mkRat (115099) 1000000), (mkRat (216659) 1000000)), ((mkRat (184491) 500000), (mkRat (38013) 50000)), ((mkRat (316857) 1000000), (mkRat (655903) 1000000)), ((mkRat (224031) 250000), 1), ((mkRat (447791) 1000000), (mkRat (881647) 1000000)), ((mkRat (26927) 62500), (mkRat (440351) 500000)), ((mkRat (738007) 1000000), 1), ((mkRat (330841) 1000000), (mkRat (78881) 100000)), ((mkRat (90993) 125000), (mkRat (866397) 1000000))]

def bittt_node_rpmppmpppStage1Facts0 : List SFact := (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmppmpppStage1SignData1 : List SignStep := (bittt_node_rpmppmpppStage1.signs.drop 0).take 8
def bittt_node_rpmppmpppStage1Facts1 : List SFact := bittt_node_rpmppmpppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppStage1Facts0
theorem bittt_node_rpmppmpppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmppmpppStage1Input bittt_node_rpmppmpppStage1Facts0 bittt_node_rpmppmpppStage1SignData1 = some bittt_node_rpmppmpppStage1Facts1 := by
  decide +kernel

def bittt_node_rpmppmpppStage1SignData2 : List SignStep := (bittt_node_rpmppmpppStage1.signs.drop 8).take 8
def bittt_node_rpmppmpppStage1Facts2 : List SFact := bittt_node_rpmppmpppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppStage1Facts1
theorem bittt_node_rpmppmpppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmppmpppStage1Input bittt_node_rpmppmpppStage1Facts1 bittt_node_rpmppmpppStage1SignData2 = some bittt_node_rpmppmpppStage1Facts2 := by
  decide +kernel

def bittt_node_rpmppmpppStage1SignData3 : List SignStep := (bittt_node_rpmppmpppStage1.signs.drop 16).take 8
def bittt_node_rpmppmpppStage1Facts3 : List SFact := bittt_node_rpmppmpppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppStage1Facts2
theorem bittt_node_rpmppmpppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmppmpppStage1Input bittt_node_rpmppmpppStage1Facts2 bittt_node_rpmppmpppStage1SignData3 = some bittt_node_rpmppmpppStage1Facts3 := by
  decide +kernel

def bittt_node_rpmppmpppStage1SignData4 : List SignStep := (bittt_node_rpmppmpppStage1.signs.drop 24).take 8
def bittt_node_rpmppmpppStage1Facts4 : List SFact := bittt_node_rpmppmpppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppStage1Facts3
theorem bittt_node_rpmppmpppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmppmpppStage1Input bittt_node_rpmppmpppStage1Facts3 bittt_node_rpmppmpppStage1SignData4 = some bittt_node_rpmppmpppStage1Facts4 := by
  decide +kernel

def bittt_node_rpmppmpppStage1SignData5 : List SignStep := (bittt_node_rpmppmpppStage1.signs.drop 32).take 8
def bittt_node_rpmppmpppStage1Facts5 : List SFact := bittt_node_rpmppmpppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppStage1Facts4
theorem bittt_node_rpmppmpppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmppmpppStage1Input bittt_node_rpmppmpppStage1Facts4 bittt_node_rpmppmpppStage1SignData5 = some bittt_node_rpmppmpppStage1Facts5 := by
  decide +kernel

def bittt_node_rpmppmpppStage1SignData6 : List SignStep := (bittt_node_rpmppmpppStage1.signs.drop 40).take 1
def bittt_node_rpmppmpppStage1Facts6 : List SFact := bittt_node_rpmppmpppStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppStage1Facts5
theorem bittt_node_rpmppmpppStage1Signs6_checked :
    replaySigns .bittt bittt_node_rpmppmpppStage1Input bittt_node_rpmppmpppStage1Facts5 bittt_node_rpmppmpppStage1SignData6 = some bittt_node_rpmppmpppStage1Facts6 := by
  decide +kernel

theorem bittt_node_rpmppmpppStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmppmpppStage1Input bittt_node_rpmppmpppStage1Facts0 bittt_node_rpmppmpppStage1.signs = some bittt_node_rpmppmpppStage1Facts6 := by
  let chunks := bittt_node_rpmppmpppStage1SignData1 ++ (bittt_node_rpmppmpppStage1SignData2 ++ (bittt_node_rpmppmpppStage1SignData3 ++ (bittt_node_rpmppmpppStage1SignData4 ++ (bittt_node_rpmppmpppStage1SignData5 ++ (bittt_node_rpmppmpppStage1SignData6)))))
  have hSteps : chunks = bittt_node_rpmppmpppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmppmpppStage1Input bittt_node_rpmppmpppStage1Facts0 steps = some bittt_node_rpmppmpppStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rpmppmpppStage1Signs1_checked (replaySigns_compose bittt_node_rpmppmpppStage1Signs2_checked (replaySigns_compose bittt_node_rpmppmpppStage1Signs3_checked (replaySigns_compose bittt_node_rpmppmpppStage1Signs4_checked (replaySigns_compose bittt_node_rpmppmpppStage1Signs5_checked (bittt_node_rpmppmpppStage1Signs6_checked))))))

theorem bittt_node_rpmppmpppStage1Seeds0_checked :
    (listSlice bittt_node_rpmppmpppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppStage1Input bittt_node_rpmppmpppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage1Seeds1_checked :
    (listSlice bittt_node_rpmppmpppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppStage1Input bittt_node_rpmppmpppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage1Seeds2_checked :
    (listSlice bittt_node_rpmppmpppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppStage1Input bittt_node_rpmppmpppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage1Seeds3_checked :
    (listSlice bittt_node_rpmppmpppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppStage1Input bittt_node_rpmppmpppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage1Seeds4_checked :
    (listSlice bittt_node_rpmppmpppStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppStage1Input bittt_node_rpmppmpppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage1Seeds5_checked :
    (listSlice bittt_node_rpmppmpppStage1.area.seeds (40,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppStage1Input bittt_node_rpmppmpppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage1Seeds_checked : bittt_node_rpmppmpppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppStage1Input bittt_node_rpmppmpppStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmpppStage1Seeds0_checked, bittt_node_rpmppmpppStage1Seeds1_checked, bittt_node_rpmppmpppStage1Seeds2_checked, bittt_node_rpmppmpppStage1Seeds3_checked, bittt_node_rpmppmpppStage1Seeds4_checked, bittt_node_rpmppmpppStage1Seeds5_checked]

def bittt_node_rpmppmpppStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (11422738363) 12500000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (44169875731) 62500000000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (279) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (495130659141) 500000000000))⟩,
    ⟨37, false, ((mkRat (197425945369) 250000000000))⟩,
    ⟨47, false, ((mkRat (478748286931) 500000000000))⟩,
    ⟨347, false, ((mkRat (176275127943) 250000000000))⟩,
    ⟨359, false, ((mkRat (9248892841) 15625000000))⟩,
    ⟨457, false, ((mkRat (785919387903) 1000000000000))⟩,
    ⟨468, false, ((mkRat (67100354889) 125000000000))⟩,
    ⟨479, false, ((mkRat (218310793773) 1000000000000))⟩,
    ⟨578, false, ((mkRat (619218662007) 1000000000000))⟩,
    ⟨46, false, ((mkRat (309131) 500000))⟩,
    ⟨456, false, ((mkRat (2587) 6250))⟩,
    ⟨459, false, ((mkRat (2587) 6250))⟩,
    ⟨45, true, ((mkRat (190843) 1000000))⟩,
    ⟨49, true, ((mkRat (106871) 500000))⟩,
    ⟨459, true, ((mkRat (64167) 500000))⟩,
    ⟨456, true, ((mkRat (73067) 500000))⟩,
    ⟨678, true, ((mkRat (31343) 250000))⟩,
    ⟨379, true, ((mkRat (31343) 250000))⟩,
    ⟨345, true, ((mkRat (166067) 500000))⟩,
    ⟨467, false, ((mkRat (273393) 500000))⟩,
    ⟨458, true, ((mkRat (157167) 500000))⟩,
    ⟨578, true, ((mkRat (77843) 250000))⟩,
    ⟨45, false, ((mkRat (70641) 125000))⟩,
    ⟨57, false, ((mkRat (384301) 1000000))⟩,
    ⟨459, true, ((mkRat (135343) 1000000))⟩,
    ⟨46, true, ((mkRat (308029) 1000000))⟩,
    ⟨678, true, ((mkRat (127309) 1000000))⟩,
    ⟨49, false, ((mkRat (571157) 1000000))⟩,
    ⟨459, true, ((mkRat (71447) 500000))⟩,
    ⟨456, true, ((mkRat (1893) 12500))⟩,
    ⟨467, false, ((mkRat (535879) 1000000))⟩,
    ⟨36, false, ((mkRat (589233) 1000000))⟩,
    ⟨345, true, ((mkRat (2109) 6250))⟩,
    ⟨458, true, ((mkRat (164447) 500000))⟩,
    ⟨578, true, ((mkRat (313309) 1000000))⟩,
    ⟨45, true, ((mkRat (192847) 1000000))⟩,
    ⟨459, true, ((mkRat (146723) 1000000))⟩,
    ⟨357, true, ((mkRat (84869) 500000))⟩,
    ⟨456, true, ((mkRat (153627) 1000000))⟩,
    ⟨79, true, ((mkRat (144133) 1000000))⟩,
    ⟨379, true, ((mkRat (136471) 1000000))⟩,
    ⟨37, true, ((mkRat (177869) 500000))⟩,
    ⟨345, true, ((mkRat (339627) 1000000))⟩,
    ⟨347, true, ((mkRat (322471) 1000000))⟩,
    ⟨458, true, ((mkRat (332723) 1000000))⟩,
    ⟨45, false, ((mkRat (111527) 200000))⟩,
    ⟨367, true, ((mkRat (124263) 1000000))⟩,
    ⟨46, true, ((mkRat (77351) 250000))⟩,
    ⟨678, true, ((mkRat (127613) 1000000))⟩,
    ⟨459, true, ((mkRat (73551) 500000))⟩,
    ⟨379, true, ((mkRat (138171) 1000000))⟩,
    ⟨456, true, ((mkRat (77101) 500000))⟩,
    ⟨36, false, ((mkRat (293929) 500000))⟩,
    ⟨345, true, ((mkRat (170101) 500000))⟩,
    ⟨347, true, ((mkRat (324171) 1000000))⟩,
    ⟨458, true, ((mkRat (166551) 500000))⟩,
    ⟨578, true, ((mkRat (313613) 1000000))⟩,
    ⟨45, true, ((mkRat (38703) 200000))⟩,
    ⟨459, true, ((mkRat (73601) 500000))⟩,
    ⟨357, true, ((mkRat (172479) 1000000))⟩,
    ⟨456, true, ((mkRat (154259) 1000000))⟩,
    ⟨37, true, ((mkRat (358479) 1000000))⟩,
    ⟨345, true, ((mkRat (340259) 1000000))⟩,
    ⟨458, true, ((mkRat (166601) 500000))⟩,
    ⟨45, false, ((mkRat (557003) 1000000))⟩,
    ⟨367, true, ((mkRat (124999) 1000000))⟩,
    ⟨46, true, ((mkRat (154931) 500000))⟩,
    ⟨678, true, ((mkRat (127661) 1000000))⟩,
    ⟨459, true, ((mkRat (36803) 250000))⟩,
    ⟨379, true, ((mkRat (138593) 1000000))⟩,
    ⟨456, true, ((mkRat (77137) 500000))⟩,
    ⟨36, false, ((mkRat (2937) 5000))⟩,
    ⟨345, true, ((mkRat (170137) 500000))⟩,
    ⟨347, true, ((mkRat (324593) 1000000))⟩,
    ⟨458, true, ((mkRat (83303) 250000))⟩,
    ⟨45, true, ((mkRat (193739) 1000000))⟩,
    ⟨459, true, ((mkRat (29443) 200000))⟩,
    ⟨357, true, ((mkRat (172687) 1000000))⟩,
    ⟨456, true, ((mkRat (38569) 250000))⟩,
    ⟨37, true, ((mkRat (358687) 1000000))⟩,
    ⟨345, true, ((mkRat (85069) 250000))⟩,
    ⟨458, true, ((mkRat (66643) 200000))⟩,
    ⟨45, false, ((mkRat (278493) 500000))⟩,
    ⟨367, true, ((mkRat (62569) 500000))⟩,
    ⟨49, false, ((mkRat (285097) 500000))⟩,
    ⟨379, true, ((mkRat (13869) 100000))⟩,
    ⟨347, true, ((mkRat (32469) 100000))⟩,
    ⟨367, true, ((mkRat (25033) 200000))⟩,
    ⟨357, true, ((mkRat (172693) 1000000))⟩,
    ⟨37, true, ((mkRat (358693) 1000000))⟩,
    ⟨379, true, ((mkRat (17339) 125000))⟩,
    ⟨347, true, ((mkRat (40589) 125000))⟩,
    ⟨367, true, ((mkRat (31293) 250000))⟩,
    ⟨379, true, ((mkRat (138717) 1000000))⟩,
    ⟨347, true, ((mkRat (324717) 1000000))⟩,
    ⟨367, true, ((mkRat (125173) 1000000))⟩,
    ⟨379, true, ((mkRat (69359) 500000))⟩,
    ⟨347, true, ((mkRat (162359) 500000))⟩]
theorem bittt_node_rpmppmpppStage1Records_eq : bittt_node_rpmppmpppStage1Records = bittt_node_rpmppmpppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmppmpppStage1Area0_checked :
    bittt_node_rpmppmpppStage1.area.checkSlice .bittt bittt_node_rpmppmpppStage1Input bittt_node_rpmppmpppStage1Facts6 bittt_node_rpmppmpppStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage1Area1_checked :
    bittt_node_rpmppmpppStage1.area.checkSlice .bittt bittt_node_rpmppmpppStage1Input bittt_node_rpmppmpppStage1Facts6 bittt_node_rpmppmpppStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage1Area2_checked :
    bittt_node_rpmppmpppStage1.area.checkSlice .bittt bittt_node_rpmppmpppStage1Input bittt_node_rpmppmpppStage1Facts6 bittt_node_rpmppmpppStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage1Area3_checked :
    bittt_node_rpmppmpppStage1.area.checkSlice .bittt bittt_node_rpmppmpppStage1Input bittt_node_rpmppmpppStage1Facts6 bittt_node_rpmppmpppStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage1Area4_checked :
    bittt_node_rpmppmpppStage1.area.checkSlice .bittt bittt_node_rpmppmpppStage1Input bittt_node_rpmppmpppStage1Facts6 bittt_node_rpmppmpppStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage1Area5_checked :
    bittt_node_rpmppmpppStage1.area.checkSlice .bittt bittt_node_rpmppmpppStage1Input bittt_node_rpmppmpppStage1Facts6 bittt_node_rpmppmpppStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage1Area6_checked :
    bittt_node_rpmppmpppStage1.area.checkSlice .bittt bittt_node_rpmppmpppStage1Input bittt_node_rpmppmpppStage1Facts6 bittt_node_rpmppmpppStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage1Area7_checked :
    bittt_node_rpmppmpppStage1.area.checkSlice .bittt bittt_node_rpmppmpppStage1Input bittt_node_rpmppmpppStage1Facts6 bittt_node_rpmppmpppStage1Records (84,5) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage1Area_checked :
    bittt_node_rpmppmpppStage1.area.check .bittt bittt_node_rpmppmpppStage1Input bittt_node_rpmppmpppStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmppmpppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 5)] bittt_node_rpmppmpppStage1Records_eq (by decide +kernel) bittt_node_rpmppmpppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmpppStage1Area0_checked, bittt_node_rpmppmpppStage1Area1_checked, bittt_node_rpmppmpppStage1Area2_checked, bittt_node_rpmppmpppStage1Area3_checked, bittt_node_rpmppmpppStage1Area4_checked, bittt_node_rpmppmpppStage1Area5_checked, bittt_node_rpmppmpppStage1Area6_checked, bittt_node_rpmppmpppStage1Area7_checked]

theorem bittt_node_rpmppmpppStage1Factors0_checked :
    (listSlice bittt_node_rpmppmpppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpppStage1Input bittt_node_rpmppmpppStage1Facts6 bittt_node_rpmppmpppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage1Factors1_checked :
    (listSlice bittt_node_rpmppmpppStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpppStage1Input bittt_node_rpmppmpppStage1Facts6 bittt_node_rpmppmpppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage1Factors2_checked :
    (listSlice bittt_node_rpmppmpppStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpppStage1Input bittt_node_rpmppmpppStage1Facts6 bittt_node_rpmppmpppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage1Factors3_checked :
    (listSlice bittt_node_rpmppmpppStage1.coordinate.factors (24,2)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpppStage1Input bittt_node_rpmppmpppStage1Facts6 bittt_node_rpmppmpppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppStage1Factors_checked : bittt_node_rpmppmpppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmppmpppStage1Input bittt_node_rpmppmpppStage1Facts6 bittt_node_rpmppmpppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmpppStage1Factors0_checked, bittt_node_rpmppmpppStage1Factors1_checked, bittt_node_rpmppmpppStage1Factors2_checked, bittt_node_rpmppmpppStage1Factors3_checked]

def bittt_node_rpmppmpppStage1CutData1 : List Cut := (bittt_node_rpmppmpppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmppmpppStage1CutBox1 : Box := [((mkRat (6764) 15625), (mkRat (9491) 10000)), ((mkRat (16991) 40000), (mkRat (14049) 15625)), ((mkRat (12929) 125000), (mkRat (80231) 200000)), ((mkRat (97987) 1000000), (mkRat (13427) 62500)), ((mkRat (221561) 1000000), (mkRat (627589) 1000000)), ((mkRat (115099) 1000000), (mkRat (216659) 1000000)), ((mkRat (184491) 500000), (mkRat (38013) 50000)), ((mkRat (316857) 1000000), (mkRat (655903) 1000000)), ((mkRat (224031) 250000), 1), ((mkRat (22569) 50000), (mkRat (881647) 1000000)), ((mkRat (26927) 62500), (mkRat (440351) 500000)), ((mkRat (738561) 1000000), 1), ((mkRat (330841) 1000000), (mkRat (78881) 100000)), ((mkRat (90993) 125000), (mkRat (866397) 1000000))]
theorem bittt_node_rpmppmpppStage1Cut1_checked : fastRefineBox (bittt_node_rpmppmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage1Input bittt_node_rpmppmpppStage1CutData1 = some bittt_node_rpmppmpppStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmppmpppStage1CutData2 : List Cut := (bittt_node_rpmppmpppStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmppmpppStage1CutBox2 : Box := [((mkRat (6764) 15625), (mkRat (188933) 200000)), ((mkRat (16991) 40000), (mkRat (447151) 500000)), ((mkRat (12929) 125000), (mkRat (80231) 200000)), ((mkRat (97987) 1000000), (mkRat (13427) 62500)), ((mkRat (221561) 1000000), (mkRat (627589) 1000000)), ((mkRat (115099) 1000000), (mkRat (216659) 1000000)), ((mkRat (184491) 500000), (mkRat (38013) 50000)), ((mkRat (316857) 1000000), (mkRat (655903) 1000000)), ((mkRat (224031) 250000), 1), ((mkRat (7241) 15625), (mkRat (13768) 15625)), ((mkRat (26927) 62500), (mkRat (55031) 62500)), ((mkRat (738561) 1000000), 1), ((mkRat (330841) 1000000), (mkRat (78881) 100000)), ((mkRat (90993) 125000), (mkRat (866397) 1000000))]
theorem bittt_node_rpmppmpppStage1Cut2_checked : fastRefineBox (bittt_node_rpmppmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage1CutBox1 bittt_node_rpmppmpppStage1CutData2 = some bittt_node_rpmppmpppStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmppmpppStage1CutData3 : List Cut := (bittt_node_rpmppmpppStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmppmpppStage1CutBox3 : Box := [((mkRat (6764) 15625), (mkRat (188933) 200000)), ((mkRat (85849) 200000), (mkRat (447151) 500000)), ((mkRat (12929) 125000), (mkRat (80231) 200000)), ((mkRat (97987) 1000000), (mkRat (13427) 62500)), ((mkRat (221561) 1000000), (mkRat (627589) 1000000)), ((mkRat (115099) 1000000), (mkRat (216659) 1000000)), ((mkRat (184491) 500000), (mkRat (38013) 50000)), ((mkRat (316857) 1000000), (mkRat (128691) 200000)), ((mkRat (224031) 250000), 1), ((mkRat (7241) 15625), (mkRat (13768) 15625)), ((mkRat (506393) 1000000), (mkRat (55031) 62500)), ((mkRat (738561) 1000000), 1), ((mkRat (33613) 100000), (mkRat (78881) 100000)), ((mkRat (90993) 125000), (mkRat (866397) 1000000))]
theorem bittt_node_rpmppmpppStage1Cut3_checked : fastRefineBox (bittt_node_rpmppmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage1CutBox2 bittt_node_rpmppmpppStage1CutData3 = some bittt_node_rpmppmpppStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmppmpppStage1CutData4 : List Cut := (bittt_node_rpmppmpppStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmppmpppStage1CutBox4 : Box := [((mkRat (6764) 15625), (mkRat (4699) 5000)), ((mkRat (85849) 200000), (mkRat (447151) 500000)), ((mkRat (12929) 125000), (mkRat (80231) 200000)), ((mkRat (97987) 1000000), (mkRat (13427) 62500)), ((mkRat (223429) 1000000), (mkRat (627589) 1000000)), ((mkRat (28979) 250000), (mkRat (216659) 1000000)), ((mkRat (94179) 250000), (mkRat (38013) 50000)), ((mkRat (316857) 1000000), (mkRat (128691) 200000)), ((mkRat (224031) 250000), 1), ((mkRat (7241) 15625), (mkRat (13768) 15625)), ((mkRat (506393) 1000000), (mkRat (55031) 62500)), ((mkRat (738561) 1000000), 1), ((mkRat (33613) 100000), (mkRat (78881) 100000)), ((mkRat (90993) 125000), (mkRat (10819) 12500))]
theorem bittt_node_rpmppmpppStage1Cut4_checked : fastRefineBox (bittt_node_rpmppmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage1CutBox3 bittt_node_rpmppmpppStage1CutData4 = some bittt_node_rpmppmpppStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmppmpppStage1CutData5 : List Cut := (bittt_node_rpmppmpppStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmppmpppStage1CutBox5 : Box := [((mkRat (6764) 15625), (mkRat (4699) 5000)), ((mkRat (85849) 200000), (mkRat (447151) 500000)), ((mkRat (12929) 125000), (mkRat (80231) 200000)), ((mkRat (97987) 1000000), (mkRat (13427) 62500)), ((mkRat (223429) 1000000), (mkRat (150883) 250000)), ((mkRat (28979) 250000), (mkRat (216659) 1000000)), ((mkRat (94179) 250000), (mkRat (756497) 1000000)), ((mkRat (79491) 250000), (mkRat (128691) 200000)), ((mkRat (224031) 250000), 1), ((mkRat (7241) 15625), (mkRat (13768) 15625)), ((mkRat (506393) 1000000), (mkRat (55031) 62500)), ((mkRat (738561) 1000000), 1), ((mkRat (33613) 100000), (mkRat (94517) 125000)), ((mkRat (364383) 500000), (mkRat (10819) 12500))]
theorem bittt_node_rpmppmpppStage1Cut5_checked : fastRefineBox (bittt_node_rpmppmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage1CutBox4 bittt_node_rpmppmpppStage1CutData5 = some bittt_node_rpmppmpppStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmppmpppStage1CutData6 : List Cut := (bittt_node_rpmppmpppStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmppmpppStage1CutBox6 : Box := [((mkRat (6764) 15625), (mkRat (4699) 5000)), ((mkRat (85849) 200000), (mkRat (447151) 500000)), ((mkRat (103991) 1000000), (mkRat (199559) 500000)), ((mkRat (97987) 1000000), (mkRat (213699) 1000000)), ((mkRat (223429) 1000000), (mkRat (150883) 250000)), ((mkRat (28979) 250000), (mkRat (107041) 500000)), ((mkRat (94179) 250000), (mkRat (756497) 1000000)), ((mkRat (79491) 250000), (mkRat (128691) 200000)), ((mkRat (899843) 1000000), 1), ((mkRat (7241) 15625), (mkRat (13768) 15625)), ((mkRat (506393) 1000000), (mkRat (55031) 62500)), ((mkRat (738561) 1000000), 1), ((mkRat (33613) 100000), (mkRat (94517) 125000)), ((mkRat (364383) 500000), (mkRat (10819) 12500))]
theorem bittt_node_rpmppmpppStage1Cut6_checked : fastRefineBox (bittt_node_rpmppmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage1CutBox5 bittt_node_rpmppmpppStage1CutData6 = some bittt_node_rpmppmpppStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmppmpppStage1CutData7 : List Cut := (bittt_node_rpmppmpppStage1.coordinate.updates.drop 30).take 5
def bittt_node_rpmppmpppStage1CutBox7 : Box := [((mkRat (435191) 1000000), (mkRat (4699) 5000)), ((mkRat (85849) 200000), (mkRat (111717) 125000)), ((mkRat (103991) 1000000), (mkRat (199559) 500000)), ((mkRat (98957) 1000000), (mkRat (213699) 1000000)), ((mkRat (223429) 1000000), (mkRat (150883) 250000)), ((mkRat (28979) 250000), (mkRat (107041) 500000)), ((mkRat (94179) 250000), (mkRat (756497) 1000000)), ((mkRat (79491) 250000), (mkRat (128691) 200000)), ((mkRat (899843) 1000000), 1), ((mkRat (7241) 15625), (mkRat (13768) 15625)), ((mkRat (506393) 1000000), (mkRat (440167) 500000)), ((mkRat (37333) 50000), 1), ((mkRat (33613) 100000), (mkRat (94517) 125000)), ((mkRat (364383) 500000), (mkRat (10819) 12500))]
theorem bittt_node_rpmppmpppStage1Cut7_checked : fastRefineBox (bittt_node_rpmppmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage1CutBox6 bittt_node_rpmppmpppStage1CutData7 = some bittt_node_rpmppmpppStage1CutBox7 := by
  decide +kernel

def bittt_node_rpmppmpppStage1CutData8 : List Cut := (bittt_node_rpmppmpppStage1.coordinate.updates.drop 35).take 5
def bittt_node_rpmppmpppStage1CutBox8 : Box := [((mkRat (435191) 1000000), (mkRat (4699) 5000)), ((mkRat (108603) 250000), (mkRat (111717) 125000)), ((mkRat (103991) 1000000), (mkRat (199559) 500000)), ((mkRat (98957) 1000000), (mkRat (213699) 1000000)), ((mkRat (223429) 1000000), (mkRat (150883) 250000)), ((mkRat (28979) 250000), (mkRat (107041) 500000)), ((mkRat (94179) 250000), (mkRat (756497) 1000000)), ((mkRat (79491) 250000), (mkRat (642939) 1000000)), ((mkRat (899843) 1000000), 1), ((mkRat (464371) 1000000), (mkRat (44049) 50000)), ((mkRat (254013) 500000), (mkRat (440167) 500000)), ((mkRat (37333) 50000), 1), ((mkRat (33613) 100000), (mkRat (94517) 125000)), ((mkRat (364383) 500000), (mkRat (10819) 12500))]
theorem bittt_node_rpmppmpppStage1Cut8_checked : fastRefineBox (bittt_node_rpmppmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage1CutBox7 bittt_node_rpmppmpppStage1CutData8 = some bittt_node_rpmppmpppStage1CutBox8 := by
  decide +kernel

def bittt_node_rpmppmpppStage1CutData9 : List Cut := (bittt_node_rpmppmpppStage1.coordinate.updates.drop 40).take 5
def bittt_node_rpmppmpppStage1CutBox9 : Box := [((mkRat (435191) 1000000), (mkRat (58463) 62500)), ((mkRat (108603) 250000), (mkRat (111717) 125000)), ((mkRat (103991) 1000000), (mkRat (199559) 500000)), ((mkRat (98957) 1000000), (mkRat (213699) 1000000)), ((mkRat (223429) 1000000), (mkRat (150883) 250000)), ((mkRat (58117) 500000), (mkRat (107041) 500000)), ((mkRat (379379) 1000000), (mkRat (756497) 1000000)), ((mkRat (79491) 250000), (mkRat (642939) 1000000)), ((mkRat (899843) 1000000), 1), ((mkRat (464371) 1000000), (mkRat (44049) 50000)), ((mkRat (254013) 500000), (mkRat (440167) 500000)), ((mkRat (37333) 50000), 1), ((mkRat (168993) 500000), (mkRat (94517) 125000)), ((mkRat (364383) 500000), (mkRat (865213) 1000000))]
theorem bittt_node_rpmppmpppStage1Cut9_checked : fastRefineBox (bittt_node_rpmppmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage1CutBox8 bittt_node_rpmppmpppStage1CutData9 = some bittt_node_rpmppmpppStage1CutBox9 := by
  decide +kernel

def bittt_node_rpmppmpppStage1CutData10 : List Cut := (bittt_node_rpmppmpppStage1.coordinate.updates.drop 45).take 5
def bittt_node_rpmppmpppStage1CutBox10 : Box := [((mkRat (435191) 1000000), (mkRat (58463) 62500)), ((mkRat (108603) 250000), (mkRat (111717) 125000)), ((mkRat (103991) 1000000), (mkRat (199559) 500000)), ((mkRat (98957) 1000000), (mkRat (213699) 1000000)), ((mkRat (112143) 500000), (mkRat (37671) 62500)), ((mkRat (58117) 500000), (mkRat (107041) 500000)), ((mkRat (379379) 1000000), (mkRat (377829) 500000)), ((mkRat (79613) 250000), (mkRat (642939) 1000000)), ((mkRat (899843) 1000000), 1), ((mkRat (464371) 1000000), (mkRat (44049) 50000)), ((mkRat (254013) 500000), (mkRat (440167) 500000)), ((mkRat (37333) 50000), 1), ((mkRat (168993) 500000), (mkRat (94517) 125000)), ((mkRat (729147) 1000000), (mkRat (865213) 1000000))]
theorem bittt_node_rpmppmpppStage1Cut10_checked : fastRefineBox (bittt_node_rpmppmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage1CutBox9 bittt_node_rpmppmpppStage1CutData10 = some bittt_node_rpmppmpppStage1CutBox10 := by
  decide +kernel

def bittt_node_rpmppmpppStage1CutData11 : List Cut := (bittt_node_rpmppmpppStage1.coordinate.updates.drop 50).take 5
def bittt_node_rpmppmpppStage1CutBox11 : Box := [((mkRat (435191) 1000000), (mkRat (58463) 62500)), ((mkRat (108603) 250000), (mkRat (111717) 125000)), ((mkRat (103991) 1000000), (mkRat (398471) 1000000)), ((mkRat (98957) 1000000), (mkRat (213237) 1000000)), ((mkRat (112143) 500000), (mkRat (37671) 62500)), ((mkRat (58117) 500000), (mkRat (213227) 1000000)), ((mkRat (379379) 1000000), (mkRat (377829) 500000)), ((mkRat (79613) 250000), (mkRat (642939) 1000000)), ((mkRat (901111) 1000000), 1), ((mkRat (464371) 1000000), (mkRat (44049) 50000)), ((mkRat (254013) 500000), (mkRat (440167) 500000)), ((mkRat (37333) 50000), 1), ((mkRat (168993) 500000), (mkRat (75509) 100000)), ((mkRat (729147) 1000000), (mkRat (865213) 1000000))]
theorem bittt_node_rpmppmpppStage1Cut11_checked : fastRefineBox (bittt_node_rpmppmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage1CutBox10 bittt_node_rpmppmpppStage1CutData11 = some bittt_node_rpmppmpppStage1CutBox11 := by
  decide +kernel

def bittt_node_rpmppmpppStage1CutData12 : List Cut := (bittt_node_rpmppmpppStage1.coordinate.updates.drop 55).take 5
def bittt_node_rpmppmpppStage1CutBox12 : Box := [((mkRat (218067) 500000), (mkRat (58463) 62500)), ((mkRat (108603) 250000), (mkRat (446771) 500000)), ((mkRat (104057) 1000000), (mkRat (398471) 1000000)), ((mkRat (99421) 1000000), (mkRat (213237) 1000000)), ((mkRat (112143) 500000), (mkRat (37671) 62500)), ((mkRat (58117) 500000), (mkRat (213227) 1000000)), ((mkRat (379379) 1000000), (mkRat (377829) 500000)), ((mkRat (79613) 250000), (mkRat (642939) 1000000)), ((mkRat (901111) 1000000), 1), ((mkRat (464371) 1000000), (mkRat (44049) 50000)), ((mkRat (254013) 500000), (mkRat (440167) 500000)), ((mkRat (746863) 1000000), 1), ((mkRat (168993) 500000), (mkRat (75509) 100000)), ((mkRat (729147) 1000000), (mkRat (865213) 1000000))]
theorem bittt_node_rpmppmpppStage1Cut12_checked : fastRefineBox (bittt_node_rpmppmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage1CutBox11 bittt_node_rpmppmpppStage1CutData12 = some bittt_node_rpmppmpppStage1CutBox12 := by
  decide +kernel

def bittt_node_rpmppmpppStage1CutData13 : List Cut := (bittt_node_rpmppmpppStage1.coordinate.updates.drop 60).take 5
def bittt_node_rpmppmpppStage1CutBox13 : Box := [((mkRat (218067) 500000), (mkRat (58463) 62500)), ((mkRat (218077) 500000), (mkRat (446771) 500000)), ((mkRat (104057) 1000000), (mkRat (398471) 1000000)), ((mkRat (99421) 1000000), (mkRat (213237) 1000000)), ((mkRat (112143) 500000), (mkRat (37671) 62500)), ((mkRat (58117) 500000), (mkRat (213227) 1000000)), ((mkRat (379379) 1000000), (mkRat (377829) 500000)), ((mkRat (79613) 250000), (mkRat (64271) 100000)), ((mkRat (901111) 1000000), 1), ((mkRat (232311) 500000), (mkRat (110113) 125000)), ((mkRat (254013) 500000), (mkRat (440149) 500000)), ((mkRat (746863) 1000000), 1), ((mkRat (168993) 500000), (mkRat (75509) 100000)), ((mkRat (729147) 1000000), (mkRat (865213) 1000000))]
theorem bittt_node_rpmppmpppStage1Cut13_checked : fastRefineBox (bittt_node_rpmppmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage1CutBox12 bittt_node_rpmppmpppStage1CutData13 = some bittt_node_rpmppmpppStage1CutBox13 := by
  decide +kernel

def bittt_node_rpmppmpppStage1CutData14 : List Cut := (bittt_node_rpmppmpppStage1.coordinate.updates.drop 65).take 5
def bittt_node_rpmppmpppStage1CutBox14 : Box := [((mkRat (218067) 500000), (mkRat (934957) 1000000)), ((mkRat (218077) 500000), (mkRat (446771) 500000)), ((mkRat (104057) 1000000), (mkRat (398471) 1000000)), ((mkRat (99421) 1000000), (mkRat (213237) 1000000)), ((mkRat (112143) 500000), (mkRat (37671) 62500)), ((mkRat (58117) 500000), (mkRat (213227) 1000000)), ((mkRat (380539) 1000000), (mkRat (377829) 500000)), ((mkRat (79613) 250000), (mkRat (64271) 100000)), ((mkRat (901111) 1000000), 1), ((mkRat (232311) 500000), (mkRat (110113) 125000)), ((mkRat (508783) 1000000), (mkRat (440149) 500000)), ((mkRat (746863) 1000000), 1), ((mkRat (169353) 500000), (mkRat (75509) 100000)), ((mkRat (729147) 1000000), (mkRat (86509) 100000))]
theorem bittt_node_rpmppmpppStage1Cut14_checked : fastRefineBox (bittt_node_rpmppmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage1CutBox13 bittt_node_rpmppmpppStage1CutData14 = some bittt_node_rpmppmpppStage1CutBox14 := by
  decide +kernel

def bittt_node_rpmppmpppStage1CutData15 : List Cut := (bittt_node_rpmppmpppStage1.coordinate.updates.drop 70).take 5
def bittt_node_rpmppmpppStage1CutBox15 : Box := [((mkRat (218067) 500000), (mkRat (934957) 1000000)), ((mkRat (218077) 500000), (mkRat (446771) 500000)), ((mkRat (104057) 1000000), (mkRat (398471) 1000000)), ((mkRat (99421) 1000000), (mkRat (213237) 1000000)), ((mkRat (11229) 50000), (mkRat (301227) 500000)), ((mkRat (58169) 500000), (mkRat (213227) 1000000)), ((mkRat (380539) 1000000), (mkRat (377829) 500000)), ((mkRat (318597) 1000000), (mkRat (64271) 100000)), ((mkRat (901111) 1000000), 1), ((mkRat (232311) 500000), (mkRat (110113) 125000)), ((mkRat (508783) 1000000), (mkRat (440149) 500000)), ((mkRat (746863) 1000000), 1), ((mkRat (169353) 500000), (mkRat (75509) 100000)), ((mkRat (182311) 250000), (mkRat (86509) 100000))]
theorem bittt_node_rpmppmpppStage1Cut15_checked : fastRefineBox (bittt_node_rpmppmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage1CutBox14 bittt_node_rpmppmpppStage1CutData15 = some bittt_node_rpmppmpppStage1CutBox15 := by
  decide +kernel

def bittt_node_rpmppmpppStage1CutData16 : List Cut := (bittt_node_rpmppmpppStage1.coordinate.updates.drop 75).take 5
def bittt_node_rpmppmpppStage1CutBox16 : Box := [((mkRat (218067) 500000), (mkRat (934957) 1000000)), ((mkRat (218077) 500000), (mkRat (446771) 500000)), ((mkRat (104057) 1000000), (mkRat (398471) 1000000)), ((mkRat (99421) 1000000), (mkRat (213083) 1000000)), ((mkRat (11229) 50000), (mkRat (301227) 500000)), ((mkRat (58169) 500000), (mkRat (106417) 500000)), ((mkRat (380539) 1000000), (mkRat (47207) 62500)), ((mkRat (318597) 1000000), (mkRat (64271) 100000)), ((mkRat (901657) 1000000), 1), ((mkRat (232311) 500000), (mkRat (110113) 125000)), ((mkRat (508783) 1000000), (mkRat (440149) 500000)), ((mkRat (746863) 1000000), 1), ((mkRat (169353) 500000), (mkRat (94333) 125000)), ((mkRat (182311) 250000), (mkRat (86509) 100000))]
theorem bittt_node_rpmppmpppStage1Cut16_checked : fastRefineBox (bittt_node_rpmppmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage1CutBox15 bittt_node_rpmppmpppStage1CutData16 = some bittt_node_rpmppmpppStage1CutBox16 := by
  decide +kernel

def bittt_node_rpmppmpppStage1CutData17 : List Cut := (bittt_node_rpmppmpppStage1.coordinate.updates.drop 80).take 2
def bittt_node_rpmppmpppStage1CutBox17 : Box := [((mkRat (218077) 500000), (mkRat (934957) 1000000)), ((mkRat (218077) 500000), (mkRat (446771) 500000)), ((mkRat (104057) 1000000), (mkRat (398161) 1000000)), ((mkRat (99421) 1000000), (mkRat (213083) 1000000)), ((mkRat (11229) 50000), (mkRat (301227) 500000)), ((mkRat (58169) 500000), (mkRat (106417) 500000)), ((mkRat (380539) 1000000), (mkRat (47207) 62500)), ((mkRat (318597) 1000000), (mkRat (64271) 100000)), ((mkRat (901657) 1000000), 1), ((mkRat (232311) 500000), (mkRat (110113) 125000)), ((mkRat (508783) 1000000), (mkRat (440149) 500000)), ((mkRat (746863) 1000000), 1), ((mkRat (169353) 500000), (mkRat (94333) 125000)), ((mkRat (182311) 250000), (mkRat (86509) 100000))]
theorem bittt_node_rpmppmpppStage1Cut17_checked : fastRefineBox (bittt_node_rpmppmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage1CutBox16 bittt_node_rpmppmpppStage1CutData17 = some bittt_node_rpmppmpppStage1CutBox17 := by
  decide +kernel

theorem bittt_node_rpmppmpppStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmppmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage1Input bittt_node_rpmppmpppStage1.coordinate.updates = some bittt_node_rpmppmpppStage1.coordinate.final := by
  let chunks := bittt_node_rpmppmpppStage1CutData1 ++ (bittt_node_rpmppmpppStage1CutData2 ++ (bittt_node_rpmppmpppStage1CutData3 ++ (bittt_node_rpmppmpppStage1CutData4 ++ (bittt_node_rpmppmpppStage1CutData5 ++ (bittt_node_rpmppmpppStage1CutData6 ++ (bittt_node_rpmppmpppStage1CutData7 ++ (bittt_node_rpmppmpppStage1CutData8 ++ (bittt_node_rpmppmpppStage1CutData9 ++ (bittt_node_rpmppmpppStage1CutData10 ++ (bittt_node_rpmppmpppStage1CutData11 ++ (bittt_node_rpmppmpppStage1CutData12 ++ (bittt_node_rpmppmpppStage1CutData13 ++ (bittt_node_rpmppmpppStage1CutData14 ++ (bittt_node_rpmppmpppStage1CutData15 ++ (bittt_node_rpmppmpppStage1CutData16 ++ (bittt_node_rpmppmpppStage1CutData17))))))))))))))))
  have hUpdates : chunks = bittt_node_rpmppmpppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmppmpppStage1CutBox17 = bittt_node_rpmppmpppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmppmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage1Input updates = some bittt_node_rpmppmpppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmppmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmppmpppStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmppmpppStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmppmpppStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmppmpppStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmppmpppStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmppmpppStage1Cut6_checked (fastRefineBox_compose bittt_node_rpmppmpppStage1Cut7_checked (fastRefineBox_compose bittt_node_rpmppmpppStage1Cut8_checked (fastRefineBox_compose bittt_node_rpmppmpppStage1Cut9_checked (fastRefineBox_compose bittt_node_rpmppmpppStage1Cut10_checked (fastRefineBox_compose bittt_node_rpmppmpppStage1Cut11_checked (fastRefineBox_compose bittt_node_rpmppmpppStage1Cut12_checked (fastRefineBox_compose bittt_node_rpmppmpppStage1Cut13_checked (fastRefineBox_compose bittt_node_rpmppmpppStage1Cut14_checked (fastRefineBox_compose bittt_node_rpmppmpppStage1Cut15_checked (fastRefineBox_compose bittt_node_rpmppmpppStage1Cut16_checked (bittt_node_rpmppmpppStage1Cut17_checked))))))))))))))))))

theorem bittt_node_rpmppmpppStage1Coordinate_checked :
    bittt_node_rpmppmpppStage1.coordinate.check .bittt bittt_node_rpmppmpppStage1Input bittt_node_rpmppmpppStage1Facts6 bittt_node_rpmppmpppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmppmpppStage1Factors_checked bittt_node_rpmppmpppStage1Cuts_checked

theorem bittt_node_rpmppmpppStage1_checked : bittt_node_rpmppmpppStage1.check .bittt bittt_node_rpmppmpppStage1Input (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmppmpppStage1Signs_checked bittt_node_rpmppmpppStage1Area_checked (bittt_node_rpmppmpppStage1Records_eq ▸ bittt_node_rpmppmpppStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
