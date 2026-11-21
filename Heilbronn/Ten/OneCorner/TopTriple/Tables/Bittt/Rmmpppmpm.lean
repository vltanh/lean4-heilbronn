module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmpppmpm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmpppmpmStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (14435182251) 226750000000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 2, 5), [], 4, ((2, 4, 5), true)⟩ 8 4 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 4, 5), [], 0, ((0, 3, 5), true)⟩ 0 2 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 0, ((0, 3, 6), true)⟩ 0 2 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 7), [], 0, ((0, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 0, ((0, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨0, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨6, 7, 5, .triangle (0, 1, 2), 1, true⟩,
    .plucker ⟨1, 0, 6, 7, 8⟩ ((1, 6, 8), true),
    .plucker ⟨5, 0, 6, 7, 9⟩ ((5, 7, 9), false),
    .plucker ⟨5, 0, 6, 8, 9⟩ ((5, 8, 9), false),
    .plucker ⟨6, 0, 3, 5, 9⟩ ((0, 6, 9), false),
    .plucker ⟨6, 0, 5, 7, 9⟩ ((6, 7, 9), false),
    .plucker ⟨6, 2, 3, 5, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 3, 5, 8, 9⟩ ((6, 8, 9), false),
    .plucker ⟨7, 1, 3, 5, 9⟩ ((1, 7, 9), false),
    .plucker ⟨8, 1, 3, 5, 9⟩ ((1, 8, 9), false)],
   ⟨[(.cost (0, 1, 2) false [5], ((mkRat (279) 1000))),
    (.floor (0, 1, 3) false, ((mkRat (307607) 1000000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) false [6], ((mkRat (279) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (176582786893) 226750000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (709690549) 1000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (409959195167) 500000000000))),
    (.cap (5, 7, 9) false .box, ((mkRat (12696254241) 25000000000)))], #[⟨.relation (.fan (0, 1, 4) 5), [35, 10, 8], ⟨areaIndex (0, 1, 5), false, ((mkRat (108211) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [42, 18, 29], ⟨areaIndex (3, 6, 7), false, ((mkRat (529769) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [42, 23, 32], ⟨areaIndex (3, 5, 9), false, ((mkRat (343769) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [6, 3, 8, 0, 35], ⟨areaIndex (0, 2, 5), true, ((mkRat (64477) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [7, 3, 8, 1, 35], ⟨areaIndex (0, 3, 5), true, ((mkRat (66191) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [12, 7, 15, 5, 38], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 7, 9⟩), [23, 18, 19, 21, 46], ⟨areaIndex (3, 5, 9), true, ((mkRat (34539) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 7, 8, 9⟩), [22, 51, 24, 19, 43], ⟨areaIndex (3, 7, 9), true, ((mkRat (23597) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [16, 2, 11, 7, 40], ⟨areaIndex (0, 4, 8), true, ((mkRat (200037) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 9⟩), [19, 30, 51, 29, 44], ⟨areaIndex (3, 5, 6), true, ((mkRat (38097) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 7, 8, 9⟩), [20, 32, 51, 31, 42], ⟨areaIndex (5, 8, 9), true, ((mkRat (57693) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 5, 8⟩), [17, 55, 24, 26, 47], ⟨areaIndex (4, 8, 9), true, ((mkRat (38379) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 5, 6, 7⟩), [52, 30, 21, 32, 47], ⟨areaIndex (6, 7, 9), true, ((mkRat (25253) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 10, 50, 3, 7, 9, 36], ⟨areaIndex (1, 3, 5), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [9, 48, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (157477) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [58, 49, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (28503) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [17, 24, 56], ⟨areaIndex (3, 4, 8), true, ((mkRat (84879) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [42, 54, 29], ⟨areaIndex (3, 6, 7), false, ((mkRat (470381) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [52, 42, 51], ⟨areaIndex (5, 7, 9), false, ((mkRat (19329) 40000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [29, 30, 57], ⟨areaIndex (5, 7, 9), true, ((mkRat (71753) 250000))⟩⟩,
    ⟨.support (.relation (.supportQuad (5, 3, 7, 8) [6, 9] true 2)) ⟨areaIndex (3, 5, 8), areaIndex (3, 5, 7), areaIndex (5, 7, 8), (mkRat (897) 1000)⟩, [20, 42], ⟨areaIndex (5, 7, 8), true, ((mkRat (140217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [34, 58, 49, 3, 53, 11, 61], ⟨areaIndex (4, 5, 8), true, ((mkRat (63223) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [35, 10, 8, 3, 59, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (137263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [35, 10, 8, 3, 60, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (299069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, true⟩, [35, 10, 8, 3, 34, 37], ⟨areaIndex (0, 3, 5), false, ((mkRat (766901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 0, 3, true⟩, [42, 64, 52, 51, 69, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (487017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 3, 5, false⟩, [42, 64, 52, 51, 42], ⟨areaIndex (3, 5, 9), false, ((mkRat (334369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [42, 64, 52, 51, 61, 66, 28], ⟨areaIndex (4, 8, 9), true, ((mkRat (196259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 3, 5, true⟩, [62, 57, 52, 21, 54, 19], ⟨areaIndex (3, 5, 9), true, ((mkRat (16779) 100000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 7), 6, 3, 5, true⟩, [63, 57, 30, 29, 19, 73], ⟨areaIndex (3, 5, 6), true, ((mkRat (165857) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [9, 67, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (323263) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [58, 68, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (490353) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [14, 74, 25], ⟨areaIndex (3, 4, 5), true, ((mkRat (351857) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [17, 24, 72], ⟨areaIndex (3, 4, 8), true, ((mkRat (382259) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [42, 74, 29], ⟨areaIndex (3, 6, 7), false, ((mkRat (28557) 62500))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [42, 52, 73], ⟨areaIndex (5, 7, 9), false, ((mkRat (453591) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 75, 34], ⟨areaIndex (0, 2, 4), true, ((mkRat (296859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [81, 3, 8, 75, 35], ⟨areaIndex (0, 2, 5), true, ((mkRat (14331) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [7, 3, 8, 76, 35], ⟨areaIndex (0, 3, 5), true, ((mkRat (306997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [13, 7, 17, 5, 70], ⟨areaIndex (2, 3, 4), true, ((mkRat (177793) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 7, 9⟩), [52, 74, 19, 21, 79], ⟨areaIndex (3, 5, 9), true, ((mkRat (175519) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 7, 8, 9⟩), [22, 85, 24, 19, 43], ⟨areaIndex (3, 7, 9), true, ((mkRat (789) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 4, 7, 8⟩), [77, 65, 19, 66, 43], ⟨areaIndex (4, 5, 7), true, ((mkRat (167199) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 9⟩), [19, 30, 85, 29, 80], ⟨areaIndex (3, 5, 6), true, ((mkRat (178277) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 5, 6, 7⟩), [86, 30, 21, 64, 71], ⟨areaIndex (6, 7, 9), true, ((mkRat (107259) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 10, 84, 3, 7, 9, 36], ⟨areaIndex (1, 3, 5), true, ((mkRat (103123) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [9, 82, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (32931) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [90, 83, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (6289) 12500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [78, 7, 39], ⟨areaIndex (0, 4, 8), true, ((mkRat (64393) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [42, 88, 29], ⟨areaIndex (3, 6, 7), false, ((mkRat (111123) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [86, 42, 85], ⟨areaIndex (5, 7, 9), false, ((mkRat (3533) 8000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [29, 30, 89], ⟨areaIndex (5, 7, 9), true, ((mkRat (293259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [34, 90, 83, 3, 93, 11, 78], ⟨areaIndex (4, 5, 8), true, ((mkRat (17109) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [35, 10, 8, 3, 91, 81], ⟨areaIndex (0, 2, 5), true, ((mkRat (36177) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [35, 10, 8, 3, 92, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (309947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 0, 3, true⟩, [42, 96, 86, 85, 69, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (479457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 3, 5, false⟩, [42, 96, 86, 85, 42], ⟨areaIndex (3, 5, 9), false, ((mkRat (64777) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [42, 96, 86, 85, 78, 97, 28], ⟨areaIndex (4, 8, 9), true, ((mkRat (108779) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 3, 5, true⟩, [94, 89, 86, 21, 88, 19], ⟨areaIndex (3, 5, 9), true, ((mkRat (4619) 25000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 7), 6, 3, 5, true⟩, [95, 89, 30, 29, 19, 103], ⟨areaIndex (3, 5, 6), true, ((mkRat (92527) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 7), 6, 4, 5, false⟩, [95, 89, 30, 29, 87, 26], ⟨areaIndex (4, 5, 6), true, ((mkRat (93963) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [9, 98, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (82677) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [90, 99, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (50607) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [14, 104, 105], ⟨areaIndex (3, 4, 5), true, ((mkRat (372017) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [17, 24, 102], ⟨areaIndex (3, 4, 8), true, ((mkRat (201779) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [42, 104, 29], ⟨areaIndex (3, 6, 7), false, ((mkRat (87543) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [42, 86, 103], ⟨areaIndex (5, 7, 9), false, ((mkRat (6756) 15625))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [105, 27, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (279963) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 106, 34], ⟨areaIndex (0, 2, 4), true, ((mkRat (303099) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [113, 3, 8, 106, 35], ⟨areaIndex (0, 2, 5), true, ((mkRat (146473) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [7, 3, 8, 107, 35], ⟨areaIndex (0, 3, 5), true, ((mkRat (310629) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [13, 7, 17, 5, 100], ⟨areaIndex (2, 3, 4), true, ((mkRat (45149) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 7, 9⟩), [86, 104, 19, 21, 110], ⟨areaIndex (3, 5, 9), true, ((mkRat (47287) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 7, 8, 9⟩), [22, 117, 24, 19, 43], ⟨areaIndex (3, 7, 9), true, ((mkRat (100171) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 4, 7, 8⟩), [108, 65, 19, 97, 43], ⟨areaIndex (4, 5, 7), true, ((mkRat (179471) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 9⟩), [19, 30, 117, 29, 111], ⟨areaIndex (3, 5, 6), true, ((mkRat (189953) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 9⟩), [119, 30, 112, 29, 111], ⟨areaIndex (4, 5, 6), true, ((mkRat (49409) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 5, 6, 7⟩), [118, 30, 21, 96, 101], ⟨areaIndex (6, 7, 9), true, ((mkRat (112969) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 10, 116, 3, 7, 9, 36], ⟨areaIndex (1, 3, 5), true, ((mkRat (103383) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [9, 114, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (332473) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [123, 115, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (126753) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [109, 7, 39], ⟨areaIndex (0, 4, 8), true, ((mkRat (278871) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [42, 120, 29], ⟨areaIndex (3, 6, 7), false, ((mkRat (27051) 62500))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [118, 42, 117], ⟨areaIndex (5, 7, 9), false, ((mkRat (8529) 20000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [121, 27, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (142409) 500000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [29, 30, 122], ⟨areaIndex (5, 7, 9), true, ((mkRat (298969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [34, 123, 115, 3, 126, 11, 109], ⟨areaIndex (4, 5, 8), true, ((mkRat (141097) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [35, 10, 8, 3, 124, 113], ⟨areaIndex (0, 2, 5), true, ((mkRat (146881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [35, 10, 8, 3, 125, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (310847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 0, 3, true⟩, [42, 130, 118, 117, 69, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (23637) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 3, 5, false⟩, [42, 130, 118, 117, 42], ⟨areaIndex (3, 5, 9), false, ((mkRat (316629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [42, 130, 118, 117, 109, 131, 28], ⟨areaIndex (4, 8, 9), true, ((mkRat (28681) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 3, 5, true⟩, [127, 122, 118, 21, 120, 19], ⟨areaIndex (3, 5, 9), true, ((mkRat (193083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 7), 6, 3, 5, true⟩, [128, 122, 30, 29, 19, 137], ⟨areaIndex (3, 5, 6), true, ((mkRat (96727) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 7), 6, 4, 5, false⟩, [128, 122, 30, 29, 119, 129], ⟨areaIndex (4, 5, 6), true, ((mkRat (101251) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [9, 132, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (332881) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [123, 133, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (50723) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [14, 138, 139], ⟨areaIndex (3, 4, 5), true, ((mkRat (77541) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [17, 24, 136], ⟨areaIndex (3, 4, 8), true, ((mkRat (51931) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [42, 138, 29], ⟨areaIndex (3, 6, 7), false, ((mkRat (85863) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [42, 118, 137], ⟨areaIndex (5, 7, 9), false, ((mkRat (84503) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [139, 27, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (287251) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 140, 34], ⟨areaIndex (0, 2, 4), true, ((mkRat (7623) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [147, 3, 8, 140, 35], ⟨areaIndex (0, 2, 5), true, ((mkRat (36849) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [7, 3, 8, 141, 35], ⟨areaIndex (0, 3, 5), true, ((mkRat (310897) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [13, 7, 17, 5, 134], ⟨areaIndex (2, 3, 4), true, ((mkRat (91581) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 7, 9⟩), [118, 138, 19, 21, 144], ⟨areaIndex (3, 5, 9), true, ((mkRat (7819) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 7, 8, 9⟩), [22, 151, 24, 19, 43], ⟨areaIndex (3, 7, 9), true, ((mkRat (100889) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 4, 7, 8⟩), [142, 65, 19, 131, 43], ⟨areaIndex (4, 5, 7), true, ((mkRat (18573) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 9⟩), [19, 30, 151, 29, 145], ⟨areaIndex (3, 5, 6), true, ((mkRat (97891) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 9⟩), [153, 30, 146, 29, 145], ⟨areaIndex (4, 5, 6), true, ((mkRat (26027) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 5, 6, 7⟩), [152, 30, 21, 130, 135], ⟨areaIndex (6, 7, 9), true, ((mkRat (23489) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 10, 150, 3, 7, 9, 36], ⟨areaIndex (1, 3, 5), true, ((mkRat (51811) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [9, 148, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (83349) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [157, 149, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (507519) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [143, 7, 39], ⟨areaIndex (0, 4, 8), true, ((mkRat (290761) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [42, 154, 29], ⟨areaIndex (3, 6, 7), false, ((mkRat (426987) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [152, 42, 151], ⟨areaIndex (5, 7, 9), false, ((mkRat (83881) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [155, 27, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (72527) 250000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [29, 30, 156], ⟨areaIndex (5, 7, 9), true, ((mkRat (60689) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [34, 157, 149, 3, 160, 11, 143], ⟨areaIndex (4, 5, 8), true, ((mkRat (3587) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [35, 10, 8, 3, 158, 147], ⟨areaIndex (0, 2, 5), true, ((mkRat (29503) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [35, 10, 8, 3, 159, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (77741) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 0, 3, true⟩, [42, 164, 152, 151, 69, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (93503) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 3, 5, false⟩, [42, 164, 152, 151, 42], ⟨areaIndex (3, 5, 9), false, ((mkRat (62287) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [42, 164, 152, 151, 143, 165, 28], ⟨areaIndex (4, 8, 9), true, ((mkRat (118407) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 3, 5, true⟩, [161, 156, 152, 21, 154, 19], ⟨areaIndex (3, 5, 9), true, ((mkRat (24677) 125000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 7), 6, 3, 5, true⟩, [162, 156, 30, 29, 19, 171], ⟨areaIndex (3, 5, 6), true, ((mkRat (6177) 31250))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 7), 6, 4, 5, false⟩, [162, 156, 30, 29, 153, 163], ⟨areaIndex (4, 5, 6), true, ((mkRat (105513) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [9, 166, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (66703) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [157, 167, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (253793) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [14, 172, 173], ⟨areaIndex (3, 4, 5), true, ((mkRat (396177) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [17, 24, 170], ⟨areaIndex (3, 4, 8), true, ((mkRat (211407) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [42, 172, 29], ⟨areaIndex (3, 6, 7), false, ((mkRat (85021) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [42, 152, 171], ⟨areaIndex (5, 7, 9), false, ((mkRat (52183) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [173, 27, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (291513) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 174, 34], ⟨areaIndex (0, 2, 4), true, ((mkRat (305451) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [181, 3, 8, 174, 35], ⟨areaIndex (0, 2, 5), true, ((mkRat (29533) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [7, 3, 8, 175, 35], ⟨areaIndex (0, 3, 5), true, ((mkRat (310979) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [13, 7, 17, 5, 168], ⟨areaIndex (2, 3, 4), true, ((mkRat (185209) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 7, 9⟩), [152, 172, 19, 21, 178], ⟨areaIndex (3, 5, 9), true, ((mkRat (198737) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 7, 8, 9⟩), [22, 185, 24, 19, 43], ⟨areaIndex (3, 7, 9), true, ((mkRat (101259) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 4, 7, 8⟩), [176, 65, 19, 165, 43], ⟨areaIndex (4, 5, 7), true, ((mkRat (47299) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 9⟩), [19, 30, 185, 29, 179], ⟨areaIndex (3, 5, 6), true, ((mkRat (99439) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 9⟩), [187, 30, 180, 29, 179], ⟨areaIndex (4, 5, 6), true, ((mkRat (107089) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 5, 6, 7⟩), [186, 30, 21, 164, 169], ⟨areaIndex (6, 7, 9), true, ((mkRat (120851) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 10, 184, 3, 7, 9, 36], ⟨areaIndex (1, 3, 5), true, ((mkRat (25953) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [9, 182, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (66733) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [191, 183, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (507791) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [177, 7, 39], ⟨areaIndex (0, 4, 8), true, ((mkRat (298127) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [42, 188, 29], ⟨areaIndex (3, 6, 7), false, ((mkRat (423891) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [186, 42, 185], ⟨areaIndex (5, 7, 9), false, ((mkRat (415773) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [189, 27, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (293089) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [29, 30, 190], ⟨areaIndex (5, 7, 9), true, ((mkRat (306851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [34, 191, 183, 3, 194, 11, 177], ⟨areaIndex (4, 5, 8), true, ((mkRat (144967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [35, 10, 8, 3, 192, 181], ⟨areaIndex (0, 2, 5), true, ((mkRat (1477) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [35, 10, 8, 3, 193, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (311027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 0, 3, true⟩, [42, 198, 186, 185, 69, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (463553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 3, 5, false⟩, [42, 198, 186, 185, 42], ⟨areaIndex (3, 5, 9), false, ((mkRat (307659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [42, 198, 186, 185, 177, 199, 28], ⟨areaIndex (4, 8, 9), true, ((mkRat (241743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 3, 5, true⟩, [195, 190, 186, 21, 188, 19], ⟨areaIndex (3, 5, 9), true, ((mkRat (24971) 125000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 7), 6, 3, 5, true⟩, [196, 190, 30, 29, 19, 205], ⟨areaIndex (3, 5, 6), true, ((mkRat (199917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 7), 6, 4, 5, false⟩, [196, 190, 30, 29, 187, 197], ⟨areaIndex (4, 5, 6), true, ((mkRat (107877) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [9, 200, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (3337) 10000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [191, 201, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (507839) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [14, 206, 207], ⟨areaIndex (3, 4, 5), true, ((mkRat (200397) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [17, 24, 204], ⟨areaIndex (3, 4, 8), true, ((mkRat (427743) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [42, 206, 29], ⟨areaIndex (3, 6, 7), false, ((mkRat (105713) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [42, 186, 205], ⟨areaIndex (5, 7, 9), false, ((mkRat (207371) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [207, 27, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (293877) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 208, 34], ⟨areaIndex (0, 2, 4), true, ((mkRat (152803) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [215, 3, 8, 208, 35], ⟨areaIndex (0, 2, 5), true, ((mkRat (4617) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [7, 3, 8, 209, 35], ⟨areaIndex (0, 3, 5), true, ((mkRat (155519) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [13, 7, 17, 5, 202], ⟨areaIndex (2, 3, 4), true, ((mkRat (23349) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 7, 9⟩), [186, 206, 19, 21, 212], ⟨areaIndex (3, 5, 9), true, ((mkRat (50127) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 7, 8, 9⟩), [22, 219, 24, 19, 43], ⟨areaIndex (3, 7, 9), true, ((mkRat (5073) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 4, 7, 8⟩), [210, 65, 19, 199, 43], ⟨areaIndex (4, 5, 7), true, ((mkRat (47811) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 9⟩), [19, 30, 219, 29, 213], ⟨areaIndex (3, 5, 6), true, ((mkRat (10029) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 9⟩), [221, 30, 214, 29, 213], ⟨areaIndex (4, 5, 6), true, ((mkRat (108781) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 5, 6, 7⟩), [220, 30, 21, 198, 203], ⟨areaIndex (6, 7, 9), true, ((mkRat (4937) 40000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 10, 218, 3, 7, 9, 36], ⟨areaIndex (1, 3, 5), true, ((mkRat (103959) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [9, 216, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (20859) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [225, 217, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (507997) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [211, 7, 39], ⟨areaIndex (0, 4, 8), true, ((mkRat (18941) 62500))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [42, 222, 29], ⟨areaIndex (3, 6, 7), false, ((mkRat (422189) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [220, 42, 219], ⟨areaIndex (5, 7, 9), false, ((mkRat (413801) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [223, 27, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (294781) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [29, 30, 224], ⟨areaIndex (5, 7, 9), true, ((mkRat (12377) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [34, 225, 217, 3, 228, 11, 211], ⟨areaIndex (4, 5, 8), true, ((mkRat (9123) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [35, 10, 8, 3, 226, 215], ⟨areaIndex (0, 2, 5), true, ((mkRat (73877) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [35, 10, 8, 3, 227, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (155537) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 0, 3, true⟩, [42, 232, 220, 219, 69, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (230283) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 3, 5, false⟩, [42, 232, 220, 219, 42], ⟨areaIndex (3, 5, 9), false, ((mkRat (76221) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [42, 232, 220, 219, 211, 233, 28], ⟨areaIndex (4, 8, 9), true, ((mkRat (7663) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 3, 5, true⟩, [229, 224, 220, 21, 222, 19], ⟨areaIndex (3, 5, 9), true, ((mkRat (201077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 7), 6, 3, 5, true⟩, [230, 224, 30, 29, 19, 239], ⟨areaIndex (3, 5, 6), true, ((mkRat (50291) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 7), 6, 4, 5, false⟩, [230, 224, 30, 29, 221, 231], ⟨areaIndex (4, 5, 6), true, ((mkRat (6827) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [9, 234, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (166877) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [225, 235, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (508033) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [14, 240, 241], ⟨areaIndex (3, 4, 5), true, ((mkRat (100849) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [17, 24, 238], ⟨areaIndex (3, 4, 8), true, ((mkRat (26951) 62500))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [42, 240, 29], ⟨areaIndex (3, 6, 7), false, ((mkRat (84321) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [42, 220, 239], ⟨areaIndex (5, 7, 9), false, ((mkRat (25827) 62500))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [241, 27, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (4613) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 242, 34], ⟨areaIndex (0, 2, 4), true, ((mkRat (305651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [249, 3, 8, 242, 35], ⟨areaIndex (0, 2, 5), true, ((mkRat (147767) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [7, 3, 8, 243, 35], ⟨areaIndex (0, 3, 5), true, ((mkRat (311083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [13, 7, 17, 5, 236], ⟨areaIndex (2, 3, 4), true, ((mkRat (47001) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 7, 9⟩), [220, 240, 19, 21, 246], ⟨areaIndex (3, 5, 9), true, ((mkRat (25187) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 7, 8, 9⟩), [22, 253, 24, 19, 43], ⟨areaIndex (3, 7, 9), true, ((mkRat (25393) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 4, 7, 8⟩), [244, 65, 19, 233, 43], ⟨areaIndex (4, 5, 7), true, ((mkRat (192537) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 9⟩), [19, 30, 253, 29, 247], ⟨areaIndex (3, 5, 6), true, ((mkRat (3149) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 9⟩), [255, 30, 248, 29, 247], ⟨areaIndex (4, 5, 6), true, ((mkRat (54887) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 5, 6, 7⟩), [254, 30, 21, 232, 237], ⟨areaIndex (6, 7, 9), true, ((mkRat (15671) 125000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 10, 252, 3, 7, 9, 36], ⟨areaIndex (1, 3, 5), true, ((mkRat (13009) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [9, 250, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (333767) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [259, 251, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (101631) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [245, 7, 39], ⟨areaIndex (0, 4, 8), true, ((mkRat (306529) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [42, 256, 29], ⟨areaIndex (3, 6, 7), false, ((mkRat (421233) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [254, 42, 253], ⟨areaIndex (5, 7, 9), false, ((mkRat (412701) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [257, 27, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (147887) 500000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [29, 30, 258], ⟨areaIndex (5, 7, 9), true, ((mkRat (38921) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [34, 259, 251, 3, 262, 11, 245], ⟨areaIndex (4, 5, 8), true, ((mkRat (36669) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [35, 10, 8, 3, 260, 249], ⟨areaIndex (0, 2, 5), true, ((mkRat (14777) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [35, 10, 8, 3, 261, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (311111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 0, 3, true⟩, [42, 266, 254, 253, 69, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (91663) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 3, 5, false⟩, [42, 266, 254, 253, 42], ⟨areaIndex (3, 5, 9), false, ((mkRat (302829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [42, 266, 254, 253, 245, 267, 28], ⟨areaIndex (4, 8, 9), true, ((mkRat (49549) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 3, 5, true⟩, [263, 258, 254, 21, 256, 19], ⟨areaIndex (3, 5, 9), true, ((mkRat (100909) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 7), 6, 3, 5, true⟩, [264, 258, 30, 29, 19, 273], ⟨areaIndex (3, 5, 6), true, ((mkRat (201867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 7), 6, 4, 5, false⟩, [264, 258, 30, 29, 255, 265], ⟨areaIndex (4, 5, 6), true, ((mkRat (55019) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [9, 268, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (33377) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [259, 269, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (508183) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [14, 274, 275], ⟨areaIndex (3, 4, 5), true, ((mkRat (80981) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [17, 24, 272], ⟨areaIndex (3, 4, 8), true, ((mkRat (86749) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [42, 274, 29], ⟨areaIndex (3, 6, 7), false, ((mkRat (210451) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [42, 254, 273], ⟨areaIndex (5, 7, 9), false, ((mkRat (412379) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [275, 27, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (148019) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 276, 34], ⟨areaIndex (0, 2, 4), true, ((mkRat (61133) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [283, 3, 8, 276, 35], ⟨areaIndex (0, 2, 5), true, ((mkRat (73887) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [7, 3, 8, 277, 35], ⟨areaIndex (0, 3, 5), true, ((mkRat (311117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [13, 7, 17, 5, 270], ⟨areaIndex (2, 3, 4), true, ((mkRat (188927) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 7, 9⟩), [254, 274, 19, 21, 280], ⟨areaIndex (3, 5, 9), true, ((mkRat (25257) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 7, 8, 9⟩), [22, 287, 24, 19, 43], ⟨areaIndex (3, 7, 9), true, ((mkRat (20327) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 4, 7, 8⟩), [278, 65, 19, 267, 43], ⟨areaIndex (4, 5, 7), true, ((mkRat (96697) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 9⟩), [19, 30, 287, 29, 281], ⟨areaIndex (3, 5, 6), true, ((mkRat (202079) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 9⟩), [289, 30, 282, 29, 281], ⟨areaIndex (4, 5, 6), true, ((mkRat (110377) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 5, 6, 7⟩), [288, 30, 21, 266, 271], ⟨areaIndex (6, 7, 9), true, ((mkRat (63417) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 10, 286, 3, 7, 9, 36], ⟨areaIndex (1, 3, 5), true, ((mkRat (52079) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [9, 284, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (166887) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [293, 285, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (20331) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [279, 7, 39], ⟨areaIndex (0, 4, 8), true, ((mkRat (154529) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [42, 290, 29], ⟨areaIndex (3, 6, 7), false, ((mkRat (42069) 100000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [288, 42, 287], ⟨areaIndex (5, 7, 9), false, ((mkRat (206039) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [291, 27, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (296377) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [29, 30, 292], ⟨areaIndex (5, 7, 9), true, ((mkRat (156417) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [34, 293, 285, 3, 296, 11, 279], ⟨areaIndex (4, 5, 8), true, ((mkRat (147193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [35, 10, 8, 3, 294, 283], ⟨areaIndex (0, 2, 5), true, ((mkRat (5911) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [35, 10, 8, 3, 295, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (155569) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 0, 3, true⟩, [42, 300, 288, 287, 69, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (456617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 3, 5, false⟩, [42, 300, 288, 287, 42], ⟨areaIndex (3, 5, 9), false, ((mkRat (3013) 10000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [42, 300, 288, 287, 279, 301, 28], ⟨areaIndex (4, 8, 9), true, ((mkRat (249621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 3, 5, true⟩, [297, 292, 288, 21, 290, 19], ⟨areaIndex (3, 5, 9), true, ((mkRat (202239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 7), 6, 3, 5, true⟩, [298, 292, 30, 29, 19, 307], ⟨areaIndex (3, 5, 6), true, ((mkRat (50567) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 7), 6, 4, 5, false⟩, [298, 292, 30, 29, 289, 299], ⟨areaIndex (4, 5, 6), true, ((mkRat (55267) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [9, 302, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (13351) 40000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [293, 303, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (63537) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [14, 308, 309], ⟨areaIndex (3, 4, 5), true, ((mkRat (202901) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [17, 24, 306], ⟨areaIndex (3, 4, 8), true, ((mkRat (435621) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [42, 308, 29], ⟨areaIndex (3, 6, 7), false, ((mkRat (420501) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [42, 288, 307], ⟨areaIndex (5, 7, 9), false, ((mkRat (82379) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [309, 27, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (148267) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 310, 34], ⟨areaIndex (0, 2, 4), true, ((mkRat (305669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [317, 3, 8, 310, 35], ⟨areaIndex (0, 2, 5), true, ((mkRat (2309) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [7, 3, 8, 311, 35], ⟨areaIndex (0, 3, 5), true, ((mkRat (311143) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [13, 7, 17, 5, 304], ⟨areaIndex (2, 3, 4), true, ((mkRat (18963) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 7, 9⟩), [288, 308, 19, 21, 314], ⟨areaIndex (3, 5, 9), true, ((mkRat (25297) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 7, 8, 9⟩), [22, 321, 24, 19, 43], ⟨areaIndex (3, 7, 9), true, ((mkRat (12709) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 4, 7, 8⟩), [312, 65, 19, 301, 43], ⟨areaIndex (4, 5, 7), true, ((mkRat (38797) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 9⟩), [19, 30, 321, 29, 315], ⟨areaIndex (3, 5, 6), true, ((mkRat (50597) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 9⟩), [323, 30, 316, 29, 315], ⟨areaIndex (4, 5, 6), true, ((mkRat (3461) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 5, 6, 7⟩), [322, 30, 21, 300, 305], ⟨areaIndex (6, 7, 9), true, ((mkRat (63971) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 10, 320, 3, 7, 9, 36], ⟨areaIndex (1, 3, 5), true, ((mkRat (104223) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [9, 318, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (20861) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [327, 319, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (254183) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [313, 7, 39], ⟨areaIndex (0, 4, 8), true, ((mkRat (155467) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [42, 324, 29], ⟨areaIndex (3, 6, 7), false, ((mkRat (420381) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [322, 42, 321], ⟨areaIndex (5, 7, 9), false, ((mkRat (411721) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [325, 27, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (18547) 62500))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [29, 30, 326], ⟨areaIndex (5, 7, 9), true, ((mkRat (156971) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [34, 327, 319, 3, 330, 11, 313], ⟨areaIndex (4, 5, 8), true, ((mkRat (147577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [35, 10, 8, 3, 329, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (311159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 0, 3, true⟩, [42, 334, 322, 321, 69, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (56917) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [42, 334, 322, 321, 313, 335, 28], ⟨areaIndex (4, 8, 9), true, ((mkRat (62757) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 3, 5, true⟩, [331, 326, 322, 21, 324, 19], ⟨areaIndex (3, 5, 9), true, ((mkRat (202481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 7), 6, 3, 5, true⟩, [332, 326, 30, 29, 19, 339], ⟨areaIndex (3, 5, 6), true, ((mkRat (101249) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 7), 6, 4, 5, false⟩, [332, 326, 30, 29, 323, 333], ⟨areaIndex (4, 5, 6), true, ((mkRat (1732) 15625))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [327, 336, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (254191) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [14, 340, 341], ⟨areaIndex (3, 4, 5), true, ((mkRat (203173) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [17, 24, 338], ⟨areaIndex (3, 4, 8), true, ((mkRat (109257) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [42, 340, 29], ⟨areaIndex (3, 6, 7), false, ((mkRat (420271) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 328, 34], ⟨areaIndex (0, 2, 4), true, ((mkRat (30567) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [7, 3, 8, 342, 35], ⟨areaIndex (0, 3, 5), true, ((mkRat (311163) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [13, 7, 17, 5, 337], ⟨areaIndex (2, 3, 4), true, ((mkRat (190163) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 7, 9⟩), [322, 340, 19, 21, 345], ⟨areaIndex (3, 5, 9), true, ((mkRat (633) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 7, 8, 9⟩), [22, 349, 24, 19, 43], ⟨areaIndex (3, 7, 9), true, ((mkRat (101693) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 10, 348, 3, 7, 9, 36], ⟨areaIndex (1, 3, 5), true, ((mkRat (104273) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 3 4 5 8), [343, 33, 335, 350, 344, 334, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (231729) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [351, 347, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (127109) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [17, 350, 352], ⟨areaIndex (3, 4, 7), true, ((mkRat (213211) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(8, 4, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 4) true), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 4, 8) false .box), ((mkRat (394577) 500000))⟩, ⟨.seed (.cost (2, 3, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (22557383) 28343750))⟩⟩) ⟨areaIndex (3, 4, 8), areaIndex (2, 3, 8), areaIndex (2, 4, 8), (mkRat (20164) 15625)⟩, [344, 41], ⟨areaIndex (2, 4, 8), true, ((mkRat (19669) 100000))⟩⟩]⟩,
   ⟨[⟨.endpoint 346 (0, 2, 4) true, [((mkRat (-30567) 100000), []), (1, [1])]⟩,
    ⟨.endpoint 328 (0, 1, 2) false, [((mkRat (-20861) 62500), []), (1, [0, 1])]⟩,
    ⟨.endpoint 353 (0, 1, 3) false, [((mkRat (-127109) 250000), []), (1, [0])]⟩,
    ⟨.endpoint 4 (0, 1, 7) false, [((mkRat (-347) 500), []), (1, [0, 8])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-279) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 355 (2, 4, 8) false, [((mkRat (-19669) 100000), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 354 (3, 4, 7) false, [((mkRat (-713211) 500000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 344 (3, 4, 8) false, [((mkRat (-359257) 250000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 28 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 11 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 3 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 45 (0, 1, 5) false, [((mkRat (108211) 500000), []), (-1, [0, 4])]⟩,
    ⟨.endpoint 9 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 318 (0, 2, 5) true, [((mkRat (-2309) 15625), []), (1, [1, 5])]⟩,
    ⟨.endpoint 19 (3, 5, 7) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩],
    [⟨0, 1, true, ((mkRat (30567) 100000))⟩,
    ⟨1, 0, true, ((mkRat (20861) 62500))⟩,
    ⟨1, 1, true, ((mkRat (20861) 62500))⟩,
    ⟨2, 0, true, ((mkRat (127109) 250000))⟩,
    ⟨3, 0, true, ((mkRat (347) 500))⟩,
    ⟨3, 8, true, ((mkRat (347) 500))⟩,
    ⟨4, 3, true, ((mkRat (279) 1000))⟩,
    ⟨5, 10, true, ((mkRat (47569) 100000))⟩,
    ⟨6, 2, false, ((mkRat (290729) 1000000))⟩,
    ⟨6, 8, true, ((mkRat (842819) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (684431) 1000000))⟩,
    ⟨7, 2, false, ((mkRat (275429) 1000000))⟩,
    ⟨7, 3, false, ((mkRat (80063) 200000))⟩,
    ⟨7, 10, true, ((mkRat (760839) 1000000))⟩,
    ⟨7, 11, true, ((mkRat (211847) 250000))⟩,
    ⟨8, 9, false, ((mkRat (845811) 1000000))⟩,
    ⟨9, 0, false, ((mkRat (933781) 1000000))⟩,
    ⟨10, 4, true, ((mkRat (19919) 200000))⟩,
    ⟨11, 4, false, ((mkRat (38981) 125000))⟩,
    ⟨12, 5, false, ((mkRat (373891) 500000))⟩,
    ⟨13, 5, true, ((mkRat (2309) 15625))⟩],
    [((mkRat (347) 500), (mkRat (933781) 1000000)), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (275429) 1000000)), ((mkRat (279) 1000), (mkRat (80063) 200000)), ((mkRat (19919) 200000), (mkRat (38981) 125000)), ((mkRat (2309) 15625), (mkRat (373891) 500000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (842819) 1000000), 1), ((mkRat (684431) 1000000), (mkRat (845811) 1000000)), ((mkRat (760839) 1000000), (mkRat (441077) 500000)), ((mkRat (211847) 250000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmmpppmpmEnd : CoordinateLeaf := ⟨bittt_node_rmmpppmpmStage0, 14⟩

def bittt_node_rmmpppmpmStage0Input : Box := [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (655111) 1000000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmmpppmpmStage0Facts0 : List SFact := (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmmpppmpmStage0SignData1 : List SignStep := (bittt_node_rmmpppmpmStage0.signs.drop 0).take 8
def bittt_node_rmmpppmpmStage0Facts1 : List SFact := bittt_node_rmmpppmpmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppmpmStage0Facts0
theorem bittt_node_rmmpppmpmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts0 bittt_node_rmmpppmpmStage0SignData1 = some bittt_node_rmmpppmpmStage0Facts1 := by
  decide +kernel

def bittt_node_rmmpppmpmStage0SignData2 : List SignStep := (bittt_node_rmmpppmpmStage0.signs.drop 8).take 8
def bittt_node_rmmpppmpmStage0Facts2 : List SFact := bittt_node_rmmpppmpmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppmpmStage0Facts1
theorem bittt_node_rmmpppmpmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts1 bittt_node_rmmpppmpmStage0SignData2 = some bittt_node_rmmpppmpmStage0Facts2 := by
  decide +kernel

def bittt_node_rmmpppmpmStage0SignData3 : List SignStep := (bittt_node_rmmpppmpmStage0.signs.drop 16).take 8
def bittt_node_rmmpppmpmStage0Facts3 : List SFact := bittt_node_rmmpppmpmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppmpmStage0Facts2
theorem bittt_node_rmmpppmpmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts2 bittt_node_rmmpppmpmStage0SignData3 = some bittt_node_rmmpppmpmStage0Facts3 := by
  decide +kernel

def bittt_node_rmmpppmpmStage0SignData4 : List SignStep := (bittt_node_rmmpppmpmStage0.signs.drop 24).take 8
def bittt_node_rmmpppmpmStage0Facts4 : List SFact := bittt_node_rmmpppmpmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppmpmStage0Facts3
theorem bittt_node_rmmpppmpmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts3 bittt_node_rmmpppmpmStage0SignData4 = some bittt_node_rmmpppmpmStage0Facts4 := by
  decide +kernel

def bittt_node_rmmpppmpmStage0SignData5 : List SignStep := (bittt_node_rmmpppmpmStage0.signs.drop 32).take 8
def bittt_node_rmmpppmpmStage0Facts5 : List SFact := bittt_node_rmmpppmpmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppmpmStage0Facts4
theorem bittt_node_rmmpppmpmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts4 bittt_node_rmmpppmpmStage0SignData5 = some bittt_node_rmmpppmpmStage0Facts5 := by
  decide +kernel

def bittt_node_rmmpppmpmStage0SignData6 : List SignStep := (bittt_node_rmmpppmpmStage0.signs.drop 40).take 1
def bittt_node_rmmpppmpmStage0Facts6 : List SFact := bittt_node_rmmpppmpmStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppmpmStage0Facts5
theorem bittt_node_rmmpppmpmStage0Signs6_checked :
    replaySigns .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts5 bittt_node_rmmpppmpmStage0SignData6 = some bittt_node_rmmpppmpmStage0Facts6 := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts0 bittt_node_rmmpppmpmStage0.signs = some bittt_node_rmmpppmpmStage0Facts6 := by
  let chunks := bittt_node_rmmpppmpmStage0SignData1 ++ (bittt_node_rmmpppmpmStage0SignData2 ++ (bittt_node_rmmpppmpmStage0SignData3 ++ (bittt_node_rmmpppmpmStage0SignData4 ++ (bittt_node_rmmpppmpmStage0SignData5 ++ (bittt_node_rmmpppmpmStage0SignData6)))))
  have hSteps : chunks = bittt_node_rmmpppmpmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts0 steps = some bittt_node_rmmpppmpmStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rmmpppmpmStage0Signs1_checked (replaySigns_compose bittt_node_rmmpppmpmStage0Signs2_checked (replaySigns_compose bittt_node_rmmpppmpmStage0Signs3_checked (replaySigns_compose bittt_node_rmmpppmpmStage0Signs4_checked (replaySigns_compose bittt_node_rmmpppmpmStage0Signs5_checked (bittt_node_rmmpppmpmStage0Signs6_checked))))))

theorem bittt_node_rmmpppmpmStage0Seeds0_checked :
    (listSlice bittt_node_rmmpppmpmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Seeds1_checked :
    (listSlice bittt_node_rmmpppmpmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Seeds2_checked :
    (listSlice bittt_node_rmmpppmpmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Seeds3_checked :
    (listSlice bittt_node_rmmpppmpmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Seeds4_checked :
    (listSlice bittt_node_rmmpppmpmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Seeds5_checked :
    (listSlice bittt_node_rmmpppmpmStage0.area.seeds (40,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Seeds_checked : bittt_node_rmmpppmpmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppmpmStage0Seeds0_checked, bittt_node_rmmpppmpmStage0Seeds1_checked, bittt_node_rmmpppmpmStage0Seeds2_checked, bittt_node_rmmpppmpmStage0Seeds3_checked, bittt_node_rmmpppmpmStage0Seeds4_checked, bittt_node_rmmpppmpmStage0Seeds5_checked]

def bittt_node_rmmpppmpmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (279) 1000))⟩,
    ⟨13, true, ((mkRat (307607) 1000000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (347) 500))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (279) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨134, false, ((mkRat (176582786893) 226750000000))⟩,
    ⟨238, false, ((mkRat (709690549) 1000000000))⟩,
    ⟨357, false, ((mkRat (17894203) 25000000))⟩,
    ⟨358, false, ((mkRat (409959195167) 500000000000))⟩,
    ⟨579, false, ((mkRat (12696254241) 25000000000))⟩,
    ⟨15, false, ((mkRat (108211) 500000))⟩,
    ⟨367, false, ((mkRat (529769) 1000000))⟩,
    ⟨359, false, ((mkRat (343769) 1000000))⟩,
    ⟨25, true, ((mkRat (64477) 500000))⟩,
    ⟨35, true, ((mkRat (66191) 250000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨359, true, ((mkRat (34539) 250000))⟩,
    ⟨379, true, ((mkRat (23597) 250000))⟩,
    ⟨48, true, ((mkRat (200037) 1000000))⟩,
    ⟨356, true, ((mkRat (38097) 250000))⟩,
    ⟨589, true, ((mkRat (57693) 200000))⟩,
    ⟨489, true, ((mkRat (38379) 250000))⟩,
    ⟨679, true, ((mkRat (25253) 250000))⟩,
    ⟨135, true, ((mkRat (24571) 250000))⟩,
    ⟨12, true, ((mkRat (157477) 500000))⟩,
    ⟨13, true, ((mkRat (28503) 62500))⟩,
    ⟨348, true, ((mkRat (84879) 250000))⟩,
    ⟨367, false, ((mkRat (470381) 1000000))⟩,
    ⟨579, false, ((mkRat (19329) 40000))⟩,
    ⟨579, true, ((mkRat (71753) 250000))⟩,
    ⟨578, true, ((mkRat (140217) 1000000))⟩,
    ⟨458, true, ((mkRat (63223) 500000))⟩,
    ⟨25, true, ((mkRat (137263) 1000000))⟩,
    ⟨35, true, ((mkRat (299069) 1000000))⟩,
    ⟨35, false, ((mkRat (766901) 1000000))⟩,
    ⟨39, false, ((mkRat (487017) 1000000))⟩,
    ⟨359, false, ((mkRat (334369) 1000000))⟩,
    ⟨489, true, ((mkRat (196259) 1000000))⟩,
    ⟨359, true, ((mkRat (16779) 100000))⟩,
    ⟨356, true, ((mkRat (165857) 1000000))⟩,
    ⟨12, true, ((mkRat (323263) 1000000))⟩,
    ⟨13, true, ((mkRat (490353) 1000000))⟩,
    ⟨345, true, ((mkRat (351857) 1000000))⟩,
    ⟨348, true, ((mkRat (382259) 1000000))⟩,
    ⟨367, false, ((mkRat (28557) 62500))⟩,
    ⟨579, false, ((mkRat (453591) 1000000))⟩,
    ⟨24, true, ((mkRat (296859) 1000000))⟩,
    ⟨25, true, ((mkRat (14331) 100000))⟩,
    ⟨35, true, ((mkRat (306997) 1000000))⟩,
    ⟨234, true, ((mkRat (177793) 1000000))⟩,
    ⟨359, true, ((mkRat (175519) 1000000))⟩,
    ⟨379, true, ((mkRat (789) 8000))⟩,
    ⟨457, true, ((mkRat (167199) 1000000))⟩,
    ⟨356, true, ((mkRat (178277) 1000000))⟩,
    ⟨679, true, ((mkRat (107259) 1000000))⟩,
    ⟨135, true, ((mkRat (103123) 1000000))⟩,
    ⟨12, true, ((mkRat (32931) 100000))⟩,
    ⟨13, true, ((mkRat (6289) 12500))⟩,
    ⟨48, true, ((mkRat (64393) 250000))⟩,
    ⟨367, false, ((mkRat (111123) 250000))⟩,
    ⟨579, false, ((mkRat (3533) 8000))⟩,
    ⟨579, true, ((mkRat (293259) 1000000))⟩,
    ⟨458, true, ((mkRat (17109) 125000))⟩,
    ⟨25, true, ((mkRat (36177) 250000))⟩,
    ⟨35, true, ((mkRat (309947) 1000000))⟩,
    ⟨39, false, ((mkRat (479457) 1000000))⟩,
    ⟨359, false, ((mkRat (64777) 200000))⟩,
    ⟨489, true, ((mkRat (108779) 500000))⟩,
    ⟨359, true, ((mkRat (4619) 25000))⟩,
    ⟨356, true, ((mkRat (92527) 500000))⟩,
    ⟨456, true, ((mkRat (93963) 1000000))⟩,
    ⟨12, true, ((mkRat (82677) 250000))⟩,
    ⟨13, true, ((mkRat (50607) 100000))⟩,
    ⟨345, true, ((mkRat (372017) 1000000))⟩,
    ⟨348, true, ((mkRat (201779) 500000))⟩,
    ⟨367, false, ((mkRat (87543) 200000))⟩,
    ⟨579, false, ((mkRat (6756) 15625))⟩,
    ⟨459, true, ((mkRat (279963) 1000000))⟩,
    ⟨24, true, ((mkRat (303099) 1000000))⟩,
    ⟨25, true, ((mkRat (146473) 1000000))⟩,
    ⟨35, true, ((mkRat (310629) 1000000))⟩,
    ⟨234, true, ((mkRat (45149) 250000))⟩,
    ⟨359, true, ((mkRat (47287) 250000))⟩,
    ⟨379, true, ((mkRat (100171) 1000000))⟩,
    ⟨457, true, ((mkRat (179471) 1000000))⟩,
    ⟨356, true, ((mkRat (189953) 1000000))⟩,
    ⟨456, true, ((mkRat (49409) 500000))⟩,
    ⟨679, true, ((mkRat (112969) 1000000))⟩,
    ⟨135, true, ((mkRat (103383) 1000000))⟩,
    ⟨12, true, ((mkRat (332473) 1000000))⟩,
    ⟨13, true, ((mkRat (126753) 250000))⟩,
    ⟨48, true, ((mkRat (278871) 1000000))⟩,
    ⟨367, false, ((mkRat (27051) 62500))⟩,
    ⟨579, false, ((mkRat (8529) 20000))⟩,
    ⟨459, true, ((mkRat (142409) 500000))⟩,
    ⟨579, true, ((mkRat (298969) 1000000))⟩,
    ⟨458, true, ((mkRat (141097) 1000000))⟩,
    ⟨25, true, ((mkRat (146881) 1000000))⟩,
    ⟨35, true, ((mkRat (310847) 1000000))⟩,
    ⟨39, false, ((mkRat (23637) 50000))⟩,
    ⟨359, false, ((mkRat (316629) 1000000))⟩,
    ⟨489, true, ((mkRat (28681) 125000))⟩,
    ⟨359, true, ((mkRat (193083) 1000000))⟩,
    ⟨356, true, ((mkRat (96727) 500000))⟩,
    ⟨456, true, ((mkRat (101251) 1000000))⟩,
    ⟨12, true, ((mkRat (332881) 1000000))⟩,
    ⟨13, true, ((mkRat (50723) 100000))⟩,
    ⟨345, true, ((mkRat (77541) 200000))⟩,
    ⟨348, true, ((mkRat (51931) 125000))⟩,
    ⟨367, false, ((mkRat (85863) 200000))⟩,
    ⟨579, false, ((mkRat (84503) 200000))⟩,
    ⟨459, true, ((mkRat (287251) 1000000))⟩,
    ⟨24, true, ((mkRat (7623) 25000))⟩,
    ⟨25, true, ((mkRat (36849) 250000))⟩,
    ⟨35, true, ((mkRat (310897) 1000000))⟩,
    ⟨234, true, ((mkRat (91581) 500000))⟩,
    ⟨359, true, ((mkRat (7819) 40000))⟩,
    ⟨379, true, ((mkRat (100889) 1000000))⟩,
    ⟨457, true, ((mkRat (18573) 100000))⟩,
    ⟨356, true, ((mkRat (97891) 500000))⟩,
    ⟨456, true, ((mkRat (26027) 250000))⟩,
    ⟨679, true, ((mkRat (23489) 200000))⟩,
    ⟨135, true, ((mkRat (51811) 500000))⟩,
    ⟨12, true, ((mkRat (83349) 250000))⟩,
    ⟨13, true, ((mkRat (507519) 1000000))⟩,
    ⟨48, true, ((mkRat (290761) 1000000))⟩,
    ⟨367, false, ((mkRat (426987) 1000000))⟩,
    ⟨579, false, ((mkRat (83881) 200000))⟩,
    ⟨459, true, ((mkRat (72527) 250000))⟩,
    ⟨579, true, ((mkRat (60689) 200000))⟩,
    ⟨458, true, ((mkRat (3587) 25000))⟩,
    ⟨25, true, ((mkRat (29503) 200000))⟩,
    ⟨35, true, ((mkRat (77741) 250000))⟩,
    ⟨39, false, ((mkRat (93503) 200000))⟩,
    ⟨359, false, ((mkRat (62287) 200000))⟩,
    ⟨489, true, ((mkRat (118407) 500000))⟩,
    ⟨359, true, ((mkRat (24677) 125000))⟩,
    ⟨356, true, ((mkRat (6177) 31250))⟩,
    ⟨456, true, ((mkRat (105513) 1000000))⟩,
    ⟨12, true, ((mkRat (66703) 200000))⟩,
    ⟨13, true, ((mkRat (253793) 500000))⟩,
    ⟨345, true, ((mkRat (396177) 1000000))⟩,
    ⟨348, true, ((mkRat (211407) 500000))⟩,
    ⟨367, false, ((mkRat (85021) 200000))⟩,
    ⟨579, false, ((mkRat (52183) 125000))⟩,
    ⟨459, true, ((mkRat (291513) 1000000))⟩,
    ⟨24, true, ((mkRat (305451) 1000000))⟩,
    ⟨25, true, ((mkRat (29533) 200000))⟩,
    ⟨35, true, ((mkRat (310979) 1000000))⟩,
    ⟨234, true, ((mkRat (185209) 1000000))⟩,
    ⟨359, true, ((mkRat (198737) 1000000))⟩,
    ⟨379, true, ((mkRat (101259) 1000000))⟩,
    ⟨457, true, ((mkRat (47299) 250000))⟩,
    ⟨356, true, ((mkRat (99439) 500000))⟩,
    ⟨456, true, ((mkRat (107089) 1000000))⟩,
    ⟨679, true, ((mkRat (120851) 1000000))⟩,
    ⟨135, true, ((mkRat (25953) 250000))⟩,
    ⟨12, true, ((mkRat (66733) 200000))⟩,
    ⟨13, true, ((mkRat (507791) 1000000))⟩,
    ⟨48, true, ((mkRat (298127) 1000000))⟩,
    ⟨367, false, ((mkRat (423891) 1000000))⟩,
    ⟨579, false, ((mkRat (415773) 1000000))⟩,
    ⟨459, true, ((mkRat (293089) 1000000))⟩,
    ⟨579, true, ((mkRat (306851) 1000000))⟩,
    ⟨458, true, ((mkRat (144967) 1000000))⟩,
    ⟨25, true, ((mkRat (1477) 10000))⟩,
    ⟨35, true, ((mkRat (311027) 1000000))⟩,
    ⟨39, false, ((mkRat (463553) 1000000))⟩,
    ⟨359, false, ((mkRat (307659) 1000000))⟩,
    ⟨489, true, ((mkRat (241743) 1000000))⟩,
    ⟨359, true, ((mkRat (24971) 125000))⟩,
    ⟨356, true, ((mkRat (199917) 1000000))⟩,
    ⟨456, true, ((mkRat (107877) 1000000))⟩,
    ⟨12, true, ((mkRat (3337) 10000))⟩,
    ⟨13, true, ((mkRat (507839) 1000000))⟩,
    ⟨345, true, ((mkRat (200397) 500000))⟩,
    ⟨348, true, ((mkRat (427743) 1000000))⟩,
    ⟨367, false, ((mkRat (105713) 250000))⟩,
    ⟨579, false, ((mkRat (207371) 500000))⟩,
    ⟨459, true, ((mkRat (293877) 1000000))⟩,
    ⟨24, true, ((mkRat (152803) 500000))⟩,
    ⟨25, true, ((mkRat (4617) 31250))⟩,
    ⟨35, true, ((mkRat (155519) 500000))⟩,
    ⟨234, true, ((mkRat (23349) 125000))⟩,
    ⟨359, true, ((mkRat (50127) 250000))⟩,
    ⟨379, true, ((mkRat (5073) 50000))⟩,
    ⟨457, true, ((mkRat (47811) 250000))⟩,
    ⟨356, true, ((mkRat (10029) 50000))⟩,
    ⟨456, true, ((mkRat (108781) 1000000))⟩,
    ⟨679, true, ((mkRat (4937) 40000))⟩,
    ⟨135, true, ((mkRat (103959) 1000000))⟩,
    ⟨12, true, ((mkRat (20859) 62500))⟩,
    ⟨13, true, ((mkRat (507997) 1000000))⟩,
    ⟨48, true, ((mkRat (18941) 62500))⟩,
    ⟨367, false, ((mkRat (422189) 1000000))⟩,
    ⟨579, false, ((mkRat (413801) 1000000))⟩,
    ⟨459, true, ((mkRat (294781) 1000000))⟩,
    ⟨579, true, ((mkRat (12377) 40000))⟩,
    ⟨458, true, ((mkRat (9123) 62500))⟩,
    ⟨25, true, ((mkRat (73877) 500000))⟩,
    ⟨35, true, ((mkRat (155537) 500000))⟩,
    ⟨39, false, ((mkRat (230283) 500000))⟩,
    ⟨359, false, ((mkRat (76221) 250000))⟩,
    ⟨489, true, ((mkRat (7663) 31250))⟩,
    ⟨359, true, ((mkRat (201077) 1000000))⟩,
    ⟨356, true, ((mkRat (50291) 250000))⟩,
    ⟨456, true, ((mkRat (6827) 62500))⟩,
    ⟨12, true, ((mkRat (166877) 500000))⟩,
    ⟨13, true, ((mkRat (508033) 1000000))⟩,
    ⟨345, true, ((mkRat (100849) 250000))⟩,
    ⟨348, true, ((mkRat (26951) 62500))⟩,
    ⟨367, false, ((mkRat (84321) 200000))⟩,
    ⟨579, false, ((mkRat (25827) 62500))⟩,
    ⟨459, true, ((mkRat (4613) 15625))⟩,
    ⟨24, true, ((mkRat (305651) 1000000))⟩,
    ⟨25, true, ((mkRat (147767) 1000000))⟩,
    ⟨35, true, ((mkRat (311083) 1000000))⟩,
    ⟨234, true, ((mkRat (47001) 250000))⟩,
    ⟨359, true, ((mkRat (25187) 125000))⟩,
    ⟨379, true, ((mkRat (25393) 250000))⟩,
    ⟨457, true, ((mkRat (192537) 1000000))⟩,
    ⟨356, true, ((mkRat (3149) 15625))⟩,
    ⟨456, true, ((mkRat (54887) 500000))⟩,
    ⟨679, true, ((mkRat (15671) 125000))⟩,
    ⟨135, true, ((mkRat (13009) 125000))⟩,
    ⟨12, true, ((mkRat (333767) 1000000))⟩,
    ⟨13, true, ((mkRat (101631) 200000))⟩,
    ⟨48, true, ((mkRat (306529) 1000000))⟩,
    ⟨367, false, ((mkRat (421233) 1000000))⟩,
    ⟨579, false, ((mkRat (412701) 1000000))⟩,
    ⟨459, true, ((mkRat (147887) 500000))⟩,
    ⟨579, true, ((mkRat (38921) 125000))⟩,
    ⟨458, true, ((mkRat (36669) 250000))⟩,
    ⟨25, true, ((mkRat (14777) 100000))⟩,
    ⟨35, true, ((mkRat (311111) 1000000))⟩,
    ⟨39, false, ((mkRat (91663) 200000))⟩,
    ⟨359, false, ((mkRat (302829) 1000000))⟩,
    ⟨489, true, ((mkRat (49549) 200000))⟩,
    ⟨359, true, ((mkRat (100909) 500000))⟩,
    ⟨356, true, ((mkRat (201867) 1000000))⟩,
    ⟨456, true, ((mkRat (55019) 500000))⟩,
    ⟨12, true, ((mkRat (33377) 100000))⟩,
    ⟨13, true, ((mkRat (508183) 1000000))⟩,
    ⟨345, true, ((mkRat (80981) 200000))⟩,
    ⟨348, true, ((mkRat (86749) 200000))⟩,
    ⟨367, false, ((mkRat (210451) 500000))⟩,
    ⟨579, false, ((mkRat (412379) 1000000))⟩,
    ⟨459, true, ((mkRat (148019) 500000))⟩,
    ⟨24, true, ((mkRat (61133) 200000))⟩,
    ⟨25, true, ((mkRat (73887) 500000))⟩,
    ⟨35, true, ((mkRat (311117) 1000000))⟩,
    ⟨234, true, ((mkRat (188927) 1000000))⟩,
    ⟨359, true, ((mkRat (25257) 125000))⟩,
    ⟨379, true, ((mkRat (20327) 200000))⟩,
    ⟨457, true, ((mkRat (96697) 500000))⟩,
    ⟨356, true, ((mkRat (202079) 1000000))⟩,
    ⟨456, true, ((mkRat (110377) 1000000))⟩,
    ⟨679, true, ((mkRat (63417) 500000))⟩,
    ⟨135, true, ((mkRat (52079) 500000))⟩,
    ⟨12, true, ((mkRat (166887) 500000))⟩,
    ⟨13, true, ((mkRat (20331) 40000))⟩,
    ⟨48, true, ((mkRat (154529) 500000))⟩,
    ⟨367, false, ((mkRat (42069) 100000))⟩,
    ⟨579, false, ((mkRat (206039) 500000))⟩,
    ⟨459, true, ((mkRat (296377) 1000000))⟩,
    ⟨579, true, ((mkRat (156417) 500000))⟩,
    ⟨458, true, ((mkRat (147193) 1000000))⟩,
    ⟨25, true, ((mkRat (5911) 40000))⟩,
    ⟨35, true, ((mkRat (155569) 500000))⟩,
    ⟨39, false, ((mkRat (456617) 1000000))⟩,
    ⟨359, false, ((mkRat (3013) 10000))⟩,
    ⟨489, true, ((mkRat (249621) 1000000))⟩,
    ⟨359, true, ((mkRat (202239) 1000000))⟩,
    ⟨356, true, ((mkRat (50567) 250000))⟩,
    ⟨456, true, ((mkRat (55267) 500000))⟩,
    ⟨12, true, ((mkRat (13351) 40000))⟩,
    ⟨13, true, ((mkRat (63537) 125000))⟩,
    ⟨345, true, ((mkRat (202901) 500000))⟩,
    ⟨348, true, ((mkRat (435621) 1000000))⟩,
    ⟨367, false, ((mkRat (420501) 1000000))⟩,
    ⟨579, false, ((mkRat (82379) 200000))⟩,
    ⟨459, true, ((mkRat (148267) 500000))⟩,
    ⟨24, true, ((mkRat (305669) 1000000))⟩,
    ⟨25, true, ((mkRat (2309) 15625))⟩,
    ⟨35, true, ((mkRat (311143) 1000000))⟩,
    ⟨234, true, ((mkRat (18963) 100000))⟩,
    ⟨359, true, ((mkRat (25297) 125000))⟩,
    ⟨379, true, ((mkRat (12709) 125000))⟩,
    ⟨457, true, ((mkRat (38797) 200000))⟩,
    ⟨356, true, ((mkRat (50597) 250000))⟩,
    ⟨456, true, ((mkRat (3461) 31250))⟩,
    ⟨679, true, ((mkRat (63971) 500000))⟩,
    ⟨135, true, ((mkRat (104223) 1000000))⟩,
    ⟨12, true, ((mkRat (20861) 62500))⟩,
    ⟨13, true, ((mkRat (254183) 500000))⟩,
    ⟨48, true, ((mkRat (155467) 500000))⟩,
    ⟨367, false, ((mkRat (420381) 1000000))⟩,
    ⟨579, false, ((mkRat (411721) 1000000))⟩,
    ⟨459, true, ((mkRat (18547) 62500))⟩,
    ⟨579, true, ((mkRat (156971) 500000))⟩,
    ⟨458, true, ((mkRat (147577) 1000000))⟩,
    ⟨35, true, ((mkRat (311159) 1000000))⟩,
    ⟨39, false, ((mkRat (56917) 125000))⟩,
    ⟨489, true, ((mkRat (62757) 250000))⟩,
    ⟨359, true, ((mkRat (202481) 1000000))⟩,
    ⟨356, true, ((mkRat (101249) 500000))⟩,
    ⟨456, true, ((mkRat (1732) 15625))⟩,
    ⟨13, true, ((mkRat (254191) 500000))⟩,
    ⟨345, true, ((mkRat (203173) 500000))⟩,
    ⟨348, true, ((mkRat (109257) 250000))⟩,
    ⟨367, false, ((mkRat (420271) 1000000))⟩,
    ⟨24, true, ((mkRat (30567) 100000))⟩,
    ⟨35, true, ((mkRat (311163) 1000000))⟩,
    ⟨234, true, ((mkRat (190163) 1000000))⟩,
    ⟨359, true, ((mkRat (633) 3125))⟩,
    ⟨379, true, ((mkRat (101693) 1000000))⟩,
    ⟨135, true, ((mkRat (104273) 1000000))⟩,
    ⟨479, true, ((mkRat (231729) 1000000))⟩,
    ⟨13, true, ((mkRat (127109) 250000))⟩,
    ⟨347, true, ((mkRat (213211) 500000))⟩,
    ⟨248, true, ((mkRat (19669) 100000))⟩]
theorem bittt_node_rmmpppmpmStage0Records_eq : bittt_node_rmmpppmpmStage0Records = bittt_node_rmmpppmpmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmpppmpmStage0Area0_checked :
    bittt_node_rmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 bittt_node_rmmpppmpmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Area1_checked :
    bittt_node_rmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 bittt_node_rmmpppmpmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Area2_checked :
    bittt_node_rmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 bittt_node_rmmpppmpmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Area3_checked :
    bittt_node_rmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 bittt_node_rmmpppmpmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Area4_checked :
    bittt_node_rmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 bittt_node_rmmpppmpmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Area5_checked :
    bittt_node_rmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 bittt_node_rmmpppmpmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Area6_checked :
    bittt_node_rmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 bittt_node_rmmpppmpmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Area7_checked :
    bittt_node_rmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 bittt_node_rmmpppmpmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Area8_checked :
    bittt_node_rmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 bittt_node_rmmpppmpmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Area9_checked :
    bittt_node_rmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 bittt_node_rmmpppmpmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Area10_checked :
    bittt_node_rmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 bittt_node_rmmpppmpmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Area11_checked :
    bittt_node_rmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 bittt_node_rmmpppmpmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Area12_checked :
    bittt_node_rmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 bittt_node_rmmpppmpmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Area13_checked :
    bittt_node_rmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 bittt_node_rmmpppmpmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Area14_checked :
    bittt_node_rmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 bittt_node_rmmpppmpmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Area15_checked :
    bittt_node_rmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 bittt_node_rmmpppmpmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Area16_checked :
    bittt_node_rmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 bittt_node_rmmpppmpmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Area17_checked :
    bittt_node_rmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 bittt_node_rmmpppmpmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Area18_checked :
    bittt_node_rmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 bittt_node_rmmpppmpmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Area19_checked :
    bittt_node_rmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 bittt_node_rmmpppmpmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Area20_checked :
    bittt_node_rmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 bittt_node_rmmpppmpmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Area21_checked :
    bittt_node_rmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 bittt_node_rmmpppmpmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Area22_checked :
    bittt_node_rmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 bittt_node_rmmpppmpmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Area23_checked :
    bittt_node_rmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 bittt_node_rmmpppmpmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Area24_checked :
    bittt_node_rmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 bittt_node_rmmpppmpmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Area25_checked :
    bittt_node_rmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 bittt_node_rmmpppmpmStage0Records (300,11) = true := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Area_checked :
    bittt_node_rmmpppmpmStage0.area.check .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmpppmpmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 11)] bittt_node_rmmpppmpmStage0Records_eq (by decide +kernel) bittt_node_rmmpppmpmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppmpmStage0Area0_checked, bittt_node_rmmpppmpmStage0Area1_checked, bittt_node_rmmpppmpmStage0Area2_checked, bittt_node_rmmpppmpmStage0Area3_checked, bittt_node_rmmpppmpmStage0Area4_checked, bittt_node_rmmpppmpmStage0Area5_checked, bittt_node_rmmpppmpmStage0Area6_checked, bittt_node_rmmpppmpmStage0Area7_checked, bittt_node_rmmpppmpmStage0Area8_checked, bittt_node_rmmpppmpmStage0Area9_checked, bittt_node_rmmpppmpmStage0Area10_checked, bittt_node_rmmpppmpmStage0Area11_checked, bittt_node_rmmpppmpmStage0Area12_checked, bittt_node_rmmpppmpmStage0Area13_checked, bittt_node_rmmpppmpmStage0Area14_checked, bittt_node_rmmpppmpmStage0Area15_checked, bittt_node_rmmpppmpmStage0Area16_checked, bittt_node_rmmpppmpmStage0Area17_checked, bittt_node_rmmpppmpmStage0Area18_checked, bittt_node_rmmpppmpmStage0Area19_checked, bittt_node_rmmpppmpmStage0Area20_checked, bittt_node_rmmpppmpmStage0Area21_checked, bittt_node_rmmpppmpmStage0Area22_checked, bittt_node_rmmpppmpmStage0Area23_checked, bittt_node_rmmpppmpmStage0Area24_checked, bittt_node_rmmpppmpmStage0Area25_checked]

theorem bittt_node_rmmpppmpmStage0Factors0_checked :
    (listSlice bittt_node_rmmpppmpmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 bittt_node_rmmpppmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Factors1_checked :
    (listSlice bittt_node_rmmpppmpmStage0.coordinate.factors (8,7)).all (CoordinateFactor.check .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 bittt_node_rmmpppmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Factors_checked : bittt_node_rmmpppmpmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 bittt_node_rmmpppmpmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppmpmStage0Factors0_checked, bittt_node_rmmpppmpmStage0Factors1_checked]

def bittt_node_rmmpppmpmStage0CutData1 : List Cut := (bittt_node_rmmpppmpmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmpppmpmStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (655111) 1000000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmpppmpmStage0Cut1_checked : fastRefineBox (bittt_node_rmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0CutData1 = some bittt_node_rmmpppmpmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmpppmpmStage0CutData2 : List Cut := (bittt_node_rmmpppmpmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmpppmpmStage0CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (290729) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (655111) 1000000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (842819) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (47569) 100000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmpppmpmStage0Cut2_checked : fastRefineBox (bittt_node_rmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppmpmStage0CutBox1 bittt_node_rmmpppmpmStage0CutData2 = some bittt_node_rmmpppmpmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmpppmpmStage0CutData3 : List Cut := (bittt_node_rmmpppmpmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmpppmpmStage0CutBox3 : Box := [((mkRat (347) 500), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (275429) 1000000)), ((mkRat (279) 1000), (mkRat (80063) 200000)), ((mkRat (93) 1000), (mkRat (655111) 1000000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (842819) 1000000), 1), ((mkRat (684431) 1000000), (mkRat (11027) 12500)), ((mkRat (760839) 1000000), (mkRat (441077) 500000)), ((mkRat (211847) 250000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmpppmpmStage0Cut3_checked : fastRefineBox (bittt_node_rmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppmpmStage0CutBox2 bittt_node_rmmpppmpmStage0CutData3 = some bittt_node_rmmpppmpmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmpppmpmStage0CutData4 : List Cut := (bittt_node_rmmpppmpmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmpppmpmStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (933781) 1000000)), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (275429) 1000000)), ((mkRat (279) 1000), (mkRat (80063) 200000)), ((mkRat (19919) 200000), (mkRat (38981) 125000)), ((mkRat (116171) 1000000), (mkRat (373891) 500000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (842819) 1000000), 1), ((mkRat (684431) 1000000), (mkRat (845811) 1000000)), ((mkRat (760839) 1000000), (mkRat (441077) 500000)), ((mkRat (211847) 250000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmpppmpmStage0Cut4_checked : fastRefineBox (bittt_node_rmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppmpmStage0CutBox3 bittt_node_rmmpppmpmStage0CutData4 = some bittt_node_rmmpppmpmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmpppmpmStage0CutData5 : List Cut := (bittt_node_rmmpppmpmStage0.coordinate.updates.drop 20).take 1
def bittt_node_rmmpppmpmStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (933781) 1000000)), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (275429) 1000000)), ((mkRat (279) 1000), (mkRat (80063) 200000)), ((mkRat (19919) 200000), (mkRat (38981) 125000)), ((mkRat (2309) 15625), (mkRat (373891) 500000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (842819) 1000000), 1), ((mkRat (684431) 1000000), (mkRat (845811) 1000000)), ((mkRat (760839) 1000000), (mkRat (441077) 500000)), ((mkRat (211847) 250000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmpppmpmStage0Cut5_checked : fastRefineBox (bittt_node_rmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppmpmStage0CutBox4 bittt_node_rmmpppmpmStage0CutData5 = some bittt_node_rmmpppmpmStage0CutBox5 := by
  decide +kernel

theorem bittt_node_rmmpppmpmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0.coordinate.updates = some bittt_node_rmmpppmpmStage0.coordinate.final := by
  let chunks := bittt_node_rmmpppmpmStage0CutData1 ++ (bittt_node_rmmpppmpmStage0CutData2 ++ (bittt_node_rmmpppmpmStage0CutData3 ++ (bittt_node_rmmpppmpmStage0CutData4 ++ (bittt_node_rmmpppmpmStage0CutData5))))
  have hUpdates : chunks = bittt_node_rmmpppmpmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmpppmpmStage0CutBox5 = bittt_node_rmmpppmpmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppmpmStage0Input updates = some bittt_node_rmmpppmpmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppmpmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmpppmpmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmpppmpmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmpppmpmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmpppmpmStage0Cut4_checked (bittt_node_rmmpppmpmStage0Cut5_checked))))))

theorem bittt_node_rmmpppmpmStage0Coordinate_checked :
    bittt_node_rmmpppmpmStage0.coordinate.check .bittt bittt_node_rmmpppmpmStage0Input bittt_node_rmmpppmpmStage0Facts6 bittt_node_rmmpppmpmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmpppmpmStage0Factors_checked bittt_node_rmmpppmpmStage0Cuts_checked

theorem bittt_node_rmmpppmpmStage0_checked : bittt_node_rmmpppmpmStage0.check .bittt bittt_node_rmmpppmpmStage0Input (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmpppmpmStage0Signs_checked bittt_node_rmmpppmpmStage0Area_checked (bittt_node_rmmpppmpmStage0Records_eq ▸ bittt_node_rmmpppmpmStage0Coordinate_checked)

theorem bittt_node_rmmpppmpmEnd_checked : bittt_node_rmmpppmpmEnd.check .bittt [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (655111) 1000000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))] (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  apply CoordinateLeaf.check_of_parts bittt_node_rmmpppmpmStage0_checked
  decide +kernel

def bittt_node_rmmpppmpm : Branch :=
  .coordinateEnd bittt_node_rmmpppmpmEnd

theorem bittt_node_rmmpppmpm_checked : bittt_node_rmmpppmpm.check .bittt [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (655111) 1000000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))] (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  change bittt_node_rmmpppmpmEnd.check .bittt [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (655111) 1000000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))] (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true
  rw [bittt_node_rmmpppmpmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
