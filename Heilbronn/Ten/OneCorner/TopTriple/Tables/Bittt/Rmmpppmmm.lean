module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmpppmmm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmpppmmmStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (14435182251) 226750000000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 5, 7), [], 0, ((0, 3, 5), true)⟩ 0 2 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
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
    .plucker ⟨5, 0, 6, 7, 9⟩ ((5, 7, 9), false),
    .plucker ⟨5, 1, 6, 8, 9⟩ ((5, 8, 9), false),
    .plucker ⟨6, 0, 3, 5, 9⟩ ((0, 6, 9), false),
    .plucker ⟨6, 1, 4, 5, 7⟩ ((1, 6, 7), true),
    .plucker ⟨6, 1, 4, 5, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 2, 3, 5, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 3, 5, 7, 9⟩ ((6, 7, 9), false),
    .plucker ⟨6, 3, 5, 8, 9⟩ ((6, 8, 9), false),
    .plucker ⟨7, 1, 3, 5, 9⟩ ((1, 7, 9), false),
    .plucker ⟨8, 1, 3, 5, 9⟩ ((1, 8, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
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
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (853009567) 1000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (409959195167) 500000000000))),
    (.cap (5, 7, 9) false .box, ((mkRat (12696254241) 25000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [47, 6, 9], ⟨areaIndex (3, 4, 5), false, ((mkRat (805351) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [47, 24, 9], ⟨areaIndex (0, 3, 5), false, ((mkRat (619351) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [52, 9, 14], ⟨areaIndex (4, 5, 9), false, ((mkRat (66701) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [52, 38, 15], ⟨areaIndex (0, 4, 6), false, ((mkRat (66701) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [54, 28, 35], ⟨areaIndex (4, 8, 9), false, ((mkRat (529763) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [55, 29, 40], ⟨areaIndex (3, 6, 7), false, ((mkRat (529769) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [55, 34, 43], ⟨areaIndex (3, 5, 9), false, ((mkRat (343769) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 12, 7, 9, 61], ⟨areaIndex (0, 3, 5), true, ((mkRat (25963) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [59, 50, 8, 9, 5], ⟨areaIndex (0, 5, 7), false, ((mkRat (350589) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [11, 12, 9, 15, 61], ⟨areaIndex (0, 5, 9), true, ((mkRat (109729) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [22, 5, 26, 3, 48], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 7, 9⟩), [34, 29, 30, 32, 63], ⟨areaIndex (3, 5, 9), true, ((mkRat (34539) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 7, 8, 9⟩), [33, 69, 35, 30, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (23597) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 9⟩), [30, 41, 69, 40, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (38097) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 7, 8, 9⟩), [31, 43, 69, 42, 55], ⟨areaIndex (5, 8, 9), true, ((mkRat (57693) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 5, 8⟩), [28, 72, 35, 37, 64], ⟨areaIndex (4, 8, 9), true, ((mkRat (38379) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 5, 6, 7⟩), [70, 41, 32, 43, 64], ⟨areaIndex (6, 7, 9), true, ((mkRat (25253) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 5, 6, 8⟩), [35, 41, 32, 72, 64], ⟨areaIndex (6, 8, 9), true, ((mkRat (103197) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 18, 68, 1, 5, 17, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 9), [12, 28, 41, 5, 67, 25, 58], ⟨areaIndex (0, 6, 9), true, ((mkRat (120187) 1000000))⟩⟩,
    ⟨.relation (.six 5 9 0 3 4 6), [5, 41, 25, 67, 10, 69, 60], ⟨areaIndex (0, 3, 6), true, ((mkRat (11871) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [27, 5, 49], ⟨areaIndex (0, 4, 8), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [27, 5, 51], ⟨areaIndex (0, 3, 8), true, ((mkRat (145507) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [38, 52, 77], ⟨areaIndex (0, 4, 6), false, ((mkRat (639823) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [25, 71, 36], ⟨areaIndex (3, 4, 5), true, ((mkRat (84597) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [28, 35, 73], ⟨areaIndex (3, 4, 8), true, ((mkRat (84879) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [55, 71, 40], ⟨areaIndex (3, 6, 7), false, ((mkRat (470381) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [70, 55, 69], ⟨areaIndex (5, 7, 9), false, ((mkRat (19329) 40000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [35, 56, 69], ⟨areaIndex (5, 8, 9), false, ((mkRat (588763) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [70, 32, 74], ⟨areaIndex (3, 6, 7), true, ((mkRat (721) 2500))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [35, 32, 75], ⟨areaIndex (3, 6, 8), true, ((mkRat (289197) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [40, 41, 74], ⟨areaIndex (5, 7, 9), true, ((mkRat (71753) 250000))⟩⟩,
    ⟨.support (.relation (.supportQuad (5, 3, 7, 8) [6, 9] true 2)) ⟨areaIndex (3, 5, 8), areaIndex (3, 5, 7), areaIndex (5, 7, 8), (mkRat (897) 1000)⟩, [31, 55], ⟨areaIndex (5, 7, 8), true, ((mkRat (140217) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (7, 3, 2, 0, 5) false)) ⟨areaIndex (3, 5, 7), areaIndex (0, 5, 7), areaIndex (0, 3, 7), (mkRat (1023) 1000)⟩, [30, 66], ⟨areaIndex (0, 3, 7), true, ((mkRat (218323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [45, 76, 65, 1, 79, 20, 83], ⟨areaIndex (4, 5, 8), true, ((mkRat (3811) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [47, 82, 9, 65, 47], ⟨areaIndex (0, 3, 5), false, ((mkRat (559963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [47, 82, 9, 65, 91, 50], ⟨areaIndex (0, 5, 7), false, ((mkRat (523323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, false⟩, [47, 25, 10, 78, 51, 54], ⟨areaIndex (4, 6, 8), false, ((mkRat (636743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [81, 36, 12, 9, 5, 78], ⟨areaIndex (0, 3, 5), true, ((mkRat (149421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [81, 36, 12, 9, 11, 77], ⟨areaIndex (0, 5, 9), true, ((mkRat (14793) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [81, 36, 12, 9, 3, 68, 21], ⟨areaIndex (2, 3, 5), true, ((mkRat (48881) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [81, 36, 12, 9, 51, 95], ⟨areaIndex (4, 5, 8), false, ((mkRat (678461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [52, 37, 97, 9, 47, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (91949) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [54, 73, 35, 28, 5, 80], ⟨areaIndex (0, 3, 9), true, ((mkRat (146701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [54, 73, 35, 28, 47, 51], ⟨areaIndex (0, 4, 9), false, ((mkRat (168213) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 5, true⟩, [54, 73, 35, 28, 100, 99], ⟨areaIndex (4, 5, 9), false, ((mkRat (632593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 3, true⟩, [55, 40, 87, 71, 93, 48], ⟨areaIndex (0, 3, 6), false, ((mkRat (152877) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 5, false⟩, [55, 40, 87, 71, 55], ⟨areaIndex (3, 5, 6), false, ((mkRat (334369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 5, 8, true⟩, [55, 40, 87, 71, 31, 90], ⟨areaIndex (5, 6, 8), true, ((mkRat (15003) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 0, 3, true⟩, [55, 89, 70, 69, 93, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (28733) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 3, 5, false⟩, [55, 89, 70, 69, 55], ⟨areaIndex (3, 5, 9), false, ((mkRat (334369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [55, 89, 70, 69, 83, 92, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (195667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 3, 5, true⟩, [84, 74, 70, 32, 71, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (16779) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [103, 41, 38, 36, 5, 96, 101], ⟨areaIndex (0, 3, 6), true, ((mkRat (248739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 2, 3, false⟩, [103, 41, 38, 36, 68, 98, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (24629) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 7), 6, 3, 5, true⟩, [85, 74, 41, 40, 30, 110], ⟨areaIndex (3, 5, 6), true, ((mkRat (165857) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 8), 6, 4, 8, false⟩, [86, 75, 41, 106, 99, 62], ⟨areaIndex (4, 6, 8), false, ((mkRat (27049) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [102, 38, 77], ⟨areaIndex (0, 4, 6), false, ((mkRat (313939) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [25, 113, 36], ⟨areaIndex (3, 4, 5), true, ((mkRat (351857) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 35, 109], ⟨areaIndex (3, 4, 8), true, ((mkRat (381667) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [55, 113, 40], ⟨areaIndex (3, 6, 7), false, ((mkRat (28557) 62500))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [55, 70, 110], ⟨areaIndex (5, 7, 9), false, ((mkRat (453591) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 12, 111, 9, 115], ⟨areaIndex (0, 3, 5), true, ((mkRat (80487) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [11, 12, 9, 77, 115], ⟨areaIndex (0, 5, 9), true, ((mkRat (24119) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [23, 5, 28, 3, 107], ⟨areaIndex (2, 3, 4), true, ((mkRat (94173) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 7, 8⟩), [117, 30, 116, 33, 56], ⟨areaIndex (3, 4, 7), true, ((mkRat (181481) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 7, 9⟩), [70, 113, 30, 32, 118], ⟨areaIndex (3, 5, 9), true, ((mkRat (175519) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 7, 8, 9⟩), [33, 124, 35, 30, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (789) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [31, 40, 113, 90, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (61331) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 9⟩), [30, 41, 124, 40, 119], ⟨areaIndex (3, 5, 6), true, ((mkRat (178277) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [25, 12, 127, 10, 104], ⟨areaIndex (4, 5, 6), true, ((mkRat (47741) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 8, 9⟩), [88, 41, 32, 126, 105], ⟨areaIndex (6, 8, 9), true, ((mkRat (14319) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 5, 6, 7⟩), [125, 41, 32, 89, 108], ⟨areaIndex (6, 7, 9), true, ((mkRat (107259) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 18, 122, 1, 5, 17, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (13013) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 9), [12, 28, 41, 5, 121, 25, 100], ⟨areaIndex (0, 6, 9), true, ((mkRat (132959) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 3 4 5 8), [116, 44, 92, 125, 117, 89, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (188181) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [123, 5, 48], ⟨areaIndex (0, 4, 7), true, ((mkRat (37497) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [117, 5, 49], ⟨areaIndex (0, 4, 8), true, ((mkRat (12849) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [117, 5, 51], ⟨areaIndex (0, 3, 8), true, ((mkRat (393681) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [38, 102, 132], ⟨areaIndex (0, 4, 6), false, ((mkRat (307553) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [25, 127, 128], ⟨areaIndex (3, 4, 5), true, ((mkRat (366759) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 125, 133], ⟨areaIndex (3, 4, 7), true, ((mkRat (189903) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [55, 127, 40], ⟨areaIndex (3, 6, 7), false, ((mkRat (111123) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [125, 55, 124], ⟨areaIndex (5, 7, 9), false, ((mkRat (3533) 8000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [35, 56, 124], ⟨areaIndex (5, 8, 9), false, ((mkRat (2757) 5000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [125, 32, 130], ⟨areaIndex (3, 6, 7), true, ((mkRat (74721) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [35, 32, 129], ⟨areaIndex (3, 6, 8), true, ((mkRat (37569) 125000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [128, 38, 41], ⟨areaIndex (4, 5, 9), true, ((mkRat (140741) 500000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [40, 41, 130], ⟨areaIndex (5, 7, 9), true, ((mkRat (293259) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (7, 3, 2, 0, 5) false)) ⟨areaIndex (3, 5, 7), areaIndex (0, 5, 7), areaIndex (0, 3, 7), (mkRat (1023) 1000)⟩, [30, 94], ⟨areaIndex (0, 3, 7), true, ((mkRat (338979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [45, 131, 120, 1, 135, 20, 117], ⟨areaIndex (4, 5, 8), true, ((mkRat (136917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [47, 138, 9, 120, 47], ⟨areaIndex (0, 3, 5), false, ((mkRat (66449) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [47, 138, 9, 120, 147, 50], ⟨areaIndex (0, 5, 7), false, ((mkRat (121113) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 7, true⟩, [47, 138, 9, 120, 134, 139], ⟨areaIndex (4, 5, 7), true, ((mkRat (174353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [137, 128, 12, 9, 5, 111], ⟨areaIndex (0, 3, 5), true, ((mkRat (41079) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [137, 128, 12, 9, 11, 132], ⟨areaIndex (0, 5, 9), true, ((mkRat (12503) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [137, 128, 12, 9, 3, 122, 112], ⟨areaIndex (2, 3, 5), true, ((mkRat (108249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [137, 128, 12, 9, 51, 114], ⟨areaIndex (4, 5, 8), false, ((mkRat (164513) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [102, 145, 153, 9, 47, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (724079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [54, 109, 35, 28, 5, 136], ⟨areaIndex (0, 3, 9), true, ((mkRat (160041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 5, true⟩, [54, 109, 35, 28, 156, 155], ⟨areaIndex (4, 5, 9), false, ((mkRat (31071) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 3, true⟩, [55, 40, 143, 127, 149, 48], ⟨areaIndex (0, 3, 6), false, ((mkRat (148941) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 5, false⟩, [55, 40, 143, 127, 55], ⟨areaIndex (3, 5, 6), false, ((mkRat (64777) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 5, 8, true⟩, [55, 40, 143, 127, 31, 90], ⟨areaIndex (5, 6, 8), true, ((mkRat (25019) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 0, 3, true⟩, [55, 146, 125, 124, 149, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (223517) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 3, 5, false⟩, [55, 146, 125, 124, 55], ⟨areaIndex (3, 5, 9), false, ((mkRat (64777) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [55, 146, 125, 124, 117, 148, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (217321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 3, 5, true⟩, [140, 130, 125, 32, 127, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (4619) 25000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [158, 41, 38, 128, 5, 152, 157], ⟨areaIndex (0, 3, 6), true, ((mkRat (5243) 20000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 2, 3, false⟩, [158, 41, 38, 128, 122, 154, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (109551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 7), 6, 3, 5, true⟩, [141, 130, 41, 40, 30, 165], ⟨areaIndex (3, 5, 6), true, ((mkRat (92527) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 7), 6, 4, 5, false⟩, [141, 130, 41, 40, 151, 145], ⟨areaIndex (4, 5, 6), true, ((mkRat (11999) 125000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 8), 6, 4, 8, false⟩, [142, 129, 41, 161, 155, 62], ⟨areaIndex (4, 6, 8), false, ((mkRat (12949) 25000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [169, 9, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (35249) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [25, 168, 169], ⟨areaIndex (3, 4, 5), true, ((mkRat (187023) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 35, 164], ⟨areaIndex (3, 4, 8), true, ((mkRat (403321) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [55, 168, 40], ⟨areaIndex (3, 6, 7), false, ((mkRat (87543) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [55, 125, 165], ⟨areaIndex (5, 7, 9), false, ((mkRat (6756) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 12, 166, 9, 137], ⟨areaIndex (0, 3, 5), true, ((mkRat (20793) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [23, 5, 28, 3, 162], ⟨areaIndex (2, 3, 4), true, ((mkRat (38739) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 7, 8⟩), [173, 30, 172, 33, 56], ⟨areaIndex (3, 4, 7), true, ((mkRat (383807) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 7, 9⟩), [125, 168, 30, 32, 174], ⟨areaIndex (3, 5, 9), true, ((mkRat (47287) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 7, 8, 9⟩), [33, 179, 35, 30, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (100171) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [31, 40, 168, 90, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (126423) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 9⟩), [30, 41, 179, 40, 175], ⟨areaIndex (3, 5, 6), true, ((mkRat (189953) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [25, 12, 182, 171, 159], ⟨areaIndex (4, 5, 6), true, ((mkRat (104427) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 8, 9⟩), [144, 41, 32, 181, 160], ⟨areaIndex (6, 8, 9), true, ((mkRat (122601) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 5, 6, 7⟩), [180, 41, 32, 146, 163], ⟨areaIndex (6, 7, 9), true, ((mkRat (112969) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 9), [12, 28, 41, 5, 153, 25, 156], ⟨areaIndex (0, 6, 9), true, ((mkRat (67821) 500000))⟩⟩,
    ⟨.relation (.six 7 9 3 4 5 8), [172, 44, 148, 180, 173, 146, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (203409) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [178, 5, 48], ⟨areaIndex (0, 4, 7), true, ((mkRat (79163) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [173, 5, 49], ⟨areaIndex (0, 4, 8), true, ((mkRat (139317) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [30, 176, 150], ⟨areaIndex (0, 3, 7), true, ((mkRat (93973) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [38, 102, 186], ⟨areaIndex (0, 4, 6), false, ((mkRat (612423) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [25, 182, 183], ⟨areaIndex (3, 4, 5), true, ((mkRat (19369) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 180, 187], ⟨areaIndex (3, 4, 7), true, ((mkRat (19829) 50000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [55, 182, 40], ⟨areaIndex (3, 6, 7), false, ((mkRat (27051) 62500))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [180, 55, 179], ⟨areaIndex (5, 7, 9), false, ((mkRat (8529) 20000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [35, 56, 179], ⟨areaIndex (5, 8, 9), false, ((mkRat (537771) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [180, 32, 185], ⟨areaIndex (3, 6, 7), true, ((mkRat (15307) 50000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [35, 32, 184], ⟨areaIndex (3, 6, 8), true, ((mkRat (308601) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [183, 38, 41], ⟨areaIndex (4, 5, 9), true, ((mkRat (290427) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [40, 41, 185], ⟨areaIndex (5, 7, 9), true, ((mkRat (298969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [47, 192, 9, 176, 47], ⟨areaIndex (0, 3, 5), false, ((mkRat (510971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [47, 192, 9, 176, 190, 50], ⟨areaIndex (0, 5, 7), false, ((mkRat (460963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 7, true⟩, [47, 192, 9, 176, 188, 193], ⟨areaIndex (4, 5, 7), true, ((mkRat (2998) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 8, true⟩, [47, 192, 9, 176, 189, 173], ⟨areaIndex (4, 5, 8), true, ((mkRat (29343) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [191, 183, 12, 9, 5, 166], ⟨areaIndex (0, 3, 5), true, ((mkRat (5221) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [191, 183, 12, 9, 11, 186], ⟨areaIndex (0, 5, 9), true, ((mkRat (25197) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [191, 183, 12, 9, 3, 177, 167], ⟨areaIndex (2, 3, 5), true, ((mkRat (27701) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [191, 183, 12, 9, 51, 170], ⟨areaIndex (4, 5, 8), false, ((mkRat (32691) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [102, 199, 206, 9, 47, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (361477) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, false⟩, [53, 187, 180, 28, 5, 190], ⟨areaIndex (0, 3, 9), true, ((mkRat (1329) 8000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 5, true⟩, [54, 164, 35, 28, 209, 208], ⟨areaIndex (4, 5, 9), false, ((mkRat (620037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 3, true⟩, [55, 40, 197, 182, 201, 48], ⟨areaIndex (0, 3, 6), false, ((mkRat (583959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 5, false⟩, [55, 40, 197, 182, 55], ⟨areaIndex (3, 5, 6), false, ((mkRat (316629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 5, 8, true⟩, [55, 40, 197, 182, 31, 90], ⟨areaIndex (5, 6, 8), true, ((mkRat (63691) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 0, 3, true⟩, [55, 200, 180, 179, 201, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (436923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 3, 5, false⟩, [55, 200, 180, 179, 55], ⟨areaIndex (3, 5, 9), false, ((mkRat (316629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [55, 200, 180, 179, 173, 204, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (46027) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 3, 5, true⟩, [194, 185, 180, 32, 182, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (193083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [211, 41, 38, 183, 5, 205, 210], ⟨areaIndex (0, 3, 6), true, ((mkRat (5341) 20000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 2, 3, false⟩, [211, 41, 38, 183, 177, 207, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (110773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 7), 6, 3, 5, true⟩, [195, 185, 41, 40, 30, 218], ⟨areaIndex (3, 5, 6), true, ((mkRat (96727) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 7), 6, 4, 5, false⟩, [195, 185, 41, 40, 203, 199], ⟨areaIndex (4, 5, 6), true, ((mkRat (105179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 8), 6, 4, 8, false⟩, [196, 184, 41, 214, 208, 62], ⟨areaIndex (4, 6, 8), false, ((mkRat (255683) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [222, 9, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (291179) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [25, 221, 222], ⟨areaIndex (3, 4, 5), true, ((mkRat (391633) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 35, 217], ⟨areaIndex (3, 4, 8), true, ((mkRat (83227) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [55, 221, 40], ⟨areaIndex (3, 6, 7), false, ((mkRat (85863) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [55, 180, 218], ⟨areaIndex (5, 7, 9), false, ((mkRat (84503) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 12, 219, 9, 191], ⟨areaIndex (0, 3, 5), true, ((mkRat (20977) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [23, 5, 28, 3, 215], ⟨areaIndex (2, 3, 4), true, ((mkRat (198177) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 7, 9⟩), [180, 221, 30, 32, 227], ⟨areaIndex (3, 5, 9), true, ((mkRat (7819) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 7, 8, 9⟩), [33, 231, 35, 30, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (100889) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 8⟩), [226, 9, 225, 189, 47], ⟨areaIndex (4, 5, 8), true, ((mkRat (18639) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [31, 40, 221, 90, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (32017) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 9⟩), [30, 41, 231, 40, 228], ⟨areaIndex (3, 5, 6), true, ((mkRat (97891) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [25, 12, 235, 224, 212], ⟨areaIndex (4, 5, 6), true, ((mkRat (112433) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 8, 9⟩), [198, 41, 32, 234, 213], ⟨areaIndex (6, 8, 9), true, ((mkRat (64129) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 5, 6, 7⟩), [232, 41, 32, 200, 216], ⟨areaIndex (6, 7, 9), true, ((mkRat (23489) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 9), [12, 28, 41, 5, 206, 25, 209], ⟨areaIndex (0, 6, 9), true, ((mkRat (16997) 125000))⟩⟩,
    ⟨.relation (.six 7 9 3 4 5 8), [225, 44, 233, 232, 226, 200, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (42901) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [226, 5, 49], ⟨areaIndex (0, 4, 8), true, ((mkRat (36431) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [30, 229, 202], ⟨areaIndex (0, 3, 7), true, ((mkRat (400853) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [236, 9, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (298433) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [38, 102, 239], ⟨areaIndex (0, 4, 6), false, ((mkRat (612089) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [25, 235, 236], ⟨areaIndex (3, 4, 5), true, ((mkRat (80243) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [55, 235, 40], ⟨areaIndex (3, 6, 7), false, ((mkRat (426987) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [232, 55, 231], ⟨areaIndex (5, 7, 9), false, ((mkRat (83881) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [35, 56, 231], ⟨areaIndex (5, 8, 9), false, ((mkRat (132861) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [232, 32, 238], ⟨areaIndex (3, 6, 7), true, ((mkRat (155667) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [35, 32, 237], ⟨areaIndex (3, 6, 8), true, ((mkRat (157129) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [236, 38, 41], ⟨areaIndex (4, 5, 9), true, ((mkRat (298433) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [40, 41, 238], ⟨areaIndex (5, 7, 9), true, ((mkRat (60689) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [47, 245, 9, 229, 47], ⟨areaIndex (0, 3, 5), false, ((mkRat (31071) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [47, 245, 9, 229, 242, 50], ⟨areaIndex (0, 5, 7), false, ((mkRat (222593) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 8, true⟩, [47, 245, 9, 229, 241, 226], ⟨areaIndex (4, 5, 8), true, ((mkRat (156991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [47, 25, 243, 219, 11, 28], ⟨areaIndex (4, 6, 9), true, ((mkRat (93101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [244, 236, 12, 9, 5, 219], ⟨areaIndex (0, 3, 5), true, ((mkRat (41977) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [244, 236, 12, 9, 11, 239], ⟨areaIndex (0, 5, 9), true, ((mkRat (25221) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [244, 236, 12, 9, 3, 230, 220], ⟨areaIndex (2, 3, 5), true, ((mkRat (349) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [244, 236, 12, 9, 51, 223], ⟨areaIndex (4, 5, 8), false, ((mkRat (163181) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [102, 251, 258, 9, 47, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (180703) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [102, 256, 239, 243, 102], ⟨areaIndex (0, 4, 6), false, ((mkRat (152997) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, false⟩, [53, 240, 232, 28, 5, 242], ⟨areaIndex (0, 3, 9), true, ((mkRat (5319) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 5, true⟩, [54, 217, 35, 28, 261, 260], ⟨areaIndex (4, 5, 9), false, ((mkRat (61979) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 3, true⟩, [55, 40, 249, 235, 253, 48], ⟨areaIndex (0, 3, 6), false, ((mkRat (115131) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 5, false⟩, [55, 40, 249, 235, 55], ⟨areaIndex (3, 5, 6), false, ((mkRat (62287) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 5, 8, true⟩, [55, 40, 249, 235, 31, 90], ⟨areaIndex (5, 6, 8), true, ((mkRat (32131) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 0, 3, true⟩, [55, 252, 232, 231, 253, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (429491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 3, 5, false⟩, [55, 252, 232, 231, 55], ⟨areaIndex (3, 5, 9), false, ((mkRat (62287) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [55, 252, 232, 231, 226, 255, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (23901) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 3, 5, true⟩, [246, 238, 232, 32, 235, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (24677) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [264, 41, 256, 236, 5, 257, 263], ⟨areaIndex (0, 3, 6), true, ((mkRat (268881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 2, 3, false⟩, [264, 41, 256, 236, 230, 259, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (111587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 7), 6, 3, 5, true⟩, [247, 238, 41, 40, 30, 271], ⟨areaIndex (3, 5, 6), true, ((mkRat (6177) 31250))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 8), 6, 4, 8, false⟩, [248, 237, 41, 267, 260, 62], ⟨areaIndex (4, 6, 8), false, ((mkRat (127191) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [25, 274, 236], ⟨areaIndex (3, 4, 5), true, ((mkRat (403097) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 35, 270], ⟨areaIndex (3, 4, 8), true, ((mkRat (42501) 100000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [55, 274, 40], ⟨areaIndex (3, 6, 7), false, ((mkRat (85021) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [55, 232, 271], ⟨areaIndex (5, 7, 9), false, ((mkRat (52183) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 12, 272, 9, 262], ⟨areaIndex (0, 3, 5), true, ((mkRat (84107) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [11, 12, 9, 239, 262], ⟨areaIndex (0, 5, 9), true, ((mkRat (63063) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [23, 5, 28, 3, 268], ⟨areaIndex (2, 3, 4), true, ((mkRat (100803) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 7, 9⟩), [232, 274, 30, 32, 278], ⟨areaIndex (3, 5, 9), true, ((mkRat (198737) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 7, 8, 9⟩), [33, 283, 35, 30, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (101259) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 8⟩), [277, 9, 276, 241, 47], ⟨areaIndex (4, 5, 8), true, ((mkRat (158377) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [31, 40, 274, 90, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (128893) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 9⟩), [30, 41, 283, 40, 279], ⟨areaIndex (3, 5, 6), true, ((mkRat (99439) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [25, 12, 287, 243, 265], ⟨areaIndex (4, 5, 6), true, ((mkRat (118127) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 8, 9⟩), [250, 41, 32, 286, 266], ⟨areaIndex (6, 8, 9), true, ((mkRat (33083) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 5, 6, 7⟩), [284, 41, 32, 252, 269], ⟨areaIndex (6, 7, 9), true, ((mkRat (120851) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 9), [12, 28, 41, 5, 281, 25, 261], ⟨areaIndex (0, 6, 9), true, ((mkRat (136021) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 3 4 5 8), [276, 44, 285, 284, 277, 252, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (222573) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [277, 5, 49], ⟨areaIndex (0, 4, 8), true, ((mkRat (300323) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [30, 280, 254], ⟨areaIndex (0, 3, 7), true, ((mkRat (104257) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [288, 9, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (304127) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [256, 102, 291], ⟨areaIndex (0, 4, 6), false, ((mkRat (611943) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [25, 287, 288], ⟨areaIndex (3, 4, 5), true, ((mkRat (82001) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [55, 287, 40], ⟨areaIndex (3, 6, 7), false, ((mkRat (423891) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [284, 55, 283], ⟨areaIndex (5, 7, 9), false, ((mkRat (415773) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [35, 56, 283], ⟨areaIndex (5, 8, 9), false, ((mkRat (264091) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [284, 32, 290], ⟨areaIndex (3, 6, 7), true, ((mkRat (31511) 100000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [35, 32, 289], ⟨areaIndex (3, 6, 8), true, ((mkRat (79583) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [288, 256, 41], ⟨areaIndex (4, 5, 9), true, ((mkRat (76057) 250000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [40, 41, 290], ⟨areaIndex (5, 7, 9), true, ((mkRat (306851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [47, 297, 9, 280, 47], ⟨areaIndex (0, 3, 5), false, ((mkRat (244173) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [47, 297, 9, 280, 294, 50], ⟨areaIndex (0, 5, 7), false, ((mkRat (108783) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 8, true⟩, [47, 297, 9, 280, 293, 277], ⟨areaIndex (4, 5, 8), true, ((mkRat (82039) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [47, 25, 295, 272, 11, 28], ⟨areaIndex (4, 6, 9), true, ((mkRat (18727) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [296, 288, 12, 9, 5, 272], ⟨areaIndex (0, 3, 5), true, ((mkRat (84113) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [296, 288, 12, 9, 11, 291], ⟨areaIndex (0, 5, 9), true, ((mkRat (63071) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [296, 288, 12, 9, 3, 282, 273], ⟨areaIndex (2, 3, 5), true, ((mkRat (11233) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [296, 288, 12, 9, 51, 275], ⟨areaIndex (4, 5, 8), false, ((mkRat (652287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [102, 303, 310, 9, 47, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (722769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [102, 308, 291, 295, 102], ⟨areaIndex (0, 4, 6), false, ((mkRat (611409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, false⟩, [53, 292, 284, 28, 5, 294], ⟨areaIndex (0, 3, 9), true, ((mkRat (172743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 5, true⟩, [54, 270, 35, 28, 313, 312], ⟨areaIndex (4, 5, 9), false, ((mkRat (619701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 3, true⟩, [55, 40, 301, 287, 305, 48], ⟨areaIndex (0, 3, 6), false, ((mkRat (11401) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 5, false⟩, [55, 40, 301, 287, 55], ⟨areaIndex (3, 5, 6), false, ((mkRat (307659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 8, true⟩, [55, 40, 301, 287, 56, 33], ⟨areaIndex (3, 6, 8), false, ((mkRat (45973) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 5, 8, true⟩, [55, 40, 301, 287, 31, 90], ⟨areaIndex (5, 6, 8), true, ((mkRat (129131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 0, 3, true⟩, [55, 304, 284, 283, 305, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (212073) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 3, 5, false⟩, [55, 304, 284, 283, 55], ⟨areaIndex (3, 5, 9), false, ((mkRat (307659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [55, 304, 284, 283, 277, 307, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (61347) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 3, 5, true⟩, [298, 290, 284, 32, 287, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (24971) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 4, 8, false⟩, [319, 289, 35, 32, 54, 275], ⟨areaIndex (4, 8, 9), false, ((mkRat (105819) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [316, 41, 308, 288, 5, 309, 315], ⟨areaIndex (0, 3, 6), true, ((mkRat (26961) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 2, 3, false⟩, [316, 41, 308, 288, 282, 311, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (112219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 7), 6, 3, 5, true⟩, [299, 290, 41, 40, 30, 324], ⟨areaIndex (3, 5, 6), true, ((mkRat (199917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 8), 6, 4, 8, false⟩, [300, 289, 41, 320, 312, 325], ⟨areaIndex (4, 6, 8), false, ((mkRat (507317) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [25, 328, 288], ⟨areaIndex (3, 4, 5), true, ((mkRat (102761) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 35, 323], ⟨areaIndex (3, 4, 8), true, ((mkRat (107847) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [55, 328, 40], ⟨areaIndex (3, 6, 7), false, ((mkRat (105713) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [55, 284, 324], ⟨areaIndex (5, 7, 9), false, ((mkRat (207371) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 12, 326, 9, 314], ⟨areaIndex (0, 3, 5), true, ((mkRat (42121) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [11, 12, 9, 291, 314], ⟨areaIndex (0, 5, 9), true, ((mkRat (31563) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [23, 5, 28, 3, 321], ⟨areaIndex (2, 3, 4), true, ((mkRat (204147) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 7, 9⟩), [284, 328, 30, 32, 332], ⟨areaIndex (3, 5, 9), true, ((mkRat (50127) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 7, 8, 9⟩), [33, 337, 35, 30, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (5073) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 8⟩), [331, 9, 330, 293, 47], ⟨areaIndex (4, 5, 8), true, ((mkRat (2578) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [31, 40, 328, 90, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (64667) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 9⟩), [30, 41, 337, 40, 333], ⟨areaIndex (3, 5, 6), true, ((mkRat (10029) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [25, 12, 341, 295, 317], ⟨areaIndex (4, 5, 6), true, ((mkRat (122183) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 8, 9⟩), [302, 41, 32, 340, 318], ⟨areaIndex (6, 8, 9), true, ((mkRat (135321) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 5, 6, 7⟩), [338, 41, 32, 304, 322], ⟨areaIndex (6, 7, 9), true, ((mkRat (4937) 40000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 9), [12, 28, 41, 5, 335, 25, 313], ⟨areaIndex (0, 6, 9), true, ((mkRat (27209) 200000))⟩⟩,
    ⟨.relation (.six 7 9 3 4 5 8), [330, 44, 339, 338, 331, 304, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (57121) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [331, 5, 49], ⟨areaIndex (0, 4, 8), true, ((mkRat (306701) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [30, 334, 306], ⟨areaIndex (0, 3, 7), true, ((mkRat (53419) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [342, 9, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (308183) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [308, 102, 345], ⟨areaIndex (0, 4, 6), false, ((mkRat (122277) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [25, 341, 342], ⟨areaIndex (3, 4, 5), true, ((mkRat (415763) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [55, 341, 40], ⟨areaIndex (3, 6, 7), false, ((mkRat (422189) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [338, 55, 337], ⟨areaIndex (5, 7, 9), false, ((mkRat (413801) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [35, 56, 337], ⟨areaIndex (5, 8, 9), false, ((mkRat (526411) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [338, 32, 344], ⟨areaIndex (3, 6, 7), true, ((mkRat (63577) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [35, 32, 343], ⟨areaIndex (3, 6, 8), true, ((mkRat (321321) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [342, 308, 41], ⟨areaIndex (4, 5, 9), true, ((mkRat (154409) 500000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [40, 41, 344], ⟨areaIndex (5, 7, 9), true, ((mkRat (12377) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [47, 351, 9, 334, 47], ⟨areaIndex (0, 3, 5), false, ((mkRat (120647) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [47, 351, 9, 334, 348, 50], ⟨areaIndex (0, 5, 7), false, ((mkRat (107143) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 8, true⟩, [47, 351, 9, 334, 347, 331], ⟨areaIndex (4, 5, 8), true, ((mkRat (21137) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [47, 25, 349, 326, 11, 28], ⟨areaIndex (4, 6, 9), true, ((mkRat (1469) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [350, 342, 12, 9, 5, 326], ⟨areaIndex (0, 3, 5), true, ((mkRat (168491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [350, 342, 12, 9, 11, 345], ⟨areaIndex (0, 5, 9), true, ((mkRat (126261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [350, 342, 12, 9, 3, 336, 327], ⟨areaIndex (2, 3, 5), true, ((mkRat (11283) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [350, 342, 12, 9, 51, 329], ⟨areaIndex (4, 5, 8), false, ((mkRat (651909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [102, 357, 364, 9, 47, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (180657) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [102, 362, 345, 349, 102], ⟨areaIndex (0, 4, 6), false, ((mkRat (152751) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, false⟩, [53, 346, 338, 28, 5, 348], ⟨areaIndex (0, 3, 9), true, ((mkRat (2179) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 5, true⟩, [54, 323, 35, 28, 367, 366], ⟨areaIndex (4, 5, 9), false, ((mkRat (154887) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 3, true⟩, [55, 40, 355, 341, 359, 48], ⟨areaIndex (0, 3, 6), false, ((mkRat (70773) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 5, false⟩, [55, 40, 355, 341, 55], ⟨areaIndex (3, 5, 6), false, ((mkRat (76221) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 8, true⟩, [55, 40, 355, 341, 56, 33], ⟨areaIndex (3, 6, 8), false, ((mkRat (457559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 5, 8, true⟩, [55, 40, 355, 341, 31, 90], ⟨areaIndex (5, 6, 8), true, ((mkRat (16183) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 0, 3, true⟩, [55, 358, 338, 337, 359, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (84053) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 3, 5, false⟩, [55, 358, 338, 337, 55], ⟨areaIndex (3, 5, 9), false, ((mkRat (76221) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [55, 358, 338, 337, 331, 361, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (25007) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 3, 5, true⟩, [352, 344, 338, 32, 341, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (201077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 4, 8, false⟩, [373, 343, 35, 32, 54, 329], ⟨areaIndex (4, 8, 9), false, ((mkRat (131979) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [370, 41, 362, 342, 5, 363, 369], ⟨areaIndex (0, 3, 6), true, ((mkRat (67537) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 2, 3, false⟩, [370, 41, 362, 342, 336, 365, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (112693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 7), 6, 3, 5, true⟩, [353, 344, 41, 40, 30, 378], ⟨areaIndex (3, 5, 6), true, ((mkRat (50291) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 8), 6, 4, 8, false⟩, [354, 343, 41, 374, 366, 379], ⟨areaIndex (4, 6, 8), false, ((mkRat (126561) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [25, 382, 342], ⟨areaIndex (3, 4, 5), true, ((mkRat (416347) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 35, 377], ⟨areaIndex (3, 4, 8), true, ((mkRat (43607) 100000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [55, 382, 40], ⟨areaIndex (3, 6, 7), false, ((mkRat (84321) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [55, 338, 378], ⟨areaIndex (5, 7, 9), false, ((mkRat (25827) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 12, 380, 9, 368], ⟨areaIndex (0, 3, 5), true, ((mkRat (84339) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [11, 12, 9, 345, 368], ⟨areaIndex (0, 5, 9), true, ((mkRat (126339) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [23, 5, 28, 3, 375], ⟨areaIndex (2, 3, 4), true, ((mkRat (12877) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 7, 9⟩), [338, 382, 30, 32, 386], ⟨areaIndex (3, 5, 9), true, ((mkRat (25187) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 7, 8, 9⟩), [33, 391, 35, 30, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (25393) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 8⟩), [385, 9, 384, 347, 47], ⟨areaIndex (4, 5, 8), true, ((mkRat (42429) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [31, 40, 382, 90, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (129579) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 9⟩), [30, 41, 391, 40, 387], ⟨areaIndex (3, 5, 6), true, ((mkRat (3149) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [25, 12, 395, 349, 371], ⟨areaIndex (4, 5, 6), true, ((mkRat (4999) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 8, 9⟩), [356, 41, 32, 394, 372], ⟨areaIndex (6, 8, 9), true, ((mkRat (137539) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 5, 6, 7⟩), [392, 41, 32, 358, 376], ⟨areaIndex (6, 7, 9), true, ((mkRat (15671) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 9), [12, 28, 41, 5, 389, 25, 367], ⟨areaIndex (0, 6, 9), true, ((mkRat (136083) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 3 4 5 8), [384, 44, 393, 392, 385, 358, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (46563) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [385, 5, 49], ⟨areaIndex (0, 4, 8), true, ((mkRat (311383) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [30, 388, 360], ⟨areaIndex (0, 3, 7), true, ((mkRat (217053) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [396, 9, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (12439) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [362, 102, 399], ⟨areaIndex (0, 4, 6), false, ((mkRat (305483) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [25, 395, 396], ⟨areaIndex (3, 4, 5), true, ((mkRat (419511) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [55, 395, 40], ⟨areaIndex (3, 6, 7), false, ((mkRat (421233) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [392, 55, 391], ⟨areaIndex (5, 7, 9), false, ((mkRat (412701) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [35, 56, 391], ⟨areaIndex (5, 8, 9), false, ((mkRat (525423) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [392, 32, 398], ⟨areaIndex (3, 6, 7), true, ((mkRat (15997) 50000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [35, 32, 397], ⟨areaIndex (3, 6, 8), true, ((mkRat (323539) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [396, 362, 41], ⟨areaIndex (4, 5, 9), true, ((mkRat (311991) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [40, 41, 398], ⟨areaIndex (5, 7, 9), true, ((mkRat (38921) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [47, 405, 9, 388, 47], ⟨areaIndex (0, 3, 5), false, ((mkRat (11971) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [47, 405, 9, 388, 402, 50], ⟨areaIndex (0, 5, 7), false, ((mkRat (424299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 8, true⟩, [47, 405, 9, 388, 401, 385], ⟨areaIndex (4, 5, 8), true, ((mkRat (43169) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [47, 25, 403, 380, 11, 28], ⟨areaIndex (4, 6, 9), true, ((mkRat (47139) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [404, 396, 12, 9, 5, 380], ⟨areaIndex (0, 3, 5), true, ((mkRat (10543) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [404, 396, 12, 9, 11, 399], ⟨areaIndex (0, 5, 9), true, ((mkRat (126353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [404, 396, 12, 9, 3, 390, 381], ⟨areaIndex (2, 3, 5), true, ((mkRat (113203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [404, 396, 12, 9, 51, 383], ⟨areaIndex (4, 5, 8), false, ((mkRat (325813) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [102, 411, 418, 9, 47, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (18063) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [102, 416, 399, 403, 102], ⟨areaIndex (0, 4, 6), false, ((mkRat (38169) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, false⟩, [53, 400, 392, 28, 5, 402], ⟨areaIndex (0, 3, 9), true, ((mkRat (175329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 5, true⟩, [54, 377, 35, 28, 421, 420], ⟨areaIndex (4, 5, 9), false, ((mkRat (619431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 3, true⟩, [55, 40, 409, 395, 413, 48], ⟨areaIndex (0, 3, 6), false, ((mkRat (281761) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 5, false⟩, [55, 40, 409, 395, 55], ⟨areaIndex (3, 5, 6), false, ((mkRat (302829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 8, true⟩, [55, 40, 409, 395, 56, 33], ⟨areaIndex (3, 6, 8), false, ((mkRat (22817) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 5, 8, true⟩, [55, 40, 409, 395, 31, 90], ⟨areaIndex (5, 6, 8), true, ((mkRat (32413) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 0, 3, true⟩, [55, 412, 392, 391, 413, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (417437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 3, 5, false⟩, [55, 412, 392, 391, 55], ⟨areaIndex (3, 5, 9), false, ((mkRat (302829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [55, 412, 392, 391, 385, 415, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (126773) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 3, 5, true⟩, [406, 398, 392, 32, 395, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (100909) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 4, 8, false⟩, [427, 397, 35, 32, 54, 383], ⟨areaIndex (4, 8, 9), false, ((mkRat (105439) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [424, 41, 416, 396, 5, 417, 423], ⟨areaIndex (0, 3, 6), true, ((mkRat (10821) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 2, 3, false⟩, [424, 41, 416, 396, 390, 419, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (22609) 200000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 7), 6, 3, 5, true⟩, [407, 398, 41, 40, 30, 432], ⟨areaIndex (3, 5, 6), true, ((mkRat (201867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 8), 6, 4, 8, false⟩, [408, 397, 41, 428, 420, 433], ⟨areaIndex (4, 6, 8), false, ((mkRat (31599) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [25, 436, 396], ⟨areaIndex (3, 4, 5), true, ((mkRat (209921) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 35, 431], ⟨areaIndex (3, 4, 8), true, ((mkRat (219773) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [55, 436, 40], ⟨areaIndex (3, 6, 7), false, ((mkRat (210451) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [55, 392, 432], ⟨areaIndex (5, 7, 9), false, ((mkRat (412379) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 12, 434, 9, 422], ⟨areaIndex (0, 3, 5), true, ((mkRat (84409) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [11, 12, 9, 399, 422], ⟨areaIndex (0, 5, 9), true, ((mkRat (126407) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [23, 5, 28, 3, 429], ⟨areaIndex (2, 3, 4), true, ((mkRat (51857) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 7, 9⟩), [392, 436, 30, 32, 440], ⟨areaIndex (3, 5, 9), true, ((mkRat (25257) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 7, 8, 9⟩), [33, 445, 35, 30, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (20327) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 8⟩), [439, 9, 438, 401, 47], ⟨areaIndex (4, 5, 8), true, ((mkRat (86553) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [31, 40, 436, 90, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (32429) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 9⟩), [30, 41, 445, 40, 441], ⟨areaIndex (3, 5, 6), true, ((mkRat (202079) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [25, 12, 449, 403, 425], ⟨areaIndex (4, 5, 6), true, ((mkRat (126863) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 8, 9⟩), [410, 41, 32, 448, 426], ⟨areaIndex (6, 8, 9), true, ((mkRat (34799) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 5, 6, 7⟩), [446, 41, 32, 412, 430], ⟨areaIndex (6, 7, 9), true, ((mkRat (63417) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 9), [12, 28, 41, 5, 443, 25, 421], ⟨areaIndex (0, 6, 9), true, ((mkRat (8507) 62500))⟩⟩,
    ⟨.relation (.six 7 9 3 4 5 8), [438, 44, 447, 446, 439, 412, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (117999) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [439, 5, 49], ⟨areaIndex (0, 4, 8), true, ((mkRat (314859) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [30, 442, 414], ⟨areaIndex (0, 3, 7), true, ((mkRat (438519) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [450, 9, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (312863) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [416, 102, 453], ⟨areaIndex (0, 4, 6), false, ((mkRat (24427) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [25, 449, 450], ⟨areaIndex (3, 4, 5), true, ((mkRat (210971) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [55, 449, 40], ⟨areaIndex (3, 6, 7), false, ((mkRat (42069) 100000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [446, 55, 445], ⟨areaIndex (5, 7, 9), false, ((mkRat (206039) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [35, 56, 445], ⟨areaIndex (5, 8, 9), false, ((mkRat (524863) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [446, 32, 452], ⟨areaIndex (3, 6, 7), true, ((mkRat (321469) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [35, 32, 451], ⟨areaIndex (3, 6, 8), true, ((mkRat (81299) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [450, 416, 41], ⟨areaIndex (4, 5, 9), true, ((mkRat (314141) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [40, 41, 452], ⟨areaIndex (5, 7, 9), true, ((mkRat (156417) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [47, 459, 9, 442, 47], ⟨areaIndex (0, 3, 5), false, ((mkRat (476409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [47, 459, 9, 442, 456, 50], ⟨areaIndex (0, 5, 7), false, ((mkRat (105381) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 8, true⟩, [47, 459, 9, 442, 455, 439], ⟨areaIndex (4, 5, 8), true, ((mkRat (35049) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [47, 25, 457, 434, 11, 28], ⟨areaIndex (4, 6, 9), true, ((mkRat (18891) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [458, 450, 12, 9, 5, 434], ⟨areaIndex (0, 3, 5), true, ((mkRat (84413) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [458, 450, 12, 9, 11, 453], ⟨areaIndex (0, 5, 9), true, ((mkRat (63209) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [458, 450, 12, 9, 3, 444, 435], ⟨areaIndex (2, 3, 5), true, ((mkRat (56739) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [458, 450, 12, 9, 51, 437], ⟨areaIndex (4, 5, 8), false, ((mkRat (325721) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [102, 465, 472, 9, 47, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (722443) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [102, 470, 453, 457, 102], ⟨areaIndex (0, 4, 6), false, ((mkRat (305249) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, false⟩, [53, 454, 446, 28, 5, 456], ⟨areaIndex (0, 3, 9), true, ((mkRat (21997) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 5, true⟩, [54, 431, 35, 28, 475, 474], ⟨areaIndex (4, 5, 9), false, ((mkRat (12387) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 3, true⟩, [55, 40, 463, 449, 467, 48], ⟨areaIndex (0, 3, 6), false, ((mkRat (561689) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 5, false⟩, [55, 40, 463, 449, 55], ⟨areaIndex (3, 5, 6), false, ((mkRat (3013) 10000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 8, true⟩, [55, 40, 463, 449, 56, 33], ⟨areaIndex (3, 6, 8), false, ((mkRat (455647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 5, 8, true⟩, [55, 40, 463, 449, 31, 90], ⟨areaIndex (5, 6, 8), true, ((mkRat (64879) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 0, 3, true⟩, [55, 466, 446, 445, 467, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (415369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 3, 5, false⟩, [55, 466, 446, 445, 55], ⟨areaIndex (3, 5, 9), false, ((mkRat (3013) 10000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [55, 466, 446, 445, 439, 469, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (256139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 3, 5, true⟩, [460, 452, 446, 32, 449, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (202239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 4, 8, false⟩, [481, 451, 35, 32, 54, 437], ⟨areaIndex (4, 8, 9), false, ((mkRat (263387) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [478, 41, 470, 450, 5, 471, 477], ⟨areaIndex (0, 3, 6), true, ((mkRat (13539) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 2, 3, false⟩, [478, 41, 470, 450, 444, 473, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (22661) 200000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 7), 6, 3, 5, true⟩, [461, 452, 41, 40, 30, 486], ⟨areaIndex (3, 5, 6), true, ((mkRat (50567) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 8), 6, 4, 8, false⟩, [462, 451, 41, 482, 474, 487], ⟨areaIndex (4, 6, 8), false, ((mkRat (505193) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [25, 490, 450], ⟨areaIndex (3, 4, 5), true, ((mkRat (422131) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 35, 485], ⟨areaIndex (3, 4, 8), true, ((mkRat (442139) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [55, 490, 40], ⟨areaIndex (3, 6, 7), false, ((mkRat (420501) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [55, 446, 486], ⟨areaIndex (5, 7, 9), false, ((mkRat (82379) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 12, 488, 9, 476], ⟨areaIndex (0, 3, 5), true, ((mkRat (84457) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [11, 12, 9, 453, 476], ⟨areaIndex (0, 5, 9), true, ((mkRat (63227) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [23, 5, 28, 3, 483], ⟨areaIndex (2, 3, 4), true, ((mkRat (208461) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 7, 9⟩), [446, 490, 30, 32, 494], ⟨areaIndex (3, 5, 9), true, ((mkRat (25297) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 7, 8, 9⟩), [33, 499, 35, 30, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (12709) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 8⟩), [493, 9, 492, 455, 47], ⟨areaIndex (4, 5, 8), true, ((mkRat (43887) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [31, 40, 490, 90, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (25959) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 9⟩), [30, 41, 499, 40, 495], ⟨areaIndex (3, 5, 6), true, ((mkRat (50597) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [25, 12, 503, 457, 479], ⟨areaIndex (4, 5, 6), true, ((mkRat (128129) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 8, 9⟩), [464, 41, 32, 502, 480], ⟨areaIndex (6, 8, 9), true, ((mkRat (70219) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 5, 6, 7⟩), [500, 41, 32, 466, 484], ⟨areaIndex (6, 7, 9), true, ((mkRat (63971) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 9), [12, 28, 41, 5, 497, 25, 475], ⟨areaIndex (0, 6, 9), true, ((mkRat (136133) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 3 4 5 8), [492, 44, 501, 500, 493, 466, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (238343) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [493, 5, 49], ⟨areaIndex (0, 4, 8), true, ((mkRat (79363) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [30, 496, 468], ⟨areaIndex (0, 3, 7), true, ((mkRat (44139) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [504, 9, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (314129) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [470, 102, 507], ⟨areaIndex (0, 4, 6), false, ((mkRat (610477) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [25, 503, 504], ⟨areaIndex (3, 4, 5), true, ((mkRat (423517) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [55, 503, 40], ⟨areaIndex (3, 6, 7), false, ((mkRat (420381) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [500, 55, 499], ⟨areaIndex (5, 7, 9), false, ((mkRat (411721) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [35, 56, 499], ⟨areaIndex (5, 8, 9), false, ((mkRat (524543) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [500, 32, 506], ⟨areaIndex (3, 6, 7), true, ((mkRat (161307) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [504, 470, 41], ⟨areaIndex (4, 5, 9), true, ((mkRat (4931) 15625))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [40, 41, 506], ⟨areaIndex (5, 7, 9), true, ((mkRat (156971) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [47, 513, 9, 496, 47], ⟨areaIndex (0, 3, 5), false, ((mkRat (237417) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [47, 513, 9, 496, 510, 50], ⟨areaIndex (0, 5, 7), false, ((mkRat (16789) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 8, true⟩, [47, 513, 9, 496, 509, 493], ⟨areaIndex (4, 5, 8), true, ((mkRat (22137) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [47, 25, 511, 488, 11, 28], ⟨areaIndex (4, 6, 9), true, ((mkRat (94573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [512, 504, 12, 9, 5, 488], ⟨areaIndex (0, 3, 5), true, ((mkRat (4223) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [512, 504, 12, 9, 11, 507], ⟨areaIndex (0, 5, 9), true, ((mkRat (63231) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [512, 504, 12, 9, 3, 498, 489], ⟨areaIndex (2, 3, 5), true, ((mkRat (56841) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [512, 504, 12, 9, 51, 491], ⟨areaIndex (4, 5, 8), false, ((mkRat (325663) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [102, 518, 525, 9, 47, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (722391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [102, 523, 507, 511, 102], ⟨areaIndex (0, 4, 6), false, ((mkRat (610359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, false⟩, [53, 508, 500, 28, 5, 510], ⟨areaIndex (0, 3, 9), true, ((mkRat (22049) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 5, true⟩, [54, 485, 35, 28, 528, 527], ⟨areaIndex (4, 5, 9), false, ((mkRat (619297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 3, true⟩, [55, 40, 517, 503, 520, 48], ⟨areaIndex (0, 3, 6), false, ((mkRat (28021) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 8, true⟩, [55, 40, 517, 503, 56, 33], ⟨areaIndex (3, 6, 8), false, ((mkRat (455253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 5, 8, true⟩, [55, 40, 517, 503, 31, 90], ⟨areaIndex (5, 6, 8), true, ((mkRat (64909) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 0, 3, true⟩, [55, 519, 500, 499, 520, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (413849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 3, 5, false⟩, [55, 519, 500, 499, 55], ⟨areaIndex (3, 5, 9), false, ((mkRat (60031) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [55, 519, 500, 499, 493, 522, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (1613) 6250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 3, 5, true⟩, [514, 506, 500, 32, 503, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (202481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 4, 8, false⟩, [533, 505, 35, 32, 54, 491], ⟨areaIndex (4, 8, 9), false, ((mkRat (52653) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [531, 41, 523, 504, 5, 524, 530], ⟨areaIndex (0, 3, 6), true, ((mkRat (5419) 20000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 2, 3, false⟩, [531, 41, 523, 504, 498, 526, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (113497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 7), 6, 3, 5, true⟩, [515, 506, 41, 40, 30, 538], ⟨areaIndex (3, 5, 6), true, ((mkRat (101249) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 8), 6, 4, 8, false⟩, [516, 505, 41, 534, 527, 539], ⟨areaIndex (4, 6, 8), false, ((mkRat (504963) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [25, 542, 504], ⟨areaIndex (3, 4, 5), true, ((mkRat (423627) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 35, 537], ⟨areaIndex (3, 4, 8), true, ((mkRat (5551) 12500))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [55, 542, 40], ⟨areaIndex (3, 6, 7), false, ((mkRat (420271) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [55, 500, 538], ⟨areaIndex (5, 7, 9), false, ((mkRat (12863) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 12, 540, 9, 529], ⟨areaIndex (0, 3, 5), true, ((mkRat (84489) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [11, 12, 9, 507, 529], ⟨areaIndex (0, 5, 9), true, ((mkRat (63243) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [23, 5, 28, 3, 535], ⟨areaIndex (2, 3, 4), true, ((mkRat (104613) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 7, 9⟩), [500, 542, 30, 32, 546], ⟨areaIndex (3, 5, 9), true, ((mkRat (633) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 7, 8, 9⟩), [33, 551, 35, 30, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (101693) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [545, 0, 20, 5, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (144349) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 8⟩), [545, 9, 544, 509, 47], ⟨areaIndex (4, 5, 8), true, ((mkRat (88657) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 9⟩), [30, 41, 551, 40, 547], ⟨areaIndex (3, 5, 6), true, ((mkRat (202567) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [25, 12, 555, 511, 532], ⟨areaIndex (4, 5, 6), true, ((mkRat (8061) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 5, 6, 7⟩), [552, 41, 32, 519, 536], ⟨areaIndex (6, 7, 9), true, ((mkRat (6439) 50000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [16, 548, 18, 3, 17, 5, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (102303) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 18, 550, 1, 5, 17, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (53023) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 9), [12, 28, 41, 5, 549, 25, 528], ⟨areaIndex (0, 6, 9), true, ((mkRat (136147) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 3 4 5 8), [544, 44, 554, 552, 545, 519, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (240077) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [559, 548, 1], ⟨areaIndex (0, 1, 3), true, ((mkRat (46003) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [558, 4, 9], ⟨areaIndex (0, 2, 4), true, ((mkRat (288303) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [545, 5, 49], ⟨areaIndex (0, 4, 8), true, ((mkRat (319393) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [30, 548, 521], ⟨areaIndex (0, 3, 7), true, ((mkRat (443253) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [556, 9, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (9843) 31250))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [523, 102, 560], ⟨areaIndex (0, 4, 6), false, ((mkRat (122069) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [25, 555, 556], ⟨areaIndex (3, 4, 5), true, ((mkRat (424543) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 552, 561], ⟨areaIndex (3, 4, 7), true, ((mkRat (43477) 100000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [55, 555, 40], ⟨areaIndex (3, 6, 7), false, ((mkRat (210101) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [552, 55, 551], ⟨areaIndex (5, 7, 9), false, ((mkRat (102879) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [552, 32, 557], ⟨areaIndex (3, 6, 7), true, ((mkRat (323473) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [570, 32, 557], ⟨areaIndex (3, 7, 9), false, ((mkRat (99211) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [556, 523, 41], ⟨areaIndex (4, 5, 9), true, ((mkRat (316549) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [40, 41, 557], ⟨areaIndex (5, 7, 9), true, ((mkRat (15739) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [47, 568, 9, 548, 47], ⟨areaIndex (0, 3, 5), false, ((mkRat (29613) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 8, true⟩, [47, 568, 9, 548, 564, 545], ⟨areaIndex (4, 5, 8), true, ((mkRat (89219) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [47, 25, 566, 540, 11, 28], ⟨areaIndex (4, 6, 9), true, ((mkRat (94653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [567, 556, 12, 9, 11, 560], ⟨areaIndex (0, 5, 9), true, ((mkRat (126491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [567, 556, 12, 9, 3, 550, 541], ⟨areaIndex (2, 3, 5), true, ((mkRat (14229) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [567, 556, 12, 9, 51, 543], ⟨areaIndex (4, 5, 8), false, ((mkRat (651253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [102, 574, 579, 9, 47, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (722357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 5, true⟩, [54, 537, 35, 28, 582, 581], ⟨areaIndex (4, 5, 9), false, ((mkRat (309631) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 3, true⟩, [55, 40, 572, 555, 576, 48], ⟨areaIndex (0, 3, 6), false, ((mkRat (279767) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 5, false⟩, [55, 40, 572, 555, 55], ⟨areaIndex (3, 5, 6), false, ((mkRat (9353) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 4, 8, true⟩, [55, 40, 572, 555, 545, 577, 39], ⟨areaIndex (4, 6, 8), true, ((mkRat (177227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 5, 8, true⟩, [55, 40, 572, 555, 31, 90], ⟨areaIndex (5, 6, 8), true, ((mkRat (129853) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 0, 3, true⟩, [55, 575, 552, 551, 576, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (206363) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 3, 5, false⟩, [55, 575, 552, 551, 55], ⟨areaIndex (3, 5, 9), false, ((mkRat (9353) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [55, 575, 552, 551, 545, 577, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (16221) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 3, 5, true⟩, [570, 557, 552, 32, 555, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (10131) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 2, 3, false⟩, [583, 41, 578, 556, 550, 580, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (56819) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 7), 6, 3, 5, true⟩, [571, 557, 41, 40, 30, 591], ⟨areaIndex (3, 5, 6), true, ((mkRat (20263) 100000))⟩⟩]⟩,
   ⟨[⟨.endpoint 563 (0, 2, 4) true, [((mkRat (-288303) 1000000), []), (1, [1])]⟩,
    ⟨.endpoint 565 (0, 3, 7) true, [((mkRat (-443253) 1000000), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 562 (0, 1, 3) false, [((mkRat (-46003) 125000), []), (1, [0])]⟩,
    ⟨.endpoint 569 (3, 4, 7) false, [((mkRat (-143477) 100000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 545 (3, 4, 8) false, [((mkRat (-18051) 12500), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 30 (3, 5, 7) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 18 (1, 4, 5) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 592 (2, 3, 6) true, [((mkRat (-56819) 500000), []), (1, [1, 2]), (-1, [1, 7]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 25 (3, 4, 6) true, [((mkRat (907) 1000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 572 (3, 6, 7) false, [((mkRat (-323473) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 586 (4, 6, 8) true, [((mkRat (-177227) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 6) false, [((mkRat (-279) 1000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 552 (3, 7, 9) true, [((mkRat (-101693) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 573 (3, 7, 9) true, [((mkRat (99211) 500000), []), (1, [2, 8]), (-1, [2, 12]), (-1, [8, 13]), (-1, [9]), (1, [9, 12]), (1, [13])]⟩,
    ⟨.endpoint 44 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 590 (4, 8, 9) false, [((mkRat (-16221) 62500), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 28 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 23 (2, 3, 9) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 13]), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 35 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 12 (0, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [5, 6])]⟩,
    ⟨.endpoint 593 (3, 5, 6) false, [((mkRat (-20263) 100000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 587 (5, 6, 8) true, [((mkRat (-129853) 1000000), []), (1, [4, 7]), (-1, [4, 11]), (-1, [5, 6]), (1, [5, 10]), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 40 (5, 6, 7) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [4, 9]), (-1, [5, 6]), (1, [5, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 9 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 13 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 588 (0, 3, 9) true, [((mkRat (206363) 500000), []), (1, [2, 12]), (-1, [13])]⟩,
    ⟨.endpoint 566 (0, 4, 6) false, [((mkRat (-9843) 31250), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 11 (0, 4, 9) false, [((mkRat (-347) 500), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 31 (3, 5, 8) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 591 (3, 5, 9) false, [((mkRat (-10131) 50000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.endpoint 589 (3, 5, 9) false, [((mkRat (9353) 31250), []), (-1, [2, 4]), (1, [2, 12]), (1, [4, 13]), (1, [5]), (-1, [5, 12]), (-1, [13])]⟩,
    ⟨.endpoint 584 (0, 3, 6) true, [((mkRat (279767) 500000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 579 (0, 5, 9) false, [((mkRat (-126491) 1000000), []), (-1, [4, 13]), (1, [5, 12])]⟩,
    ⟨.relation (.quad (0, 2, 4, 1) [5] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (1, [1])]⟩,
    ⟨.relation (.quad (0, 6, 4, 1) [5] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 22 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 550 (2, 3, 4) true, [((mkRat (395387) 500000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 33 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 553 (1, 3, 4) true, [((mkRat (855651) 1000000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 39 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 19 (1, 4, 7) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 20 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 570 (3, 6, 7) false, [((mkRat (210101) 500000), []), (-1, [2, 6]), (1, [2, 8]), (1, [6, 9]), (1, [7]), (-1, [7, 8]), (-1, [9])]⟩,
    ⟨.endpoint 585 (3, 5, 6) false, [((mkRat (9353) 31250), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    ⟨.endpoint 41 (5, 6, 9) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [4, 13]), (1, [5, 6]), (-1, [5, 12]), (-1, [6, 13]), (1, [7, 12])]⟩],
    [⟨0, 1, true, ((mkRat (288303) 1000000))⟩,
    ⟨1, 9, true, ((mkRat (499363) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (46003) 125000))⟩,
    ⟨3, 8, true, ((mkRat (690189) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (572349) 1000000))⟩,
    ⟨4, 3, false, ((mkRat (19627) 50000))⟩,
    ⟨4, 10, true, ((mkRat (291307) 500000))⟩,
    ⟨4, 11, true, ((mkRat (35023) 50000))⟩,
    ⟨5, 2, false, ((mkRat (117431) 1000000))⟩,
    ⟨5, 4, false, ((mkRat (15073) 125000))⟩,
    ⟨5, 9, true, ((mkRat (858159) 1000000))⟩,
    ⟨6, 5, false, ((mkRat (381541) 500000))⟩,
    ⟨7, 1, false, ((mkRat (192107) 200000))⟩,
    ⟨7, 7, true, ((mkRat (19767) 125000))⟩,
    ⟨8, 6, false, ((mkRat (86661) 100000))⟩,
    ⟨9, 6, false, ((mkRat (118021) 200000))⟩,
    ⟨10, 7, false, ((mkRat (387711) 500000))⟩,
    ⟨11, 0, true, ((mkRat (472797) 1000000))⟩,
    ⟨12, 12, false, ((mkRat (435569) 500000))⟩,
    ⟨13, 12, true, ((mkRat (412279) 1000000))⟩,
    ⟨14, 13, false, ((mkRat (83507) 100000))⟩,
    ⟨15, 13, false, ((mkRat (335561) 500000))⟩,
    ⟨16, 12, true, ((mkRat (524413) 1000000))⟩,
    ⟨16, 13, true, ((mkRat (324397) 1000000))⟩,
    ⟨17, 1, false, ((mkRat (932903) 1000000))⟩,
    ⟨18, 12, false, ((mkRat (867399) 1000000))⟩,
    ⟨19, 5, true, ((mkRat (182521) 1000000))⟩,
    ⟨20, 7, true, ((mkRat (356863) 1000000))⟩,
    ⟨21, 7, false, ((mkRat (29911) 40000))⟩,
    ⟨22, 7, false, ((mkRat (72581) 100000))⟩,
    ⟨23, 3, false, ((mkRat (18891) 125000))⟩,
    ⟨23, 4, true, ((mkRat (54987) 500000))⟩,
    ⟨23, 5, false, ((mkRat (296603) 1000000))⟩,
    ⟨24, 5, true, ((mkRat (1499) 8000))⟩,
    ⟨25, 13, false, ((mkRat (257293) 500000))⟩,
    ⟨26, 6, true, ((mkRat (87041) 250000))⟩,
    ⟨27, 12, true, ((mkRat (90521) 125000))⟩,
    ⟨28, 11, true, ((mkRat (13832) 15625))⟩,
    ⟨29, 13, true, ((mkRat (83679) 250000))⟩,
    ⟨30, 13, false, ((mkRat (128491) 250000))⟩,
    ⟨31, 7, false, ((mkRat (628831) 1000000))⟩,
    ⟨32, 5, true, ((mkRat (37653) 200000))⟩,
    ⟨33, 1, true, ((mkRat (18617) 62500))⟩,
    ⟨34, 6, true, ((mkRat (351803) 1000000))⟩,
    ⟨35, 1, true, ((mkRat (395977) 500000))⟩,
    ⟨35, 2, true, ((mkRat (12461) 125000))⟩,
    ⟨36, 0, true, ((mkRat (153843) 250000))⟩,
    ⟨37, 1, false, ((mkRat (925963) 1000000))⟩,
    ⟨38, 1, false, ((mkRat (883617) 1000000))⟩,
    ⟨39, 8, true, ((mkRat (702641) 1000000))⟩,
    ⟨39, 10, false, ((mkRat (440573) 500000))⟩,
    ⟨4, 10, true, ((mkRat (586251) 1000000))⟩,
    ⟨40, 0, false, ((mkRat (990239) 1000000))⟩,
    ⟨41, 9, false, ((mkRat (441001) 500000))⟩,
    ⟨41, 10, true, ((mkRat (748663) 1000000))⟩,
    ⟨41, 11, true, ((mkRat (121147) 125000))⟩,
    ⟨42, 0, false, ((mkRat (57231) 62500))⟩,
    ⟨43, 0, false, ((mkRat (885639) 1000000))⟩,
    ⟨44, 0, true, ((mkRat (385623) 500000))⟩,
    ⟨5, 2, false, ((mkRat (409) 4000))⟩,
    ⟨5, 4, false, ((mkRat (112889) 1000000))⟩,
    ⟨5, 8, true, ((mkRat (974261) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (10993) 12500))⟩,
    ⟨6, 3, true, ((mkRat (28711) 250000))⟩,
    ⟨9, 6, false, ((mkRat (293259) 500000))⟩,
    ⟨45, 6, true, ((mkRat (110473) 250000))⟩,
    ⟨13, 12, true, ((mkRat (731057) 1000000))⟩,
    ⟨16, 13, true, ((mkRat (2717) 8000))⟩,
    ⟨17, 1, false, ((mkRat (210227) 250000))⟩,
    ⟨17, 13, true, ((mkRat (208543) 500000))⟩,
    ⟨18, 12, false, ((mkRat (427401) 500000))⟩,
    ⟨19, 5, true, ((mkRat (9019) 40000))⟩,
    ⟨19, 6, true, ((mkRat (445867) 1000000))⟩,
    ⟨20, 7, true, ((mkRat (6028) 15625))⟩,
    ⟨46, 7, false, ((mkRat (140259) 250000))⟩,
    ⟨22, 7, false, ((mkRat (511773) 1000000))⟩,
    ⟨47, 7, true, ((mkRat (218373) 500000))⟩],
    [((mkRat (385623) 500000), (mkRat (885639) 1000000)), ((mkRat (395977) 500000), (mkRat (210227) 250000)), ((mkRat (12461) 125000), (mkRat (409) 4000)), ((mkRat (28711) 250000), (mkRat (18891) 125000)), ((mkRat (54987) 500000), (mkRat (112889) 1000000)), ((mkRat (9019) 40000), (mkRat (296603) 1000000)), ((mkRat (445867) 1000000), (mkRat (293259) 500000)), ((mkRat (218373) 500000), (mkRat (511773) 1000000)), ((mkRat (974261) 1000000), 1), ((mkRat (10993) 12500), (mkRat (441001) 500000)), ((mkRat (748663) 1000000), (mkRat (440573) 500000)), ((mkRat (121147) 125000), 1), ((mkRat (731057) 1000000), (mkRat (427401) 500000)), ((mkRat (208543) 500000), (mkRat (128491) 250000))]⟩⟩

def bittt_node_rmmpppmmmEnd : CoordinateLeaf := ⟨bittt_node_rmmpppmmmStage0, 23⟩

def bittt_node_rmmpppmmmStage0Input : Box := [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (655111) 1000000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmmpppmmmStage0Facts0 : List SFact := (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmmpppmmmStage0SignData1 : List SignStep := (bittt_node_rmmpppmmmStage0.signs.drop 0).take 8
def bittt_node_rmmpppmmmStage0Facts1 : List SFact := bittt_node_rmmpppmmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppmmmStage0Facts0
theorem bittt_node_rmmpppmmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts0 bittt_node_rmmpppmmmStage0SignData1 = some bittt_node_rmmpppmmmStage0Facts1 := by
  decide +kernel

def bittt_node_rmmpppmmmStage0SignData2 : List SignStep := (bittt_node_rmmpppmmmStage0.signs.drop 8).take 8
def bittt_node_rmmpppmmmStage0Facts2 : List SFact := bittt_node_rmmpppmmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppmmmStage0Facts1
theorem bittt_node_rmmpppmmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts1 bittt_node_rmmpppmmmStage0SignData2 = some bittt_node_rmmpppmmmStage0Facts2 := by
  decide +kernel

def bittt_node_rmmpppmmmStage0SignData3 : List SignStep := (bittt_node_rmmpppmmmStage0.signs.drop 16).take 8
def bittt_node_rmmpppmmmStage0Facts3 : List SFact := bittt_node_rmmpppmmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppmmmStage0Facts2
theorem bittt_node_rmmpppmmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts2 bittt_node_rmmpppmmmStage0SignData3 = some bittt_node_rmmpppmmmStage0Facts3 := by
  decide +kernel

def bittt_node_rmmpppmmmStage0SignData4 : List SignStep := (bittt_node_rmmpppmmmStage0.signs.drop 24).take 8
def bittt_node_rmmpppmmmStage0Facts4 : List SFact := bittt_node_rmmpppmmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppmmmStage0Facts3
theorem bittt_node_rmmpppmmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts3 bittt_node_rmmpppmmmStage0SignData4 = some bittt_node_rmmpppmmmStage0Facts4 := by
  decide +kernel

def bittt_node_rmmpppmmmStage0SignData5 : List SignStep := (bittt_node_rmmpppmmmStage0.signs.drop 32).take 6
def bittt_node_rmmpppmmmStage0Facts5 : List SFact := bittt_node_rmmpppmmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppmmmStage0Facts4
theorem bittt_node_rmmpppmmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts4 bittt_node_rmmpppmmmStage0SignData5 = some bittt_node_rmmpppmmmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts0 bittt_node_rmmpppmmmStage0.signs = some bittt_node_rmmpppmmmStage0Facts5 := by
  let chunks := bittt_node_rmmpppmmmStage0SignData1 ++ (bittt_node_rmmpppmmmStage0SignData2 ++ (bittt_node_rmmpppmmmStage0SignData3 ++ (bittt_node_rmmpppmmmStage0SignData4 ++ (bittt_node_rmmpppmmmStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmpppmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts0 steps = some bittt_node_rmmpppmmmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmpppmmmStage0Signs1_checked (replaySigns_compose bittt_node_rmmpppmmmStage0Signs2_checked (replaySigns_compose bittt_node_rmmpppmmmStage0Signs3_checked (replaySigns_compose bittt_node_rmmpppmmmStage0Signs4_checked (bittt_node_rmmpppmmmStage0Signs5_checked)))))

theorem bittt_node_rmmpppmmmStage0Seeds0_checked :
    (listSlice bittt_node_rmmpppmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Seeds1_checked :
    (listSlice bittt_node_rmmpppmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Seeds2_checked :
    (listSlice bittt_node_rmmpppmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Seeds3_checked :
    (listSlice bittt_node_rmmpppmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Seeds4_checked :
    (listSlice bittt_node_rmmpppmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Seeds5_checked :
    (listSlice bittt_node_rmmpppmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Seeds6_checked :
    (listSlice bittt_node_rmmpppmmmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Seeds7_checked :
    (listSlice bittt_node_rmmpppmmmStage0.area.seeds (56,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Seeds_checked : bittt_node_rmmpppmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppmmmStage0Seeds0_checked, bittt_node_rmmpppmmmStage0Seeds1_checked, bittt_node_rmmpppmmmStage0Seeds2_checked, bittt_node_rmmpppmmmStage0Seeds3_checked, bittt_node_rmmpppmmmStage0Seeds4_checked, bittt_node_rmmpppmmmStage0Seeds5_checked, bittt_node_rmmpppmmmStage0Seeds6_checked, bittt_node_rmmpppmmmStage0Seeds7_checked]

def bittt_node_rmmpppmmmStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (93) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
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
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨49, false, ((mkRat (853009567) 1000000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨357, false, ((mkRat (17894203) 25000000))⟩,
    ⟨358, false, ((mkRat (409959195167) 500000000000))⟩,
    ⟨579, false, ((mkRat (12696254241) 25000000000))⟩,
    ⟨345, false, ((mkRat (805351) 1000000))⟩,
    ⟨35, false, ((mkRat (619351) 1000000))⟩,
    ⟨459, false, ((mkRat (66701) 100000))⟩,
    ⟨46, false, ((mkRat (66701) 100000))⟩,
    ⟨489, false, ((mkRat (529763) 1000000))⟩,
    ⟨367, false, ((mkRat (529769) 1000000))⟩,
    ⟨359, false, ((mkRat (343769) 1000000))⟩,
    ⟨35, true, ((mkRat (25963) 200000))⟩,
    ⟨57, false, ((mkRat (350589) 500000))⟩,
    ⟨59, true, ((mkRat (109729) 1000000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨359, true, ((mkRat (34539) 250000))⟩,
    ⟨379, true, ((mkRat (23597) 250000))⟩,
    ⟨356, true, ((mkRat (38097) 250000))⟩,
    ⟨589, true, ((mkRat (57693) 200000))⟩,
    ⟨489, true, ((mkRat (38379) 250000))⟩,
    ⟨679, true, ((mkRat (25253) 250000))⟩,
    ⟨689, true, ((mkRat (103197) 1000000))⟩,
    ⟨135, true, ((mkRat (24571) 250000))⟩,
    ⟨69, true, ((mkRat (120187) 1000000))⟩,
    ⟨36, true, ((mkRat (11871) 62500))⟩,
    ⟨48, true, ((mkRat (154313) 1000000))⟩,
    ⟨38, true, ((mkRat (145507) 500000))⟩,
    ⟨46, false, ((mkRat (639823) 1000000))⟩,
    ⟨345, true, ((mkRat (84597) 250000))⟩,
    ⟨348, true, ((mkRat (84879) 250000))⟩,
    ⟨367, false, ((mkRat (470381) 1000000))⟩,
    ⟨579, false, ((mkRat (19329) 40000))⟩,
    ⟨589, false, ((mkRat (588763) 1000000))⟩,
    ⟨367, true, ((mkRat (721) 2500))⟩,
    ⟨368, true, ((mkRat (289197) 1000000))⟩,
    ⟨579, true, ((mkRat (71753) 250000))⟩,
    ⟨578, true, ((mkRat (140217) 1000000))⟩,
    ⟨37, true, ((mkRat (218323) 1000000))⟩,
    ⟨458, true, ((mkRat (3811) 31250))⟩,
    ⟨35, false, ((mkRat (559963) 1000000))⟩,
    ⟨57, false, ((mkRat (523323) 1000000))⟩,
    ⟨468, false, ((mkRat (636743) 1000000))⟩,
    ⟨35, true, ((mkRat (149421) 1000000))⟩,
    ⟨59, true, ((mkRat (14793) 125000))⟩,
    ⟨235, true, ((mkRat (48881) 500000))⟩,
    ⟨458, false, ((mkRat (678461) 1000000))⟩,
    ⟨345, false, ((mkRat (91949) 125000))⟩,
    ⟨39, true, ((mkRat (146701) 1000000))⟩,
    ⟨49, false, ((mkRat (168213) 200000))⟩,
    ⟨459, false, ((mkRat (632593) 1000000))⟩,
    ⟨36, false, ((mkRat (152877) 250000))⟩,
    ⟨356, false, ((mkRat (334369) 1000000))⟩,
    ⟨568, true, ((mkRat (15003) 125000))⟩,
    ⟨39, false, ((mkRat (28733) 62500))⟩,
    ⟨359, false, ((mkRat (334369) 1000000))⟩,
    ⟨489, true, ((mkRat (195667) 1000000))⟩,
    ⟨359, true, ((mkRat (16779) 100000))⟩,
    ⟨36, true, ((mkRat (248739) 1000000))⟩,
    ⟨236, true, ((mkRat (24629) 250000))⟩,
    ⟨356, true, ((mkRat (165857) 1000000))⟩,
    ⟨468, false, ((mkRat (27049) 50000))⟩,
    ⟨46, false, ((mkRat (313939) 500000))⟩,
    ⟨345, true, ((mkRat (351857) 1000000))⟩,
    ⟨348, true, ((mkRat (381667) 1000000))⟩,
    ⟨367, false, ((mkRat (28557) 62500))⟩,
    ⟨579, false, ((mkRat (453591) 1000000))⟩,
    ⟨35, true, ((mkRat (80487) 500000))⟩,
    ⟨59, true, ((mkRat (24119) 200000))⟩,
    ⟨234, true, ((mkRat (94173) 500000))⟩,
    ⟨347, true, ((mkRat (181481) 500000))⟩,
    ⟨359, true, ((mkRat (175519) 1000000))⟩,
    ⟨379, true, ((mkRat (789) 8000))⟩,
    ⟨568, true, ((mkRat (61331) 500000))⟩,
    ⟨356, true, ((mkRat (178277) 1000000))⟩,
    ⟨456, true, ((mkRat (47741) 500000))⟩,
    ⟨689, true, ((mkRat (14319) 125000))⟩,
    ⟨679, true, ((mkRat (107259) 1000000))⟩,
    ⟨135, true, ((mkRat (13013) 125000))⟩,
    ⟨69, true, ((mkRat (132959) 1000000))⟩,
    ⟨479, true, ((mkRat (188181) 1000000))⟩,
    ⟨47, true, ((mkRat (37497) 100000))⟩,
    ⟨48, true, ((mkRat (12849) 50000))⟩,
    ⟨38, true, ((mkRat (393681) 1000000))⟩,
    ⟨46, false, ((mkRat (307553) 500000))⟩,
    ⟨345, true, ((mkRat (366759) 1000000))⟩,
    ⟨347, true, ((mkRat (189903) 500000))⟩,
    ⟨367, false, ((mkRat (111123) 250000))⟩,
    ⟨579, false, ((mkRat (3533) 8000))⟩,
    ⟨589, false, ((mkRat (2757) 5000))⟩,
    ⟨367, true, ((mkRat (74721) 250000))⟩,
    ⟨368, true, ((mkRat (37569) 125000))⟩,
    ⟨459, true, ((mkRat (140741) 500000))⟩,
    ⟨579, true, ((mkRat (293259) 1000000))⟩,
    ⟨37, true, ((mkRat (338979) 1000000))⟩,
    ⟨458, true, ((mkRat (136917) 1000000))⟩,
    ⟨35, false, ((mkRat (66449) 125000))⟩,
    ⟨57, false, ((mkRat (121113) 250000))⟩,
    ⟨457, true, ((mkRat (174353) 1000000))⟩,
    ⟨35, true, ((mkRat (41079) 250000))⟩,
    ⟨59, true, ((mkRat (12503) 100000))⟩,
    ⟨235, true, ((mkRat (108249) 1000000))⟩,
    ⟨458, false, ((mkRat (164513) 250000))⟩,
    ⟨345, false, ((mkRat (724079) 1000000))⟩,
    ⟨39, true, ((mkRat (160041) 1000000))⟩,
    ⟨459, false, ((mkRat (31071) 50000))⟩,
    ⟨36, false, ((mkRat (148941) 250000))⟩,
    ⟨356, false, ((mkRat (64777) 200000))⟩,
    ⟨568, true, ((mkRat (25019) 200000))⟩,
    ⟨39, false, ((mkRat (223517) 500000))⟩,
    ⟨359, false, ((mkRat (64777) 200000))⟩,
    ⟨489, true, ((mkRat (217321) 1000000))⟩,
    ⟨359, true, ((mkRat (4619) 25000))⟩,
    ⟨36, true, ((mkRat (5243) 20000))⟩,
    ⟨236, true, ((mkRat (109551) 1000000))⟩,
    ⟨356, true, ((mkRat (92527) 500000))⟩,
    ⟨456, true, ((mkRat (11999) 125000))⟩,
    ⟨468, false, ((mkRat (12949) 25000))⟩,
    ⟨46, true, ((mkRat (35249) 125000))⟩,
    ⟨345, true, ((mkRat (187023) 500000))⟩,
    ⟨348, true, ((mkRat (403321) 1000000))⟩,
    ⟨367, false, ((mkRat (87543) 200000))⟩,
    ⟨579, false, ((mkRat (6756) 15625))⟩,
    ⟨35, true, ((mkRat (20793) 125000))⟩,
    ⟨234, true, ((mkRat (38739) 200000))⟩,
    ⟨347, true, ((mkRat (383807) 1000000))⟩,
    ⟨359, true, ((mkRat (47287) 250000))⟩,
    ⟨379, true, ((mkRat (100171) 1000000))⟩,
    ⟨568, true, ((mkRat (126423) 1000000))⟩,
    ⟨356, true, ((mkRat (189953) 1000000))⟩,
    ⟨456, true, ((mkRat (104427) 1000000))⟩,
    ⟨689, true, ((mkRat (122601) 1000000))⟩,
    ⟨679, true, ((mkRat (112969) 1000000))⟩,
    ⟨69, true, ((mkRat (67821) 500000))⟩,
    ⟨479, true, ((mkRat (203409) 1000000))⟩,
    ⟨47, true, ((mkRat (79163) 200000))⟩,
    ⟨48, true, ((mkRat (139317) 500000))⟩,
    ⟨37, true, ((mkRat (93973) 250000))⟩,
    ⟨46, false, ((mkRat (612423) 1000000))⟩,
    ⟨345, true, ((mkRat (19369) 50000))⟩,
    ⟨347, true, ((mkRat (19829) 50000))⟩,
    ⟨367, false, ((mkRat (27051) 62500))⟩,
    ⟨579, false, ((mkRat (8529) 20000))⟩,
    ⟨589, false, ((mkRat (537771) 1000000))⟩,
    ⟨367, true, ((mkRat (15307) 50000))⟩,
    ⟨368, true, ((mkRat (308601) 1000000))⟩,
    ⟨459, true, ((mkRat (290427) 1000000))⟩,
    ⟨579, true, ((mkRat (298969) 1000000))⟩,
    ⟨35, false, ((mkRat (510971) 1000000))⟩,
    ⟨57, false, ((mkRat (460963) 1000000))⟩,
    ⟨457, true, ((mkRat (2998) 15625))⟩,
    ⟨458, true, ((mkRat (29343) 200000))⟩,
    ⟨35, true, ((mkRat (5221) 31250))⟩,
    ⟨59, true, ((mkRat (25197) 200000))⟩,
    ⟨235, true, ((mkRat (27701) 250000))⟩,
    ⟨458, false, ((mkRat (32691) 50000))⟩,
    ⟨345, false, ((mkRat (361477) 500000))⟩,
    ⟨39, true, ((mkRat (1329) 8000))⟩,
    ⟨459, false, ((mkRat (620037) 1000000))⟩,
    ⟨36, false, ((mkRat (583959) 1000000))⟩,
    ⟨356, false, ((mkRat (316629) 1000000))⟩,
    ⟨568, true, ((mkRat (63691) 500000))⟩,
    ⟨39, false, ((mkRat (436923) 1000000))⟩,
    ⟨359, false, ((mkRat (316629) 1000000))⟩,
    ⟨489, true, ((mkRat (46027) 200000))⟩,
    ⟨359, true, ((mkRat (193083) 1000000))⟩,
    ⟨36, true, ((mkRat (5341) 20000))⟩,
    ⟨236, true, ((mkRat (110773) 1000000))⟩,
    ⟨356, true, ((mkRat (96727) 500000))⟩,
    ⟨456, true, ((mkRat (105179) 1000000))⟩,
    ⟨468, false, ((mkRat (255683) 500000))⟩,
    ⟨46, true, ((mkRat (291179) 1000000))⟩,
    ⟨345, true, ((mkRat (391633) 1000000))⟩,
    ⟨348, true, ((mkRat (83227) 200000))⟩,
    ⟨367, false, ((mkRat (85863) 200000))⟩,
    ⟨579, false, ((mkRat (84503) 200000))⟩,
    ⟨35, true, ((mkRat (20977) 125000))⟩,
    ⟨234, true, ((mkRat (198177) 1000000))⟩,
    ⟨359, true, ((mkRat (7819) 40000))⟩,
    ⟨379, true, ((mkRat (100889) 1000000))⟩,
    ⟨458, true, ((mkRat (18639) 125000))⟩,
    ⟨568, true, ((mkRat (32017) 250000))⟩,
    ⟨356, true, ((mkRat (97891) 500000))⟩,
    ⟨456, true, ((mkRat (112433) 1000000))⟩,
    ⟨689, true, ((mkRat (64129) 500000))⟩,
    ⟨679, true, ((mkRat (23489) 200000))⟩,
    ⟨69, true, ((mkRat (16997) 125000))⟩,
    ⟨479, true, ((mkRat (42901) 200000))⟩,
    ⟨48, true, ((mkRat (36431) 125000))⟩,
    ⟨37, true, ((mkRat (400853) 1000000))⟩,
    ⟨46, true, ((mkRat (298433) 1000000))⟩,
    ⟨46, false, ((mkRat (612089) 1000000))⟩,
    ⟨345, true, ((mkRat (80243) 200000))⟩,
    ⟨367, false, ((mkRat (426987) 1000000))⟩,
    ⟨579, false, ((mkRat (83881) 200000))⟩,
    ⟨589, false, ((mkRat (132861) 250000))⟩,
    ⟨367, true, ((mkRat (155667) 500000))⟩,
    ⟨368, true, ((mkRat (157129) 500000))⟩,
    ⟨459, true, ((mkRat (298433) 1000000))⟩,
    ⟨579, true, ((mkRat (60689) 200000))⟩,
    ⟨35, false, ((mkRat (31071) 62500))⟩,
    ⟨57, false, ((mkRat (222593) 500000))⟩,
    ⟨458, true, ((mkRat (156991) 1000000))⟩,
    ⟨469, true, ((mkRat (93101) 1000000))⟩,
    ⟨35, true, ((mkRat (41977) 250000))⟩,
    ⟨59, true, ((mkRat (25221) 200000))⟩,
    ⟨235, true, ((mkRat (349) 3125))⟩,
    ⟨458, false, ((mkRat (163181) 250000))⟩,
    ⟨345, false, ((mkRat (180703) 250000))⟩,
    ⟨46, false, ((mkRat (152997) 250000))⟩,
    ⟨39, true, ((mkRat (5319) 31250))⟩,
    ⟨459, false, ((mkRat (61979) 100000))⟩,
    ⟨36, false, ((mkRat (115131) 200000))⟩,
    ⟨356, false, ((mkRat (62287) 200000))⟩,
    ⟨568, true, ((mkRat (32131) 250000))⟩,
    ⟨39, false, ((mkRat (429491) 1000000))⟩,
    ⟨359, false, ((mkRat (62287) 200000))⟩,
    ⟨489, true, ((mkRat (23901) 100000))⟩,
    ⟨359, true, ((mkRat (24677) 125000))⟩,
    ⟨36, true, ((mkRat (268881) 1000000))⟩,
    ⟨236, true, ((mkRat (111587) 1000000))⟩,
    ⟨356, true, ((mkRat (6177) 31250))⟩,
    ⟨468, false, ((mkRat (127191) 250000))⟩,
    ⟨345, true, ((mkRat (403097) 1000000))⟩,
    ⟨348, true, ((mkRat (42501) 100000))⟩,
    ⟨367, false, ((mkRat (85021) 200000))⟩,
    ⟨579, false, ((mkRat (52183) 125000))⟩,
    ⟨35, true, ((mkRat (84107) 500000))⟩,
    ⟨59, true, ((mkRat (63063) 500000))⟩,
    ⟨234, true, ((mkRat (100803) 500000))⟩,
    ⟨359, true, ((mkRat (198737) 1000000))⟩,
    ⟨379, true, ((mkRat (101259) 1000000))⟩,
    ⟨458, true, ((mkRat (158377) 1000000))⟩,
    ⟨568, true, ((mkRat (128893) 1000000))⟩,
    ⟨356, true, ((mkRat (99439) 500000))⟩,
    ⟨456, true, ((mkRat (118127) 1000000))⟩,
    ⟨689, true, ((mkRat (33083) 250000))⟩,
    ⟨679, true, ((mkRat (120851) 1000000))⟩,
    ⟨69, true, ((mkRat (136021) 1000000))⟩,
    ⟨479, true, ((mkRat (222573) 1000000))⟩,
    ⟨48, true, ((mkRat (300323) 1000000))⟩,
    ⟨37, true, ((mkRat (104257) 250000))⟩,
    ⟨46, true, ((mkRat (304127) 1000000))⟩,
    ⟨46, false, ((mkRat (611943) 1000000))⟩,
    ⟨345, true, ((mkRat (82001) 200000))⟩,
    ⟨367, false, ((mkRat (423891) 1000000))⟩,
    ⟨579, false, ((mkRat (415773) 1000000))⟩,
    ⟨589, false, ((mkRat (264091) 500000))⟩,
    ⟨367, true, ((mkRat (31511) 100000))⟩,
    ⟨368, true, ((mkRat (79583) 250000))⟩,
    ⟨459, true, ((mkRat (76057) 250000))⟩,
    ⟨579, true, ((mkRat (306851) 1000000))⟩,
    ⟨35, false, ((mkRat (244173) 500000))⟩,
    ⟨57, false, ((mkRat (108783) 250000))⟩,
    ⟨458, true, ((mkRat (82039) 500000))⟩,
    ⟨469, true, ((mkRat (18727) 200000))⟩,
    ⟨35, true, ((mkRat (84113) 500000))⟩,
    ⟨59, true, ((mkRat (63071) 500000))⟩,
    ⟨235, true, ((mkRat (11233) 100000))⟩,
    ⟨458, false, ((mkRat (652287) 1000000))⟩,
    ⟨345, false, ((mkRat (722769) 1000000))⟩,
    ⟨46, false, ((mkRat (611409) 1000000))⟩,
    ⟨39, true, ((mkRat (172743) 1000000))⟩,
    ⟨459, false, ((mkRat (619701) 1000000))⟩,
    ⟨36, false, ((mkRat (11401) 20000))⟩,
    ⟨356, false, ((mkRat (307659) 1000000))⟩,
    ⟨368, false, ((mkRat (45973) 100000))⟩,
    ⟨568, true, ((mkRat (129131) 1000000))⟩,
    ⟨39, false, ((mkRat (212073) 500000))⟩,
    ⟨359, false, ((mkRat (307659) 1000000))⟩,
    ⟨489, true, ((mkRat (61347) 250000))⟩,
    ⟨359, true, ((mkRat (24971) 125000))⟩,
    ⟨489, false, ((mkRat (105819) 200000))⟩,
    ⟨36, true, ((mkRat (26961) 100000))⟩,
    ⟨236, true, ((mkRat (112219) 1000000))⟩,
    ⟨356, true, ((mkRat (199917) 1000000))⟩,
    ⟨468, false, ((mkRat (507317) 1000000))⟩,
    ⟨345, true, ((mkRat (102761) 250000))⟩,
    ⟨348, true, ((mkRat (107847) 250000))⟩,
    ⟨367, false, ((mkRat (105713) 250000))⟩,
    ⟨579, false, ((mkRat (207371) 500000))⟩,
    ⟨35, true, ((mkRat (42121) 250000))⟩,
    ⟨59, true, ((mkRat (31563) 250000))⟩,
    ⟨234, true, ((mkRat (204147) 1000000))⟩,
    ⟨359, true, ((mkRat (50127) 250000))⟩,
    ⟨379, true, ((mkRat (5073) 50000))⟩,
    ⟨458, true, ((mkRat (2578) 15625))⟩,
    ⟨568, true, ((mkRat (64667) 500000))⟩,
    ⟨356, true, ((mkRat (10029) 50000))⟩,
    ⟨456, true, ((mkRat (122183) 1000000))⟩,
    ⟨689, true, ((mkRat (135321) 1000000))⟩,
    ⟨679, true, ((mkRat (4937) 40000))⟩,
    ⟨69, true, ((mkRat (27209) 200000))⟩,
    ⟨479, true, ((mkRat (57121) 250000))⟩,
    ⟨48, true, ((mkRat (306701) 1000000))⟩,
    ⟨37, true, ((mkRat (53419) 125000))⟩,
    ⟨46, true, ((mkRat (308183) 1000000))⟩,
    ⟨46, false, ((mkRat (122277) 200000))⟩,
    ⟨345, true, ((mkRat (415763) 1000000))⟩,
    ⟨367, false, ((mkRat (422189) 1000000))⟩,
    ⟨579, false, ((mkRat (413801) 1000000))⟩,
    ⟨589, false, ((mkRat (526411) 1000000))⟩,
    ⟨367, true, ((mkRat (63577) 200000))⟩,
    ⟨368, true, ((mkRat (321321) 1000000))⟩,
    ⟨459, true, ((mkRat (154409) 500000))⟩,
    ⟨579, true, ((mkRat (12377) 40000))⟩,
    ⟨35, false, ((mkRat (120647) 250000))⟩,
    ⟨57, false, ((mkRat (107143) 250000))⟩,
    ⟨458, true, ((mkRat (21137) 125000))⟩,
    ⟨469, true, ((mkRat (1469) 15625))⟩,
    ⟨35, true, ((mkRat (168491) 1000000))⟩,
    ⟨59, true, ((mkRat (126261) 1000000))⟩,
    ⟨235, true, ((mkRat (11283) 100000))⟩,
    ⟨458, false, ((mkRat (651909) 1000000))⟩,
    ⟨345, false, ((mkRat (180657) 250000))⟩,
    ⟨46, false, ((mkRat (152751) 250000))⟩,
    ⟨39, true, ((mkRat (2179) 12500))⟩,
    ⟨459, false, ((mkRat (154887) 250000))⟩,
    ⟨36, false, ((mkRat (70773) 125000))⟩,
    ⟨356, false, ((mkRat (76221) 250000))⟩,
    ⟨368, false, ((mkRat (457559) 1000000))⟩,
    ⟨568, true, ((mkRat (16183) 125000))⟩,
    ⟨39, false, ((mkRat (84053) 200000))⟩,
    ⟨359, false, ((mkRat (76221) 250000))⟩,
    ⟨489, true, ((mkRat (25007) 100000))⟩,
    ⟨359, true, ((mkRat (201077) 1000000))⟩,
    ⟨489, false, ((mkRat (131979) 250000))⟩,
    ⟨36, true, ((mkRat (67537) 250000))⟩,
    ⟨236, true, ((mkRat (112693) 1000000))⟩,
    ⟨356, true, ((mkRat (50291) 250000))⟩,
    ⟨468, false, ((mkRat (126561) 250000))⟩,
    ⟨345, true, ((mkRat (416347) 1000000))⟩,
    ⟨348, true, ((mkRat (43607) 100000))⟩,
    ⟨367, false, ((mkRat (84321) 200000))⟩,
    ⟨579, false, ((mkRat (25827) 62500))⟩,
    ⟨35, true, ((mkRat (84339) 500000))⟩,
    ⟨59, true, ((mkRat (126339) 1000000))⟩,
    ⟨234, true, ((mkRat (12877) 62500))⟩,
    ⟨359, true, ((mkRat (25187) 125000))⟩,
    ⟨379, true, ((mkRat (25393) 250000))⟩,
    ⟨458, true, ((mkRat (42429) 250000))⟩,
    ⟨568, true, ((mkRat (129579) 1000000))⟩,
    ⟨356, true, ((mkRat (3149) 15625))⟩,
    ⟨456, true, ((mkRat (4999) 40000))⟩,
    ⟨689, true, ((mkRat (137539) 1000000))⟩,
    ⟨679, true, ((mkRat (15671) 125000))⟩,
    ⟨69, true, ((mkRat (136083) 1000000))⟩,
    ⟨479, true, ((mkRat (46563) 200000))⟩,
    ⟨48, true, ((mkRat (311383) 1000000))⟩,
    ⟨37, true, ((mkRat (217053) 500000))⟩,
    ⟨46, true, ((mkRat (12439) 40000))⟩,
    ⟨46, false, ((mkRat (305483) 500000))⟩,
    ⟨345, true, ((mkRat (419511) 1000000))⟩,
    ⟨367, false, ((mkRat (421233) 1000000))⟩,
    ⟨579, false, ((mkRat (412701) 1000000))⟩,
    ⟨589, false, ((mkRat (525423) 1000000))⟩,
    ⟨367, true, ((mkRat (15997) 50000))⟩,
    ⟨368, true, ((mkRat (323539) 1000000))⟩,
    ⟨459, true, ((mkRat (311991) 1000000))⟩,
    ⟨579, true, ((mkRat (38921) 125000))⟩,
    ⟨35, false, ((mkRat (11971) 25000))⟩,
    ⟨57, false, ((mkRat (424299) 1000000))⟩,
    ⟨458, true, ((mkRat (43169) 250000))⟩,
    ⟨469, true, ((mkRat (47139) 500000))⟩,
    ⟨35, true, ((mkRat (10543) 62500))⟩,
    ⟨59, true, ((mkRat (126353) 1000000))⟩,
    ⟨235, true, ((mkRat (113203) 1000000))⟩,
    ⟨458, false, ((mkRat (325813) 500000))⟩,
    ⟨345, false, ((mkRat (18063) 25000))⟩,
    ⟨46, false, ((mkRat (38169) 62500))⟩,
    ⟨39, true, ((mkRat (175329) 1000000))⟩,
    ⟨459, false, ((mkRat (619431) 1000000))⟩,
    ⟨36, false, ((mkRat (281761) 500000))⟩,
    ⟨356, false, ((mkRat (302829) 1000000))⟩,
    ⟨368, false, ((mkRat (22817) 50000))⟩,
    ⟨568, true, ((mkRat (32413) 250000))⟩,
    ⟨39, false, ((mkRat (417437) 1000000))⟩,
    ⟨359, false, ((mkRat (302829) 1000000))⟩,
    ⟨489, true, ((mkRat (126773) 500000))⟩,
    ⟨359, true, ((mkRat (100909) 500000))⟩,
    ⟨489, false, ((mkRat (105439) 200000))⟩,
    ⟨36, true, ((mkRat (10821) 40000))⟩,
    ⟨236, true, ((mkRat (22609) 200000))⟩,
    ⟨356, true, ((mkRat (201867) 1000000))⟩,
    ⟨468, false, ((mkRat (31599) 62500))⟩,
    ⟨345, true, ((mkRat (209921) 500000))⟩,
    ⟨348, true, ((mkRat (219773) 500000))⟩,
    ⟨367, false, ((mkRat (210451) 500000))⟩,
    ⟨579, false, ((mkRat (412379) 1000000))⟩,
    ⟨35, true, ((mkRat (84409) 500000))⟩,
    ⟨59, true, ((mkRat (126407) 1000000))⟩,
    ⟨234, true, ((mkRat (51857) 250000))⟩,
    ⟨359, true, ((mkRat (25257) 125000))⟩,
    ⟨379, true, ((mkRat (20327) 200000))⟩,
    ⟨458, true, ((mkRat (86553) 500000))⟩,
    ⟨568, true, ((mkRat (32429) 250000))⟩,
    ⟨356, true, ((mkRat (202079) 1000000))⟩,
    ⟨456, true, ((mkRat (126863) 1000000))⟩,
    ⟨689, true, ((mkRat (34799) 250000))⟩,
    ⟨679, true, ((mkRat (63417) 500000))⟩,
    ⟨69, true, ((mkRat (8507) 62500))⟩,
    ⟨479, true, ((mkRat (117999) 500000))⟩,
    ⟨48, true, ((mkRat (314859) 1000000))⟩,
    ⟨37, true, ((mkRat (438519) 1000000))⟩,
    ⟨46, true, ((mkRat (312863) 1000000))⟩,
    ⟨46, false, ((mkRat (24427) 40000))⟩,
    ⟨345, true, ((mkRat (210971) 500000))⟩,
    ⟨367, false, ((mkRat (42069) 100000))⟩,
    ⟨579, false, ((mkRat (206039) 500000))⟩,
    ⟨589, false, ((mkRat (524863) 1000000))⟩,
    ⟨367, true, ((mkRat (321469) 1000000))⟩,
    ⟨368, true, ((mkRat (81299) 250000))⟩,
    ⟨459, true, ((mkRat (314141) 1000000))⟩,
    ⟨579, true, ((mkRat (156417) 500000))⟩,
    ⟨35, false, ((mkRat (476409) 1000000))⟩,
    ⟨57, false, ((mkRat (105381) 250000))⟩,
    ⟨458, true, ((mkRat (35049) 200000))⟩,
    ⟨469, true, ((mkRat (18891) 200000))⟩,
    ⟨35, true, ((mkRat (84413) 500000))⟩,
    ⟨59, true, ((mkRat (63209) 500000))⟩,
    ⟨235, true, ((mkRat (56739) 500000))⟩,
    ⟨458, false, ((mkRat (325721) 500000))⟩,
    ⟨345, false, ((mkRat (722443) 1000000))⟩,
    ⟨46, false, ((mkRat (305249) 500000))⟩,
    ⟨39, true, ((mkRat (21997) 125000))⟩,
    ⟨459, false, ((mkRat (12387) 20000))⟩,
    ⟨36, false, ((mkRat (561689) 1000000))⟩,
    ⟨356, false, ((mkRat (3013) 10000))⟩,
    ⟨368, false, ((mkRat (455647) 1000000))⟩,
    ⟨568, true, ((mkRat (64879) 500000))⟩,
    ⟨39, false, ((mkRat (415369) 1000000))⟩,
    ⟨359, false, ((mkRat (3013) 10000))⟩,
    ⟨489, true, ((mkRat (256139) 1000000))⟩,
    ⟨359, true, ((mkRat (202239) 1000000))⟩,
    ⟨489, false, ((mkRat (263387) 500000))⟩,
    ⟨36, true, ((mkRat (13539) 50000))⟩,
    ⟨236, true, ((mkRat (22661) 200000))⟩,
    ⟨356, true, ((mkRat (50567) 250000))⟩,
    ⟨468, false, ((mkRat (505193) 1000000))⟩,
    ⟨345, true, ((mkRat (422131) 1000000))⟩,
    ⟨348, true, ((mkRat (442139) 1000000))⟩,
    ⟨367, false, ((mkRat (420501) 1000000))⟩,
    ⟨579, false, ((mkRat (82379) 200000))⟩,
    ⟨35, true, ((mkRat (84457) 500000))⟩,
    ⟨59, true, ((mkRat (63227) 500000))⟩,
    ⟨234, true, ((mkRat (208461) 1000000))⟩,
    ⟨359, true, ((mkRat (25297) 125000))⟩,
    ⟨379, true, ((mkRat (12709) 125000))⟩,
    ⟨458, true, ((mkRat (43887) 250000))⟩,
    ⟨568, true, ((mkRat (25959) 200000))⟩,
    ⟨356, true, ((mkRat (50597) 250000))⟩,
    ⟨456, true, ((mkRat (128129) 1000000))⟩,
    ⟨689, true, ((mkRat (70219) 500000))⟩,
    ⟨679, true, ((mkRat (63971) 500000))⟩,
    ⟨69, true, ((mkRat (136133) 1000000))⟩,
    ⟨479, true, ((mkRat (238343) 1000000))⟩,
    ⟨48, true, ((mkRat (79363) 250000))⟩,
    ⟨37, true, ((mkRat (44139) 100000))⟩,
    ⟨46, true, ((mkRat (314129) 1000000))⟩,
    ⟨46, false, ((mkRat (610477) 1000000))⟩,
    ⟨345, true, ((mkRat (423517) 1000000))⟩,
    ⟨367, false, ((mkRat (420381) 1000000))⟩,
    ⟨579, false, ((mkRat (411721) 1000000))⟩,
    ⟨589, false, ((mkRat (524543) 1000000))⟩,
    ⟨367, true, ((mkRat (161307) 500000))⟩,
    ⟨459, true, ((mkRat (4931) 15625))⟩,
    ⟨579, true, ((mkRat (156971) 500000))⟩,
    ⟨35, false, ((mkRat (237417) 500000))⟩,
    ⟨57, false, ((mkRat (16789) 40000))⟩,
    ⟨458, true, ((mkRat (22137) 125000))⟩,
    ⟨469, true, ((mkRat (94573) 1000000))⟩,
    ⟨35, true, ((mkRat (4223) 25000))⟩,
    ⟨59, true, ((mkRat (63231) 500000))⟩,
    ⟨235, true, ((mkRat (56841) 500000))⟩,
    ⟨458, false, ((mkRat (325663) 500000))⟩,
    ⟨345, false, ((mkRat (722391) 1000000))⟩,
    ⟨46, false, ((mkRat (610359) 1000000))⟩,
    ⟨39, true, ((mkRat (22049) 125000))⟩,
    ⟨459, false, ((mkRat (619297) 1000000))⟩,
    ⟨36, false, ((mkRat (28021) 50000))⟩,
    ⟨368, false, ((mkRat (455253) 1000000))⟩,
    ⟨568, true, ((mkRat (64909) 500000))⟩,
    ⟨39, false, ((mkRat (413849) 1000000))⟩,
    ⟨359, false, ((mkRat (60031) 200000))⟩,
    ⟨489, true, ((mkRat (1613) 6250))⟩,
    ⟨359, true, ((mkRat (202481) 1000000))⟩,
    ⟨489, false, ((mkRat (52653) 100000))⟩,
    ⟨36, true, ((mkRat (5419) 20000))⟩,
    ⟨236, true, ((mkRat (113497) 1000000))⟩,
    ⟨356, true, ((mkRat (101249) 500000))⟩,
    ⟨468, false, ((mkRat (504963) 1000000))⟩,
    ⟨345, true, ((mkRat (423627) 1000000))⟩,
    ⟨348, true, ((mkRat (5551) 12500))⟩,
    ⟨367, false, ((mkRat (420271) 1000000))⟩,
    ⟨579, false, ((mkRat (12863) 31250))⟩,
    ⟨35, true, ((mkRat (84489) 500000))⟩,
    ⟨59, true, ((mkRat (63243) 500000))⟩,
    ⟨234, true, ((mkRat (104613) 500000))⟩,
    ⟨359, true, ((mkRat (633) 3125))⟩,
    ⟨379, true, ((mkRat (101693) 1000000))⟩,
    ⟨134, true, ((mkRat (144349) 1000000))⟩,
    ⟨458, true, ((mkRat (88657) 500000))⟩,
    ⟨356, true, ((mkRat (202567) 1000000))⟩,
    ⟨456, true, ((mkRat (8061) 62500))⟩,
    ⟨679, true, ((mkRat (6439) 50000))⟩,
    ⟨245, true, ((mkRat (102303) 1000000))⟩,
    ⟨135, true, ((mkRat (53023) 500000))⟩,
    ⟨69, true, ((mkRat (136147) 1000000))⟩,
    ⟨479, true, ((mkRat (240077) 1000000))⟩,
    ⟨13, true, ((mkRat (46003) 125000))⟩,
    ⟨24, true, ((mkRat (288303) 1000000))⟩,
    ⟨48, true, ((mkRat (319393) 1000000))⟩,
    ⟨37, true, ((mkRat (443253) 1000000))⟩,
    ⟨46, true, ((mkRat (9843) 31250))⟩,
    ⟨46, false, ((mkRat (122069) 200000))⟩,
    ⟨345, true, ((mkRat (424543) 1000000))⟩,
    ⟨347, true, ((mkRat (43477) 100000))⟩,
    ⟨367, false, ((mkRat (210101) 500000))⟩,
    ⟨579, false, ((mkRat (102879) 250000))⟩,
    ⟨367, true, ((mkRat (323473) 1000000))⟩,
    ⟨379, false, ((mkRat (99211) 500000))⟩,
    ⟨459, true, ((mkRat (316549) 1000000))⟩,
    ⟨579, true, ((mkRat (15739) 50000))⟩,
    ⟨35, false, ((mkRat (29613) 62500))⟩,
    ⟨458, true, ((mkRat (89219) 500000))⟩,
    ⟨469, true, ((mkRat (94653) 1000000))⟩,
    ⟨59, true, ((mkRat (126491) 1000000))⟩,
    ⟨235, true, ((mkRat (14229) 125000))⟩,
    ⟨458, false, ((mkRat (651253) 1000000))⟩,
    ⟨345, false, ((mkRat (722357) 1000000))⟩,
    ⟨459, false, ((mkRat (309631) 500000))⟩,
    ⟨36, false, ((mkRat (279767) 500000))⟩,
    ⟨356, false, ((mkRat (9353) 31250))⟩,
    ⟨468, true, ((mkRat (177227) 1000000))⟩,
    ⟨568, true, ((mkRat (129853) 1000000))⟩,
    ⟨39, false, ((mkRat (206363) 500000))⟩,
    ⟨359, false, ((mkRat (9353) 31250))⟩,
    ⟨489, true, ((mkRat (16221) 62500))⟩,
    ⟨359, true, ((mkRat (10131) 50000))⟩,
    ⟨236, true, ((mkRat (56819) 500000))⟩,
    ⟨356, true, ((mkRat (20263) 100000))⟩]
theorem bittt_node_rmmpppmmmStage0Records_eq : bittt_node_rmmpppmmmStage0Records = bittt_node_rmmpppmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmpppmmmStage0Area0_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area1_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area2_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area3_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area4_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area5_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area6_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area7_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area8_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area9_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area10_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area11_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area12_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area13_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area14_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area15_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area16_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area17_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area18_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area19_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area20_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area21_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area22_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area23_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area24_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area25_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area26_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area27_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area28_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area29_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area30_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area31_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area32_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area33_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area34_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area35_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area36_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area37_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area38_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area39_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area40_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area41_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area42_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (504,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area43_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (516,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area44_checked :
    bittt_node_rmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records (528,8) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Area_checked :
    bittt_node_rmmpppmmmStage0.area.check .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmpppmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 8)] bittt_node_rmmpppmmmStage0Records_eq (by decide +kernel) bittt_node_rmmpppmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppmmmStage0Area0_checked, bittt_node_rmmpppmmmStage0Area1_checked, bittt_node_rmmpppmmmStage0Area2_checked, bittt_node_rmmpppmmmStage0Area3_checked, bittt_node_rmmpppmmmStage0Area4_checked, bittt_node_rmmpppmmmStage0Area5_checked, bittt_node_rmmpppmmmStage0Area6_checked, bittt_node_rmmpppmmmStage0Area7_checked, bittt_node_rmmpppmmmStage0Area8_checked, bittt_node_rmmpppmmmStage0Area9_checked, bittt_node_rmmpppmmmStage0Area10_checked, bittt_node_rmmpppmmmStage0Area11_checked, bittt_node_rmmpppmmmStage0Area12_checked, bittt_node_rmmpppmmmStage0Area13_checked, bittt_node_rmmpppmmmStage0Area14_checked, bittt_node_rmmpppmmmStage0Area15_checked, bittt_node_rmmpppmmmStage0Area16_checked, bittt_node_rmmpppmmmStage0Area17_checked, bittt_node_rmmpppmmmStage0Area18_checked, bittt_node_rmmpppmmmStage0Area19_checked, bittt_node_rmmpppmmmStage0Area20_checked, bittt_node_rmmpppmmmStage0Area21_checked, bittt_node_rmmpppmmmStage0Area22_checked, bittt_node_rmmpppmmmStage0Area23_checked, bittt_node_rmmpppmmmStage0Area24_checked, bittt_node_rmmpppmmmStage0Area25_checked, bittt_node_rmmpppmmmStage0Area26_checked, bittt_node_rmmpppmmmStage0Area27_checked, bittt_node_rmmpppmmmStage0Area28_checked, bittt_node_rmmpppmmmStage0Area29_checked, bittt_node_rmmpppmmmStage0Area30_checked, bittt_node_rmmpppmmmStage0Area31_checked, bittt_node_rmmpppmmmStage0Area32_checked, bittt_node_rmmpppmmmStage0Area33_checked, bittt_node_rmmpppmmmStage0Area34_checked, bittt_node_rmmpppmmmStage0Area35_checked, bittt_node_rmmpppmmmStage0Area36_checked, bittt_node_rmmpppmmmStage0Area37_checked, bittt_node_rmmpppmmmStage0Area38_checked, bittt_node_rmmpppmmmStage0Area39_checked, bittt_node_rmmpppmmmStage0Area40_checked, bittt_node_rmmpppmmmStage0Area41_checked, bittt_node_rmmpppmmmStage0Area42_checked, bittt_node_rmmpppmmmStage0Area43_checked, bittt_node_rmmpppmmmStage0Area44_checked]

theorem bittt_node_rmmpppmmmStage0Factors0_checked :
    (listSlice bittt_node_rmmpppmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Factors1_checked :
    (listSlice bittt_node_rmmpppmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Factors2_checked :
    (listSlice bittt_node_rmmpppmmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Factors3_checked :
    (listSlice bittt_node_rmmpppmmmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Factors4_checked :
    (listSlice bittt_node_rmmpppmmmStage0.coordinate.factors (32,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Factors5_checked :
    (listSlice bittt_node_rmmpppmmmStage0.coordinate.factors (40,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Factors_checked : bittt_node_rmmpppmmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppmmmStage0Factors0_checked, bittt_node_rmmpppmmmStage0Factors1_checked, bittt_node_rmmpppmmmStage0Factors2_checked, bittt_node_rmmpppmmmStage0Factors3_checked, bittt_node_rmmpppmmmStage0Factors4_checked, bittt_node_rmmpppmmmStage0Factors5_checked]

def bittt_node_rmmpppmmmStage0CutData1 : List Cut := (bittt_node_rmmpppmmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmpppmmmStage0CutBox1 : Box := [((mkRat (46003) 125000), 1), ((mkRat (288303) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (655111) 1000000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (690189) 1000000), 1), ((mkRat (572349) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmpppmmmStage0Cut1_checked : fastRefineBox (bittt_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0CutData1 = some bittt_node_rmmpppmmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmpppmmmStage0CutData2 : List Cut := (bittt_node_rmmpppmmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmpppmmmStage0CutBox2 : Box := [((mkRat (46003) 125000), 1), ((mkRat (288303) 1000000), 1), ((mkRat (93) 1000), (mkRat (117431) 1000000)), ((mkRat (93) 1000), (mkRat (19627) 50000)), ((mkRat (93) 1000), (mkRat (15073) 125000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (690189) 1000000), 1), ((mkRat (572349) 1000000), (mkRat (11027) 12500)), ((mkRat (291307) 500000), (mkRat (441077) 500000)), ((mkRat (35023) 50000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmpppmmmStage0Cut2_checked : fastRefineBox (bittt_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppmmmStage0CutBox1 bittt_node_rmmpppmmmStage0CutData2 = some bittt_node_rmmpppmmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmpppmmmStage0CutData3 : List Cut := (bittt_node_rmmpppmmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmpppmmmStage0CutBox3 : Box := [((mkRat (46003) 125000), 1), ((mkRat (288303) 1000000), (mkRat (192107) 200000)), ((mkRat (93) 1000), (mkRat (117431) 1000000)), ((mkRat (93) 1000), (mkRat (19627) 50000)), ((mkRat (93) 1000), (mkRat (15073) 125000)), ((mkRat (116171) 1000000), (mkRat (381541) 500000)), ((mkRat (279) 1000), (mkRat (86661) 100000)), ((mkRat (19767) 125000), (mkRat (851499) 1000000)), ((mkRat (690189) 1000000), 1), ((mkRat (858159) 1000000), (mkRat (11027) 12500)), ((mkRat (291307) 500000), (mkRat (441077) 500000)), ((mkRat (35023) 50000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmpppmmmStage0Cut3_checked : fastRefineBox (bittt_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppmmmStage0CutBox2 bittt_node_rmmpppmmmStage0CutData3 = some bittt_node_rmmpppmmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmpppmmmStage0CutData4 : List Cut := (bittt_node_rmmpppmmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmpppmmmStage0CutBox4 : Box := [((mkRat (472797) 1000000), 1), ((mkRat (288303) 1000000), (mkRat (192107) 200000)), ((mkRat (93) 1000), (mkRat (117431) 1000000)), ((mkRat (93) 1000), (mkRat (19627) 50000)), ((mkRat (93) 1000), (mkRat (15073) 125000)), ((mkRat (116171) 1000000), (mkRat (381541) 500000)), ((mkRat (279) 1000), (mkRat (118021) 200000)), ((mkRat (19767) 125000), (mkRat (387711) 500000)), ((mkRat (690189) 1000000), 1), ((mkRat (858159) 1000000), (mkRat (11027) 12500)), ((mkRat (291307) 500000), (mkRat (441077) 500000)), ((mkRat (35023) 50000), 1), ((mkRat (412279) 1000000), (mkRat (435569) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmpppmmmStage0Cut4_checked : fastRefineBox (bittt_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppmmmStage0CutBox3 bittt_node_rmmpppmmmStage0CutData4 = some bittt_node_rmmpppmmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmpppmmmStage0CutData5 : List Cut := (bittt_node_rmmpppmmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmpppmmmStage0CutBox5 : Box := [((mkRat (472797) 1000000), 1), ((mkRat (288303) 1000000), (mkRat (932903) 1000000)), ((mkRat (93) 1000), (mkRat (117431) 1000000)), ((mkRat (93) 1000), (mkRat (19627) 50000)), ((mkRat (93) 1000), (mkRat (15073) 125000)), ((mkRat (116171) 1000000), (mkRat (381541) 500000)), ((mkRat (279) 1000), (mkRat (118021) 200000)), ((mkRat (19767) 125000), (mkRat (387711) 500000)), ((mkRat (690189) 1000000), 1), ((mkRat (858159) 1000000), (mkRat (11027) 12500)), ((mkRat (291307) 500000), (mkRat (441077) 500000)), ((mkRat (35023) 50000), 1), ((mkRat (524413) 1000000), (mkRat (435569) 500000)), ((mkRat (324397) 1000000), (mkRat (335561) 500000))]
theorem bittt_node_rmmpppmmmStage0Cut5_checked : fastRefineBox (bittt_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppmmmStage0CutBox4 bittt_node_rmmpppmmmStage0CutData5 = some bittt_node_rmmpppmmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmpppmmmStage0CutData6 : List Cut := (bittt_node_rmmpppmmmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmpppmmmStage0CutBox6 : Box := [((mkRat (472797) 1000000), 1), ((mkRat (288303) 1000000), (mkRat (932903) 1000000)), ((mkRat (93) 1000), (mkRat (117431) 1000000)), ((mkRat (93) 1000), (mkRat (19627) 50000)), ((mkRat (93) 1000), (mkRat (15073) 125000)), ((mkRat (182521) 1000000), (mkRat (381541) 500000)), ((mkRat (279) 1000), (mkRat (118021) 200000)), ((mkRat (356863) 1000000), (mkRat (72581) 100000)), ((mkRat (690189) 1000000), 1), ((mkRat (858159) 1000000), (mkRat (11027) 12500)), ((mkRat (291307) 500000), (mkRat (441077) 500000)), ((mkRat (35023) 50000), 1), ((mkRat (524413) 1000000), (mkRat (867399) 1000000)), ((mkRat (324397) 1000000), (mkRat (335561) 500000))]
theorem bittt_node_rmmpppmmmStage0Cut6_checked : fastRefineBox (bittt_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppmmmStage0CutBox5 bittt_node_rmmpppmmmStage0CutData6 = some bittt_node_rmmpppmmmStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmpppmmmStage0CutData7 : List Cut := (bittt_node_rmmpppmmmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmpppmmmStage0CutBox7 : Box := [((mkRat (472797) 1000000), 1), ((mkRat (288303) 1000000), (mkRat (932903) 1000000)), ((mkRat (93) 1000), (mkRat (117431) 1000000)), ((mkRat (93) 1000), (mkRat (18891) 125000)), ((mkRat (54987) 500000), (mkRat (15073) 125000)), ((mkRat (1499) 8000), (mkRat (296603) 1000000)), ((mkRat (279) 1000), (mkRat (118021) 200000)), ((mkRat (356863) 1000000), (mkRat (72581) 100000)), ((mkRat (690189) 1000000), 1), ((mkRat (858159) 1000000), (mkRat (11027) 12500)), ((mkRat (291307) 500000), (mkRat (441077) 500000)), ((mkRat (35023) 50000), 1), ((mkRat (524413) 1000000), (mkRat (867399) 1000000)), ((mkRat (324397) 1000000), (mkRat (257293) 500000))]
theorem bittt_node_rmmpppmmmStage0Cut7_checked : fastRefineBox (bittt_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppmmmStage0CutBox6 bittt_node_rmmpppmmmStage0CutData7 = some bittt_node_rmmpppmmmStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmpppmmmStage0CutData8 : List Cut := (bittt_node_rmmpppmmmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmpppmmmStage0CutBox8 : Box := [((mkRat (472797) 1000000), 1), ((mkRat (288303) 1000000), (mkRat (932903) 1000000)), ((mkRat (93) 1000), (mkRat (117431) 1000000)), ((mkRat (93) 1000), (mkRat (18891) 125000)), ((mkRat (54987) 500000), (mkRat (15073) 125000)), ((mkRat (1499) 8000), (mkRat (296603) 1000000)), ((mkRat (87041) 250000), (mkRat (118021) 200000)), ((mkRat (356863) 1000000), (mkRat (72581) 100000)), ((mkRat (690189) 1000000), 1), ((mkRat (858159) 1000000), (mkRat (11027) 12500)), ((mkRat (291307) 500000), (mkRat (441077) 500000)), ((mkRat (13832) 15625), 1), ((mkRat (90521) 125000), (mkRat (867399) 1000000)), ((mkRat (83679) 250000), (mkRat (128491) 250000))]
theorem bittt_node_rmmpppmmmStage0Cut8_checked : fastRefineBox (bittt_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppmmmStage0CutBox7 bittt_node_rmmpppmmmStage0CutData8 = some bittt_node_rmmpppmmmStage0CutBox8 := by
  decide +kernel

def bittt_node_rmmpppmmmStage0CutData9 : List Cut := (bittt_node_rmmpppmmmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmmpppmmmStage0CutBox9 : Box := [((mkRat (472797) 1000000), 1), ((mkRat (395977) 500000), (mkRat (932903) 1000000)), ((mkRat (93) 1000), (mkRat (117431) 1000000)), ((mkRat (93) 1000), (mkRat (18891) 125000)), ((mkRat (54987) 500000), (mkRat (15073) 125000)), ((mkRat (37653) 200000), (mkRat (296603) 1000000)), ((mkRat (351803) 1000000), (mkRat (118021) 200000)), ((mkRat (356863) 1000000), (mkRat (628831) 1000000)), ((mkRat (690189) 1000000), 1), ((mkRat (858159) 1000000), (mkRat (11027) 12500)), ((mkRat (291307) 500000), (mkRat (441077) 500000)), ((mkRat (13832) 15625), 1), ((mkRat (90521) 125000), (mkRat (867399) 1000000)), ((mkRat (83679) 250000), (mkRat (128491) 250000))]
theorem bittt_node_rmmpppmmmStage0Cut9_checked : fastRefineBox (bittt_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppmmmStage0CutBox8 bittt_node_rmmpppmmmStage0CutData9 = some bittt_node_rmmpppmmmStage0CutBox9 := by
  decide +kernel

def bittt_node_rmmpppmmmStage0CutData10 : List Cut := (bittt_node_rmmpppmmmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmmpppmmmStage0CutBox10 : Box := [((mkRat (153843) 250000), 1), ((mkRat (395977) 500000), (mkRat (883617) 1000000)), ((mkRat (12461) 125000), (mkRat (117431) 1000000)), ((mkRat (93) 1000), (mkRat (18891) 125000)), ((mkRat (54987) 500000), (mkRat (15073) 125000)), ((mkRat (37653) 200000), (mkRat (296603) 1000000)), ((mkRat (351803) 1000000), (mkRat (118021) 200000)), ((mkRat (356863) 1000000), (mkRat (628831) 1000000)), ((mkRat (702641) 1000000), 1), ((mkRat (858159) 1000000), (mkRat (11027) 12500)), ((mkRat (291307) 500000), (mkRat (441077) 500000)), ((mkRat (13832) 15625), 1), ((mkRat (90521) 125000), (mkRat (867399) 1000000)), ((mkRat (83679) 250000), (mkRat (128491) 250000))]
theorem bittt_node_rmmpppmmmStage0Cut10_checked : fastRefineBox (bittt_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppmmmStage0CutBox9 bittt_node_rmmpppmmmStage0CutData10 = some bittt_node_rmmpppmmmStage0CutBox10 := by
  decide +kernel

def bittt_node_rmmpppmmmStage0CutData11 : List Cut := (bittt_node_rmmpppmmmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmmpppmmmStage0CutBox11 : Box := [((mkRat (153843) 250000), (mkRat (990239) 1000000)), ((mkRat (395977) 500000), (mkRat (883617) 1000000)), ((mkRat (12461) 125000), (mkRat (117431) 1000000)), ((mkRat (93) 1000), (mkRat (18891) 125000)), ((mkRat (54987) 500000), (mkRat (15073) 125000)), ((mkRat (37653) 200000), (mkRat (296603) 1000000)), ((mkRat (351803) 1000000), (mkRat (118021) 200000)), ((mkRat (356863) 1000000), (mkRat (628831) 1000000)), ((mkRat (702641) 1000000), 1), ((mkRat (858159) 1000000), (mkRat (441001) 500000)), ((mkRat (748663) 1000000), (mkRat (440573) 500000)), ((mkRat (13832) 15625), 1), ((mkRat (90521) 125000), (mkRat (867399) 1000000)), ((mkRat (83679) 250000), (mkRat (128491) 250000))]
theorem bittt_node_rmmpppmmmStage0Cut11_checked : fastRefineBox (bittt_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppmmmStage0CutBox10 bittt_node_rmmpppmmmStage0CutData11 = some bittt_node_rmmpppmmmStage0CutBox11 := by
  decide +kernel

def bittt_node_rmmpppmmmStage0CutData12 : List Cut := (bittt_node_rmmpppmmmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmmpppmmmStage0CutBox12 : Box := [((mkRat (385623) 500000), (mkRat (885639) 1000000)), ((mkRat (395977) 500000), (mkRat (883617) 1000000)), ((mkRat (12461) 125000), (mkRat (409) 4000)), ((mkRat (93) 1000), (mkRat (18891) 125000)), ((mkRat (54987) 500000), (mkRat (15073) 125000)), ((mkRat (37653) 200000), (mkRat (296603) 1000000)), ((mkRat (351803) 1000000), (mkRat (118021) 200000)), ((mkRat (356863) 1000000), (mkRat (628831) 1000000)), ((mkRat (702641) 1000000), 1), ((mkRat (858159) 1000000), (mkRat (441001) 500000)), ((mkRat (748663) 1000000), (mkRat (440573) 500000)), ((mkRat (121147) 125000), 1), ((mkRat (90521) 125000), (mkRat (867399) 1000000)), ((mkRat (83679) 250000), (mkRat (128491) 250000))]
theorem bittt_node_rmmpppmmmStage0Cut12_checked : fastRefineBox (bittt_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppmmmStage0CutBox11 bittt_node_rmmpppmmmStage0CutData12 = some bittt_node_rmmpppmmmStage0CutBox12 := by
  decide +kernel

def bittt_node_rmmpppmmmStage0CutData13 : List Cut := (bittt_node_rmmpppmmmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmmpppmmmStage0CutBox13 : Box := [((mkRat (385623) 500000), (mkRat (885639) 1000000)), ((mkRat (395977) 500000), (mkRat (883617) 1000000)), ((mkRat (12461) 125000), (mkRat (409) 4000)), ((mkRat (28711) 250000), (mkRat (18891) 125000)), ((mkRat (54987) 500000), (mkRat (112889) 1000000)), ((mkRat (37653) 200000), (mkRat (296603) 1000000)), ((mkRat (351803) 1000000), (mkRat (293259) 500000)), ((mkRat (356863) 1000000), (mkRat (628831) 1000000)), ((mkRat (974261) 1000000), 1), ((mkRat (10993) 12500), (mkRat (441001) 500000)), ((mkRat (748663) 1000000), (mkRat (440573) 500000)), ((mkRat (121147) 125000), 1), ((mkRat (90521) 125000), (mkRat (867399) 1000000)), ((mkRat (83679) 250000), (mkRat (128491) 250000))]
theorem bittt_node_rmmpppmmmStage0Cut13_checked : fastRefineBox (bittt_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppmmmStage0CutBox12 bittt_node_rmmpppmmmStage0CutData13 = some bittt_node_rmmpppmmmStage0CutBox13 := by
  decide +kernel

def bittt_node_rmmpppmmmStage0CutData14 : List Cut := (bittt_node_rmmpppmmmStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmmpppmmmStage0CutBox14 : Box := [((mkRat (385623) 500000), (mkRat (885639) 1000000)), ((mkRat (395977) 500000), (mkRat (210227) 250000)), ((mkRat (12461) 125000), (mkRat (409) 4000)), ((mkRat (28711) 250000), (mkRat (18891) 125000)), ((mkRat (54987) 500000), (mkRat (112889) 1000000)), ((mkRat (37653) 200000), (mkRat (296603) 1000000)), ((mkRat (110473) 250000), (mkRat (293259) 500000)), ((mkRat (356863) 1000000), (mkRat (628831) 1000000)), ((mkRat (974261) 1000000), 1), ((mkRat (10993) 12500), (mkRat (441001) 500000)), ((mkRat (748663) 1000000), (mkRat (440573) 500000)), ((mkRat (121147) 125000), 1), ((mkRat (731057) 1000000), (mkRat (867399) 1000000)), ((mkRat (208543) 500000), (mkRat (128491) 250000))]
theorem bittt_node_rmmpppmmmStage0Cut14_checked : fastRefineBox (bittt_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppmmmStage0CutBox13 bittt_node_rmmpppmmmStage0CutData14 = some bittt_node_rmmpppmmmStage0CutBox14 := by
  decide +kernel

def bittt_node_rmmpppmmmStage0CutData15 : List Cut := (bittt_node_rmmpppmmmStage0.coordinate.updates.drop 70).take 5
def bittt_node_rmmpppmmmStage0CutBox15 : Box := [((mkRat (385623) 500000), (mkRat (885639) 1000000)), ((mkRat (395977) 500000), (mkRat (210227) 250000)), ((mkRat (12461) 125000), (mkRat (409) 4000)), ((mkRat (28711) 250000), (mkRat (18891) 125000)), ((mkRat (54987) 500000), (mkRat (112889) 1000000)), ((mkRat (9019) 40000), (mkRat (296603) 1000000)), ((mkRat (445867) 1000000), (mkRat (293259) 500000)), ((mkRat (6028) 15625), (mkRat (140259) 250000)), ((mkRat (974261) 1000000), 1), ((mkRat (10993) 12500), (mkRat (441001) 500000)), ((mkRat (748663) 1000000), (mkRat (440573) 500000)), ((mkRat (121147) 125000), 1), ((mkRat (731057) 1000000), (mkRat (427401) 500000)), ((mkRat (208543) 500000), (mkRat (128491) 250000))]
theorem bittt_node_rmmpppmmmStage0Cut15_checked : fastRefineBox (bittt_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppmmmStage0CutBox14 bittt_node_rmmpppmmmStage0CutData15 = some bittt_node_rmmpppmmmStage0CutBox15 := by
  decide +kernel

def bittt_node_rmmpppmmmStage0CutData16 : List Cut := (bittt_node_rmmpppmmmStage0.coordinate.updates.drop 75).take 2
def bittt_node_rmmpppmmmStage0CutBox16 : Box := [((mkRat (385623) 500000), (mkRat (885639) 1000000)), ((mkRat (395977) 500000), (mkRat (210227) 250000)), ((mkRat (12461) 125000), (mkRat (409) 4000)), ((mkRat (28711) 250000), (mkRat (18891) 125000)), ((mkRat (54987) 500000), (mkRat (112889) 1000000)), ((mkRat (9019) 40000), (mkRat (296603) 1000000)), ((mkRat (445867) 1000000), (mkRat (293259) 500000)), ((mkRat (218373) 500000), (mkRat (511773) 1000000)), ((mkRat (974261) 1000000), 1), ((mkRat (10993) 12500), (mkRat (441001) 500000)), ((mkRat (748663) 1000000), (mkRat (440573) 500000)), ((mkRat (121147) 125000), 1), ((mkRat (731057) 1000000), (mkRat (427401) 500000)), ((mkRat (208543) 500000), (mkRat (128491) 250000))]
theorem bittt_node_rmmpppmmmStage0Cut16_checked : fastRefineBox (bittt_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppmmmStage0CutBox15 bittt_node_rmmpppmmmStage0CutData16 = some bittt_node_rmmpppmmmStage0CutBox16 := by
  decide +kernel

theorem bittt_node_rmmpppmmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0.coordinate.updates = some bittt_node_rmmpppmmmStage0.coordinate.final := by
  let chunks := bittt_node_rmmpppmmmStage0CutData1 ++ (bittt_node_rmmpppmmmStage0CutData2 ++ (bittt_node_rmmpppmmmStage0CutData3 ++ (bittt_node_rmmpppmmmStage0CutData4 ++ (bittt_node_rmmpppmmmStage0CutData5 ++ (bittt_node_rmmpppmmmStage0CutData6 ++ (bittt_node_rmmpppmmmStage0CutData7 ++ (bittt_node_rmmpppmmmStage0CutData8 ++ (bittt_node_rmmpppmmmStage0CutData9 ++ (bittt_node_rmmpppmmmStage0CutData10 ++ (bittt_node_rmmpppmmmStage0CutData11 ++ (bittt_node_rmmpppmmmStage0CutData12 ++ (bittt_node_rmmpppmmmStage0CutData13 ++ (bittt_node_rmmpppmmmStage0CutData14 ++ (bittt_node_rmmpppmmmStage0CutData15 ++ (bittt_node_rmmpppmmmStage0CutData16)))))))))))))))
  have hUpdates : chunks = bittt_node_rmmpppmmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmpppmmmStage0CutBox16 = bittt_node_rmmpppmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppmmmStage0Input updates = some bittt_node_rmmpppmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmpppmmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmpppmmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmpppmmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmpppmmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmpppmmmStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmpppmmmStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmpppmmmStage0Cut7_checked (fastRefineBox_compose bittt_node_rmmpppmmmStage0Cut8_checked (fastRefineBox_compose bittt_node_rmmpppmmmStage0Cut9_checked (fastRefineBox_compose bittt_node_rmmpppmmmStage0Cut10_checked (fastRefineBox_compose bittt_node_rmmpppmmmStage0Cut11_checked (fastRefineBox_compose bittt_node_rmmpppmmmStage0Cut12_checked (fastRefineBox_compose bittt_node_rmmpppmmmStage0Cut13_checked (fastRefineBox_compose bittt_node_rmmpppmmmStage0Cut14_checked (fastRefineBox_compose bittt_node_rmmpppmmmStage0Cut15_checked (bittt_node_rmmpppmmmStage0Cut16_checked)))))))))))))))))

theorem bittt_node_rmmpppmmmStage0Coordinate_checked :
    bittt_node_rmmpppmmmStage0.coordinate.check .bittt bittt_node_rmmpppmmmStage0Input bittt_node_rmmpppmmmStage0Facts5 bittt_node_rmmpppmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmpppmmmStage0Factors_checked bittt_node_rmmpppmmmStage0Cuts_checked

theorem bittt_node_rmmpppmmmStage0_checked : bittt_node_rmmpppmmmStage0.check .bittt bittt_node_rmmpppmmmStage0Input (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmpppmmmStage0Signs_checked bittt_node_rmmpppmmmStage0Area_checked (bittt_node_rmmpppmmmStage0Records_eq ▸ bittt_node_rmmpppmmmStage0Coordinate_checked)

theorem bittt_node_rmmpppmmmEnd_checked : bittt_node_rmmpppmmmEnd.check .bittt [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (655111) 1000000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))] (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  apply CoordinateLeaf.check_of_parts bittt_node_rmmpppmmmStage0_checked
  decide +kernel

def bittt_node_rmmpppmmm : Branch :=
  .coordinateEnd bittt_node_rmmpppmmmEnd

theorem bittt_node_rmmpppmmm_checked : bittt_node_rmmpppmmm.check .bittt [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (655111) 1000000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))] (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  change bittt_node_rmmpppmmmEnd.check .bittt [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (655111) 1000000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))] (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true
  rw [bittt_node_rmmpppmmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
