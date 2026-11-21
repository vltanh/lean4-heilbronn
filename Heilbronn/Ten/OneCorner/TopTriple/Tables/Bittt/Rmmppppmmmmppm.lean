module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppppmmmmppm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmppmStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (2182945413) 28343750000)),
    .box (0, 3, 9) true ((mkRat (-4344833973) 56687500000)),
    .box (0, 4, 6) false ((mkRat (7520372047) 226750000000)),
    .box (0, 4, 9) false ((mkRat (3059320347) 226750000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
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
    .plucker ⟨5, 0, 7, 8, 9⟩ ((5, 8, 9), false),
    .plucker ⟨6, 0, 1, 4, 9⟩ ((1, 6, 9), true)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (2, 5, 7) false .box, ((mkRat (4908194889) 6250000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (342451172421) 453500000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (8781516003) 12500000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (398555638347) 500000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [40, 21, 7], ⟨areaIndex (0, 3, 5), false, ((mkRat (619351) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [41, 31, 13], ⟨areaIndex (0, 3, 9), false, ((mkRat (12801) 20000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [46, 31, 36], ⟨areaIndex (3, 5, 9), false, ((mkRat (258261) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 10, 6, 7, 43], ⟨areaIndex (0, 3, 5), true, ((mkRat (86243) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [20, 4, 24, 2, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (135283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 5, 7⟩), [19, 51, 26, 2, 41], ⟨areaIndex (2, 3, 5), true, ((mkRat (6097) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [22, 51, 25, 4, 45], ⟨areaIndex (0, 3, 6), true, ((mkRat (15557) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 7, 8⟩), [30, 51, 27, 5, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (141683) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 7, 9⟩), [31, 51, 28, 5, 46], ⟨areaIndex (0, 3, 9), true, ((mkRat (298449) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [30, 56, 32, 5, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (95869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 5, 7, 8⟩), [19, 27, 53, 30, 46], ⟨areaIndex (2, 3, 8), true, ((mkRat (20957) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 7, 9⟩), [57, 25, 26, 29, 50], ⟨areaIndex (3, 6, 7), true, ((mkRat (17777) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 7, 8, 9⟩), [30, 28, 32, 26, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (113521) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [21, 10, 27, 7, 48], ⟨areaIndex (4, 5, 8), true, ((mkRat (73051) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 7, 8⟩), [26, 10, 51, 35, 47], ⟨areaIndex (0, 5, 7), true, ((mkRat (50547) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 4, 7, 8⟩), [21, 35, 26, 61, 47], ⟨areaIndex (4, 5, 7), true, ((mkRat (79877) 500000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [21, 12, 25, 9, 22, 11, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (94591) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 3 7 9), [60, 8, 13, 23, 56, 33, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (103353) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [51, 37, 27, 13, 10, 60, 42], ⟨areaIndex (5, 7, 9), true, ((mkRat (94667) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [29, 54, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (38807) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [60, 41, 13], ⟨areaIndex (0, 3, 9), false, ((mkRat (619529) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [61, 7, 10], ⟨areaIndex (0, 4, 8), true, ((mkRat (166051) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [22, 25, 64], ⟨areaIndex (3, 4, 5), true, ((mkRat (280591) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 32, 65], ⟨areaIndex (3, 4, 8), true, ((mkRat (289353) 1000000))⟩⟩,
    ⟨.support (.relation (.supportQuad (5, 3, 7, 8) [6, 9] true 2)) ⟨areaIndex (3, 5, 8), areaIndex (3, 5, 7), areaIndex (5, 7, 8), (mkRat (897) 1000)⟩, [27, 46], ⟨areaIndex (5, 7, 8), true, ((mkRat (75233) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [40, 70, 7, 51, 40], ⟨areaIndex (0, 3, 5), false, ((mkRat (3861) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [41, 60, 13, 67, 69, 71, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (29593) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 5, 8, true⟩, [41, 60, 13, 67, 10, 27, 72], ⟨areaIndex (5, 8, 9), true, ((mkRat (9113) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 3, true⟩, [68, 29, 12, 54, 68], ⟨areaIndex (0, 3, 6), false, ((mkRat (433529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 5, 7, true⟩, [68, 29, 12, 54, 62, 26, 66], ⟨areaIndex (5, 6, 7), true, ((mkRat (116) 625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [43, 61, 10, 7, 4, 55], ⟨areaIndex (0, 3, 5), true, ((mkRat (174109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 2, 3, false⟩, [43, 61, 10, 7, 2, 52, 58], ⟨areaIndex (2, 3, 5), true, ((mkRat (99087) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 4, 5, false⟩, [46, 77, 59, 25, 70, 63], ⟨areaIndex (4, 5, 6), true, ((mkRat (95277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 4, true⟩, [47, 75, 32, 28, 4, 7, 69], ⟨areaIndex (0, 4, 9), true, ((mkRat (173523) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [40, 78, 7], ⟨areaIndex (3, 4, 5), false, ((mkRat (362121) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [22, 25, 80], ⟨areaIndex (3, 4, 5), true, ((mkRat (281277) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 32, 74], ⟨areaIndex (3, 4, 8), true, ((mkRat (66793) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [20, 4, 24, 2, 68], ⟨areaIndex (2, 3, 4), true, ((mkRat (34941) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [22, 78, 25, 4, 82], ⟨areaIndex (0, 3, 6), true, ((mkRat (32493) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 7, 8⟩), [30, 78, 27, 5, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (70863) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 5, 7, 8⟩), [19, 27, 79, 30, 46], ⟨areaIndex (2, 3, 8), true, ((mkRat (104989) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [83, 10, 27, 7, 73], ⟨areaIndex (4, 5, 8), true, ((mkRat (73411) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 7, 8⟩), [26, 10, 78, 72, 47], ⟨areaIndex (0, 5, 7), true, ((mkRat (22767) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 4, 7, 8⟩), [83, 72, 26, 89, 47], ⟨areaIndex (4, 5, 7), true, ((mkRat (45231) 250000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [83, 12, 25, 81, 22, 11, 68], ⟨areaIndex (4, 5, 6), true, ((mkRat (2707) 25000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [2, 16, 85, 1, 4, 15, 39], ⟨areaIndex (1, 3, 5), true, ((mkRat (49793) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 37, 84, 13, 69, 60, 42], ⟨areaIndex (4, 7, 9), true, ((mkRat (1219) 8000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [29, 86, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (78993) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [91, 7, 90], ⟨areaIndex (0, 4, 7), true, ((mkRat (387759) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [89, 7, 10], ⟨areaIndex (0, 4, 8), true, ((mkRat (166411) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [22, 25, 92], ⟨areaIndex (3, 4, 5), true, ((mkRat (7357) 25000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 60, 94], ⟨areaIndex (3, 4, 7), true, ((mkRat (22431) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [40, 98, 7, 78, 40], ⟨areaIndex (0, 3, 5), false, ((mkRat (604071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [41, 60, 13, 95, 97, 84, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (76543) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 5, 8, true⟩, [41, 60, 13, 95, 10, 27, 72], ⟨areaIndex (5, 8, 9), true, ((mkRat (45661) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [43, 89, 10, 7, 4, 87], ⟨areaIndex (0, 3, 5), true, ((mkRat (174133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 2, 3, false⟩, [43, 89, 10, 7, 2, 85, 88], ⟨areaIndex (2, 3, 5), true, ((mkRat (49807) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 4, true⟩, [47, 102, 32, 28, 4, 7, 97], ⟨areaIndex (0, 4, 9), true, ((mkRat (347657) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [40, 103, 7], ⟨areaIndex (3, 4, 5), false, ((mkRat (362109) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 32, 101], ⟨areaIndex (3, 4, 8), true, ((mkRat (169543) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [22, 103, 25, 4, 106], ⟨areaIndex (0, 3, 6), true, ((mkRat (129979) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 7, 8⟩), [30, 103, 27, 5, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (708633) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 5, 7, 8⟩), [19, 27, 104, 30, 46], ⟨areaIndex (2, 3, 8), true, ((mkRat (52529) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [98, 10, 27, 7, 100], ⟨areaIndex (4, 5, 8), true, ((mkRat (152151) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 7, 8⟩), [26, 10, 103, 72, 47], ⟨areaIndex (0, 5, 7), true, ((mkRat (113839) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 4, 7, 8⟩), [98, 72, 26, 111, 47], ⟨areaIndex (4, 5, 7), true, ((mkRat (94009) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [14, 103, 16, 2, 15, 4, 38], ⟨areaIndex (2, 4, 5), true, ((mkRat (51391) 500000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [98, 12, 25, 105, 22, 11, 68], ⟨areaIndex (4, 5, 6), true, ((mkRat (27581) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [99, 1, 96, 93, 5, 16, 40], ⟨areaIndex (1, 5, 7), true, ((mkRat (5509) 40000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 37, 107, 13, 97, 60, 42], ⟨areaIndex (4, 7, 9), true, ((mkRat (30591) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [114, 3, 7], ⟨areaIndex (0, 2, 4), true, ((mkRat (144391) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [29, 108, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (315979) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [113, 7, 112], ⟨areaIndex (0, 4, 7), true, ((mkRat (394857) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [111, 7, 10], ⟨areaIndex (0, 4, 8), true, ((mkRat (338151) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [22, 25, 115], ⟨areaIndex (3, 4, 5), true, ((mkRat (74081) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 60, 117], ⟨areaIndex (3, 4, 7), true, ((mkRat (89869) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [40, 122, 7, 103, 40], ⟨areaIndex (0, 3, 5), false, ((mkRat (602027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [41, 60, 13, 119, 121, 107, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (30879) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 2, 3, false⟩, [43, 111, 10, 7, 2, 85, 110], ⟨areaIndex (2, 3, 5), true, ((mkRat (49811) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 4, true⟩, [47, 102, 32, 28, 4, 7, 121], ⟨areaIndex (0, 4, 9), true, ((mkRat (174761) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 32, 125], ⟨areaIndex (3, 4, 8), true, ((mkRat (68079) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [122, 10, 27, 7, 124], ⟨areaIndex (4, 5, 8), true, ((mkRat (152983) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 2, 3, 7⟩), [126, 116, 26, 15, 44], ⟨areaIndex (1, 3, 5), true, ((mkRat (99657) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 4, 7, 8⟩), [122, 72, 26, 129, 47], ⟨areaIndex (4, 5, 7), true, ((mkRat (189129) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [122, 12, 25, 127, 22, 11, 68], ⟨areaIndex (4, 5, 6), true, ((mkRat (110911) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [123, 1, 120, 130, 5, 16, 40], ⟨areaIndex (1, 5, 7), true, ((mkRat (138521) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 37, 128, 13, 121, 60, 42], ⟨areaIndex (4, 7, 9), true, ((mkRat (153709) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [131, 7, 112], ⟨areaIndex (0, 4, 7), true, ((mkRat (6187) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [129, 7, 10], ⟨areaIndex (0, 4, 8), true, ((mkRat (338983) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [22, 25, 132], ⟨areaIndex (3, 4, 5), true, ((mkRat (296911) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 60, 134], ⟨areaIndex (3, 4, 7), true, ((mkRat (36023) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [40, 137, 7, 103, 40], ⟨areaIndex (0, 3, 5), false, ((mkRat (3759) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [41, 60, 13, 119, 136, 128, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (154657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 4, true⟩, [47, 102, 32, 28, 4, 7, 136], ⟨areaIndex (0, 4, 9), true, ((mkRat (174907) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 32, 140], ⟨areaIndex (3, 4, 8), true, ((mkRat (340657) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [137, 10, 27, 7, 139], ⟨areaIndex (4, 5, 8), true, ((mkRat (153223) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 2, 3, 7⟩), [126, 133, 26, 15, 44], ⟨areaIndex (1, 3, 5), true, ((mkRat (49879) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 4, 7, 8⟩), [137, 72, 26, 143, 47], ⟨areaIndex (4, 5, 7), true, ((mkRat (23681) 125000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [137, 12, 25, 141, 22, 11, 68], ⟨areaIndex (4, 5, 6), true, ((mkRat (111043) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [138, 1, 135, 144, 5, 16, 40], ⟨areaIndex (1, 5, 7), true, ((mkRat (17343) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 37, 142, 13, 136, 60, 42], ⟨areaIndex (4, 7, 9), true, ((mkRat (153833) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [145, 7, 112], ⟨areaIndex (0, 4, 7), true, ((mkRat (396287) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [143, 7, 10], ⟨areaIndex (0, 4, 8), true, ((mkRat (339223) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [22, 25, 146], ⟨areaIndex (3, 4, 5), true, ((mkRat (297043) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 60, 148], ⟨areaIndex (3, 4, 7), true, ((mkRat (180177) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [40, 151, 7, 103, 40], ⟨areaIndex (0, 3, 5), false, ((mkRat (150327) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [41, 60, 13, 119, 150, 142, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (154719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 4, true⟩, [47, 102, 32, 28, 4, 7, 150], ⟨areaIndex (0, 4, 9), true, ((mkRat (174949) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 32, 154], ⟨areaIndex (3, 4, 8), true, ((mkRat (340719) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [151, 10, 27, 7, 153], ⟨areaIndex (4, 5, 8), true, ((mkRat (153277) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 2, 3, 7⟩), [126, 147, 26, 15, 44], ⟨areaIndex (1, 3, 5), true, ((mkRat (99787) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 4, 7, 8⟩), [151, 72, 26, 157, 47], ⟨areaIndex (4, 5, 7), true, ((mkRat (2369) 12500))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [151, 12, 25, 155, 22, 11, 68], ⟨areaIndex (4, 5, 6), true, ((mkRat (4443) 40000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [152, 1, 149, 158, 5, 16, 40], ⟨areaIndex (1, 5, 7), true, ((mkRat (138799) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 37, 156, 13, 150, 60, 42], ⟨areaIndex (4, 7, 9), true, ((mkRat (153867) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [159, 7, 112], ⟨areaIndex (0, 4, 7), true, ((mkRat (396359) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [157, 7, 10], ⟨areaIndex (0, 4, 8), true, ((mkRat (339277) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [22, 25, 160], ⟨areaIndex (3, 4, 5), true, ((mkRat (11883) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 60, 162], ⟨areaIndex (3, 4, 7), true, ((mkRat (90097) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [40, 165, 7, 103, 40], ⟨areaIndex (0, 3, 5), false, ((mkRat (150319) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [41, 60, 13, 119, 164, 156, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (77367) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 4, true⟩, [47, 102, 32, 28, 4, 7, 164], ⟨areaIndex (0, 4, 9), true, ((mkRat (349917) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 32, 168], ⟨areaIndex (3, 4, 8), true, ((mkRat (170367) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [165, 10, 27, 7, 167], ⟨areaIndex (4, 5, 8), true, ((mkRat (15329) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 2, 3, 7⟩), [126, 161, 26, 15, 44], ⟨areaIndex (1, 3, 5), true, ((mkRat (49897) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 4, 7, 8⟩), [165, 72, 26, 171, 47], ⟨areaIndex (4, 5, 7), true, ((mkRat (94769) 500000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [165, 12, 25, 169, 22, 11, 68], ⟨areaIndex (4, 5, 6), true, ((mkRat (111083) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [166, 1, 163, 172, 5, 16, 40], ⟨areaIndex (1, 5, 7), true, ((mkRat (34703) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 37, 170, 13, 164, 60, 42], ⟨areaIndex (4, 7, 9), true, ((mkRat (1231) 8000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [173, 7, 112], ⟨areaIndex (0, 4, 7), true, ((mkRat (396377) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [171, 7, 10], ⟨areaIndex (0, 4, 8), true, ((mkRat (33929) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [22, 25, 174], ⟨areaIndex (3, 4, 5), true, ((mkRat (297083) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 60, 176], ⟨areaIndex (3, 4, 7), true, ((mkRat (90099) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [40, 179, 7, 103, 40], ⟨areaIndex (0, 3, 5), false, ((mkRat (150317) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [41, 60, 13, 119, 178, 170, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (154737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 7, 9, true⟩, [43, 171, 10, 7, 13, 176, 37], ⟨areaIndex (5, 7, 9), true, ((mkRat (99853) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 3, 5, false⟩, [46, 183, 60, 28, 46], ⟨areaIndex (3, 5, 9), false, ((mkRat (122287) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 3, 7, true⟩, [46, 183, 60, 28, 46], ⟨areaIndex (3, 7, 9), false, ((mkRat (323669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 4, true⟩, [47, 102, 32, 28, 4, 7, 178], ⟨areaIndex (0, 4, 9), true, ((mkRat (349921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 3, 7, false⟩, [184, 34, 29, 25, 26, 60], ⟨areaIndex (3, 6, 7), true, ((mkRat (153531) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 32, 182], ⟨areaIndex (3, 4, 8), true, ((mkRat (340737) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [179, 10, 27, 7, 181], ⟨areaIndex (4, 5, 8), true, ((mkRat (153293) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 2, 3, 7⟩), [126, 175, 26, 15, 44], ⟨areaIndex (1, 3, 5), true, ((mkRat (19959) 200000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [179, 12, 25, 186, 22, 11, 68], ⟨areaIndex (4, 5, 6), true, ((mkRat (27771) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [180, 1, 177, 190, 5, 16, 40], ⟨areaIndex (1, 5, 7), true, ((mkRat (27763) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 37, 188, 13, 178, 60, 42], ⟨areaIndex (4, 7, 9), true, ((mkRat (153877) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [189, 7, 10], ⟨areaIndex (0, 4, 8), true, ((mkRat (339293) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [22, 25, 191], ⟨areaIndex (3, 4, 5), true, ((mkRat (74271) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 60, 193], ⟨areaIndex (3, 4, 7), true, ((mkRat (180199) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [40, 195, 7, 103, 40], ⟨areaIndex (0, 3, 5), false, ((mkRat (601267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [41, 60, 13, 119, 194, 188, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (77369) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 4, 8, true⟩, [68, 29, 12, 108, 194, 188, 198], ⟨areaIndex (4, 6, 8), true, ((mkRat (210363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 5, 7, true⟩, [68, 29, 12, 108, 112, 26, 183], ⟨areaIndex (5, 6, 7), true, ((mkRat (95571) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 7, true⟩, [46, 200, 187, 25, 46], ⟨areaIndex (3, 6, 7), false, ((mkRat (20919) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 32, 198], ⟨areaIndex (3, 4, 8), true, ((mkRat (170369) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [195, 10, 27, 7, 197], ⟨areaIndex (4, 5, 8), true, ((mkRat (76647) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 2, 3, 7⟩), [126, 192, 26, 15, 44], ⟨areaIndex (1, 3, 5), true, ((mkRat (24949) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [204, 103, 1], ⟨areaIndex (0, 1, 3), true, ((mkRat (366929) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [203, 7, 10], ⟨areaIndex (0, 4, 8), true, ((mkRat (169647) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 118 (0, 2, 4) true, [((mkRat (-144391) 500000), []), (1, [1])]⟩,
    ⟨.endpoint 5 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 109 (0, 3, 8) true, [((mkRat (-708633) 1000000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 205 (0, 1, 3) false, [((mkRat (-366929) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 206 (0, 4, 8) false, [((mkRat (-169647) 500000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 196 (3, 4, 7) false, [((mkRat (-680199) 500000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 202 (3, 4, 8) false, [((mkRat (-670369) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 33 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 17 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 15 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 26 (3, 5, 7) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 16 (1, 4, 5) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 18 (2, 3, 6) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 7]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 22 (3, 4, 6) true, [((mkRat (907) 1000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 187 (3, 6, 7) false, [((mkRat (-153531) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 201 (3, 6, 7) false, [((mkRat (20919) 50000), []), (-1, [2, 6]), (1, [2, 8]), (1, [6, 9]), (1, [7]), (-1, [7, 8]), (-1, [9])]⟩,
    ⟨.endpoint 199 (4, 6, 8) true, [((mkRat (-210363) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 185 (3, 7, 9) true, [((mkRat (323669) 1000000), []), (1, [2, 8]), (-1, [2, 12]), (-1, [8, 13]), (-1, [9]), (1, [9, 12]), (1, [13])]⟩,
    ⟨.endpoint 37 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 198 (4, 8, 9) false, [((mkRat (-77369) 500000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 20 (2, 3, 9) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 13]), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 193 (4, 7, 9) false, [((mkRat (-153877) 1000000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 25 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 200 (5, 6, 7) true, [((mkRat (-95571) 500000), []), (1, [4, 7]), (-1, [4, 9]), (-1, [5, 6]), (1, [5, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 7 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 112 (0, 5, 7) false, [((mkRat (-113839) 1000000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 10 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 13 (0, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 68 (0, 3, 9) true, [((mkRat (619529) 1000000), []), (1, [2, 12]), (-1, [13])]⟩,
    ⟨.endpoint 27 (3, 5, 8) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 76 (0, 3, 6) true, [((mkRat (433529) 1000000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 28 (3, 5, 9) false, [((mkRat (-279) 1000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.relation (.quad (0, 2, 4, 1) [5] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (1, [1])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    ⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 19 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩],
    [⟨0, 1, true, ((mkRat (144391) 500000))⟩,
    ⟨1, 2, false, ((mkRat (311863) 1000000))⟩,
    ⟨1, 9, true, ((mkRat (75011) 100000))⟩,
    ⟨2, 11, true, ((mkRat (745889) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (366929) 1000000))⟩,
    ⟨4, 10, true, ((mkRat (408661) 1000000))⟩,
    ⟨5, 8, true, ((mkRat (608191) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (18747) 40000))⟩,
    ⟨7, 11, true, ((mkRat (797741) 1000000))⟩,
    ⟨8, 0, false, ((mkRat (487903) 500000))⟩,
    ⟨9, 5, false, ((mkRat (775677) 1000000))⟩,
    ⟨10, 2, false, ((mkRat (102573) 1000000))⟩,
    ⟨10, 4, false, ((mkRat (15073) 125000))⟩,
    ⟨10, 8, true, ((mkRat (451313) 500000))⟩,
    ⟨10, 9, true, ((mkRat (872587) 1000000))⟩,
    ⟨11, 5, false, ((mkRat (150391) 200000))⟩,
    ⟨12, 1, false, ((mkRat (30339) 31250))⟩,
    ⟨13, 6, false, ((mkRat (103387) 125000))⟩,
    ⟨14, 6, false, ((mkRat (805451) 1000000))⟩,
    ⟨15, 6, true, ((mkRat (182749) 500000))⟩,
    ⟨16, 7, false, ((mkRat (733433) 1000000))⟩,
    ⟨17, 12, true, ((mkRat (240537) 500000))⟩,
    ⟨18, 13, false, ((mkRat (102777) 125000))⟩,
    ⟨19, 13, false, ((mkRat (10049) 12500))⟩,
    ⟨20, 1, false, ((mkRat (235823) 250000))⟩,
    ⟨21, 13, false, ((mkRat (389963) 500000))⟩,
    ⟨22, 7, true, ((mkRat (108297) 500000))⟩,
    ⟨23, 7, false, ((mkRat (638991) 1000000))⟩,
    ⟨24, 3, false, ((mkRat (152811) 1000000))⟩,
    ⟨24, 5, false, ((mkRat (296603) 1000000))⟩,
    ⟨25, 5, true, ((mkRat (52409) 250000))⟩,
    ⟨26, 10, true, ((mkRat (608829) 1000000))⟩,
    ⟨27, 12, true, ((mkRat (267927) 500000))⟩,
    ⟨27, 13, false, ((mkRat (183119) 250000))⟩,
    ⟨28, 13, false, ((mkRat (353609) 500000))⟩,
    ⟨29, 11, true, ((mkRat (222007) 250000))⟩,
    ⟨30, 7, false, ((mkRat (516147) 1000000))⟩,
    ⟨31, 13, true, ((mkRat (425419) 1000000))⟩,
    ⟨32, 1, true, ((mkRat (149943) 500000))⟩,
    ⟨33, 3, false, ((mkRat (30449) 200000))⟩,
    ⟨33, 10, true, ((mkRat (822909) 1000000))⟩,
    ⟨33, 11, true, ((mkRat (495217) 500000))⟩,
    ⟨34, 1, true, ((mkRat (906671) 1000000))⟩,
    ⟨34, 2, true, ((mkRat (9859) 100000))⟩,
    ⟨35, 0, true, ((mkRat (610857) 1000000))⟩,
    ⟨35, 3, true, ((mkRat (19061) 200000))⟩],
    [((mkRat (610857) 1000000), (mkRat (487903) 500000)), ((mkRat (906671) 1000000), (mkRat (235823) 250000)), ((mkRat (9859) 100000), (mkRat (102573) 1000000)), ((mkRat (19061) 200000), (mkRat (30449) 200000)), ((mkRat (54893) 500000), (mkRat (15073) 125000)), ((mkRat (52409) 250000), (mkRat (296603) 1000000)), ((mkRat (182749) 500000), (mkRat (805451) 1000000)), ((mkRat (108297) 500000), (mkRat (516147) 1000000)), ((mkRat (451313) 500000), 1), ((mkRat (872587) 1000000), (mkRat (11027) 12500)), ((mkRat (822909) 1000000), (mkRat (441077) 500000)), ((mkRat (495217) 500000), 1), ((mkRat (267927) 500000), (mkRat (213723) 250000)), ((mkRat (425419) 1000000), (mkRat (353609) 500000))]⟩⟩

def bittt_node_rmmppppmmmmppmEnd : CoordinateLeaf := ⟨bittt_node_rmmppppmmmmppmStage0, 36⟩

def bittt_node_rmmppppmmmmppmStage0Input : Box := [((mkRat (327159) 1000000), 1), ((mkRat (142371) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54893) 500000), (mkRat (319973) 500000)), ((mkRat (180511) 1000000), (mkRat (398607) 500000)), ((mkRat (298209) 1000000), (mkRat (907) 1000)), ((mkRat (12913) 62500), (mkRat (823453) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (206091) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (68301) 200000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (882153) 1000000))]

def bittt_node_rmmppppmmmmppmStage0Facts0 : List SFact := (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))

def bittt_node_rmmppppmmmmppmStage0SignData1 : List SignStep := (bittt_node_rmmppppmmmmppmStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmmmppmStage0Facts1 : List SFact := bittt_node_rmmppppmmmmppmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppmStage0Facts0
theorem bittt_node_rmmppppmmmmppmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts0 bittt_node_rmmppppmmmmppmStage0SignData1 = some bittt_node_rmmppppmmmmppmStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmppmStage0SignData2 : List SignStep := (bittt_node_rmmppppmmmmppmStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmmmppmStage0Facts2 : List SFact := bittt_node_rmmppppmmmmppmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppmStage0Facts1
theorem bittt_node_rmmppppmmmmppmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts1 bittt_node_rmmppppmmmmppmStage0SignData2 = some bittt_node_rmmppppmmmmppmStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmppmStage0SignData3 : List SignStep := (bittt_node_rmmppppmmmmppmStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmmmppmStage0Facts3 : List SFact := bittt_node_rmmppppmmmmppmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppmStage0Facts2
theorem bittt_node_rmmppppmmmmppmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts2 bittt_node_rmmppppmmmmppmStage0SignData3 = some bittt_node_rmmppppmmmmppmStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmppmStage0SignData4 : List SignStep := (bittt_node_rmmppppmmmmppmStage0.signs.drop 24).take 8
def bittt_node_rmmppppmmmmppmStage0Facts4 : List SFact := bittt_node_rmmppppmmmmppmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppmStage0Facts3
theorem bittt_node_rmmppppmmmmppmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts3 bittt_node_rmmppppmmmmppmStage0SignData4 = some bittt_node_rmmppppmmmmppmStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmppmStage0SignData5 : List SignStep := (bittt_node_rmmppppmmmmppmStage0.signs.drop 32).take 4
def bittt_node_rmmppppmmmmppmStage0Facts5 : List SFact := bittt_node_rmmppppmmmmppmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppmStage0Facts4
theorem bittt_node_rmmppppmmmmppmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts4 bittt_node_rmmppppmmmmppmStage0SignData5 = some bittt_node_rmmppppmmmmppmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts0 bittt_node_rmmppppmmmmppmStage0.signs = some bittt_node_rmmppppmmmmppmStage0Facts5 := by
  let chunks := bittt_node_rmmppppmmmmppmStage0SignData1 ++ (bittt_node_rmmppppmmmmppmStage0SignData2 ++ (bittt_node_rmmppppmmmmppmStage0SignData3 ++ (bittt_node_rmmppppmmmmppmStage0SignData4 ++ (bittt_node_rmmppppmmmmppmStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmppmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts0 steps = some bittt_node_rmmppppmmmmppmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmppmStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmppmStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmppmStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmppmStage0Signs4_checked (bittt_node_rmmppppmmmmppmStage0Signs5_checked)))))

theorem bittt_node_rmmppppmmmmppmStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmppmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppmStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmppmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppmStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmppmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppmStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmppmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppmStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmppmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppmStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmppmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppmStage0Seeds_checked : bittt_node_rmmppppmmmmppmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmppmStage0Seeds0_checked, bittt_node_rmmppppmmmmppmStage0Seeds1_checked, bittt_node_rmmppppmmmmppmStage0Seeds2_checked, bittt_node_rmmppppmmmmppmStage0Seeds3_checked, bittt_node_rmmppppmmmmppmStage0Seeds4_checked, bittt_node_rmmppppmmmmppmStage0Seeds5_checked]

def bittt_node_rmmppppmmmmppmStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (347) 500))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨257, false, ((mkRat (4908194889) 6250000000))⟩,
    ⟨345, false, ((mkRat (342451172421) 453500000000))⟩,
    ⟨357, false, ((mkRat (8781516003) 12500000000))⟩,
    ⟨358, false, ((mkRat (398555638347) 500000000000))⟩,
    ⟨35, false, ((mkRat (619351) 1000000))⟩,
    ⟨39, false, ((mkRat (12801) 20000))⟩,
    ⟨359, false, ((mkRat (258261) 500000))⟩,
    ⟨35, true, ((mkRat (86243) 500000))⟩,
    ⟨234, true, ((mkRat (135283) 1000000))⟩,
    ⟨235, true, ((mkRat (6097) 62500))⟩,
    ⟨36, true, ((mkRat (15557) 125000))⟩,
    ⟨38, true, ((mkRat (141683) 200000))⟩,
    ⟨39, true, ((mkRat (298449) 1000000))⟩,
    ⟨379, true, ((mkRat (95869) 1000000))⟩,
    ⟨238, true, ((mkRat (20957) 200000))⟩,
    ⟨367, true, ((mkRat (17777) 125000))⟩,
    ⟨379, true, ((mkRat (113521) 1000000))⟩,
    ⟨458, true, ((mkRat (73051) 500000))⟩,
    ⟨57, true, ((mkRat (50547) 500000))⟩,
    ⟨457, true, ((mkRat (79877) 500000))⟩,
    ⟨456, true, ((mkRat (94591) 1000000))⟩,
    ⟨489, true, ((mkRat (103353) 1000000))⟩,
    ⟨579, true, ((mkRat (94667) 1000000))⟩,
    ⟨39, true, ((mkRat (38807) 125000))⟩,
    ⟨39, false, ((mkRat (619529) 1000000))⟩,
    ⟨48, true, ((mkRat (166051) 500000))⟩,
    ⟨345, true, ((mkRat (280591) 1000000))⟩,
    ⟨348, true, ((mkRat (289353) 1000000))⟩,
    ⟨578, true, ((mkRat (75233) 500000))⟩,
    ⟨35, false, ((mkRat (3861) 6250))⟩,
    ⟨489, true, ((mkRat (29593) 200000))⟩,
    ⟨589, true, ((mkRat (9113) 50000))⟩,
    ⟨36, false, ((mkRat (433529) 1000000))⟩,
    ⟨567, true, ((mkRat (116) 625))⟩,
    ⟨35, true, ((mkRat (174109) 1000000))⟩,
    ⟨235, true, ((mkRat (99087) 1000000))⟩,
    ⟨456, true, ((mkRat (95277) 1000000))⟩,
    ⟨49, true, ((mkRat (173523) 500000))⟩,
    ⟨345, false, ((mkRat (362121) 500000))⟩,
    ⟨345, true, ((mkRat (281277) 1000000))⟩,
    ⟨348, true, ((mkRat (66793) 200000))⟩,
    ⟨234, true, ((mkRat (34941) 250000))⟩,
    ⟨36, true, ((mkRat (32493) 250000))⟩,
    ⟨38, true, ((mkRat (70863) 100000))⟩,
    ⟨238, true, ((mkRat (104989) 1000000))⟩,
    ⟨458, true, ((mkRat (73411) 500000))⟩,
    ⟨57, true, ((mkRat (22767) 200000))⟩,
    ⟨457, true, ((mkRat (45231) 250000))⟩,
    ⟨456, true, ((mkRat (2707) 25000))⟩,
    ⟨135, true, ((mkRat (49793) 500000))⟩,
    ⟨479, true, ((mkRat (1219) 8000))⟩,
    ⟨39, true, ((mkRat (78993) 250000))⟩,
    ⟨47, true, ((mkRat (387759) 1000000))⟩,
    ⟨48, true, ((mkRat (166411) 500000))⟩,
    ⟨345, true, ((mkRat (7357) 25000))⟩,
    ⟨347, true, ((mkRat (22431) 62500))⟩,
    ⟨35, false, ((mkRat (604071) 1000000))⟩,
    ⟨489, true, ((mkRat (76543) 500000))⟩,
    ⟨589, true, ((mkRat (45661) 250000))⟩,
    ⟨35, true, ((mkRat (174133) 1000000))⟩,
    ⟨235, true, ((mkRat (49807) 500000))⟩,
    ⟨49, true, ((mkRat (347657) 1000000))⟩,
    ⟨345, false, ((mkRat (362109) 500000))⟩,
    ⟨348, true, ((mkRat (169543) 500000))⟩,
    ⟨36, true, ((mkRat (129979) 1000000))⟩,
    ⟨38, true, ((mkRat (708633) 1000000))⟩,
    ⟨238, true, ((mkRat (52529) 500000))⟩,
    ⟨458, true, ((mkRat (152151) 1000000))⟩,
    ⟨57, true, ((mkRat (113839) 1000000))⟩,
    ⟨457, true, ((mkRat (94009) 500000))⟩,
    ⟨245, true, ((mkRat (51391) 500000))⟩,
    ⟨456, true, ((mkRat (27581) 250000))⟩,
    ⟨157, true, ((mkRat (5509) 40000))⟩,
    ⟨479, true, ((mkRat (30591) 200000))⟩,
    ⟨24, true, ((mkRat (144391) 500000))⟩,
    ⟨39, true, ((mkRat (315979) 1000000))⟩,
    ⟨47, true, ((mkRat (394857) 1000000))⟩,
    ⟨48, true, ((mkRat (338151) 1000000))⟩,
    ⟨345, true, ((mkRat (74081) 250000))⟩,
    ⟨347, true, ((mkRat (89869) 250000))⟩,
    ⟨35, false, ((mkRat (602027) 1000000))⟩,
    ⟨489, true, ((mkRat (30879) 200000))⟩,
    ⟨235, true, ((mkRat (49811) 500000))⟩,
    ⟨49, true, ((mkRat (174761) 500000))⟩,
    ⟨348, true, ((mkRat (68079) 200000))⟩,
    ⟨458, true, ((mkRat (152983) 1000000))⟩,
    ⟨135, true, ((mkRat (99657) 1000000))⟩,
    ⟨457, true, ((mkRat (189129) 1000000))⟩,
    ⟨456, true, ((mkRat (110911) 1000000))⟩,
    ⟨157, true, ((mkRat (138521) 1000000))⟩,
    ⟨479, true, ((mkRat (153709) 1000000))⟩,
    ⟨47, true, ((mkRat (6187) 15625))⟩,
    ⟨48, true, ((mkRat (338983) 1000000))⟩,
    ⟨345, true, ((mkRat (296911) 1000000))⟩,
    ⟨347, true, ((mkRat (36023) 100000))⟩,
    ⟨35, false, ((mkRat (3759) 6250))⟩,
    ⟨489, true, ((mkRat (154657) 1000000))⟩,
    ⟨49, true, ((mkRat (174907) 500000))⟩,
    ⟨348, true, ((mkRat (340657) 1000000))⟩,
    ⟨458, true, ((mkRat (153223) 1000000))⟩,
    ⟨135, true, ((mkRat (49879) 500000))⟩,
    ⟨457, true, ((mkRat (23681) 125000))⟩,
    ⟨456, true, ((mkRat (111043) 1000000))⟩,
    ⟨157, true, ((mkRat (17343) 125000))⟩,
    ⟨479, true, ((mkRat (153833) 1000000))⟩,
    ⟨47, true, ((mkRat (396287) 1000000))⟩,
    ⟨48, true, ((mkRat (339223) 1000000))⟩,
    ⟨345, true, ((mkRat (297043) 1000000))⟩,
    ⟨347, true, ((mkRat (180177) 500000))⟩,
    ⟨35, false, ((mkRat (150327) 250000))⟩,
    ⟨489, true, ((mkRat (154719) 1000000))⟩,
    ⟨49, true, ((mkRat (174949) 500000))⟩,
    ⟨348, true, ((mkRat (340719) 1000000))⟩,
    ⟨458, true, ((mkRat (153277) 1000000))⟩,
    ⟨135, true, ((mkRat (99787) 1000000))⟩,
    ⟨457, true, ((mkRat (2369) 12500))⟩,
    ⟨456, true, ((mkRat (4443) 40000))⟩,
    ⟨157, true, ((mkRat (138799) 1000000))⟩,
    ⟨479, true, ((mkRat (153867) 1000000))⟩,
    ⟨47, true, ((mkRat (396359) 1000000))⟩,
    ⟨48, true, ((mkRat (339277) 1000000))⟩,
    ⟨345, true, ((mkRat (11883) 40000))⟩,
    ⟨347, true, ((mkRat (90097) 250000))⟩,
    ⟨35, false, ((mkRat (150319) 250000))⟩,
    ⟨489, true, ((mkRat (77367) 500000))⟩,
    ⟨49, true, ((mkRat (349917) 1000000))⟩,
    ⟨348, true, ((mkRat (170367) 500000))⟩,
    ⟨458, true, ((mkRat (15329) 100000))⟩,
    ⟨135, true, ((mkRat (49897) 500000))⟩,
    ⟨457, true, ((mkRat (94769) 500000))⟩,
    ⟨456, true, ((mkRat (111083) 1000000))⟩,
    ⟨157, true, ((mkRat (34703) 250000))⟩,
    ⟨479, true, ((mkRat (1231) 8000))⟩,
    ⟨47, true, ((mkRat (396377) 1000000))⟩,
    ⟨48, true, ((mkRat (33929) 100000))⟩,
    ⟨345, true, ((mkRat (297083) 1000000))⟩,
    ⟨347, true, ((mkRat (90099) 250000))⟩,
    ⟨35, false, ((mkRat (150317) 250000))⟩,
    ⟨489, true, ((mkRat (154737) 1000000))⟩,
    ⟨579, true, ((mkRat (99853) 1000000))⟩,
    ⟨359, false, ((mkRat (122287) 250000))⟩,
    ⟨379, false, ((mkRat (323669) 1000000))⟩,
    ⟨49, true, ((mkRat (349921) 1000000))⟩,
    ⟨367, true, ((mkRat (153531) 1000000))⟩,
    ⟨348, true, ((mkRat (340737) 1000000))⟩,
    ⟨458, true, ((mkRat (153293) 1000000))⟩,
    ⟨135, true, ((mkRat (19959) 200000))⟩,
    ⟨456, true, ((mkRat (27771) 250000))⟩,
    ⟨157, true, ((mkRat (27763) 200000))⟩,
    ⟨479, true, ((mkRat (153877) 1000000))⟩,
    ⟨48, true, ((mkRat (339293) 1000000))⟩,
    ⟨345, true, ((mkRat (74271) 250000))⟩,
    ⟨347, true, ((mkRat (180199) 500000))⟩,
    ⟨35, false, ((mkRat (601267) 1000000))⟩,
    ⟨489, true, ((mkRat (77369) 500000))⟩,
    ⟨468, true, ((mkRat (210363) 1000000))⟩,
    ⟨567, true, ((mkRat (95571) 500000))⟩,
    ⟨367, false, ((mkRat (20919) 50000))⟩,
    ⟨348, true, ((mkRat (170369) 500000))⟩,
    ⟨458, true, ((mkRat (76647) 500000))⟩,
    ⟨135, true, ((mkRat (24949) 250000))⟩,
    ⟨13, true, ((mkRat (366929) 1000000))⟩,
    ⟨48, true, ((mkRat (169647) 500000))⟩]
theorem bittt_node_rmmppppmmmmppmStage0Records_eq : bittt_node_rmmppppmmmmppmStage0Records = bittt_node_rmmppppmmmmppmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmppmStage0Area0_checked :
    bittt_node_rmmppppmmmmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts5 bittt_node_rmmppppmmmmppmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppmStage0Area1_checked :
    bittt_node_rmmppppmmmmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts5 bittt_node_rmmppppmmmmppmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppmStage0Area2_checked :
    bittt_node_rmmppppmmmmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts5 bittt_node_rmmppppmmmmppmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppmStage0Area3_checked :
    bittt_node_rmmppppmmmmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts5 bittt_node_rmmppppmmmmppmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppmStage0Area4_checked :
    bittt_node_rmmppppmmmmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts5 bittt_node_rmmppppmmmmppmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppmStage0Area5_checked :
    bittt_node_rmmppppmmmmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts5 bittt_node_rmmppppmmmmppmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppmStage0Area6_checked :
    bittt_node_rmmppppmmmmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts5 bittt_node_rmmppppmmmmppmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppmStage0Area7_checked :
    bittt_node_rmmppppmmmmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts5 bittt_node_rmmppppmmmmppmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppmStage0Area8_checked :
    bittt_node_rmmppppmmmmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts5 bittt_node_rmmppppmmmmppmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppmStage0Area9_checked :
    bittt_node_rmmppppmmmmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts5 bittt_node_rmmppppmmmmppmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppmStage0Area10_checked :
    bittt_node_rmmppppmmmmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts5 bittt_node_rmmppppmmmmppmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppmStage0Area11_checked :
    bittt_node_rmmppppmmmmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts5 bittt_node_rmmppppmmmmppmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppmStage0Area12_checked :
    bittt_node_rmmppppmmmmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts5 bittt_node_rmmppppmmmmppmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppmStage0Area13_checked :
    bittt_node_rmmppppmmmmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts5 bittt_node_rmmppppmmmmppmStage0Records (156,3) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppmStage0Area_checked :
    bittt_node_rmmppppmmmmppmStage0.area.check .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmppmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 3)] bittt_node_rmmppppmmmmppmStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmmmppmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmppmStage0Area0_checked, bittt_node_rmmppppmmmmppmStage0Area1_checked, bittt_node_rmmppppmmmmppmStage0Area2_checked, bittt_node_rmmppppmmmmppmStage0Area3_checked, bittt_node_rmmppppmmmmppmStage0Area4_checked, bittt_node_rmmppppmmmmppmStage0Area5_checked, bittt_node_rmmppppmmmmppmStage0Area6_checked, bittt_node_rmmppppmmmmppmStage0Area7_checked, bittt_node_rmmppppmmmmppmStage0Area8_checked, bittt_node_rmmppppmmmmppmStage0Area9_checked, bittt_node_rmmppppmmmmppmStage0Area10_checked, bittt_node_rmmppppmmmmppmStage0Area11_checked, bittt_node_rmmppppmmmmppmStage0Area12_checked, bittt_node_rmmppppmmmmppmStage0Area13_checked]

theorem bittt_node_rmmppppmmmmppmStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmppmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts5 bittt_node_rmmppppmmmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppmStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmppmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts5 bittt_node_rmmppppmmmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppmStage0Factors2_checked :
    (listSlice bittt_node_rmmppppmmmmppmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts5 bittt_node_rmmppppmmmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppmStage0Factors3_checked :
    (listSlice bittt_node_rmmppppmmmmppmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts5 bittt_node_rmmppppmmmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppmStage0Factors4_checked :
    (listSlice bittt_node_rmmppppmmmmppmStage0.coordinate.factors (32,5)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts5 bittt_node_rmmppppmmmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppmStage0Factors_checked : bittt_node_rmmppppmmmmppmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts5 bittt_node_rmmppppmmmmppmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmppmStage0Factors0_checked, bittt_node_rmmppppmmmmppmStage0Factors1_checked, bittt_node_rmmppppmmmmppmStage0Factors2_checked, bittt_node_rmmppppmmmmppmStage0Factors3_checked, bittt_node_rmmppppmmmmppmStage0Factors4_checked]

def bittt_node_rmmppppmmmmppmStage0CutData1 : List Cut := (bittt_node_rmmppppmmmmppmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmppmStage0CutBox1 : Box := [((mkRat (366929) 1000000), 1), ((mkRat (144391) 500000), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54893) 500000), (mkRat (319973) 500000)), ((mkRat (180511) 1000000), (mkRat (398607) 500000)), ((mkRat (298209) 1000000), (mkRat (907) 1000)), ((mkRat (12913) 62500), (mkRat (823453) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (745889) 1000000), 1), ((mkRat (68301) 200000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmppmStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0CutData1 = some bittt_node_rmmppppmmmmppmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmppmStage0CutData2 : List Cut := (bittt_node_rmmppppmmmmppmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmppmStage0CutBox2 : Box := [((mkRat (366929) 1000000), (mkRat (487903) 500000)), ((mkRat (144391) 500000), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54893) 500000), (mkRat (319973) 500000)), ((mkRat (180511) 1000000), (mkRat (398607) 500000)), ((mkRat (298209) 1000000), (mkRat (907) 1000)), ((mkRat (12913) 62500), (mkRat (823453) 1000000)), ((mkRat (608191) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (18747) 40000), (mkRat (441077) 500000)), ((mkRat (797741) 1000000), 1), ((mkRat (68301) 200000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmppmStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppmStage0CutBox1 bittt_node_rmmppppmmmmppmStage0CutData2 = some bittt_node_rmmppppmmmmppmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmppmStage0CutData3 : List Cut := (bittt_node_rmmppppmmmmppmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmppmStage0CutBox3 : Box := [((mkRat (366929) 1000000), (mkRat (487903) 500000)), ((mkRat (144391) 500000), 1), ((mkRat (93) 1000), (mkRat (102573) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54893) 500000), (mkRat (15073) 125000)), ((mkRat (180511) 1000000), (mkRat (775677) 1000000)), ((mkRat (298209) 1000000), (mkRat (907) 1000)), ((mkRat (12913) 62500), (mkRat (823453) 1000000)), ((mkRat (451313) 500000), 1), ((mkRat (872587) 1000000), (mkRat (11027) 12500)), ((mkRat (18747) 40000), (mkRat (441077) 500000)), ((mkRat (797741) 1000000), 1), ((mkRat (68301) 200000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmppmStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppmStage0CutBox2 bittt_node_rmmppppmmmmppmStage0CutData3 = some bittt_node_rmmppppmmmmppmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmppmStage0CutData4 : List Cut := (bittt_node_rmmppppmmmmppmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmmppmStage0CutBox4 : Box := [((mkRat (366929) 1000000), (mkRat (487903) 500000)), ((mkRat (144391) 500000), (mkRat (30339) 31250)), ((mkRat (93) 1000), (mkRat (102573) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54893) 500000), (mkRat (15073) 125000)), ((mkRat (180511) 1000000), (mkRat (150391) 200000)), ((mkRat (182749) 500000), (mkRat (805451) 1000000)), ((mkRat (12913) 62500), (mkRat (823453) 1000000)), ((mkRat (451313) 500000), 1), ((mkRat (872587) 1000000), (mkRat (11027) 12500)), ((mkRat (18747) 40000), (mkRat (441077) 500000)), ((mkRat (797741) 1000000), 1), ((mkRat (68301) 200000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmppmStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppmStage0CutBox3 bittt_node_rmmppppmmmmppmStage0CutData4 = some bittt_node_rmmppppmmmmppmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmmppmStage0CutData5 : List Cut := (bittt_node_rmmppppmmmmppmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmmmppmStage0CutBox5 : Box := [((mkRat (366929) 1000000), (mkRat (487903) 500000)), ((mkRat (144391) 500000), (mkRat (235823) 250000)), ((mkRat (93) 1000), (mkRat (102573) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54893) 500000), (mkRat (15073) 125000)), ((mkRat (180511) 1000000), (mkRat (150391) 200000)), ((mkRat (182749) 500000), (mkRat (805451) 1000000)), ((mkRat (12913) 62500), (mkRat (733433) 1000000)), ((mkRat (451313) 500000), 1), ((mkRat (872587) 1000000), (mkRat (11027) 12500)), ((mkRat (18747) 40000), (mkRat (441077) 500000)), ((mkRat (797741) 1000000), 1), ((mkRat (240537) 500000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (10049) 12500))]
theorem bittt_node_rmmppppmmmmppmStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppmStage0CutBox4 bittt_node_rmmppppmmmmppmStage0CutData5 = some bittt_node_rmmppppmmmmppmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmmmppmStage0CutData6 : List Cut := (bittt_node_rmmppppmmmmppmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmmmppmStage0CutBox6 : Box := [((mkRat (366929) 1000000), (mkRat (487903) 500000)), ((mkRat (144391) 500000), (mkRat (235823) 250000)), ((mkRat (93) 1000), (mkRat (102573) 1000000)), ((mkRat (93) 1000), (mkRat (152811) 1000000)), ((mkRat (54893) 500000), (mkRat (15073) 125000)), ((mkRat (180511) 1000000), (mkRat (296603) 1000000)), ((mkRat (182749) 500000), (mkRat (805451) 1000000)), ((mkRat (108297) 500000), (mkRat (638991) 1000000)), ((mkRat (451313) 500000), 1), ((mkRat (872587) 1000000), (mkRat (11027) 12500)), ((mkRat (18747) 40000), (mkRat (441077) 500000)), ((mkRat (797741) 1000000), 1), ((mkRat (240537) 500000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (389963) 500000))]
theorem bittt_node_rmmppppmmmmppmStage0Cut6_checked : fastRefineBox (bittt_node_rmmppppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppmStage0CutBox5 bittt_node_rmmppppmmmmppmStage0CutData6 = some bittt_node_rmmppppmmmmppmStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmmmppmStage0CutData7 : List Cut := (bittt_node_rmmppppmmmmppmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmmmmppmStage0CutBox7 : Box := [((mkRat (366929) 1000000), (mkRat (487903) 500000)), ((mkRat (144391) 500000), (mkRat (235823) 250000)), ((mkRat (93) 1000), (mkRat (102573) 1000000)), ((mkRat (93) 1000), (mkRat (152811) 1000000)), ((mkRat (54893) 500000), (mkRat (15073) 125000)), ((mkRat (52409) 250000), (mkRat (296603) 1000000)), ((mkRat (182749) 500000), (mkRat (805451) 1000000)), ((mkRat (108297) 500000), (mkRat (638991) 1000000)), ((mkRat (451313) 500000), 1), ((mkRat (872587) 1000000), (mkRat (11027) 12500)), ((mkRat (608829) 1000000), (mkRat (441077) 500000)), ((mkRat (797741) 1000000), 1), ((mkRat (267927) 500000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (353609) 500000))]
theorem bittt_node_rmmppppmmmmppmStage0Cut7_checked : fastRefineBox (bittt_node_rmmppppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppmStage0CutBox6 bittt_node_rmmppppmmmmppmStage0CutData7 = some bittt_node_rmmppppmmmmppmStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmmmmppmStage0CutData8 : List Cut := (bittt_node_rmmppppmmmmppmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppmmmmppmStage0CutBox8 : Box := [((mkRat (366929) 1000000), (mkRat (487903) 500000)), ((mkRat (149943) 500000), (mkRat (235823) 250000)), ((mkRat (93) 1000), (mkRat (102573) 1000000)), ((mkRat (93) 1000), (mkRat (30449) 200000)), ((mkRat (54893) 500000), (mkRat (15073) 125000)), ((mkRat (52409) 250000), (mkRat (296603) 1000000)), ((mkRat (182749) 500000), (mkRat (805451) 1000000)), ((mkRat (108297) 500000), (mkRat (516147) 1000000)), ((mkRat (451313) 500000), 1), ((mkRat (872587) 1000000), (mkRat (11027) 12500)), ((mkRat (608829) 1000000), (mkRat (441077) 500000)), ((mkRat (222007) 250000), 1), ((mkRat (267927) 500000), (mkRat (213723) 250000)), ((mkRat (425419) 1000000), (mkRat (353609) 500000))]
theorem bittt_node_rmmppppmmmmppmStage0Cut8_checked : fastRefineBox (bittt_node_rmmppppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppmStage0CutBox7 bittt_node_rmmppppmmmmppmStage0CutData8 = some bittt_node_rmmppppmmmmppmStage0CutBox8 := by
  decide +kernel

def bittt_node_rmmppppmmmmppmStage0CutData9 : List Cut := (bittt_node_rmmppppmmmmppmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppmmmmppmStage0CutBox9 : Box := [((mkRat (610857) 1000000), (mkRat (487903) 500000)), ((mkRat (906671) 1000000), (mkRat (235823) 250000)), ((mkRat (9859) 100000), (mkRat (102573) 1000000)), ((mkRat (93) 1000), (mkRat (30449) 200000)), ((mkRat (54893) 500000), (mkRat (15073) 125000)), ((mkRat (52409) 250000), (mkRat (296603) 1000000)), ((mkRat (182749) 500000), (mkRat (805451) 1000000)), ((mkRat (108297) 500000), (mkRat (516147) 1000000)), ((mkRat (451313) 500000), 1), ((mkRat (872587) 1000000), (mkRat (11027) 12500)), ((mkRat (822909) 1000000), (mkRat (441077) 500000)), ((mkRat (495217) 500000), 1), ((mkRat (267927) 500000), (mkRat (213723) 250000)), ((mkRat (425419) 1000000), (mkRat (353609) 500000))]
theorem bittt_node_rmmppppmmmmppmStage0Cut9_checked : fastRefineBox (bittt_node_rmmppppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppmStage0CutBox8 bittt_node_rmmppppmmmmppmStage0CutData9 = some bittt_node_rmmppppmmmmppmStage0CutBox9 := by
  decide +kernel

def bittt_node_rmmppppmmmmppmStage0CutData10 : List Cut := (bittt_node_rmmppppmmmmppmStage0.coordinate.updates.drop 45).take 1
def bittt_node_rmmppppmmmmppmStage0CutBox10 : Box := [((mkRat (610857) 1000000), (mkRat (487903) 500000)), ((mkRat (906671) 1000000), (mkRat (235823) 250000)), ((mkRat (9859) 100000), (mkRat (102573) 1000000)), ((mkRat (19061) 200000), (mkRat (30449) 200000)), ((mkRat (54893) 500000), (mkRat (15073) 125000)), ((mkRat (52409) 250000), (mkRat (296603) 1000000)), ((mkRat (182749) 500000), (mkRat (805451) 1000000)), ((mkRat (108297) 500000), (mkRat (516147) 1000000)), ((mkRat (451313) 500000), 1), ((mkRat (872587) 1000000), (mkRat (11027) 12500)), ((mkRat (822909) 1000000), (mkRat (441077) 500000)), ((mkRat (495217) 500000), 1), ((mkRat (267927) 500000), (mkRat (213723) 250000)), ((mkRat (425419) 1000000), (mkRat (353609) 500000))]
theorem bittt_node_rmmppppmmmmppmStage0Cut10_checked : fastRefineBox (bittt_node_rmmppppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppmStage0CutBox9 bittt_node_rmmppppmmmmppmStage0CutData10 = some bittt_node_rmmppppmmmmppmStage0CutBox10 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0.coordinate.updates = some bittt_node_rmmppppmmmmppmStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmppmStage0CutData1 ++ (bittt_node_rmmppppmmmmppmStage0CutData2 ++ (bittt_node_rmmppppmmmmppmStage0CutData3 ++ (bittt_node_rmmppppmmmmppmStage0CutData4 ++ (bittt_node_rmmppppmmmmppmStage0CutData5 ++ (bittt_node_rmmppppmmmmppmStage0CutData6 ++ (bittt_node_rmmppppmmmmppmStage0CutData7 ++ (bittt_node_rmmppppmmmmppmStage0CutData8 ++ (bittt_node_rmmppppmmmmppmStage0CutData9 ++ (bittt_node_rmmppppmmmmppmStage0CutData10)))))))))
  have hUpdates : chunks = bittt_node_rmmppppmmmmppmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmppmStage0CutBox10 = bittt_node_rmmppppmmmmppmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppmStage0Input updates = some bittt_node_rmmppppmmmmppmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmppmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppmStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppmStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppmStage0Cut7_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppmStage0Cut8_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppmStage0Cut9_checked (bittt_node_rmmppppmmmmppmStage0Cut10_checked)))))))))))

theorem bittt_node_rmmppppmmmmppmStage0Coordinate_checked :
    bittt_node_rmmppppmmmmppmStage0.coordinate.check .bittt bittt_node_rmmppppmmmmppmStage0Input bittt_node_rmmppppmmmmppmStage0Facts5 bittt_node_rmmppppmmmmppmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmppmStage0Factors_checked bittt_node_rmmppppmmmmppmStage0Cuts_checked

theorem bittt_node_rmmppppmmmmppmStage0_checked : bittt_node_rmmppppmmmmppmStage0.check .bittt bittt_node_rmmppppmmmmppmStage0Input (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmppmStage0Signs_checked bittt_node_rmmppppmmmmppmStage0Area_checked (bittt_node_rmmppppmmmmppmStage0Records_eq ▸ bittt_node_rmmppppmmmmppmStage0Coordinate_checked)

theorem bittt_node_rmmppppmmmmppmEnd_checked : bittt_node_rmmppppmmmmppmEnd.check .bittt [((mkRat (327159) 1000000), 1), ((mkRat (142371) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54893) 500000), (mkRat (319973) 500000)), ((mkRat (180511) 1000000), (mkRat (398607) 500000)), ((mkRat (298209) 1000000), (mkRat (907) 1000)), ((mkRat (12913) 62500), (mkRat (823453) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (206091) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (68301) 200000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (882153) 1000000))] (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  apply CoordinateLeaf.check_of_parts bittt_node_rmmppppmmmmppmStage0_checked
  decide +kernel

def bittt_node_rmmppppmmmmppm : Branch :=
  .coordinateEnd bittt_node_rmmppppmmmmppmEnd

theorem bittt_node_rmmppppmmmmppm_checked : bittt_node_rmmppppmmmmppm.check .bittt [((mkRat (327159) 1000000), 1), ((mkRat (142371) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54893) 500000), (mkRat (319973) 500000)), ((mkRat (180511) 1000000), (mkRat (398607) 500000)), ((mkRat (298209) 1000000), (mkRat (907) 1000)), ((mkRat (12913) 62500), (mkRat (823453) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (206091) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (68301) 200000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (882153) 1000000))] (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  change bittt_node_rmmppppmmmmppmEnd.check .bittt [((mkRat (327159) 1000000), 1), ((mkRat (142371) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54893) 500000), (mkRat (319973) 500000)), ((mkRat (180511) 1000000), (mkRat (398607) 500000)), ((mkRat (298209) 1000000), (mkRat (907) 1000)), ((mkRat (12913) 62500), (mkRat (823453) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (206091) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (68301) 200000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (882153) 1000000))] (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true
  rw [bittt_node_rmmppppmmmmppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
