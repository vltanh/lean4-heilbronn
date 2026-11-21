module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppppmmmmppp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmpppStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (2182945413) 28343750000)),
    .box (0, 3, 9) true ((mkRat (-4344833973) 56687500000)),
    .box (0, 4, 6) false ((mkRat (7520372047) 226750000000)),
    .box (0, 4, 9) false ((mkRat (3059320347) 226750000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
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
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨6, 0, 1, 4, 9⟩ ((1, 6, 9), true)],
   ⟨[(.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 1, 6) false .box, ((mkRat (907) 1000))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (480833537) 500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (342451172421) 453500000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000)))], #[⟨.relation (.fan (0, 4, 7) 9), [43, 35, 14], ⟨areaIndex (0, 4, 9), false, ((mkRat (193917) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [3, 11, 4, 5, 47], ⟨areaIndex (0, 3, 5), true, ((mkRat (133931) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [6, 11, 5, 14, 47], ⟨areaIndex (0, 5, 7), true, ((mkRat (47179) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [21, 3, 24, 1, 42], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [23, 48, 27, 3, 45], ⟨areaIndex (0, 3, 6), true, ((mkRat (119707) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 8⟩), [25, 5, 22, 7, 41], ⟨areaIndex (4, 5, 8), true, ((mkRat (104693) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [22, 12, 27, 6, 23, 49, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (120167) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [1, 17, 50, 0, 3, 16, 40], ⟨areaIndex (1, 3, 5), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [30, 51, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (305707) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [53, 5, 9], ⟨areaIndex (0, 4, 6), true, ((mkRat (306167) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [52, 5, 10], ⟨areaIndex (0, 4, 8), true, ((mkRat (290693) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 27, 53], ⟨areaIndex (3, 4, 5), true, ((mkRat (306167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [37, 54, 48, 0, 57, 18, 25], ⟨areaIndex (4, 5, 8), true, ((mkRat (2027) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [39, 20, 9, 0, 8, 19, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (112071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [41, 23, 56, 51, 37, 38], ⟨areaIndex (0, 1, 6), false, ((mkRat (834031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [44, 59, 10, 5, 41, 25], ⟨areaIndex (3, 4, 5), false, ((mkRat (368359) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [47, 60, 11, 5, 3, 55], ⟨areaIndex (0, 3, 5), true, ((mkRat (137133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [47, 60, 11, 5, 12, 33, 36], ⟨areaIndex (5, 6, 7), true, ((mkRat (1153) 10000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [62, 53, 27, 23, 3, 63], ⟨areaIndex (0, 3, 6), true, ((mkRat (123103) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [30, 65, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (309103) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [60, 5, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (298071) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [27, 29, 64], ⟨areaIndex (3, 5, 7), true, ((mkRat (3013) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [3, 11, 66, 5, 47], ⟨areaIndex (0, 3, 5), true, ((mkRat (6877) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [23, 69, 27, 3, 62], ⟨areaIndex (0, 3, 6), true, ((mkRat (24631) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [58, 12, 27, 6, 23, 49, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (61613) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [23, 41, 70], ⟨areaIndex (0, 4, 6), false, ((mkRat (193799) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [30, 70, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (61831) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [71, 5, 9], ⟨areaIndex (0, 4, 6), true, ((mkRat (154613) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 27, 71], ⟨areaIndex (3, 4, 5), true, ((mkRat (154613) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [61, 20, 9, 0, 67, 19, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (57933) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [41, 23, 74, 70, 37, 38], ⟨areaIndex (0, 1, 6), false, ((mkRat (51997) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [47, 76, 11, 5, 3, 73], ⟨areaIndex (0, 3, 5), true, ((mkRat (68773) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [54, 78, 0], ⟨areaIndex (0, 1, 3), true, ((mkRat (32883) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [76, 5, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (150933) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [15, 78, 17, 1, 16, 3, 37], ⟨areaIndex (2, 4, 5), true, ((mkRat (4969) 50000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [75, 12, 27, 6, 23, 49, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (12357) 100000))⟩⟩,
    ⟨.relation (.six 1 5 0 4 6 7), [33, 0, 12, 17, 6, 20, 72], ⟨areaIndex (1, 5, 7), true, ((mkRat (127887) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [81, 2, 5], ⟨areaIndex (0, 2, 4), true, ((mkRat (14269) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 27, 82], ⟨areaIndex (3, 4, 5), true, ((mkRat (30957) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [77, 20, 9, 0, 80, 19, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (29087) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 5, false⟩, [46, 35, 31, 26, 54, 17, 83], ⟨areaIndex (1, 5, 9), true, ((mkRat (98219) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [87, 0, 11], ⟨areaIndex (0, 1, 9), true, ((mkRat (284219) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [86, 5, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (75587) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [85, 12, 27, 6, 23, 49, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (123609) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 27, 90], ⟨areaIndex (3, 4, 5), true, ((mkRat (309609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [77, 20, 9, 0, 89, 19, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (58201) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [92, 5, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (151201) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [91, 12, 27, 6, 23, 49, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (123613) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 27, 94], ⟨areaIndex (3, 4, 5), true, ((mkRat (309613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [77, 20, 9, 0, 93, 19, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (14551) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [96, 5, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (37801) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [95, 12, 27, 6, 23, 49, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (61807) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [98, 5, 9], ⟨areaIndex (0, 4, 6), true, ((mkRat (154807) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 84 (0, 2, 4) true, [((mkRat (-14269) 50000), []), (1, [1])]⟩,
    ⟨.endpoint 79 (0, 1, 3) false, [((mkRat (-32883) 100000), []), (1, [0])]⟩,
    ⟨.endpoint 6 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 68 (3, 5, 7) false, [((mkRat (-3013) 10000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 88 (0, 1, 9) false, [((mkRat (-284219) 1000000), []), (1, [0, 12])]⟩,
    ⟨.endpoint 99 (0, 4, 6) false, [((mkRat (-154807) 500000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 97 (0, 4, 9) false, [((mkRat (-37801) 125000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 33 (4, 6, 7) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.top .extremeSum, [((mkRat (-17029) 10000), []), (1, [8]), (1, [11])]⟩,
    ⟨.endpoint 10 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 28 (3, 5, 9) false, [((mkRat (-279) 1000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.endpoint 32 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 27 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 5 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.lowerSum, [((mkRat (907) 1000), []), (-1, [4]), (-1, [5])]⟩],
    [⟨0, 1, true, ((mkRat (14269) 50000))⟩,
    ⟨1, 0, true, ((mkRat (32883) 100000))⟩,
    ⟨2, 8, true, ((mkRat (183083) 250000))⟩,
    ⟨3, 4, false, ((mkRat (309101) 500000))⟩,
    ⟨3, 9, true, ((mkRat (431457) 1000000))⟩,
    ⟨4, 0, true, ((mkRat (332461) 1000000))⟩,
    ⟨5, 6, true, ((mkRat (82207) 250000))⟩,
    ⟨6, 12, true, ((mkRat (34153) 100000))⟩,
    ⟨7, 7, false, ((mkRat (330877) 500000))⟩,
    ⟨8, 11, true, ((mkRat (7029) 10000))⟩,
    ⟨2, 8, true, ((mkRat (5873) 8000))⟩,
    ⟨9, 5, true, ((mkRat (192901) 1000000))⟩,
    ⟨10, 13, true, ((mkRat (105673) 250000))⟩,
    ⟨11, 12, false, ((mkRat (213657) 250000))⟩,
    ⟨12, 7, true, ((mkRat (41581) 200000))⟩,
    ⟨13, 4, true, ((mkRat (110939) 1000000))⟩,
    ⟨9, 5, true, ((mkRat (193819) 1000000))⟩,
    ⟨5, 6, true, ((mkRat (328949) 1000000))⟩,
    ⟨6, 12, true, ((mkRat (170859) 500000))⟩,
    ⟨7, 7, false, ((mkRat (330869) 500000))⟩,
    ⟨10, 13, true, ((mkRat (423299) 1000000))⟩,
    ⟨14, 5, false, ((mkRat (796061) 1000000))⟩],
    [((mkRat (332461) 1000000), 1), ((mkRat (14269) 50000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (110939) 1000000), (mkRat (309101) 500000)), ((mkRat (193819) 1000000), (mkRat (796061) 1000000)), ((mkRat (328949) 1000000), (mkRat (907) 1000)), ((mkRat (41581) 200000), (mkRat (330869) 500000)), ((mkRat (5873) 8000), 1), ((mkRat (431457) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (7029) 10000), 1), ((mkRat (170859) 500000), (mkRat (213657) 250000)), ((mkRat (423299) 1000000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmmppppmmmmpppStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (778866003) 14171875000)),
    .box (0, 3, 9) true ((mkRat (-8999548939) 113375000000)),
    .box (0, 4, 6) false ((mkRat (-3551563747) 56687500000)),
    .box (0, 4, 9) false ((mkRat (3011022597) 226750000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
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
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨6, 0, 1, 4, 9⟩ ((1, 6, 9), true)],
   ⟨[(.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.floor (0, 3, 8) true, ((mkRat (39443452327) 113375000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 1, 6) false .box, ((mkRat (907) 1000))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (6511091) 8000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (959874499) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (8167843) 10000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (676740841313) 907000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000)))], #[⟨.relation (.fan (0, 4, 7) 9), [43, 35, 14], ⟨areaIndex (0, 4, 9), false, ((mkRat (6191) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [3, 10, 4, 5, 44], ⟨areaIndex (0, 3, 5), true, ((mkRat (67517) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [6, 11, 5, 14, 47], ⟨areaIndex (0, 5, 7), true, ((mkRat (94577) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [21, 3, 24, 1, 42], ⟨areaIndex (2, 3, 4), true, ((mkRat (63821) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [23, 48, 27, 3, 45], ⟨areaIndex (0, 3, 6), true, ((mkRat (15161) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 8⟩), [25, 5, 22, 7, 41], ⟨areaIndex (4, 5, 8), true, ((mkRat (104693) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [22, 12, 27, 6, 23, 49, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (30497) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [1, 17, 50, 0, 3, 16, 40], ⟨areaIndex (1, 3, 5), true, ((mkRat (98459) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [30, 51, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (38411) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [53, 5, 9], ⟨areaIndex (0, 4, 6), true, ((mkRat (76997) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [52, 5, 10], ⟨areaIndex (0, 4, 8), true, ((mkRat (290693) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 27, 53], ⟨areaIndex (3, 4, 5), true, ((mkRat (76997) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [37, 54, 48, 0, 57, 18, 25], ⟨areaIndex (4, 5, 8), true, ((mkRat (64881) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [39, 20, 9, 0, 8, 19, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (112071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [41, 23, 56, 51, 37, 38], ⟨areaIndex (0, 1, 6), false, ((mkRat (416539) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [44, 59, 10, 5, 41, 25], ⟨areaIndex (3, 4, 5), false, ((mkRat (91729) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [47, 60, 11, 5, 3, 55], ⟨areaIndex (0, 3, 5), true, ((mkRat (137641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [47, 60, 11, 5, 12, 33, 36], ⟨areaIndex (5, 6, 7), true, ((mkRat (14419) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [62, 53, 27, 23, 3, 63], ⟨areaIndex (0, 3, 6), true, ((mkRat (30913) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [30, 65, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (77413) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [60, 5, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (298071) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [27, 29, 64], ⟨areaIndex (3, 5, 7), true, ((mkRat (37669) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [3, 11, 66, 5, 47], ⟨areaIndex (0, 3, 5), true, ((mkRat (5517) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [23, 69, 27, 3, 62], ⟨areaIndex (0, 3, 6), true, ((mkRat (15461) 125000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [15, 69, 17, 1, 16, 3, 37], ⟨areaIndex (2, 4, 5), true, ((mkRat (19883) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [58, 12, 27, 6, 23, 49, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (1253) 10000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [71, 2, 5], ⟨areaIndex (0, 2, 4), true, ((mkRat (57083) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [23, 41, 70], ⟨areaIndex (0, 4, 6), false, ((mkRat (774663) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [72, 5, 9], ⟨areaIndex (0, 4, 6), true, ((mkRat (3113) 10000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 27, 72], ⟨areaIndex (3, 4, 5), true, ((mkRat (3113) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [61, 20, 9, 0, 67, 19, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (28973) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [41, 23, 75, 70, 37, 38], ⟨areaIndex (0, 1, 6), false, ((mkRat (831631) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [77, 5, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (75473) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [76, 12, 27, 6, 23, 49, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (125679) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 4 6 7), [33, 0, 12, 17, 6, 20, 74], ⟨areaIndex (1, 5, 7), true, ((mkRat (5119) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 27, 80], ⟨areaIndex (3, 4, 5), true, ((mkRat (311679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [78, 20, 9, 0, 79, 19, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (2909) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 5, false⟩, [46, 35, 31, 26, 54, 17, 81], ⟨areaIndex (1, 5, 9), true, ((mkRat (98253) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [84, 0, 11], ⟨areaIndex (0, 1, 9), true, ((mkRat (284253) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [83, 5, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (7559) 25000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [82, 12, 27, 6, 23, 49, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (62861) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 27, 87], ⟨areaIndex (3, 4, 5), true, ((mkRat (155861) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [78, 20, 9, 0, 86, 19, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (29103) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [89, 5, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (75603) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [88, 12, 27, 6, 23, 49, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (125727) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [91, 5, 9], ⟨areaIndex (0, 4, 6), true, ((mkRat (311727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [78, 20, 9, 0, 90, 19, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (58209) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [93, 5, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (151209) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 73 (0, 2, 4) true, [((mkRat (-57083) 200000), []), (1, [1])]⟩,
    ⟨.endpoint 68 (3, 5, 7) false, [((mkRat (-37669) 125000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 85 (0, 1, 9) false, [((mkRat (-284253) 1000000), []), (1, [0, 12])]⟩,
    ⟨.endpoint 32 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 27 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 5 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 10 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 92 (0, 4, 6) false, [((mkRat (-311727) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 94 (0, 4, 9) false, [((mkRat (-151209) 500000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 33 (4, 6, 7) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 28 (3, 5, 9) false, [((mkRat (-279) 1000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.lowerSum, [((mkRat (907) 1000), []), (-1, [4]), (-1, [5])]⟩,
    ⟨.endpoint 6 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩],
    [⟨0, 1, true, ((mkRat (57083) 200000))⟩,
    ⟨1, 4, false, ((mkRat (77267) 125000))⟩,
    ⟨1, 9, true, ((mkRat (86391) 200000))⟩,
    ⟨2, 0, true, ((mkRat (83151) 250000))⟩,
    ⟨3, 12, false, ((mkRat (854549) 1000000))⟩,
    ⟨4, 7, true, ((mkRat (4163) 20000))⟩,
    ⟨5, 4, true, ((mkRat (4441) 40000))⟩,
    ⟨6, 5, true, ((mkRat (6059) 31250))⟩,
    ⟨7, 6, true, ((mkRat (82771) 250000))⟩,
    ⟨8, 12, true, ((mkRat (42723) 125000))⟩,
    ⟨9, 7, false, ((mkRat (33073) 50000))⟩,
    ⟨10, 13, true, ((mkRat (423351) 1000000))⟩,
    ⟨11, 5, false, ((mkRat (31839) 40000))⟩,
    ⟨12, 8, true, ((mkRat (734171) 1000000))⟩,
    ⟨1, 9, true, ((mkRat (107997) 250000))⟩,
    ⟨2, 0, true, ((mkRat (66527) 200000))⟩,
    ⟨4, 7, true, ((mkRat (208169) 1000000))⟩],
    [((mkRat (66527) 200000), 1), ((mkRat (57083) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (4441) 40000), (mkRat (77267) 125000)), ((mkRat (6059) 31250), (mkRat (31839) 40000)), ((mkRat (82771) 250000), (mkRat (907) 1000)), ((mkRat (208169) 1000000), (mkRat (33073) 50000)), ((mkRat (734171) 1000000), 1), ((mkRat (107997) 250000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (7029) 10000), 1), ((mkRat (42723) 125000), (mkRat (854549) 1000000)), ((mkRat (423351) 1000000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmmppppmmmmpppStage0Input : Box := [((mkRat (327159) 1000000), 1), ((mkRat (142371) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54893) 500000), (mkRat (319973) 500000)), ((mkRat (180511) 1000000), (mkRat (398607) 500000)), ((mkRat (298209) 1000000), (mkRat (907) 1000)), ((mkRat (12913) 62500), (mkRat (823453) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (206091) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (68301) 200000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (882153) 1000000))]

def bittt_node_rmmppppmmmmpppStage0Facts0 : List SFact := (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))

def bittt_node_rmmppppmmmmpppStage0SignData1 : List SignStep := (bittt_node_rmmppppmmmmpppStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppStage0Facts1 : List SFact := bittt_node_rmmppppmmmmpppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppStage0Facts0
theorem bittt_node_rmmppppmmmmpppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppStage0Input bittt_node_rmmppppmmmmpppStage0Facts0 bittt_node_rmmppppmmmmpppStage0SignData1 = some bittt_node_rmmppppmmmmpppStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppStage0SignData2 : List SignStep := (bittt_node_rmmppppmmmmpppStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppStage0Facts2 : List SFact := bittt_node_rmmppppmmmmpppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppStage0Facts1
theorem bittt_node_rmmppppmmmmpppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppStage0Input bittt_node_rmmppppmmmmpppStage0Facts1 bittt_node_rmmppppmmmmpppStage0SignData2 = some bittt_node_rmmppppmmmmpppStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppStage0SignData3 : List SignStep := (bittt_node_rmmppppmmmmpppStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppStage0Facts3 : List SFact := bittt_node_rmmppppmmmmpppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppStage0Facts2
theorem bittt_node_rmmppppmmmmpppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppStage0Input bittt_node_rmmppppmmmmpppStage0Facts2 bittt_node_rmmppppmmmmpppStage0SignData3 = some bittt_node_rmmppppmmmmpppStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppStage0SignData4 : List SignStep := (bittt_node_rmmppppmmmmpppStage0.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppStage0Facts4 : List SFact := bittt_node_rmmppppmmmmpppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppStage0Facts3
theorem bittt_node_rmmppppmmmmpppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppStage0Input bittt_node_rmmppppmmmmpppStage0Facts3 bittt_node_rmmppppmmmmpppStage0SignData4 = some bittt_node_rmmppppmmmmpppStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppStage0SignData5 : List SignStep := (bittt_node_rmmppppmmmmpppStage0.signs.drop 32).take 1
def bittt_node_rmmppppmmmmpppStage0Facts5 : List SFact := bittt_node_rmmppppmmmmpppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppStage0Facts4
theorem bittt_node_rmmppppmmmmpppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppStage0Input bittt_node_rmmppppmmmmpppStage0Facts4 bittt_node_rmmppppmmmmpppStage0SignData5 = some bittt_node_rmmppppmmmmpppStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppStage0Input bittt_node_rmmppppmmmmpppStage0Facts0 bittt_node_rmmppppmmmmpppStage0.signs = some bittt_node_rmmppppmmmmpppStage0Facts5 := by
  let chunks := bittt_node_rmmppppmmmmpppStage0SignData1 ++ (bittt_node_rmmppppmmmmpppStage0SignData2 ++ (bittt_node_rmmppppmmmmpppStage0SignData3 ++ (bittt_node_rmmppppmmmmpppStage0SignData4 ++ (bittt_node_rmmppppmmmmpppStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppStage0Input bittt_node_rmmppppmmmmpppStage0Facts0 steps = some bittt_node_rmmppppmmmmpppStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppStage0Signs4_checked (bittt_node_rmmppppmmmmpppStage0Signs5_checked)))))

theorem bittt_node_rmmppppmmmmpppStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppStage0Input bittt_node_rmmppppmmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppStage0Input bittt_node_rmmppppmmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppStage0Input bittt_node_rmmppppmmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppStage0Input bittt_node_rmmppppmmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppStage0Input bittt_node_rmmppppmmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppStage0.area.seeds (40,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppStage0Input bittt_node_rmmppppmmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppStage0Seeds_checked : bittt_node_rmmppppmmmmpppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppStage0Input bittt_node_rmmppppmmmmpppStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppStage0Seeds0_checked, bittt_node_rmmppppmmmmpppStage0Seeds1_checked, bittt_node_rmmppppmmmmpppStage0Seeds2_checked, bittt_node_rmmppppmmmmpppStage0Seeds3_checked, bittt_node_rmmppppmmmmpppStage0Seeds4_checked, bittt_node_rmmppppmmmmpppStage0Seeds5_checked]

def bittt_node_rmmppppmmmmpppStage0Records : Array Endpoint := #[⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨16, false, ((mkRat (907) 1000))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨47, false, ((mkRat (480833537) 500000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨345, false, ((mkRat (342451172421) 453500000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨49, false, ((mkRat (193917) 250000))⟩,
    ⟨35, true, ((mkRat (133931) 1000000))⟩,
    ⟨57, true, ((mkRat (47179) 500000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨36, true, ((mkRat (119707) 1000000))⟩,
    ⟨458, true, ((mkRat (104693) 1000000))⟩,
    ⟨456, true, ((mkRat (120167) 1000000))⟩,
    ⟨135, true, ((mkRat (24571) 250000))⟩,
    ⟨39, true, ((mkRat (305707) 1000000))⟩,
    ⟨46, true, ((mkRat (306167) 1000000))⟩,
    ⟨48, true, ((mkRat (290693) 1000000))⟩,
    ⟨345, true, ((mkRat (306167) 1000000))⟩,
    ⟨458, true, ((mkRat (2027) 15625))⟩,
    ⟨459, true, ((mkRat (112071) 1000000))⟩,
    ⟨16, false, ((mkRat (834031) 1000000))⟩,
    ⟨345, false, ((mkRat (368359) 500000))⟩,
    ⟨35, true, ((mkRat (137133) 1000000))⟩,
    ⟨567, true, ((mkRat (1153) 10000))⟩,
    ⟨36, true, ((mkRat (123103) 1000000))⟩,
    ⟨39, true, ((mkRat (309103) 1000000))⟩,
    ⟨49, true, ((mkRat (298071) 1000000))⟩,
    ⟨357, true, ((mkRat (3013) 10000))⟩,
    ⟨35, true, ((mkRat (6877) 50000))⟩,
    ⟨36, true, ((mkRat (24631) 200000))⟩,
    ⟨456, true, ((mkRat (61613) 500000))⟩,
    ⟨46, false, ((mkRat (193799) 250000))⟩,
    ⟨39, true, ((mkRat (61831) 200000))⟩,
    ⟨46, true, ((mkRat (154613) 500000))⟩,
    ⟨345, true, ((mkRat (154613) 500000))⟩,
    ⟨459, true, ((mkRat (57933) 500000))⟩,
    ⟨16, false, ((mkRat (51997) 62500))⟩,
    ⟨35, true, ((mkRat (68773) 500000))⟩,
    ⟨13, true, ((mkRat (32883) 100000))⟩,
    ⟨49, true, ((mkRat (150933) 500000))⟩,
    ⟨245, true, ((mkRat (4969) 50000))⟩,
    ⟨456, true, ((mkRat (12357) 100000))⟩,
    ⟨157, true, ((mkRat (127887) 1000000))⟩,
    ⟨24, true, ((mkRat (14269) 50000))⟩,
    ⟨345, true, ((mkRat (30957) 100000))⟩,
    ⟨459, true, ((mkRat (29087) 250000))⟩,
    ⟨159, true, ((mkRat (98219) 1000000))⟩,
    ⟨19, true, ((mkRat (284219) 1000000))⟩,
    ⟨49, true, ((mkRat (75587) 250000))⟩,
    ⟨456, true, ((mkRat (123609) 1000000))⟩,
    ⟨345, true, ((mkRat (309609) 1000000))⟩,
    ⟨459, true, ((mkRat (58201) 500000))⟩,
    ⟨49, true, ((mkRat (151201) 500000))⟩,
    ⟨456, true, ((mkRat (123613) 1000000))⟩,
    ⟨345, true, ((mkRat (309613) 1000000))⟩,
    ⟨459, true, ((mkRat (14551) 125000))⟩,
    ⟨49, true, ((mkRat (37801) 125000))⟩,
    ⟨456, true, ((mkRat (61807) 500000))⟩,
    ⟨46, true, ((mkRat (154807) 500000))⟩]
theorem bittt_node_rmmppppmmmmpppStage0Records_eq : bittt_node_rmmppppmmmmpppStage0Records = bittt_node_rmmppppmmmmpppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppStage0Area0_checked :
    bittt_node_rmmppppmmmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppStage0Input bittt_node_rmmppppmmmmpppStage0Facts5 bittt_node_rmmppppmmmmpppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppStage0Area1_checked :
    bittt_node_rmmppppmmmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppStage0Input bittt_node_rmmppppmmmmpppStage0Facts5 bittt_node_rmmppppmmmmpppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppStage0Area2_checked :
    bittt_node_rmmppppmmmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppStage0Input bittt_node_rmmppppmmmmpppStage0Facts5 bittt_node_rmmppppmmmmpppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppStage0Area3_checked :
    bittt_node_rmmppppmmmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppStage0Input bittt_node_rmmppppmmmmpppStage0Facts5 bittt_node_rmmppppmmmmpppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppStage0Area4_checked :
    bittt_node_rmmppppmmmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppStage0Input bittt_node_rmmppppmmmmpppStage0Facts5 bittt_node_rmmppppmmmmpppStage0Records (48,5) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppStage0Area_checked :
    bittt_node_rmmppppmmmmpppStage0.area.check .bittt bittt_node_rmmppppmmmmpppStage0Input bittt_node_rmmppppmmmmpppStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 5)] bittt_node_rmmppppmmmmpppStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmmmpppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppStage0Area0_checked, bittt_node_rmmppppmmmmpppStage0Area1_checked, bittt_node_rmmppppmmmmpppStage0Area2_checked, bittt_node_rmmppppmmmmpppStage0Area3_checked, bittt_node_rmmppppmmmmpppStage0Area4_checked]

theorem bittt_node_rmmppppmmmmpppStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmpppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppStage0Input bittt_node_rmmppppmmmmpppStage0Facts5 bittt_node_rmmppppmmmmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmpppStage0.coordinate.factors (8,7)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppStage0Input bittt_node_rmmppppmmmmpppStage0Facts5 bittt_node_rmmppppmmmmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppStage0Factors_checked : bittt_node_rmmppppmmmmpppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppStage0Input bittt_node_rmmppppmmmmpppStage0Facts5 bittt_node_rmmppppmmmmpppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppStage0Factors0_checked, bittt_node_rmmppppmmmmpppStage0Factors1_checked]

def bittt_node_rmmppppmmmmpppStage0CutData1 : List Cut := (bittt_node_rmmppppmmmmpppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmpppStage0CutBox1 : Box := [((mkRat (32883) 100000), 1), ((mkRat (14269) 50000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54893) 500000), (mkRat (309101) 500000)), ((mkRat (180511) 1000000), (mkRat (398607) 500000)), ((mkRat (298209) 1000000), (mkRat (907) 1000)), ((mkRat (12913) 62500), (mkRat (823453) 1000000)), ((mkRat (183083) 250000), 1), ((mkRat (431457) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (68301) 200000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmpppStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppStage0Input bittt_node_rmmppppmmmmpppStage0CutData1 = some bittt_node_rmmppppmmmmpppStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppStage0CutData2 : List Cut := (bittt_node_rmmppppmmmmpppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmpppStage0CutBox2 : Box := [((mkRat (332461) 1000000), 1), ((mkRat (14269) 50000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54893) 500000), (mkRat (309101) 500000)), ((mkRat (180511) 1000000), (mkRat (398607) 500000)), ((mkRat (82207) 250000), (mkRat (907) 1000)), ((mkRat (12913) 62500), (mkRat (330877) 500000)), ((mkRat (183083) 250000), 1), ((mkRat (431457) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (7029) 10000), 1), ((mkRat (34153) 100000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmpppStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppStage0CutBox1 bittt_node_rmmppppmmmmpppStage0CutData2 = some bittt_node_rmmppppmmmmpppStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppStage0CutData3 : List Cut := (bittt_node_rmmppppmmmmpppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmpppStage0CutBox3 : Box := [((mkRat (332461) 1000000), 1), ((mkRat (14269) 50000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54893) 500000), (mkRat (309101) 500000)), ((mkRat (192901) 1000000), (mkRat (398607) 500000)), ((mkRat (82207) 250000), (mkRat (907) 1000)), ((mkRat (41581) 200000), (mkRat (330877) 500000)), ((mkRat (5873) 8000), 1), ((mkRat (431457) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (7029) 10000), 1), ((mkRat (34153) 100000), (mkRat (213657) 250000)), ((mkRat (105673) 250000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmpppStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppStage0CutBox2 bittt_node_rmmppppmmmmpppStage0CutData3 = some bittt_node_rmmppppmmmmpppStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppStage0CutData4 : List Cut := (bittt_node_rmmppppmmmmpppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmmpppStage0CutBox4 : Box := [((mkRat (332461) 1000000), 1), ((mkRat (14269) 50000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (110939) 1000000), (mkRat (309101) 500000)), ((mkRat (193819) 1000000), (mkRat (398607) 500000)), ((mkRat (328949) 1000000), (mkRat (907) 1000)), ((mkRat (41581) 200000), (mkRat (330869) 500000)), ((mkRat (5873) 8000), 1), ((mkRat (431457) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (7029) 10000), 1), ((mkRat (170859) 500000), (mkRat (213657) 250000)), ((mkRat (105673) 250000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmpppStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppStage0CutBox3 bittt_node_rmmppppmmmmpppStage0CutData4 = some bittt_node_rmmppppmmmmpppStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppStage0CutData5 : List Cut := (bittt_node_rmmppppmmmmpppStage0.coordinate.updates.drop 20).take 2
def bittt_node_rmmppppmmmmpppStage0CutBox5 : Box := [((mkRat (332461) 1000000), 1), ((mkRat (14269) 50000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (110939) 1000000), (mkRat (309101) 500000)), ((mkRat (193819) 1000000), (mkRat (796061) 1000000)), ((mkRat (328949) 1000000), (mkRat (907) 1000)), ((mkRat (41581) 200000), (mkRat (330869) 500000)), ((mkRat (5873) 8000), 1), ((mkRat (431457) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (7029) 10000), 1), ((mkRat (170859) 500000), (mkRat (213657) 250000)), ((mkRat (423299) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmpppStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppStage0CutBox4 bittt_node_rmmppppmmmmpppStage0CutData5 = some bittt_node_rmmppppmmmmpppStage0CutBox5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppStage0Input bittt_node_rmmppppmmmmpppStage0.coordinate.updates = some bittt_node_rmmppppmmmmpppStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmpppStage0CutData1 ++ (bittt_node_rmmppppmmmmpppStage0CutData2 ++ (bittt_node_rmmppppmmmmpppStage0CutData3 ++ (bittt_node_rmmppppmmmmpppStage0CutData4 ++ (bittt_node_rmmppppmmmmpppStage0CutData5))))
  have hUpdates : chunks = bittt_node_rmmppppmmmmpppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmpppStage0CutBox5 = bittt_node_rmmppppmmmmpppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppStage0Input updates = some bittt_node_rmmppppmmmmpppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmpppStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppStage0Cut4_checked (bittt_node_rmmppppmmmmpppStage0Cut5_checked))))))

theorem bittt_node_rmmppppmmmmpppStage0Coordinate_checked :
    bittt_node_rmmppppmmmmpppStage0.coordinate.check .bittt bittt_node_rmmppppmmmmpppStage0Input bittt_node_rmmppppmmmmpppStage0Facts5 bittt_node_rmmppppmmmmpppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmpppStage0Factors_checked bittt_node_rmmppppmmmmpppStage0Cuts_checked

theorem bittt_node_rmmppppmmmmpppStage0_checked : bittt_node_rmmppppmmmmpppStage0.check .bittt bittt_node_rmmppppmmmmpppStage0Input (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmpppStage0Signs_checked bittt_node_rmmppppmmmmpppStage0Area_checked (bittt_node_rmmppppmmmmpppStage0Records_eq ▸ bittt_node_rmmppppmmmmpppStage0Coordinate_checked)

def bittt_node_rmmppppmmmmpppStage1Input : Box := [((mkRat (332461) 1000000), 1), ((mkRat (14269) 50000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (110939) 1000000), (mkRat (309101) 500000)), ((mkRat (193819) 1000000), (mkRat (796061) 1000000)), ((mkRat (328949) 1000000), (mkRat (907) 1000)), ((mkRat (41581) 200000), (mkRat (330869) 500000)), ((mkRat (5873) 8000), 1), ((mkRat (431457) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (7029) 10000), 1), ((mkRat (170859) 500000), (mkRat (213657) 250000)), ((mkRat (423299) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmmppppmmmmpppStage1Facts0 : List SFact := (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))

def bittt_node_rmmppppmmmmpppStage1SignData1 : List SignStep := (bittt_node_rmmppppmmmmpppStage1.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppStage1Facts1 : List SFact := bittt_node_rmmppppmmmmpppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppStage1Facts0
theorem bittt_node_rmmppppmmmmpppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppStage1Input bittt_node_rmmppppmmmmpppStage1Facts0 bittt_node_rmmppppmmmmpppStage1SignData1 = some bittt_node_rmmppppmmmmpppStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppStage1SignData2 : List SignStep := (bittt_node_rmmppppmmmmpppStage1.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppStage1Facts2 : List SFact := bittt_node_rmmppppmmmmpppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppStage1Facts1
theorem bittt_node_rmmppppmmmmpppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppStage1Input bittt_node_rmmppppmmmmpppStage1Facts1 bittt_node_rmmppppmmmmpppStage1SignData2 = some bittt_node_rmmppppmmmmpppStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppStage1SignData3 : List SignStep := (bittt_node_rmmppppmmmmpppStage1.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppStage1Facts3 : List SFact := bittt_node_rmmppppmmmmpppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppStage1Facts2
theorem bittt_node_rmmppppmmmmpppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppStage1Input bittt_node_rmmppppmmmmpppStage1Facts2 bittt_node_rmmppppmmmmpppStage1SignData3 = some bittt_node_rmmppppmmmmpppStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppStage1SignData4 : List SignStep := (bittt_node_rmmppppmmmmpppStage1.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppStage1Facts4 : List SFact := bittt_node_rmmppppmmmmpppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppStage1Facts3
theorem bittt_node_rmmppppmmmmpppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppStage1Input bittt_node_rmmppppmmmmpppStage1Facts3 bittt_node_rmmppppmmmmpppStage1SignData4 = some bittt_node_rmmppppmmmmpppStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppStage1SignData5 : List SignStep := (bittt_node_rmmppppmmmmpppStage1.signs.drop 32).take 1
def bittt_node_rmmppppmmmmpppStage1Facts5 : List SFact := bittt_node_rmmppppmmmmpppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppStage1Facts4
theorem bittt_node_rmmppppmmmmpppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppStage1Input bittt_node_rmmppppmmmmpppStage1Facts4 bittt_node_rmmppppmmmmpppStage1SignData5 = some bittt_node_rmmppppmmmmpppStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppStage1Input bittt_node_rmmppppmmmmpppStage1Facts0 bittt_node_rmmppppmmmmpppStage1.signs = some bittt_node_rmmppppmmmmpppStage1Facts5 := by
  let chunks := bittt_node_rmmppppmmmmpppStage1SignData1 ++ (bittt_node_rmmppppmmmmpppStage1SignData2 ++ (bittt_node_rmmppppmmmmpppStage1SignData3 ++ (bittt_node_rmmppppmmmmpppStage1SignData4 ++ (bittt_node_rmmppppmmmmpppStage1SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppStage1Input bittt_node_rmmppppmmmmpppStage1Facts0 steps = some bittt_node_rmmppppmmmmpppStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppStage1Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppStage1Signs4_checked (bittt_node_rmmppppmmmmpppStage1Signs5_checked)))))

theorem bittt_node_rmmppppmmmmpppStage1Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppStage1Input bittt_node_rmmppppmmmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppStage1Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppStage1Input bittt_node_rmmppppmmmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppStage1Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppStage1Input bittt_node_rmmppppmmmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppStage1Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppStage1Input bittt_node_rmmppppmmmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppStage1Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppStage1Input bittt_node_rmmppppmmmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppStage1Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppStage1.area.seeds (40,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppStage1Input bittt_node_rmmppppmmmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppStage1Seeds_checked : bittt_node_rmmppppmmmmpppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppStage1Input bittt_node_rmmppppmmmmpppStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppStage1Seeds0_checked, bittt_node_rmmppppmmmmpppStage1Seeds1_checked, bittt_node_rmmppppmmmmpppStage1Seeds2_checked, bittt_node_rmmppppmmmmpppStage1Seeds3_checked, bittt_node_rmmppppmmmmpppStage1Seeds4_checked, bittt_node_rmmppppmmmmpppStage1Seeds5_checked]

def bittt_node_rmmppppmmmmpppStage1Records : Array Endpoint := #[⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨38, true, ((mkRat (39443452327) 113375000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨16, false, ((mkRat (907) 1000))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (6511091) 8000000))⟩,
    ⟨47, false, ((mkRat (959874499) 1000000000))⟩,
    ⟨48, false, ((mkRat (8167843) 10000000))⟩,
    ⟨345, false, ((mkRat (676740841313) 907000000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨49, false, ((mkRat (6191) 8000))⟩,
    ⟨35, true, ((mkRat (67517) 500000))⟩,
    ⟨57, true, ((mkRat (94577) 1000000))⟩,
    ⟨234, true, ((mkRat (63821) 500000))⟩,
    ⟨36, true, ((mkRat (15161) 125000))⟩,
    ⟨458, true, ((mkRat (104693) 1000000))⟩,
    ⟨456, true, ((mkRat (30497) 250000))⟩,
    ⟨135, true, ((mkRat (98459) 1000000))⟩,
    ⟨39, true, ((mkRat (38411) 125000))⟩,
    ⟨46, true, ((mkRat (76997) 250000))⟩,
    ⟨48, true, ((mkRat (290693) 1000000))⟩,
    ⟨345, true, ((mkRat (76997) 250000))⟩,
    ⟨458, true, ((mkRat (64881) 500000))⟩,
    ⟨459, true, ((mkRat (112071) 1000000))⟩,
    ⟨16, false, ((mkRat (416539) 500000))⟩,
    ⟨345, false, ((mkRat (91729) 125000))⟩,
    ⟨35, true, ((mkRat (137641) 1000000))⟩,
    ⟨567, true, ((mkRat (14419) 125000))⟩,
    ⟨36, true, ((mkRat (30913) 250000))⟩,
    ⟨39, true, ((mkRat (77413) 250000))⟩,
    ⟨49, true, ((mkRat (298071) 1000000))⟩,
    ⟨357, true, ((mkRat (37669) 125000))⟩,
    ⟨35, true, ((mkRat (5517) 40000))⟩,
    ⟨36, true, ((mkRat (15461) 125000))⟩,
    ⟨245, true, ((mkRat (19883) 200000))⟩,
    ⟨456, true, ((mkRat (1253) 10000))⟩,
    ⟨24, true, ((mkRat (57083) 200000))⟩,
    ⟨46, false, ((mkRat (774663) 1000000))⟩,
    ⟨46, true, ((mkRat (3113) 10000))⟩,
    ⟨345, true, ((mkRat (3113) 10000))⟩,
    ⟨459, true, ((mkRat (28973) 250000))⟩,
    ⟨16, false, ((mkRat (831631) 1000000))⟩,
    ⟨49, true, ((mkRat (75473) 250000))⟩,
    ⟨456, true, ((mkRat (125679) 1000000))⟩,
    ⟨157, true, ((mkRat (5119) 40000))⟩,
    ⟨345, true, ((mkRat (311679) 1000000))⟩,
    ⟨459, true, ((mkRat (2909) 25000))⟩,
    ⟨159, true, ((mkRat (98253) 1000000))⟩,
    ⟨19, true, ((mkRat (284253) 1000000))⟩,
    ⟨49, true, ((mkRat (7559) 25000))⟩,
    ⟨456, true, ((mkRat (62861) 500000))⟩,
    ⟨345, true, ((mkRat (155861) 500000))⟩,
    ⟨459, true, ((mkRat (29103) 250000))⟩,
    ⟨49, true, ((mkRat (75603) 250000))⟩,
    ⟨456, true, ((mkRat (125727) 1000000))⟩,
    ⟨46, true, ((mkRat (311727) 1000000))⟩,
    ⟨459, true, ((mkRat (58209) 500000))⟩,
    ⟨49, true, ((mkRat (151209) 500000))⟩]
theorem bittt_node_rmmppppmmmmpppStage1Records_eq : bittt_node_rmmppppmmmmpppStage1Records = bittt_node_rmmppppmmmmpppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppStage1Area0_checked :
    bittt_node_rmmppppmmmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppStage1Input bittt_node_rmmppppmmmmpppStage1Facts5 bittt_node_rmmppppmmmmpppStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppStage1Area1_checked :
    bittt_node_rmmppppmmmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppStage1Input bittt_node_rmmppppmmmmpppStage1Facts5 bittt_node_rmmppppmmmmpppStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppStage1Area2_checked :
    bittt_node_rmmppppmmmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppStage1Input bittt_node_rmmppppmmmmpppStage1Facts5 bittt_node_rmmppppmmmmpppStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppStage1Area3_checked :
    bittt_node_rmmppppmmmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppStage1Input bittt_node_rmmppppmmmmpppStage1Facts5 bittt_node_rmmppppmmmmpppStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppStage1Area_checked :
    bittt_node_rmmppppmmmmpppStage1.area.check .bittt bittt_node_rmmppppmmmmpppStage1Input bittt_node_rmmppppmmmmpppStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12)] bittt_node_rmmppppmmmmpppStage1Records_eq (by decide +kernel) bittt_node_rmmppppmmmmpppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppStage1Area0_checked, bittt_node_rmmppppmmmmpppStage1Area1_checked, bittt_node_rmmppppmmmmpppStage1Area2_checked, bittt_node_rmmppppmmmmpppStage1Area3_checked]

theorem bittt_node_rmmppppmmmmpppStage1Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmpppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppStage1Input bittt_node_rmmppppmmmmpppStage1Facts5 bittt_node_rmmppppmmmmpppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppStage1Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmpppStage1.coordinate.factors (8,5)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppStage1Input bittt_node_rmmppppmmmmpppStage1Facts5 bittt_node_rmmppppmmmmpppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppStage1Factors_checked : bittt_node_rmmppppmmmmpppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppStage1Input bittt_node_rmmppppmmmmpppStage1Facts5 bittt_node_rmmppppmmmmpppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppStage1Factors0_checked, bittt_node_rmmppppmmmmpppStage1Factors1_checked]

def bittt_node_rmmppppmmmmpppStage1CutData1 : List Cut := (bittt_node_rmmppppmmmmpppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmpppStage1CutBox1 : Box := [((mkRat (83151) 250000), 1), ((mkRat (57083) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (110939) 1000000), (mkRat (77267) 125000)), ((mkRat (193819) 1000000), (mkRat (796061) 1000000)), ((mkRat (328949) 1000000), (mkRat (907) 1000)), ((mkRat (41581) 200000), (mkRat (330869) 500000)), ((mkRat (5873) 8000), 1), ((mkRat (86391) 200000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (7029) 10000), 1), ((mkRat (170859) 500000), (mkRat (854549) 1000000)), ((mkRat (423299) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmpppStage1Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppStage1Input bittt_node_rmmppppmmmmpppStage1CutData1 = some bittt_node_rmmppppmmmmpppStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppStage1CutData2 : List Cut := (bittt_node_rmmppppmmmmpppStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmpppStage1CutBox2 : Box := [((mkRat (83151) 250000), 1), ((mkRat (57083) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (4441) 40000), (mkRat (77267) 125000)), ((mkRat (6059) 31250), (mkRat (796061) 1000000)), ((mkRat (82771) 250000), (mkRat (907) 1000)), ((mkRat (4163) 20000), (mkRat (330869) 500000)), ((mkRat (5873) 8000), 1), ((mkRat (86391) 200000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (7029) 10000), 1), ((mkRat (42723) 125000), (mkRat (854549) 1000000)), ((mkRat (423299) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmpppStage1Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppStage1CutBox1 bittt_node_rmmppppmmmmpppStage1CutData2 = some bittt_node_rmmppppmmmmpppStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppStage1CutData3 : List Cut := (bittt_node_rmmppppmmmmpppStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmpppStage1CutBox3 : Box := [((mkRat (83151) 250000), 1), ((mkRat (57083) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (4441) 40000), (mkRat (77267) 125000)), ((mkRat (6059) 31250), (mkRat (31839) 40000)), ((mkRat (82771) 250000), (mkRat (907) 1000)), ((mkRat (4163) 20000), (mkRat (33073) 50000)), ((mkRat (734171) 1000000), 1), ((mkRat (107997) 250000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (7029) 10000), 1), ((mkRat (42723) 125000), (mkRat (854549) 1000000)), ((mkRat (423351) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmpppStage1Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppStage1CutBox2 bittt_node_rmmppppmmmmpppStage1CutData3 = some bittt_node_rmmppppmmmmpppStage1CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppStage1CutData4 : List Cut := (bittt_node_rmmppppmmmmpppStage1.coordinate.updates.drop 15).take 2
def bittt_node_rmmppppmmmmpppStage1CutBox4 : Box := [((mkRat (66527) 200000), 1), ((mkRat (57083) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (4441) 40000), (mkRat (77267) 125000)), ((mkRat (6059) 31250), (mkRat (31839) 40000)), ((mkRat (82771) 250000), (mkRat (907) 1000)), ((mkRat (208169) 1000000), (mkRat (33073) 50000)), ((mkRat (734171) 1000000), 1), ((mkRat (107997) 250000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (7029) 10000), 1), ((mkRat (42723) 125000), (mkRat (854549) 1000000)), ((mkRat (423351) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmpppStage1Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppStage1CutBox3 bittt_node_rmmppppmmmmpppStage1CutData4 = some bittt_node_rmmppppmmmmpppStage1CutBox4 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppStage1Input bittt_node_rmmppppmmmmpppStage1.coordinate.updates = some bittt_node_rmmppppmmmmpppStage1.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmpppStage1CutData1 ++ (bittt_node_rmmppppmmmmpppStage1CutData2 ++ (bittt_node_rmmppppmmmmpppStage1CutData3 ++ (bittt_node_rmmppppmmmmpppStage1CutData4)))
  have hUpdates : chunks = bittt_node_rmmppppmmmmpppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmpppStage1CutBox4 = bittt_node_rmmppppmmmmpppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppStage1Input updates = some bittt_node_rmmppppmmmmpppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmpppStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppStage1Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppStage1Cut3_checked (bittt_node_rmmppppmmmmpppStage1Cut4_checked)))))

theorem bittt_node_rmmppppmmmmpppStage1Coordinate_checked :
    bittt_node_rmmppppmmmmpppStage1.coordinate.check .bittt bittt_node_rmmppppmmmmpppStage1Input bittt_node_rmmppppmmmmpppStage1Facts5 bittt_node_rmmppppmmmmpppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmpppStage1Factors_checked bittt_node_rmmppppmmmmpppStage1Cuts_checked

theorem bittt_node_rmmppppmmmmpppStage1_checked : bittt_node_rmmppppmmmmpppStage1.check .bittt bittt_node_rmmppppmmmmpppStage1Input (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmpppStage1Signs_checked bittt_node_rmmppppmmmmpppStage1Area_checked (bittt_node_rmmppppmmmmpppStage1Records_eq ▸ bittt_node_rmmppppmmmmpppStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
