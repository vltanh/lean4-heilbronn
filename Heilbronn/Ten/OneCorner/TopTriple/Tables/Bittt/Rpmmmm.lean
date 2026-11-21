module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmmmm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmmmmStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (16795979453) 226750000000)),
    .box (0, 4, 9) false ((mkRat (3360340687) 45350000000)),
    .support ⟨(0, 1, 5), [], 3, ((1, 3, 5), false)⟩ 2 3 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 5), [], 3, ((3, 4, 5), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 4, 5), [], 0, ((0, 4, 5), false)⟩ 0 2 true,
    .support ⟨(3, 5, 7), [], 0, ((0, 5, 7), true)⟩ 0 2 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨0, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 2, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(0, 2, 3), [5], 6, ((0, 3, 6), true)⟩ true ((mkRat (91249) 226750)),
    .plucker ⟨2, 0, 4, 6, 7⟩ ((2, 6, 7), false),
    .plucker ⟨2, 0, 4, 6, 8⟩ ((2, 6, 8), false),
    .plucker ⟨2, 0, 4, 6, 9⟩ ((2, 6, 9), false),
    .plucker ⟨5, 0, 4, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨5, 0, 4, 6, 8⟩ ((5, 6, 8), false),
    .plucker ⟨5, 0, 4, 6, 9⟩ ((5, 6, 9), false)],
   ⟨[(.cost (0, 1, 2) false [5], ((mkRat (279) 1000))),
    (.floor (0, 1, 3) false, ((mkRat (279) 1000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (1, 4, 5) false .box, ((mkRat (300101057) 453500000))),
    (.cap (4, 5, 8) true .box, ((mkRat (357881339) 500000000)))], #[⟨.relation (.fan (0, 2, 3) 5), [30, 15, 7], ⟨areaIndex (0, 2, 5), false, ((mkRat (108211) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 1, 7, 0, 30], ⟨areaIndex (0, 1, 5), true, ((mkRat (64477) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [4, 7, 5, 6, 30], ⟨areaIndex (0, 4, 5), true, ((mkRat (17703) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [16, 6, 18, 3, 33], ⟨areaIndex (2, 3, 4), true, ((mkRat (23573) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [9, 5, 37], ⟨areaIndex (0, 1, 2), true, ((mkRat (157477) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [30, 4, 32], ⟨areaIndex (2, 3, 4), false, ((mkRat (699773) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [4], ⟨areaIndex (0, 1, 3), true, ((mkRat (347) 500))⟩⟩,
    ⟨.relation (.anchorQuad true), [39], ⟨areaIndex (1, 2, 4), false, ((mkRat (101427) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [30, 15, 7, 5, 40, 42], ⟨areaIndex (0, 1, 5), true, ((mkRat (23317) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, false⟩, [30, 15, 7, 5, 31, 32], ⟨areaIndex (0, 4, 5), false, ((mkRat (766901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 3, 4, false⟩, [30, 15, 7, 5, 6, 39], ⟨areaIndex (3, 4, 5), true, ((mkRat (237257) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [9, 5, 44], ⟨areaIndex (0, 1, 2), true, ((mkRat (41917) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 42, 7, 47, 30], ⟨areaIndex (0, 1, 5), true, ((mkRat (128627) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [16, 6, 18, 3, 41], ⟨areaIndex (0, 3, 7), true, ((mkRat (44523) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 5, 8⟩), [19, 11, 46, 13, 35], ⟨areaIndex (1, 3, 4), true, ((mkRat (139579) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [38, 10, 24, 47, 8, 9, 43], ⟨areaIndex (0, 5, 6), true, ((mkRat (49641) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [50, 5, 6, 9, 2, 15, 29], ⟨areaIndex (2, 4, 5), true, ((mkRat (99569) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [9, 5, 48], ⟨areaIndex (0, 1, 2), true, ((mkRat (221627) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [30, 15, 7, 5, 53, 42], ⟨areaIndex (0, 1, 5), true, ((mkRat (13141) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [31, 52, 38, 5, 49, 16, 18], ⟨areaIndex (3, 5, 7), true, ((mkRat (123203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [45, 24, 51, 8, 4, 52], ⟨areaIndex (2, 4, 6), true, ((mkRat (96233) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [9, 5, 54], ⟨areaIndex (0, 1, 2), true, ((mkRat (22441) 50000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [56, 10, 12], ⟨areaIndex (1, 2, 4), true, ((mkRat (282233) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 42, 7, 57, 30], ⟨areaIndex (0, 1, 5), true, ((mkRat (264107) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [18, 42, 50, 49, 32], ⟨areaIndex (1, 3, 7), true, ((mkRat (113329) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [9, 5, 59], ⟨areaIndex (0, 1, 2), true, ((mkRat (450107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [30, 15, 7, 5, 61, 42], ⟨areaIndex (0, 1, 5), true, ((mkRat (66101) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 7, false⟩, [34, 24, 14, 12, 60, 18, 55], ⟨areaIndex (3, 6, 7), true, ((mkRat (159637) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [9, 5, 62], ⟨areaIndex (0, 1, 2), true, ((mkRat (112601) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 42, 7, 64, 30], ⟨areaIndex (0, 1, 5), true, ((mkRat (264473) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [9, 5, 65], ⟨areaIndex (0, 1, 2), true, ((mkRat (450473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [30, 15, 7, 5, 66, 42], ⟨areaIndex (0, 1, 5), true, ((mkRat (264489) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [9, 5, 67], ⟨areaIndex (0, 1, 2), true, ((mkRat (450489) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 42, 7, 68, 30], ⟨areaIndex (0, 1, 5), true, ((mkRat (66123) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [38, 10, 24, 68, 8, 9, 43], ⟨areaIndex (0, 5, 6), true, ((mkRat (12859) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [9, 5, 69], ⟨areaIndex (0, 1, 2), true, ((mkRat (112623) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [17, 5, 70], ⟨areaIndex (0, 2, 6), true, ((mkRat (36109) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [30, 15, 7, 5, 71, 42], ⟨areaIndex (0, 1, 5), true, ((mkRat (264493) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [9, 5, 73], ⟨areaIndex (0, 1, 2), true, ((mkRat (450493) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-279) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 4 (0, 2, 4) true, [((mkRat (-347) 500), []), (1, [1])]⟩,
    ⟨.endpoint 74 (0, 1, 2) false, [((mkRat (-450493) 1000000), []), (1, [0, 1])]⟩,
    ⟨.endpoint 42 (0, 1, 3) false, [((mkRat (-347) 500), []), (1, [0])]⟩,
    ⟨.endpoint 21 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 18 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 19 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 26 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 73 (0, 1, 5) false, [((mkRat (-264493) 1000000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 9 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 36 (0, 2, 5) true, [((mkRat (108211) 500000), []), (-1, [1, 5])]⟩,
    ⟨.endpoint 15 (2, 3, 5) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 72 (0, 2, 6) true, [((mkRat (-36109) 125000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 63 (3, 6, 7) false, [((mkRat (-159637) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 22 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 28 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 20 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 27 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 23 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 24 (4, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [3, 7]), (1, [4]), (-1, [4, 7]), (1, [5, 6]), (-1, [6])]⟩,
    ⟨.endpoint 7 (0, 3, 5) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 8 (0, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 58 (1, 2, 4) true, [((mkRat (-282233) 1000000), []), (-1, [0, 1]), (1, [0, 3]), (1, [1])]⟩,
    ⟨.endpoint 13 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 11 (1, 4, 5) false, [((mkRat (-279) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 25 (4, 6, 8) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 5 (0, 2, 5) true, [((mkRat (-93) 1000), []), (1, [1, 5])]⟩,
    ⟨.endpoint 17 (2, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [1, 5]), (1, [1, 7]), (-1, [4, 7]), (1, [5, 6])]⟩,
    ⟨.relation (.quad (1, 5, 2, 4) [6] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (1, [1]), (-1, [1, 5])]⟩,
    ⟨.relation (.contact 0), [(1, [0]), (-1, [1])]⟩],
    [⟨0, 1, true, ((mkRat (693303) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (279) 1000))⟩,
    ⟨1, 1, true, ((mkRat (347) 500))⟩,
    ⟨2, 0, true, ((mkRat (450493) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (347) 500))⟩,
    ⟨4, 9, true, ((mkRat (108539) 250000))⟩,
    ⟨4, 10, false, ((mkRat (845813) 1000000))⟩,
    ⟨5, 8, true, ((mkRat (314101) 500000))⟩,
    ⟨5, 9, true, ((mkRat (586607) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (239981) 500000))⟩,
    ⟨6, 11, true, ((mkRat (28367) 40000))⟩,
    ⟨7, 9, false, ((mkRat (54779) 62500))⟩,
    ⟨8, 4, true, ((mkRat (264493) 1000000))⟩,
    ⟨9, 5, false, ((mkRat (642507) 1000000))⟩,
    ⟨10, 5, false, ((mkRat (38981) 125000))⟩,
    ⟨11, 4, false, ((mkRat (768899) 1000000))⟩,
    ⟨12, 7, true, ((mkRat (36109) 125000))⟩,
    ⟨13, 6, false, ((mkRat (376151) 500000))⟩,
    ⟨14, 12, false, ((mkRat (445901) 500000))⟩,
    ⟨15, 13, false, ((mkRat (54779) 62500))⟩,
    ⟨16, 12, true, ((mkRat (23587) 62500))⟩,
    ⟨16, 13, true, ((mkRat (93509) 200000))⟩,
    ⟨17, 13, false, ((mkRat (861687) 1000000))⟩,
    ⟨18, 12, false, ((mkRat (207673) 250000))⟩,
    ⟨19, 6, false, ((mkRat (328161) 500000))⟩,
    ⟨20, 4, true, ((mkRat (231101) 500000))⟩,
    ⟨20, 5, false, ((mkRat (108211) 500000))⟩,
    ⟨21, 6, true, ((mkRat (23973) 200000))⟩,
    ⟨22, 3, false, ((mkRat (248261) 1000000))⟩,
    ⟨23, 8, true, ((mkRat (185541) 250000))⟩,
    ⟨23, 11, true, ((mkRat (795039) 1000000))⟩,
    ⟨24, 0, false, ((mkRat (954809) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (844343) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (438111) 500000))⟩,
    ⟨25, 0, false, ((mkRat (185869) 200000))⟩,
    ⟨26, 0, false, ((mkRat (896613) 1000000))⟩,
    ⟨27, 7, false, ((mkRat (88813) 100000))⟩,
    ⟨16, 12, true, ((mkRat (395981) 1000000))⟩,
    ⟨16, 13, true, ((mkRat (516123) 1000000))⟩,
    ⟨17, 13, false, ((mkRat (856117) 1000000))⟩,
    ⟨18, 12, false, ((mkRat (40991) 50000))⟩,
    ⟨19, 6, false, ((mkRat (24083) 40000))⟩,
    ⟨28, 1, false, ((mkRat (896613) 1000000))⟩,
    ⟨23, 8, true, ((mkRat (185617) 250000))⟩,
    ⟨23, 11, true, ((mkRat (795281) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (311171) 1000000))⟩,
    ⟨29, 3, true, ((mkRat (103723) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (417707) 500000))⟩,
    ⟨5, 9, true, ((mkRat (311229) 500000))⟩,
    ⟨6, 10, true, ((mkRat (254379) 500000))⟩,
    ⟨7, 9, false, ((mkRat (436449) 500000))⟩,
    ⟨9, 4, false, ((mkRat (69989) 100000))⟩,
    ⟨30, 5, true, ((mkRat (103723) 1000000))⟩,
    ⟨26, 0, false, ((mkRat (874921) 1000000))⟩,
    ⟨26, 3, true, ((mkRat (21967) 200000))⟩,
    ⟨12, 7, true, ((mkRat (322181) 1000000))⟩,
    ⟨27, 7, false, ((mkRat (110797) 125000))⟩,
    ⟨16, 12, true, ((mkRat (6731) 15625))⟩,
    ⟨16, 13, true, ((mkRat (555073) 1000000))⟩,
    ⟨17, 13, false, ((mkRat (849699) 1000000))⟩,
    ⟨18, 12, false, ((mkRat (100839) 125000))⟩,
    ⟨19, 6, false, ((mkRat (65031) 125000))⟩,
    ⟨20, 4, true, ((mkRat (30553) 62500))⟩,
    ⟨20, 5, false, ((mkRat (188651) 1000000))⟩,
    ⟨21, 6, true, ((mkRat (64193) 500000))⟩,
    ⟨31, 7, true, ((mkRat (10119) 31250))⟩,
    ⟨28, 1, false, ((mkRat (874921) 1000000))⟩,
    ⟨22, 2, false, ((mkRat (4889) 12500))⟩,
    ⟨22, 3, false, ((mkRat (6661) 31250))⟩,
    ⟨32, 1, true, ((mkRat (178609) 250000))⟩,
    ⟨32, 4, false, ((mkRat (696109) 1000000))⟩,
    ⟨23, 8, true, ((mkRat (158407) 200000))⟩,
    ⟨23, 11, true, ((mkRat (26221) 31250))⟩,
    ⟨33, 0, true, ((mkRat (178609) 250000))⟩],
    [((mkRat (178609) 250000), (mkRat (874921) 1000000)), ((mkRat (178609) 250000), (mkRat (874921) 1000000)), ((mkRat (311171) 1000000), (mkRat (4889) 12500)), ((mkRat (21967) 200000), (mkRat (6661) 31250)), ((mkRat (30553) 62500), (mkRat (696109) 1000000)), ((mkRat (103723) 1000000), (mkRat (188651) 1000000)), ((mkRat (64193) 500000), (mkRat (65031) 125000)), ((mkRat (10119) 31250), (mkRat (110797) 125000)), ((mkRat (158407) 200000), 1), ((mkRat (311229) 500000), (mkRat (436449) 500000)), ((mkRat (254379) 500000), (mkRat (417707) 500000)), ((mkRat (26221) 31250), 1), ((mkRat (6731) 15625), (mkRat (100839) 125000)), ((mkRat (555073) 1000000), (mkRat (849699) 1000000))]⟩⟩

def bittt_node_rpmmmmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-188013441) 1562500000)),
    .box (0, 3, 9) true ((mkRat (-748599383) 3125000000)),
    .box (0, 4, 5) false ((mkRat (-14019895689) 31250000000)),
    .box (0, 4, 9) false ((mkRat (-7802154961) 31250000000)),
    .box (0, 5, 7) true ((mkRat (-3613635887) 31250000000)),
    .box (0, 5, 8) true ((mkRat (-126288491271) 500000000000)),
    .box (0, 5, 9) true ((mkRat (-14894912549) 125000000000)),
    .box (1, 2, 9) true ((mkRat (-12132529507) 125000000000)),
    .box (1, 3, 5) false ((mkRat (-49013720823) 200000000000)),
    .box (1, 5, 7) true ((mkRat (-352413408873) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-324190541119) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (-9123133031) 125000000000)),
    .box (1, 8, 9) false ((mkRat (29654704629) 500000000000)),
    .box (2, 4, 9) false ((mkRat (76806895863) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-19456588843) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (11711843917) 500000000000)),
    .box (2, 5, 9) false ((mkRat (43338410581) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (-18250131387) 125000000000)),
    .box (2, 6, 8) false ((mkRat (3370238979) 125000000000)),
    .box (2, 7, 9) true ((mkRat (37474426121) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-305733550599) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-84726072033) 500000000000)),
    .box (3, 5, 9) false ((mkRat (-17791733839) 200000000000)),
    .box (3, 6, 8) false ((mkRat (14651647029) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-287339591473) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (38305103571) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (38716926023) 500000000000)),
    .box (5, 6, 7) false ((mkRat (-19492489559) 1000000000000)),
    .box (5, 6, 8) false ((mkRat (475224109) 20000000000)),
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 2, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨5, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .capacity ⟨(1, 4, 8), [], 6, ((1, 6, 8), true)⟩ false ((mkRat (56218692109) 250000000000)),
    .capacity ⟨(1, 4, 9), [], 6, ((1, 6, 9), true)⟩ false ((mkRat (1032564249) 3906250000)),
    .plucker ⟨2, 0, 4, 6, 9⟩ ((2, 6, 9), false),
    .capacity ⟨(1, 3, 8), [9], 6, ((1, 3, 6), false)⟩ true ((mkRat (62245722671) 100000000000)),
    .plucker ⟨1, 0, 3, 6, 7⟩ ((1, 6, 7), true)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (178609) 250000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (5457040777) 15625000000))),
    (.floor (0, 2, 4) true, ((mkRat (178609) 250000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (358059371) 390625000))),
    (.cost (0, 3, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 4, 5) false, ((mkRat (14019895689) 31250000000))),
    (.floor (1, 2, 3) true, ((mkRat (72322196587) 200000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (331002321499) 1000000000000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (765486756241) 1000000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (874921) 1000000))),
    (.cap (0, 1, 4) false .box, ((mkRat (5827848781) 31250000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (4277488769) 12500000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (874921) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (193164506643) 200000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (136943316859) 200000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (132319037191) 250000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (100532350679) 250000000000))),
    (.cap (1, 4, 5) false .box, ((mkRat (82239591963) 250000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (113412196053) 200000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [9, 4, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (2141) 4000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [19, 9, 4], ⟨areaIndex (0, 1, 5), false, ((mkRat (579487) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 3) 5), [22, 16, 4], ⟨areaIndex (0, 3, 5), false, ((mkRat (781) 5000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [26, 10, 11], ⟨areaIndex (2, 3, 6), false, ((mkRat (343277) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 5) 6), [28, 18, 14], ⟨areaIndex (1, 4, 6), false, ((mkRat (142959) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 6⟩), [10, 0, 11, 30, 26], ⟨areaIndex (0, 1, 6), true, ((mkRat (3431) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 5⟩), [15, 6, 16, 5, 22], ⟨areaIndex (3, 4, 5), true, ((mkRat (339071) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 5⟩), [12, 5, 29, 21, 25], ⟨areaIndex (1, 3, 4), true, ((mkRat (219051) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 4 5 6), [18, 0, 14, 5, 34, 32, 28], ⟨areaIndex (0, 3, 6), true, ((mkRat (196619) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 6), [11, 3, 10, 5, 33, 21, 26], ⟨areaIndex (0, 4, 6), true, ((mkRat (165643) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [7, 10, 18, 30, 39, 9, 27], ⟨areaIndex (0, 5, 6), true, ((mkRat (5317) 20000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [37, 4, 5, 9, 1, 16, 20], ⟨areaIndex (2, 4, 5), true, ((mkRat (130603) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 1 2 3 6), [8, 18, 11, 41, 10, 36, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (235013) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 1 2 5), [30, 18, 9, 39, 4, 13, 31], ⟨areaIndex (2, 4, 6), true, ((mkRat (127409) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [41, 23, 4], ⟨areaIndex (0, 4, 5), false, ((mkRat (325659) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [17, 4, 40], ⟨areaIndex (0, 2, 6), true, ((mkRat (9037) 20000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [18, 39, 40], ⟨areaIndex (0, 4, 5), true, ((mkRat (524493) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [18, 44, 40], ⟨areaIndex (0, 4, 6), false, ((mkRat (73117) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [42, 10, 11], ⟨areaIndex (1, 2, 3), true, ((mkRat (421013) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [43, 10, 13], ⟨areaIndex (1, 2, 4), true, ((mkRat (313409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 2, true⟩, [20, 11, 38, 35, 19, 22], ⟨areaIndex (0, 2, 6), false, ((mkRat (115577) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 0, 1, false⟩, [23, 43, 39, 45, 19, 21], ⟨areaIndex (0, 1, 6), false, ((mkRat (177497) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 4, false⟩, [23, 43, 39, 45, 5, 15], ⟨areaIndex (3, 4, 6), true, ((mkRat (196149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 0, 1, false⟩, [50, 17, 40, 4, 19, 51], ⟨areaIndex (0, 1, 5), false, ((mkRat (115247) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 0, 4, false⟩, [50, 17, 40, 4, 23, 47], ⟨areaIndex (0, 4, 5), false, ((mkRat (10006) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 1, 4, false⟩, [50, 17, 40, 4, 21, 27, 34], ⟨areaIndex (1, 4, 5), false, ((mkRat (162859) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 2, 4, false⟩, [50, 17, 40, 4, 3, 43], ⟨areaIndex (2, 4, 5), true, ((mkRat (135479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [50, 17, 40, 4, 5, 15, 52], ⟨areaIndex (3, 4, 5), true, ((mkRat (74827) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [54, 18, 40, 39, 3, 56], ⟨areaIndex (2, 4, 6), true, ((mkRat (138797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [54, 18, 40, 39, 5, 57], ⟨areaIndex (3, 4, 6), true, ((mkRat (57473) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 0, 2, true⟩, [26, 42, 11, 10, 19, 22], ⟨areaIndex (0, 2, 6), false, ((mkRat (278303) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 1, 4, true⟩, [26, 42, 11, 10, 49, 37], ⟨areaIndex (1, 4, 6), true, ((mkRat (93559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 1, false⟩, [55, 18, 14, 61, 21, 53], ⟨areaIndex (0, 1, 6), false, ((mkRat (150213) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 4, false⟩, [55, 18, 14, 61, 1, 54], ⟨areaIndex (0, 4, 6), false, ((mkRat (124071) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 1, 4, false⟩, [55, 18, 14, 61, 55], ⟨areaIndex (1, 4, 6), false, ((mkRat (69859) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [55, 18, 14, 61, 48, 15, 16], ⟨areaIndex (2, 3, 6), true, ((mkRat (25461) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [58, 45, 39], ⟨areaIndex (0, 2, 4), true, ((mkRat (75629) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [60, 17, 4], ⟨areaIndex (0, 5, 6), false, ((mkRat (185303) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [65, 10, 11], ⟨areaIndex (1, 2, 3), true, ((mkRat (44061) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 4, 6⟩), [17, 46, 18, 4, 67], ⟨areaIndex (2, 4, 5), true, ((mkRat (154953) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 5⟩), [17, 39, 18, 45, 67], ⟨areaIndex (2, 4, 6), true, ((mkRat (154953) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 6), [11, 66, 10, 5, 33, 21, 26], ⟨areaIndex (0, 4, 6), true, ((mkRat (172997) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [46, 10, 18, 30, 71, 9, 27], ⟨areaIndex (0, 5, 6), true, ((mkRat (142547) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [5, 10, 66, 11, 22, 64, 62], ⟨areaIndex (2, 3, 4), true, ((mkRat (14349) 40000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 5 6), [4, 59, 17, 5, 72, 73, 60], ⟨areaIndex (3, 4, 5), true, ((mkRat (75061) 200000))⟩⟩,
    ⟨.relation (.six 4 5 1 2 3 6), [68, 18, 11, 69, 10, 74, 55], ⟨areaIndex (2, 3, 6), true, ((mkRat (55441) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [70, 45, 71], ⟨areaIndex (0, 2, 4), true, ((mkRat (3899) 5000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [70, 23, 71], ⟨areaIndex (0, 2, 6), false, ((mkRat (546971) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [17, 4, 72], ⟨areaIndex (0, 2, 6), true, ((mkRat (235547) 500000))⟩⟩,
    ⟨.relation (.contact 0), [76], ⟨areaIndex (0, 1, 3), true, ((mkRat (3899) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 0, 4, false⟩, [77, 17, 72, 4, 23, 63], ⟨areaIndex (0, 4, 5), false, ((mkRat (77449) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 2, 4, false⟩, [77, 17, 72, 4, 76, 70], ⟨areaIndex (2, 4, 5), true, ((mkRat (158933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [80, 18, 72, 71, 76, 81], ⟨areaIndex (2, 4, 6), true, ((mkRat (80711) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 0, 4, true⟩, [26, 75, 11, 10, 21, 76, 5], ⟨areaIndex (0, 4, 6), true, ((mkRat (177129) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [82, 78, 83], ⟨areaIndex (0, 2, 4), true, ((mkRat (161929) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [23, 82, 83], ⟨areaIndex (0, 2, 6), false, ((mkRat (53637) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [18, 83, 72], ⟨areaIndex (0, 4, 5), true, ((mkRat (555223) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [80, 18, 83], ⟨areaIndex (0, 5, 6), false, ((mkRat (349463) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [84, 79, 22, 21, 24], ⟨areaIndex (0, 1, 2), true, ((mkRat (587627) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 4, 6⟩), [17, 86, 18, 4, 87], ⟨areaIndex (2, 4, 5), true, ((mkRat (86253) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 5⟩), [17, 83, 18, 78, 87], ⟨areaIndex (2, 4, 6), true, ((mkRat (86253) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 6), [11, 84, 10, 5, 33, 21, 26], ⟨areaIndex (0, 4, 6), true, ((mkRat (45593) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [86, 10, 18, 88, 91, 9, 27], ⟨areaIndex (0, 5, 6), true, ((mkRat (153241) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [79, 90, 5, 10, 21, 33, 85], ⟨areaIndex (1, 3, 4), true, ((mkRat (2323) 8000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [93, 24, 21], ⟨areaIndex (0, 1, 3), false, ((mkRat (861939) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [90, 23, 91], ⟨areaIndex (0, 2, 6), false, ((mkRat (520043) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [17, 4, 95], ⟨areaIndex (0, 5, 6), false, ((mkRat (334043) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [18, 91, 92], ⟨areaIndex (0, 4, 5), true, ((mkRat (290927) 500000))⟩⟩,
    ⟨.relation (.contact 0), [94], ⟨areaIndex (0, 2, 4), false, ((mkRat (861939) 1000000))⟩⟩]⟩, .baryZero ⟨(0, 2, 4), 5, 5, 6, true⟩ [98, 89, 97, 4, 96, 17, 18]⟩

def bittt_node_rpmmmmStage0Input : Box := [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]

def bittt_node_rpmmmmStage0Facts0 : List SFact := (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))

def bittt_node_rpmmmmStage0SignData1 : List SignStep := (bittt_node_rpmmmmStage0.signs.drop 0).take 8
def bittt_node_rpmmmmStage0Facts1 : List SFact := bittt_node_rpmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmmmStage0Facts0
theorem bittt_node_rpmmmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmmmmStage0Input bittt_node_rpmmmmStage0Facts0 bittt_node_rpmmmmStage0SignData1 = some bittt_node_rpmmmmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmmmmStage0SignData2 : List SignStep := (bittt_node_rpmmmmStage0.signs.drop 8).take 8
def bittt_node_rpmmmmStage0Facts2 : List SFact := bittt_node_rpmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmmmStage0Facts1
theorem bittt_node_rpmmmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmmmmStage0Input bittt_node_rpmmmmStage0Facts1 bittt_node_rpmmmmStage0SignData2 = some bittt_node_rpmmmmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmmmmStage0SignData3 : List SignStep := (bittt_node_rpmmmmStage0.signs.drop 16).take 8
def bittt_node_rpmmmmStage0Facts3 : List SFact := bittt_node_rpmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmmmStage0Facts2
theorem bittt_node_rpmmmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmmmmStage0Input bittt_node_rpmmmmStage0Facts2 bittt_node_rpmmmmStage0SignData3 = some bittt_node_rpmmmmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmmmmStage0SignData4 : List SignStep := (bittt_node_rpmmmmStage0.signs.drop 24).take 8
def bittt_node_rpmmmmStage0Facts4 : List SFact := bittt_node_rpmmmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmmmStage0Facts3
theorem bittt_node_rpmmmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmmmmStage0Input bittt_node_rpmmmmStage0Facts3 bittt_node_rpmmmmStage0SignData4 = some bittt_node_rpmmmmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmmmmStage0SignData5 : List SignStep := (bittt_node_rpmmmmStage0.signs.drop 32).take 4
def bittt_node_rpmmmmStage0Facts5 : List SFact := bittt_node_rpmmmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmmmStage0Facts4
theorem bittt_node_rpmmmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmmmmStage0Input bittt_node_rpmmmmStage0Facts4 bittt_node_rpmmmmStage0SignData5 = some bittt_node_rpmmmmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmmmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmmmmStage0Input bittt_node_rpmmmmStage0Facts0 bittt_node_rpmmmmStage0.signs = some bittt_node_rpmmmmStage0Facts5 := by
  let chunks := bittt_node_rpmmmmStage0SignData1 ++ (bittt_node_rpmmmmStage0SignData2 ++ (bittt_node_rpmmmmStage0SignData3 ++ (bittt_node_rpmmmmStage0SignData4 ++ (bittt_node_rpmmmmStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmmmStage0Input bittt_node_rpmmmmStage0Facts0 steps = some bittt_node_rpmmmmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmmmmStage0Signs1_checked (replaySigns_compose bittt_node_rpmmmmStage0Signs2_checked (replaySigns_compose bittt_node_rpmmmmStage0Signs3_checked (replaySigns_compose bittt_node_rpmmmmStage0Signs4_checked (bittt_node_rpmmmmStage0Signs5_checked)))))

theorem bittt_node_rpmmmmStage0Seeds0_checked :
    (listSlice bittt_node_rpmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmmmStage0Input bittt_node_rpmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmmmStage0Seeds1_checked :
    (listSlice bittt_node_rpmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmmmStage0Input bittt_node_rpmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmmmStage0Seeds2_checked :
    (listSlice bittt_node_rpmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmmmStage0Input bittt_node_rpmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmmmStage0Seeds3_checked :
    (listSlice bittt_node_rpmmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmmmStage0Input bittt_node_rpmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmmmStage0Seeds4_checked :
    (listSlice bittt_node_rpmmmmStage0.area.seeds (32,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmmmStage0Input bittt_node_rpmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmmmStage0Seeds_checked : bittt_node_rpmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmmmStage0Input bittt_node_rpmmmmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmmmStage0Seeds0_checked, bittt_node_rpmmmmStage0Seeds1_checked, bittt_node_rpmmmmStage0Seeds2_checked, bittt_node_rpmmmmStage0Seeds3_checked, bittt_node_rpmmmmStage0Seeds4_checked]

def bittt_node_rpmmmmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (279) 1000))⟩,
    ⟨13, true, ((mkRat (279) 1000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (279) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨145, false, ((mkRat (300101057) 453500000))⟩,
    ⟨458, false, ((mkRat (357881339) 500000000))⟩,
    ⟨25, false, ((mkRat (108211) 500000))⟩,
    ⟨15, true, ((mkRat (64477) 500000))⟩,
    ⟨45, true, ((mkRat (17703) 50000))⟩,
    ⟨234, true, ((mkRat (23573) 125000))⟩,
    ⟨12, true, ((mkRat (157477) 500000))⟩,
    ⟨234, false, ((mkRat (699773) 1000000))⟩,
    ⟨13, true, ((mkRat (347) 500))⟩,
    ⟨124, false, ((mkRat (101427) 125000))⟩,
    ⟨15, true, ((mkRat (23317) 100000))⟩,
    ⟨45, false, ((mkRat (766901) 1000000))⟩,
    ⟨345, true, ((mkRat (237257) 1000000))⟩,
    ⟨12, true, ((mkRat (41917) 100000))⟩,
    ⟨15, true, ((mkRat (128627) 500000))⟩,
    ⟨37, true, ((mkRat (44523) 200000))⟩,
    ⟨134, true, ((mkRat (139579) 1000000))⟩,
    ⟨56, true, ((mkRat (49641) 500000))⟩,
    ⟨245, true, ((mkRat (99569) 1000000))⟩,
    ⟨12, true, ((mkRat (221627) 500000))⟩,
    ⟨15, true, ((mkRat (13141) 50000))⟩,
    ⟨357, true, ((mkRat (123203) 1000000))⟩,
    ⟨246, true, ((mkRat (96233) 1000000))⟩,
    ⟨12, true, ((mkRat (22441) 50000))⟩,
    ⟨124, true, ((mkRat (282233) 1000000))⟩,
    ⟨15, true, ((mkRat (264107) 1000000))⟩,
    ⟨137, true, ((mkRat (113329) 500000))⟩,
    ⟨12, true, ((mkRat (450107) 1000000))⟩,
    ⟨15, true, ((mkRat (66101) 250000))⟩,
    ⟨367, true, ((mkRat (159637) 1000000))⟩,
    ⟨12, true, ((mkRat (112601) 250000))⟩,
    ⟨15, true, ((mkRat (264473) 1000000))⟩,
    ⟨12, true, ((mkRat (450473) 1000000))⟩,
    ⟨15, true, ((mkRat (264489) 1000000))⟩,
    ⟨12, true, ((mkRat (450489) 1000000))⟩,
    ⟨15, true, ((mkRat (66123) 250000))⟩,
    ⟨56, true, ((mkRat (12859) 125000))⟩,
    ⟨12, true, ((mkRat (112623) 250000))⟩,
    ⟨26, true, ((mkRat (36109) 125000))⟩,
    ⟨15, true, ((mkRat (264493) 1000000))⟩,
    ⟨12, true, ((mkRat (450493) 1000000))⟩]
theorem bittt_node_rpmmmmStage0Records_eq : bittt_node_rpmmmmStage0Records = bittt_node_rpmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmmmStage0Area0_checked :
    bittt_node_rpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmmmStage0Input bittt_node_rpmmmmStage0Facts5 bittt_node_rpmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmmmStage0Area1_checked :
    bittt_node_rpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmmmStage0Input bittt_node_rpmmmmStage0Facts5 bittt_node_rpmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmmmStage0Area2_checked :
    bittt_node_rpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmmmStage0Input bittt_node_rpmmmmStage0Facts5 bittt_node_rpmmmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmmmStage0Area3_checked :
    bittt_node_rpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmmmStage0Input bittt_node_rpmmmmStage0Facts5 bittt_node_rpmmmmStage0Records (36,3) = true := by
  decide +kernel

theorem bittt_node_rpmmmmStage0Area_checked :
    bittt_node_rpmmmmStage0.area.check .bittt bittt_node_rpmmmmStage0Input bittt_node_rpmmmmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 3)] bittt_node_rpmmmmStage0Records_eq (by decide +kernel) bittt_node_rpmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmmmStage0Area0_checked, bittt_node_rpmmmmStage0Area1_checked, bittt_node_rpmmmmStage0Area2_checked, bittt_node_rpmmmmStage0Area3_checked]

theorem bittt_node_rpmmmmStage0Factors0_checked :
    (listSlice bittt_node_rpmmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmmmStage0Input bittt_node_rpmmmmStage0Facts5 bittt_node_rpmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmmmStage0Factors1_checked :
    (listSlice bittt_node_rpmmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmmmStage0Input bittt_node_rpmmmmStage0Facts5 bittt_node_rpmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmmmStage0Factors2_checked :
    (listSlice bittt_node_rpmmmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmmmStage0Input bittt_node_rpmmmmStage0Facts5 bittt_node_rpmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmmmStage0Factors3_checked :
    (listSlice bittt_node_rpmmmmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmmmStage0Input bittt_node_rpmmmmStage0Facts5 bittt_node_rpmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmmmStage0Factors4_checked :
    (listSlice bittt_node_rpmmmmStage0.coordinate.factors (32,2)).all (CoordinateFactor.check .bittt bittt_node_rpmmmmStage0Input bittt_node_rpmmmmStage0Facts5 bittt_node_rpmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmmmStage0Factors_checked : bittt_node_rpmmmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmmmStage0Input bittt_node_rpmmmmStage0Facts5 bittt_node_rpmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmmmStage0Factors0_checked, bittt_node_rpmmmmStage0Factors1_checked, bittt_node_rpmmmmStage0Factors2_checked, bittt_node_rpmmmmStage0Factors3_checked, bittt_node_rpmmmmStage0Factors4_checked]

def bittt_node_rpmmmmStage0CutData1 : List Cut := (bittt_node_rpmmmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmmmmStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]
theorem bittt_node_rpmmmmStage0Cut1_checked : fastRefineBox (bittt_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmmmStage0Input bittt_node_rpmmmmStage0CutData1 = some bittt_node_rpmmmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmmmmStage0CutData2 : List Cut := (bittt_node_rpmmmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmmmmStage0CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (314101) 500000), 1), ((mkRat (586607) 1000000), (mkRat (11027) 12500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]
theorem bittt_node_rpmmmmStage0Cut2_checked : fastRefineBox (bittt_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmmmStage0CutBox1 bittt_node_rpmmmmStage0CutData2 = some bittt_node_rpmmmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmmmmStage0CutData3 : List Cut := (bittt_node_rpmmmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmmmmStage0CutBox3 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (264493) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (38981) 125000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (314101) 500000), 1), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (28367) 40000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]
theorem bittt_node_rpmmmmStage0Cut3_checked : fastRefineBox (bittt_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmmmStage0CutBox2 bittt_node_rpmmmmStage0CutData3 = some bittt_node_rpmmmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmmmmStage0CutData4 : List Cut := (bittt_node_rpmmmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmmmmStage0CutBox4 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (264493) 1000000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (38981) 125000)), ((mkRat (93) 1000), (mkRat (376151) 500000)), ((mkRat (36109) 125000), (mkRat (907) 1000)), ((mkRat (314101) 500000), 1), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (28367) 40000), 1), ((mkRat (14511) 50000), (mkRat (445901) 500000)), ((mkRat (145119) 500000), (mkRat (54779) 62500))]
theorem bittt_node_rpmmmmStage0Cut4_checked : fastRefineBox (bittt_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmmmStage0CutBox3 bittt_node_rpmmmmStage0CutData4 = some bittt_node_rpmmmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmmmmStage0CutData5 : List Cut := (bittt_node_rpmmmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmmmmStage0CutBox5 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (264493) 1000000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (38981) 125000)), ((mkRat (93) 1000), (mkRat (328161) 500000)), ((mkRat (36109) 125000), (mkRat (907) 1000)), ((mkRat (314101) 500000), 1), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (28367) 40000), 1), ((mkRat (23587) 62500), (mkRat (207673) 250000)), ((mkRat (93509) 200000), (mkRat (861687) 1000000))]
theorem bittt_node_rpmmmmStage0Cut5_checked : fastRefineBox (bittt_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmmmStage0CutBox4 bittt_node_rpmmmmStage0CutData5 = some bittt_node_rpmmmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmmmmStage0CutData6 : List Cut := (bittt_node_rpmmmmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmmmmStage0CutBox6 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (23973) 200000), (mkRat (328161) 500000)), ((mkRat (36109) 125000), (mkRat (907) 1000)), ((mkRat (185541) 250000), 1), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (28367) 40000), 1), ((mkRat (23587) 62500), (mkRat (207673) 250000)), ((mkRat (93509) 200000), (mkRat (861687) 1000000))]
theorem bittt_node_rpmmmmStage0Cut6_checked : fastRefineBox (bittt_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmmmStage0CutBox5 bittt_node_rpmmmmStage0CutData6 = some bittt_node_rpmmmmStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmmmmStage0CutData7 : List Cut := (bittt_node_rpmmmmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmmmmStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (185869) 200000)), ((mkRat (347) 500), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (23973) 200000), (mkRat (328161) 500000)), ((mkRat (36109) 125000), (mkRat (907) 1000)), ((mkRat (185541) 250000), 1), ((mkRat (586607) 1000000), (mkRat (438111) 500000)), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (795039) 1000000), 1), ((mkRat (23587) 62500), (mkRat (207673) 250000)), ((mkRat (93509) 200000), (mkRat (861687) 1000000))]
theorem bittt_node_rpmmmmStage0Cut7_checked : fastRefineBox (bittt_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmmmStage0CutBox6 bittt_node_rpmmmmStage0CutData7 = some bittt_node_rpmmmmStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmmmmStage0CutData8 : List Cut := (bittt_node_rpmmmmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmmmmStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (896613) 1000000)), ((mkRat (347) 500), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (23973) 200000), (mkRat (328161) 500000)), ((mkRat (36109) 125000), (mkRat (88813) 100000)), ((mkRat (185541) 250000), 1), ((mkRat (586607) 1000000), (mkRat (438111) 500000)), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (795039) 1000000), 1), ((mkRat (395981) 1000000), (mkRat (207673) 250000)), ((mkRat (516123) 1000000), (mkRat (856117) 1000000))]
theorem bittt_node_rpmmmmStage0Cut8_checked : fastRefineBox (bittt_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmmmStage0CutBox7 bittt_node_rpmmmmStage0CutData8 = some bittt_node_rpmmmmStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmmmmStage0CutData9 : List Cut := (bittt_node_rpmmmmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmmmmStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (896613) 1000000)), ((mkRat (347) 500), (mkRat (896613) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (23973) 200000), (mkRat (24083) 40000)), ((mkRat (36109) 125000), (mkRat (88813) 100000)), ((mkRat (185617) 250000), 1), ((mkRat (586607) 1000000), (mkRat (438111) 500000)), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (795281) 1000000), 1), ((mkRat (395981) 1000000), (mkRat (40991) 50000)), ((mkRat (516123) 1000000), (mkRat (856117) 1000000))]
theorem bittt_node_rpmmmmStage0Cut9_checked : fastRefineBox (bittt_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmmmStage0CutBox8 bittt_node_rpmmmmStage0CutData9 = some bittt_node_rpmmmmStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmmmmStage0CutData10 : List Cut := (bittt_node_rpmmmmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmmmmStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (896613) 1000000)), ((mkRat (347) 500), (mkRat (896613) 1000000)), ((mkRat (311171) 1000000), (mkRat (91249) 226750)), ((mkRat (103723) 1000000), (mkRat (248261) 1000000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (23973) 200000), (mkRat (24083) 40000)), ((mkRat (36109) 125000), (mkRat (88813) 100000)), ((mkRat (185617) 250000), 1), ((mkRat (311229) 500000), (mkRat (438111) 500000)), ((mkRat (254379) 500000), (mkRat (417707) 500000)), ((mkRat (795281) 1000000), 1), ((mkRat (395981) 1000000), (mkRat (40991) 50000)), ((mkRat (516123) 1000000), (mkRat (856117) 1000000))]
theorem bittt_node_rpmmmmStage0Cut10_checked : fastRefineBox (bittt_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmmmStage0CutBox9 bittt_node_rpmmmmStage0CutData10 = some bittt_node_rpmmmmStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmmmmStage0CutData11 : List Cut := (bittt_node_rpmmmmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmmmmStage0CutBox11 : Box := [((mkRat (347) 500), (mkRat (874921) 1000000)), ((mkRat (347) 500), (mkRat (896613) 1000000)), ((mkRat (311171) 1000000), (mkRat (91249) 226750)), ((mkRat (21967) 200000), (mkRat (248261) 1000000)), ((mkRat (231101) 500000), (mkRat (69989) 100000)), ((mkRat (103723) 1000000), (mkRat (108211) 500000)), ((mkRat (23973) 200000), (mkRat (24083) 40000)), ((mkRat (36109) 125000), (mkRat (88813) 100000)), ((mkRat (185617) 250000), 1), ((mkRat (311229) 500000), (mkRat (436449) 500000)), ((mkRat (254379) 500000), (mkRat (417707) 500000)), ((mkRat (795281) 1000000), 1), ((mkRat (395981) 1000000), (mkRat (40991) 50000)), ((mkRat (516123) 1000000), (mkRat (856117) 1000000))]
theorem bittt_node_rpmmmmStage0Cut11_checked : fastRefineBox (bittt_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmmmStage0CutBox10 bittt_node_rpmmmmStage0CutData11 = some bittt_node_rpmmmmStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmmmmStage0CutData12 : List Cut := (bittt_node_rpmmmmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmmmmStage0CutBox12 : Box := [((mkRat (347) 500), (mkRat (874921) 1000000)), ((mkRat (347) 500), (mkRat (896613) 1000000)), ((mkRat (311171) 1000000), (mkRat (91249) 226750)), ((mkRat (21967) 200000), (mkRat (248261) 1000000)), ((mkRat (231101) 500000), (mkRat (69989) 100000)), ((mkRat (103723) 1000000), (mkRat (108211) 500000)), ((mkRat (23973) 200000), (mkRat (24083) 40000)), ((mkRat (322181) 1000000), (mkRat (110797) 125000)), ((mkRat (185617) 250000), 1), ((mkRat (311229) 500000), (mkRat (436449) 500000)), ((mkRat (254379) 500000), (mkRat (417707) 500000)), ((mkRat (795281) 1000000), 1), ((mkRat (6731) 15625), (mkRat (40991) 50000)), ((mkRat (555073) 1000000), (mkRat (849699) 1000000))]
theorem bittt_node_rpmmmmStage0Cut12_checked : fastRefineBox (bittt_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmmmStage0CutBox11 bittt_node_rpmmmmStage0CutData12 = some bittt_node_rpmmmmStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmmmmStage0CutData13 : List Cut := (bittt_node_rpmmmmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmmmmStage0CutBox13 : Box := [((mkRat (347) 500), (mkRat (874921) 1000000)), ((mkRat (347) 500), (mkRat (896613) 1000000)), ((mkRat (311171) 1000000), (mkRat (91249) 226750)), ((mkRat (21967) 200000), (mkRat (248261) 1000000)), ((mkRat (30553) 62500), (mkRat (69989) 100000)), ((mkRat (103723) 1000000), (mkRat (188651) 1000000)), ((mkRat (64193) 500000), (mkRat (65031) 125000)), ((mkRat (322181) 1000000), (mkRat (110797) 125000)), ((mkRat (185617) 250000), 1), ((mkRat (311229) 500000), (mkRat (436449) 500000)), ((mkRat (254379) 500000), (mkRat (417707) 500000)), ((mkRat (795281) 1000000), 1), ((mkRat (6731) 15625), (mkRat (100839) 125000)), ((mkRat (555073) 1000000), (mkRat (849699) 1000000))]
theorem bittt_node_rpmmmmStage0Cut13_checked : fastRefineBox (bittt_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmmmStage0CutBox12 bittt_node_rpmmmmStage0CutData13 = some bittt_node_rpmmmmStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmmmmStage0CutData14 : List Cut := (bittt_node_rpmmmmStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmmmmStage0CutBox14 : Box := [((mkRat (347) 500), (mkRat (874921) 1000000)), ((mkRat (178609) 250000), (mkRat (874921) 1000000)), ((mkRat (311171) 1000000), (mkRat (4889) 12500)), ((mkRat (21967) 200000), (mkRat (6661) 31250)), ((mkRat (30553) 62500), (mkRat (69989) 100000)), ((mkRat (103723) 1000000), (mkRat (188651) 1000000)), ((mkRat (64193) 500000), (mkRat (65031) 125000)), ((mkRat (10119) 31250), (mkRat (110797) 125000)), ((mkRat (185617) 250000), 1), ((mkRat (311229) 500000), (mkRat (436449) 500000)), ((mkRat (254379) 500000), (mkRat (417707) 500000)), ((mkRat (795281) 1000000), 1), ((mkRat (6731) 15625), (mkRat (100839) 125000)), ((mkRat (555073) 1000000), (mkRat (849699) 1000000))]
theorem bittt_node_rpmmmmStage0Cut14_checked : fastRefineBox (bittt_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmmmStage0CutBox13 bittt_node_rpmmmmStage0CutData14 = some bittt_node_rpmmmmStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmmmmStage0CutData15 : List Cut := (bittt_node_rpmmmmStage0.coordinate.updates.drop 70).take 4
def bittt_node_rpmmmmStage0CutBox15 : Box := [((mkRat (178609) 250000), (mkRat (874921) 1000000)), ((mkRat (178609) 250000), (mkRat (874921) 1000000)), ((mkRat (311171) 1000000), (mkRat (4889) 12500)), ((mkRat (21967) 200000), (mkRat (6661) 31250)), ((mkRat (30553) 62500), (mkRat (696109) 1000000)), ((mkRat (103723) 1000000), (mkRat (188651) 1000000)), ((mkRat (64193) 500000), (mkRat (65031) 125000)), ((mkRat (10119) 31250), (mkRat (110797) 125000)), ((mkRat (158407) 200000), 1), ((mkRat (311229) 500000), (mkRat (436449) 500000)), ((mkRat (254379) 500000), (mkRat (417707) 500000)), ((mkRat (26221) 31250), 1), ((mkRat (6731) 15625), (mkRat (100839) 125000)), ((mkRat (555073) 1000000), (mkRat (849699) 1000000))]
theorem bittt_node_rpmmmmStage0Cut15_checked : fastRefineBox (bittt_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmmmStage0CutBox14 bittt_node_rpmmmmStage0CutData15 = some bittt_node_rpmmmmStage0CutBox15 := by
  decide +kernel

theorem bittt_node_rpmmmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmmmStage0Input bittt_node_rpmmmmStage0.coordinate.updates = some bittt_node_rpmmmmStage0.coordinate.final := by
  let chunks := bittt_node_rpmmmmStage0CutData1 ++ (bittt_node_rpmmmmStage0CutData2 ++ (bittt_node_rpmmmmStage0CutData3 ++ (bittt_node_rpmmmmStage0CutData4 ++ (bittt_node_rpmmmmStage0CutData5 ++ (bittt_node_rpmmmmStage0CutData6 ++ (bittt_node_rpmmmmStage0CutData7 ++ (bittt_node_rpmmmmStage0CutData8 ++ (bittt_node_rpmmmmStage0CutData9 ++ (bittt_node_rpmmmmStage0CutData10 ++ (bittt_node_rpmmmmStage0CutData11 ++ (bittt_node_rpmmmmStage0CutData12 ++ (bittt_node_rpmmmmStage0CutData13 ++ (bittt_node_rpmmmmStage0CutData14 ++ (bittt_node_rpmmmmStage0CutData15))))))))))))))
  have hUpdates : chunks = bittt_node_rpmmmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmmmmStage0CutBox15 = bittt_node_rpmmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmmmStage0Input updates = some bittt_node_rpmmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmmmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmmmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmmmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmmmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmmmmStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmmmmStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmmmmStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmmmmStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmmmmStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmmmmStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmmmmStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmmmmStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmmmmStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmmmmStage0Cut14_checked (bittt_node_rpmmmmStage0Cut15_checked))))))))))))))))

theorem bittt_node_rpmmmmStage0Coordinate_checked :
    bittt_node_rpmmmmStage0.coordinate.check .bittt bittt_node_rpmmmmStage0Input bittt_node_rpmmmmStage0Facts5 bittt_node_rpmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmmmStage0Factors_checked bittt_node_rpmmmmStage0Cuts_checked

theorem bittt_node_rpmmmmStage0_checked : bittt_node_rpmmmmStage0.check .bittt bittt_node_rpmmmmStage0Input (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmmmStage0Signs_checked bittt_node_rpmmmmStage0Area_checked (bittt_node_rpmmmmStage0Records_eq ▸ bittt_node_rpmmmmStage0Coordinate_checked)

def bittt_node_rpmmmmEndInput : Box := [((mkRat (178609) 250000), (mkRat (874921) 1000000)), ((mkRat (178609) 250000), (mkRat (874921) 1000000)), ((mkRat (311171) 1000000), (mkRat (4889) 12500)), ((mkRat (21967) 200000), (mkRat (6661) 31250)), ((mkRat (30553) 62500), (mkRat (696109) 1000000)), ((mkRat (103723) 1000000), (mkRat (188651) 1000000)), ((mkRat (64193) 500000), (mkRat (65031) 125000)), ((mkRat (10119) 31250), (mkRat (110797) 125000)), ((mkRat (158407) 200000), 1), ((mkRat (311229) 500000), (mkRat (436449) 500000)), ((mkRat (254379) 500000), (mkRat (417707) 500000)), ((mkRat (26221) 31250), 1), ((mkRat (6731) 15625), (mkRat (100839) 125000)), ((mkRat (555073) 1000000), (mkRat (849699) 1000000))]

def bittt_node_rpmmmmEndFacts0 : List SFact := (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))

def bittt_node_rpmmmmEndSignData1 : List SignStep := (bittt_node_rpmmmmEnd.signs.drop 0).take 8
def bittt_node_rpmmmmEndFacts1 : List SFact := bittt_node_rpmmmmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmmmEndFacts0
theorem bittt_node_rpmmmmEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmmmmEndInput bittt_node_rpmmmmEndFacts0 bittt_node_rpmmmmEndSignData1 = some bittt_node_rpmmmmEndFacts1 := by
  decide +kernel

def bittt_node_rpmmmmEndSignData2 : List SignStep := (bittt_node_rpmmmmEnd.signs.drop 8).take 8
def bittt_node_rpmmmmEndFacts2 : List SFact := bittt_node_rpmmmmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmmmEndFacts1
theorem bittt_node_rpmmmmEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmmmmEndInput bittt_node_rpmmmmEndFacts1 bittt_node_rpmmmmEndSignData2 = some bittt_node_rpmmmmEndFacts2 := by
  decide +kernel

def bittt_node_rpmmmmEndSignData3 : List SignStep := (bittt_node_rpmmmmEnd.signs.drop 16).take 8
def bittt_node_rpmmmmEndFacts3 : List SFact := bittt_node_rpmmmmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmmmEndFacts2
theorem bittt_node_rpmmmmEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmmmmEndInput bittt_node_rpmmmmEndFacts2 bittt_node_rpmmmmEndSignData3 = some bittt_node_rpmmmmEndFacts3 := by
  decide +kernel

def bittt_node_rpmmmmEndSignData4 : List SignStep := (bittt_node_rpmmmmEnd.signs.drop 24).take 8
def bittt_node_rpmmmmEndFacts4 : List SFact := bittt_node_rpmmmmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmmmEndFacts3
theorem bittt_node_rpmmmmEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmmmmEndInput bittt_node_rpmmmmEndFacts3 bittt_node_rpmmmmEndSignData4 = some bittt_node_rpmmmmEndFacts4 := by
  decide +kernel

def bittt_node_rpmmmmEndSignData5 : List SignStep := (bittt_node_rpmmmmEnd.signs.drop 32).take 8
def bittt_node_rpmmmmEndFacts5 : List SFact := bittt_node_rpmmmmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmmmEndFacts4
theorem bittt_node_rpmmmmEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmmmmEndInput bittt_node_rpmmmmEndFacts4 bittt_node_rpmmmmEndSignData5 = some bittt_node_rpmmmmEndFacts5 := by
  decide +kernel

def bittt_node_rpmmmmEndSignData6 : List SignStep := (bittt_node_rpmmmmEnd.signs.drop 40).take 2
def bittt_node_rpmmmmEndFacts6 : List SFact := bittt_node_rpmmmmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmmmmEndFacts5
theorem bittt_node_rpmmmmEndSigns6_checked :
    replaySigns .bittt bittt_node_rpmmmmEndInput bittt_node_rpmmmmEndFacts5 bittt_node_rpmmmmEndSignData6 = some bittt_node_rpmmmmEndFacts6 := by
  decide +kernel

theorem bittt_node_rpmmmmEndSigns_checked :
    replaySigns .bittt bittt_node_rpmmmmEndInput bittt_node_rpmmmmEndFacts0 bittt_node_rpmmmmEnd.signs = some bittt_node_rpmmmmEndFacts6 := by
  let chunks := bittt_node_rpmmmmEndSignData1 ++ (bittt_node_rpmmmmEndSignData2 ++ (bittt_node_rpmmmmEndSignData3 ++ (bittt_node_rpmmmmEndSignData4 ++ (bittt_node_rpmmmmEndSignData5 ++ (bittt_node_rpmmmmEndSignData6)))))
  have hSteps : chunks = bittt_node_rpmmmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmmmEndInput bittt_node_rpmmmmEndFacts0 steps = some bittt_node_rpmmmmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rpmmmmEndSigns1_checked (replaySigns_compose bittt_node_rpmmmmEndSigns2_checked (replaySigns_compose bittt_node_rpmmmmEndSigns3_checked (replaySigns_compose bittt_node_rpmmmmEndSigns4_checked (replaySigns_compose bittt_node_rpmmmmEndSigns5_checked (bittt_node_rpmmmmEndSigns6_checked))))))

theorem bittt_node_rpmmmmEndSeeds0_checked :
    (listSlice bittt_node_rpmmmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmmmEndInput bittt_node_rpmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmmmEndSeeds1_checked :
    (listSlice bittt_node_rpmmmmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmmmEndInput bittt_node_rpmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmmmEndSeeds2_checked :
    (listSlice bittt_node_rpmmmmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmmmEndInput bittt_node_rpmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmmmEndSeeds3_checked :
    (listSlice bittt_node_rpmmmmEnd.area.seeds (24,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmmmEndInput bittt_node_rpmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmmmEndSeeds_checked : bittt_node_rpmmmmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmmmEndInput bittt_node_rpmmmmEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmmmEndSeeds0_checked, bittt_node_rpmmmmEndSeeds1_checked, bittt_node_rpmmmmEndSeeds2_checked, bittt_node_rpmmmmEndSeeds3_checked]

def bittt_node_rpmmmmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (178609) 250000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (5457040777) 15625000000))⟩,
    ⟨24, true, ((mkRat (178609) 250000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (358059371) 390625000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨45, true, ((mkRat (14019895689) 31250000000))⟩,
    ⟨123, true, ((mkRat (72322196587) 200000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (331002321499) 1000000000000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (765486756241) 1000000000000))⟩,
    ⟨13, false, ((mkRat (874921) 1000000))⟩,
    ⟨14, false, ((mkRat (5827848781) 31250000000))⟩,
    ⟨23, false, ((mkRat (4277488769) 12500000000))⟩,
    ⟨24, false, ((mkRat (874921) 1000000))⟩,
    ⟨34, false, ((mkRat (193164506643) 200000000000))⟩,
    ⟨45, false, ((mkRat (136943316859) 200000000000))⟩,
    ⟨123, false, ((mkRat (132319037191) 250000000000))⟩,
    ⟨124, false, ((mkRat (100532350679) 250000000000))⟩,
    ⟨145, false, ((mkRat (82239591963) 250000000000))⟩,
    ⟨345, false, ((mkRat (113412196053) 200000000000))⟩,
    ⟨12, true, ((mkRat (2141) 4000))⟩,
    ⟨15, false, ((mkRat (579487) 1000000))⟩,
    ⟨35, false, ((mkRat (781) 5000))⟩,
    ⟨236, false, ((mkRat (343277) 1000000))⟩,
    ⟨146, false, ((mkRat (142959) 1000000))⟩,
    ⟨16, true, ((mkRat (3431) 15625))⟩,
    ⟨345, true, ((mkRat (339071) 1000000))⟩,
    ⟨134, true, ((mkRat (219051) 1000000))⟩,
    ⟨36, true, ((mkRat (196619) 500000))⟩,
    ⟨46, true, ((mkRat (165643) 1000000))⟩,
    ⟨56, true, ((mkRat (5317) 20000))⟩,
    ⟨245, true, ((mkRat (130603) 1000000))⟩,
    ⟨236, true, ((mkRat (235013) 1000000))⟩,
    ⟨246, true, ((mkRat (127409) 1000000))⟩,
    ⟨45, false, ((mkRat (325659) 500000))⟩,
    ⟨26, true, ((mkRat (9037) 20000))⟩,
    ⟨45, true, ((mkRat (524493) 1000000))⟩,
    ⟨46, false, ((mkRat (73117) 250000))⟩,
    ⟨123, true, ((mkRat (421013) 1000000))⟩,
    ⟨124, true, ((mkRat (313409) 1000000))⟩,
    ⟨26, false, ((mkRat (115577) 200000))⟩,
    ⟨16, false, ((mkRat (177497) 500000))⟩,
    ⟨346, true, ((mkRat (196149) 1000000))⟩,
    ⟨15, false, ((mkRat (115247) 200000))⟩,
    ⟨45, false, ((mkRat (10006) 15625))⟩,
    ⟨145, false, ((mkRat (162859) 500000))⟩,
    ⟨245, true, ((mkRat (135479) 1000000))⟩,
    ⟨345, true, ((mkRat (74827) 200000))⟩,
    ⟨246, true, ((mkRat (138797) 1000000))⟩,
    ⟨346, true, ((mkRat (57473) 250000))⟩,
    ⟨26, false, ((mkRat (278303) 500000))⟩,
    ⟨146, true, ((mkRat (93559) 1000000))⟩,
    ⟨16, false, ((mkRat (150213) 500000))⟩,
    ⟨46, false, ((mkRat (124071) 500000))⟩,
    ⟨146, false, ((mkRat (69859) 500000))⟩,
    ⟨236, true, ((mkRat (25461) 100000))⟩,
    ⟨24, true, ((mkRat (75629) 100000))⟩,
    ⟨56, false, ((mkRat (185303) 500000))⟩,
    ⟨123, true, ((mkRat (44061) 100000))⟩,
    ⟨245, true, ((mkRat (154953) 1000000))⟩,
    ⟨246, true, ((mkRat (154953) 1000000))⟩,
    ⟨46, true, ((mkRat (172997) 1000000))⟩,
    ⟨56, true, ((mkRat (142547) 500000))⟩,
    ⟨234, true, ((mkRat (14349) 40000))⟩,
    ⟨345, true, ((mkRat (75061) 200000))⟩,
    ⟨236, true, ((mkRat (55441) 200000))⟩,
    ⟨24, true, ((mkRat (3899) 5000))⟩,
    ⟨26, false, ((mkRat (546971) 1000000))⟩,
    ⟨26, true, ((mkRat (235547) 500000))⟩,
    ⟨13, true, ((mkRat (3899) 5000))⟩,
    ⟨45, false, ((mkRat (77449) 125000))⟩,
    ⟨245, true, ((mkRat (158933) 1000000))⟩,
    ⟨246, true, ((mkRat (80711) 500000))⟩,
    ⟨46, true, ((mkRat (177129) 1000000))⟩,
    ⟨24, true, ((mkRat (161929) 200000))⟩,
    ⟨26, false, ((mkRat (53637) 100000))⟩,
    ⟨45, true, ((mkRat (555223) 1000000))⟩,
    ⟨56, false, ((mkRat (349463) 1000000))⟩,
    ⟨12, true, ((mkRat (587627) 1000000))⟩,
    ⟨245, true, ((mkRat (86253) 500000))⟩,
    ⟨246, true, ((mkRat (86253) 500000))⟩,
    ⟨46, true, ((mkRat (45593) 250000))⟩,
    ⟨56, true, ((mkRat (153241) 500000))⟩,
    ⟨134, true, ((mkRat (2323) 8000))⟩,
    ⟨13, false, ((mkRat (861939) 1000000))⟩,
    ⟨26, false, ((mkRat (520043) 1000000))⟩,
    ⟨56, false, ((mkRat (334043) 1000000))⟩,
    ⟨45, true, ((mkRat (290927) 500000))⟩,
    ⟨24, false, ((mkRat (861939) 1000000))⟩]
theorem bittt_node_rpmmmmEndRecords_eq : bittt_node_rpmmmmEndRecords = bittt_node_rpmmmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmmmEndArea0_checked :
    bittt_node_rpmmmmEnd.area.checkSlice .bittt bittt_node_rpmmmmEndInput bittt_node_rpmmmmEndFacts6 bittt_node_rpmmmmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmmmEndArea1_checked :
    bittt_node_rpmmmmEnd.area.checkSlice .bittt bittt_node_rpmmmmEndInput bittt_node_rpmmmmEndFacts6 bittt_node_rpmmmmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmmmEndArea2_checked :
    bittt_node_rpmmmmEnd.area.checkSlice .bittt bittt_node_rpmmmmEndInput bittt_node_rpmmmmEndFacts6 bittt_node_rpmmmmEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmmmEndArea3_checked :
    bittt_node_rpmmmmEnd.area.checkSlice .bittt bittt_node_rpmmmmEndInput bittt_node_rpmmmmEndFacts6 bittt_node_rpmmmmEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmmmEndArea4_checked :
    bittt_node_rpmmmmEnd.area.checkSlice .bittt bittt_node_rpmmmmEndInput bittt_node_rpmmmmEndFacts6 bittt_node_rpmmmmEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmmmEndArea5_checked :
    bittt_node_rpmmmmEnd.area.checkSlice .bittt bittt_node_rpmmmmEndInput bittt_node_rpmmmmEndFacts6 bittt_node_rpmmmmEndRecords (60,9) = true := by
  decide +kernel

theorem bittt_node_rpmmmmEndArea_checked :
    bittt_node_rpmmmmEnd.area.check .bittt bittt_node_rpmmmmEndInput bittt_node_rpmmmmEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmmmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 9)] bittt_node_rpmmmmEndRecords_eq (by decide +kernel) bittt_node_rpmmmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmmmEndArea0_checked, bittt_node_rpmmmmEndArea1_checked, bittt_node_rpmmmmEndArea2_checked, bittt_node_rpmmmmEndArea3_checked, bittt_node_rpmmmmEndArea4_checked, bittt_node_rpmmmmEndArea5_checked]

theorem bittt_node_rpmmmmEnd_checked : bittt_node_rpmmmmEnd.check .bittt bittt_node_rpmmmmEndInput (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rpmmmmEndSigns_checked bittt_node_rpmmmmEndArea_checked
  rw [← bittt_node_rpmmmmEndRecords_eq]
  decide +kernel

def bittt_node_rpmmmm : Branch :=
  .refine bittt_node_rpmmmmStage0 (.area bittt_node_rpmmmmEnd)

theorem bittt_node_rpmmmm_checked : bittt_node_rpmmmm.check .bittt [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))] (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))) = true := by
  change bittt_node_rpmmmmStage0.check .bittt bittt_node_rpmmmmStage0Input (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))) && (bittt_node_rpmmmmEnd.check .bittt bittt_node_rpmmmmEndInput (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))) = true
  rw [bittt_node_rpmmmmStage0_checked, bittt_node_rpmmmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
