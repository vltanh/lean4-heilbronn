module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmpmmpppmmmp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpppmmmpStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (1504201609) 45350000000)),
    .box (0, 3, 9) true ((mkRat (1528685423) 113375000000)),
    .box (0, 4, 5) false ((mkRat (17463743057) 226750000000)),
    .box (0, 4, 9) false ((mkRat (-4344731661) 56687500000)),
    .support ⟨(0, 1, 5), [], 7, ((1, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 5), [], 7, ((4, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 4, ((0, 4, 6), false)⟩ 8 4 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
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
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 7) true [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 6) true .box, ((mkRat (907) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (5496292633) 6250000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (684904251499) 907000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (19927823611) 25000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [43, 21, 5], ⟨areaIndex (0, 4, 5), false, ((mkRat (619351) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [45, 36, 14], ⟨areaIndex (0, 4, 9), false, ((mkRat (97093) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [52, 34, 13], ⟨areaIndex (0, 4, 6), false, ((mkRat (73843) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [4, 10, 5, 8, 44], ⟨areaIndex (0, 4, 5), true, ((mkRat (34497) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 4, 23, 1, 44], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [24, 0, 16, 4, 46], ⟨areaIndex (1, 3, 4), true, ((mkRat (125763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [22, 54, 30, 4, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (24891) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [21, 10, 31, 5, 51], ⟨areaIndex (3, 5, 7), true, ((mkRat (73051) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [56, 2, 4, 15, 0, 17, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [23, 2, 8, 17, 7, 59, 43], ⟨areaIndex (2, 5, 7), true, ((mkRat (59469) 500000))⟩⟩,
    ⟨.relation (.six 3 9 2 4 5 7), [59, 29, 31, 19, 60, 25, 47], ⟨areaIndex (3, 5, 9), true, ((mkRat (24091) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [59, 2, 54], ⟨areaIndex (0, 2, 4), true, ((mkRat (363769) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [43, 5, 54], ⟨areaIndex (3, 4, 5), false, ((mkRat (362933) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [58, 5, 10], ⟨areaIndex (0, 3, 7), true, ((mkRat (166051) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [61, 5, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (70591) 250000))⟩⟩,
    ⟨.relation (.contact 0), [62], ⟨areaIndex (0, 1, 3), true, ((mkRat (363769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [42, 20, 9, 2, 65, 19, 27], ⟨areaIndex (3, 5, 9), true, ((mkRat (3513) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 2, 4, true⟩, [43, 21, 54, 5, 41, 55], ⟨areaIndex (2, 4, 5), false, ((mkRat (355159) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [43, 22, 57, 6, 40, 41], ⟨areaIndex (0, 2, 6), false, ((mkRat (831169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [52, 34, 13, 57, 64, 23, 29], ⟨areaIndex (3, 6, 7), true, ((mkRat (143897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [63, 30, 26, 22, 4, 54], ⟨areaIndex (0, 4, 6), true, ((mkRat (129473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, true⟩, [63, 30, 26, 22, 23, 31], ⟨areaIndex (4, 6, 7), true, ((mkRat (124663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [50, 37, 36, 32, 55, 17, 18], ⟨areaIndex (2, 3, 9), true, ((mkRat (48411) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(4, 7, 3, 2, 5), false, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (2, 3, 5) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 5, 7) true [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (2, 4, 7) false .box), ((mkRat (5496292633) 6250000000))⟩, ⟨.seed (.cost (2, 4, 5) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 5, 7) false .box), ((mkRat (9036527257) 12500000000))⟩⟩) ⟨areaIndex (4, 5, 7), areaIndex (2, 4, 5), areaIndex (2, 4, 7), (mkRat (20164) 15625)⟩, [31, 68], ⟨areaIndex (2, 4, 7), true, ((mkRat (156003) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [67, 5, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (18651) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [28, 8, 35, 64, 49], ⟨areaIndex (0, 7, 8), true, ((mkRat (133321) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 7), [59, 64, 31, 1, 74, 5, 43], ⟨areaIndex (2, 5, 7), true, ((mkRat (127299) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [77, 2, 10], ⟨areaIndex (0, 2, 7), true, ((mkRat (313299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [69, 20, 9, 2, 75, 73, 27], ⟨areaIndex (3, 5, 9), true, ((mkRat (116411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [43, 22, 71, 6, 40, 41], ⟨areaIndex (0, 2, 6), false, ((mkRat (51759) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [52, 34, 13, 71, 76, 35, 38], ⟨areaIndex (6, 7, 8), true, ((mkRat (97827) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [79, 5, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (302411) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [4, 81, 23, 12, 64, 33, 45], ⟨areaIndex (3, 6, 8), true, ((mkRat (144189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [80, 20, 9, 2, 82, 73, 27], ⟨areaIndex (3, 5, 9), true, ((mkRat (23389) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [44, 58, 10, 5, 12, 83, 81], ⟨areaIndex (5, 6, 8), true, ((mkRat (49653) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [84, 5, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (60589) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [30, 33, 85], ⟨areaIndex (4, 5, 8), true, ((mkRat (142653) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [80, 20, 9, 2, 86, 73, 27], ⟨areaIndex (3, 5, 9), true, ((mkRat (23401) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [88, 5, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (60601) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [80, 20, 9, 2, 89, 73, 27], ⟨areaIndex (3, 5, 9), true, ((mkRat (29253) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [90, 5, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (75753) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [80, 20, 9, 2, 91, 73, 27], ⟨areaIndex (3, 5, 9), true, ((mkRat (117013) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [92, 5, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (303013) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 78 (0, 2, 7) true, [((mkRat (-313299) 1000000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 62 (0, 2, 4) true, [((mkRat (-363769) 1000000), []), (1, [1])]⟩,
    ⟨.endpoint 66 (0, 1, 3) false, [((mkRat (-363769) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 8 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 87 (4, 5, 8) true, [((mkRat (-142653) 500000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 70 (3, 6, 7) false, [((mkRat (-143897) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 10 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 93 (0, 3, 9) true, [((mkRat (-303013) 1000000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 31 (4, 5, 7) true, [((mkRat (-347) 500), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 72 (4, 6, 7) true, [((mkRat (-124663) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 32 (4, 5, 9) true, [((mkRat (-279) 1000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.relation (.quad (0, 2, 3, 7) [5] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.top .extremeSum, [((mkRat (-17029) 10000), []), (1, [8]), (1, [11])]⟩,
    ⟨.endpoint 64 (0, 3, 7) true, [((mkRat (-166051) 500000), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 18 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 16 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 15 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 2 (0, 2, 5) true, [((mkRat (-93) 1000), []), (1, [1, 5])]⟩,
    ⟨.endpoint 3 (0, 2, 6) true, [((mkRat (-279) 1000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 36 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 30 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 5 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 51 (0, 4, 5) false, [((mkRat (619351) 1000000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 53 (0, 4, 6) false, [((mkRat (73843) 125000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.endpoint 1 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 28 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 35 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 29 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    ⟨.top .deficits, [((mkRat (-2029) 250), []), (2, [2]), (3, [2, 3]), (-5, [2, 8]), (2, [3]), (-5, [3, 11]), (5, [8]), (5, [11])]⟩],
    [⟨0, 1, true, ((mkRat (355149) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (363769) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (363769) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (91407) 125000))⟩,
    ⟨4, 5, false, ((mkRat (638467) 1000000))⟩,
    ⟨4, 10, true, ((mkRat (413491) 1000000))⟩,
    ⟨5, 6, false, ((mkRat (817659) 1000000))⟩,
    ⟨6, 4, true, ((mkRat (49107) 250000))⟩,
    ⟨7, 13, true, ((mkRat (68427) 200000))⟩,
    ⟨8, 3, false, ((mkRat (269847) 1000000))⟩,
    ⟨8, 5, false, ((mkRat (221403) 1000000))⟩,
    ⟨8, 8, true, ((mkRat (886277) 1000000))⟩,
    ⟨9, 7, false, ((mkRat (44059) 50000))⟩,
    ⟨10, 12, true, ((mkRat (211633) 500000))⟩,
    ⟨11, 9, true, ((mkRat (80647) 200000))⟩,
    ⟨12, 11, true, ((mkRat (7029) 10000))⟩,
    ⟨13, 9, true, ((mkRat (16581) 40000))⟩,
    ⟨14, 1, false, ((mkRat (45077) 50000))⟩,
    ⟨15, 0, false, ((mkRat (979049) 1000000))⟩,
    ⟨16, 4, false, ((mkRat (705457) 1000000))⟩,
    ⟨17, 1, true, ((mkRat (26253) 62500))⟩,
    ⟨18, 7, true, ((mkRat (30947) 100000))⟩,
    ⟨19, 13, false, ((mkRat (213639) 250000))⟩,
    ⟨20, 6, true, ((mkRat (105637) 500000))⟩,
    ⟨21, 5, true, ((mkRat (111267) 1000000))⟩,
    ⟨6, 4, true, ((mkRat (217209) 1000000))⟩,
    ⟨7, 13, true, ((mkRat (42797) 125000))⟩,
    ⟨22, 4, false, ((mkRat (84887) 125000))⟩,
    ⟨8, 3, false, ((mkRat (22279) 100000))⟩,
    ⟨8, 5, false, ((mkRat (218703) 1000000))⟩,
    ⟨8, 8, true, ((mkRat (222589) 250000))⟩,
    ⟨23, 6, false, ((mkRat (787063) 1000000))⟩,
    ⟨9, 7, false, ((mkRat (848277) 1000000))⟩,
    ⟨10, 12, true, ((mkRat (427257) 1000000))⟩,
    ⟨24, 0, true, ((mkRat (26253) 62500))⟩,
    ⟨11, 9, true, ((mkRat (444499) 1000000))⟩,
    ⟨25, 2, true, ((mkRat (25789) 250000))⟩,
    ⟨26, 3, true, ((mkRat (9499) 100000))⟩,
    ⟨14, 1, false, ((mkRat (449059) 500000))⟩,
    ⟨27, 10, false, ((mkRat (880617) 1000000))⟩,
    ⟨28, 9, false, ((mkRat (110203) 125000))⟩,
    ⟨15, 0, false, ((mkRat (479623) 500000))⟩,
    ⟨17, 1, true, ((mkRat (212617) 500000))⟩,
    ⟨4, 10, true, ((mkRat (83203) 200000))⟩,
    ⟨18, 7, true, ((mkRat (310649) 1000000))⟩,
    ⟨29, 12, false, ((mkRat (176107) 200000))⟩,
    ⟨19, 13, false, ((mkRat (426889) 500000))⟩,
    ⟨20, 6, true, ((mkRat (110249) 500000))⟩,
    ⟨21, 5, true, ((mkRat (57703) 500000))⟩,
    ⟨6, 4, true, ((mkRat (55509) 250000))⟩,
    ⟨7, 13, true, ((mkRat (347087) 1000000))⟩,
    ⟨22, 4, false, ((mkRat (167019) 250000))⟩,
    ⟨8, 3, false, ((mkRat (53611) 250000))⟩,
    ⟨8, 5, false, ((mkRat (10827) 50000))⟩,
    ⟨8, 8, true, ((mkRat (896531) 1000000))⟩,
    ⟨23, 6, false, ((mkRat (193163) 250000))⟩,
    ⟨9, 7, false, ((mkRat (211459) 250000))⟩,
    ⟨10, 12, true, ((mkRat (431389) 1000000))⟩,
    ⟨24, 0, true, ((mkRat (212617) 500000))⟩,
    ⟨30, 2, false, ((mkRat (100277) 250000))⟩,
    ⟨11, 9, true, ((mkRat (448363) 1000000))⟩,
    ⟨31, 10, false, ((mkRat (176107) 200000))⟩,
    ⟨32, 9, false, ((mkRat (881611) 1000000))⟩,
    ⟨33, 11, true, ((mkRat (17713) 25000))⟩],
    [((mkRat (212617) 500000), (mkRat (479623) 500000)), ((mkRat (212617) 500000), (mkRat (449059) 500000)), ((mkRat (25789) 250000), (mkRat (100277) 250000)), ((mkRat (9499) 100000), (mkRat (53611) 250000)), ((mkRat (55509) 250000), (mkRat (167019) 250000)), ((mkRat (57703) 500000), (mkRat (10827) 50000)), ((mkRat (110249) 500000), (mkRat (193163) 250000)), ((mkRat (310649) 1000000), (mkRat (211459) 250000)), ((mkRat (896531) 1000000), 1), ((mkRat (448363) 1000000), (mkRat (881611) 1000000)), ((mkRat (83203) 200000), (mkRat (176107) 200000)), ((mkRat (17713) 25000), 1), ((mkRat (431389) 1000000), (mkRat (176107) 200000)), ((mkRat (347087) 1000000), (mkRat (426889) 500000))]⟩⟩

def bittt_node_rpmpmmpppmmmpStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-45756349) 62500000000)),
    .box (0, 3, 9) true ((mkRat (305131639) 50000000000)),
    .box (0, 4, 5) false ((mkRat (-2195003703) 12500000000)),
    .box (0, 4, 6) false ((mkRat (-2444596551) 62500000000)),
    .box (0, 4, 9) false ((mkRat (-31037678821) 125000000000)),
    .box (0, 5, 8) true ((mkRat (1667705109) 50000000000)),
    .box (1, 3, 5) false ((mkRat (809822741) 125000000000)),
    .box (1, 5, 7) true ((mkRat (-96118055579) 500000000000)),
    .box (1, 5, 8) true ((mkRat (-70736406707) 500000000000)),
    .box (1, 5, 9) true ((mkRat (1771470749) 20000000000)),
    .box (3, 4, 5) true ((mkRat (-6095949813) 31250000000)),
    .box (3, 5, 8) false ((mkRat (-15510854601) 125000000000)),
    .box (3, 5, 9) false ((mkRat (4994244281) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-71036921359) 250000000000)),
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 9), [], 4, ((4, 5, 9), true)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (57124049753) 62500000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5], ((mkRat (279) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (176868702679) 250000000000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (13556095497) 125000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (21550884393) 125000000000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.floor (2, 4, 7) false, ((mkRat (152473562831) 500000000000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (479623) 500000))),
    (.cap (0, 2, 4) true .box, ((mkRat (449059) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (24755030289) 25000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (197282112041) 250000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (95740999863) 100000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (2033081713) 2500000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (216478185771) 250000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (14090191191) 20000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (392762783523) 500000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (69488839373) 100000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [41, 22, 5], ⟨areaIndex (0, 4, 5), false, ((mkRat (309101) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [43, 36, 12], ⟨areaIndex (0, 4, 9), false, ((mkRat (77141) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [50, 34, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (58541) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [4, 8, 5, 7, 42], ⟨areaIndex (0, 4, 5), true, ((mkRat (191091) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [25, 0, 16, 4, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (136427) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [22, 8, 31, 5, 49], ⟨areaIndex (3, 5, 7), true, ((mkRat (73187) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [13, 5, 15, 1, 14, 4, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (54071) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 7), [55, 6, 31, 1, 21, 5, 41], ⟨areaIndex (2, 5, 7), true, ((mkRat (124291) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [53, 2, 4, 14, 0, 18, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (22171) 200000))⟩⟩,
    ⟨.relation (.six 3 9 2 4 5 7), [57, 29, 31, 20, 56, 26, 45], ⟨areaIndex (3, 5, 9), true, ((mkRat (99791) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [41, 5, 52], ⟨areaIndex (3, 4, 5), false, ((mkRat (706111) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [54, 5, 8], ⟨areaIndex (0, 3, 7), true, ((mkRat (166187) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [58, 5, 9], ⟨areaIndex (0, 3, 9), true, ((mkRat (285791) 1000000))⟩⟩,
    ⟨.support (.relation (.supportQuad (5, 4, 8, 7) [6, 9] false 1)) ⟨areaIndex (4, 5, 7), areaIndex (4, 5, 8), areaIndex (5, 7, 8), (mkRat (53103) 62500)⟩, [31, 48], ⟨areaIndex (5, 7, 8), true, ((mkRat (126409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [40, 57, 52, 2, 61, 20, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (29199) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [59, 30, 27, 23, 4, 52], ⟨areaIndex (0, 4, 6), true, ((mkRat (72773) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, true⟩, [59, 30, 27, 23, 24, 31], ⟨areaIndex (4, 6, 7), true, ((mkRat (128151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [47, 37, 36, 32, 17, 18, 19], ⟨areaIndex (2, 3, 9), true, ((mkRat (102401) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [63, 5, 9], ⟨areaIndex (0, 3, 9), true, ((mkRat (75699) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [28, 7, 35, 60, 46], ⟨areaIndex (0, 7, 8), true, ((mkRat (137267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [40, 57, 52, 2, 67, 66, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (24179) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [44, 33, 10, 64, 8, 31, 62], ⟨areaIndex (5, 6, 7), true, ((mkRat (41927) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [50, 34, 11, 64, 68, 35, 38], ⟨areaIndex (6, 7, 8), true, ((mkRat (3073) 31250))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [47, 70, 65, 30, 4, 5, 60], ⟨areaIndex (0, 3, 6), true, ((mkRat (148309) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [69, 5, 9], ⟨areaIndex (0, 3, 9), true, ((mkRat (61379) 200000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [4, 71, 24, 10, 60, 33, 43], ⟨areaIndex (3, 6, 8), true, ((mkRat (76631) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [40, 57, 52, 2, 73, 66, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (121401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [42, 54, 8, 5, 10, 74, 71], ⟨areaIndex (5, 6, 8), true, ((mkRat (10073) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [75, 5, 9], ⟨areaIndex (0, 3, 9), true, ((mkRat (307401) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [30, 33, 76], ⟨areaIndex (4, 5, 8), true, ((mkRat (28673) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [40, 57, 52, 2, 77, 66, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (121463) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [79, 5, 9], ⟨areaIndex (0, 3, 9), true, ((mkRat (307463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [40, 57, 52, 2, 80, 66, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (121471) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [81, 5, 9], ⟨areaIndex (0, 3, 9), true, ((mkRat (307471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [40, 57, 52, 2, 82, 66, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (1898) 15625))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [83, 5, 9], ⟨areaIndex (0, 3, 9), true, ((mkRat (19217) 62500))⟩⟩]⟩,
   ⟨[⟨.endpoint 1 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 19 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 28 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 35 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 16 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 2, 5) true, [((mkRat (-93) 1000), []), (1, [1, 5])]⟩,
    ⟨.endpoint 78 (4, 5, 8) true, [((mkRat (-28673) 100000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 3 (0, 2, 6) true, [((mkRat (-279) 1000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 29 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 36 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 30 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 5 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 8 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 72 (0, 3, 6) true, [((mkRat (-148309) 500000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 84 (0, 3, 9) true, [((mkRat (-19217) 62500), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 49 (0, 4, 5) false, [((mkRat (309101) 500000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 51 (0, 4, 6) false, [((mkRat (58541) 100000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 31 (4, 5, 7) true, [((mkRat (-347) 500), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 32 (4, 5, 9) true, [((mkRat (-279) 1000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.endpoint 65 (4, 6, 7) true, [((mkRat (-128151) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (0, 2, 3, 7) [5] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.top .deficits, [((mkRat (-2029) 250), []), (2, [2]), (3, [2, 3]), (-5, [2, 8]), (2, [3]), (-5, [3, 11]), (5, [8]), (5, [11])]⟩],
    [⟨0, 2, true, ((mkRat (103549) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (433679) 1000000))⟩,
    ⟨1, 3, true, ((mkRat (96951) 1000000))⟩,
    ⟨2, 1, false, ((mkRat (894243) 1000000))⟩,
    ⟨3, 10, false, ((mkRat (880473) 1000000))⟩,
    ⟨4, 9, false, ((mkRat (440653) 500000))⟩,
    ⟨5, 0, false, ((mkRat (119277) 125000))⟩,
    ⟨6, 1, true, ((mkRat (429481) 1000000))⟩,
    ⟨7, 10, true, ((mkRat (13159) 31250))⟩,
    ⟨8, 7, true, ((mkRat (62399) 200000))⟩,
    ⟨9, 12, false, ((mkRat (440213) 500000))⟩,
    ⟨10, 13, false, ((mkRat (853059) 1000000))⟩,
    ⟨11, 6, true, ((mkRat (223883) 1000000))⟩,
    ⟨12, 5, true, ((mkRat (115991) 1000000))⟩,
    ⟨13, 4, true, ((mkRat (1397) 6250))⟩,
    ⟨14, 7, true, ((mkRat (1599) 5000))⟩,
    ⟨15, 13, true, ((mkRat (352141) 1000000))⟩,
    ⟨16, 4, false, ((mkRat (332319) 500000))⟩,
    ⟨17, 6, false, ((mkRat (153359) 200000))⟩,
    ⟨18, 3, false, ((mkRat (21361) 100000))⟩,
    ⟨18, 5, false, ((mkRat (214857) 1000000))⟩,
    ⟨18, 8, true, ((mkRat (179801) 200000))⟩,
    ⟨19, 12, true, ((mkRat (433597) 1000000))⟩,
    ⟨20, 7, false, ((mkRat (13147) 15625))⟩,
    ⟨21, 2, false, ((mkRat (399807) 1000000))⟩,
    ⟨22, 9, true, ((mkRat (449493) 1000000))⟩,
    ⟨23, 10, false, ((mkRat (440213) 500000))⟩,
    ⟨24, 11, true, ((mkRat (177323) 250000))⟩,
    ⟨0, 2, true, ((mkRat (51999) 500000))⟩,
    ⟨1, 0, true, ((mkRat (108843) 250000))⟩,
    ⟨1, 3, true, ((mkRat (48731) 500000))⟩,
    ⟨2, 1, false, ((mkRat (893869) 1000000))⟩,
    ⟨3, 10, false, ((mkRat (880357) 1000000))⟩,
    ⟨4, 9, false, ((mkRat (881211) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (953653) 1000000))⟩,
    ⟨6, 1, true, ((mkRat (216423) 500000))⟩,
    ⟨7, 10, true, ((mkRat (421813) 1000000))⟩,
    ⟨9, 12, false, ((mkRat (440171) 500000))⟩,
    ⟨10, 13, false, ((mkRat (852717) 1000000))⟩,
    ⟨11, 6, true, ((mkRat (225279) 1000000))⟩,
    ⟨12, 5, true, ((mkRat (23249) 200000))⟩,
    ⟨13, 4, true, ((mkRat (3502) 15625))⟩,
    ⟨14, 7, true, ((mkRat (160023) 500000))⟩,
    ⟨15, 13, true, ((mkRat (70513) 200000))⟩,
    ⟨16, 4, false, ((mkRat (332049) 500000))⟩,
    ⟨17, 6, false, ((mkRat (95643) 125000))⟩,
    ⟨18, 3, false, ((mkRat (213253) 1000000))⟩,
    ⟨18, 5, false, ((mkRat (107193) 500000))⟩,
    ⟨18, 8, true, ((mkRat (899773) 1000000))⟩,
    ⟨19, 12, true, ((mkRat (434269) 1000000))⟩,
    ⟨20, 7, false, ((mkRat (210297) 250000))⟩,
    ⟨21, 2, false, ((mkRat (399467) 1000000))⟩,
    ⟨22, 9, true, ((mkRat (224807) 500000))⟩,
    ⟨23, 10, false, ((mkRat (440171) 500000))⟩,
    ⟨24, 11, true, ((mkRat (709701) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (52021) 500000))⟩,
    ⟨1, 0, true, ((mkRat (436101) 1000000))⟩,
    ⟨1, 3, true, ((mkRat (97519) 1000000))⟩,
    ⟨2, 1, false, ((mkRat (893753) 1000000))⟩,
    ⟨4, 9, false, ((mkRat (2203) 2500))⟩,
    ⟨5, 0, false, ((mkRat (953391) 1000000))⟩,
    ⟨6, 1, true, ((mkRat (108449) 250000))⟩,
    ⟨7, 10, true, ((mkRat (105491) 250000))⟩,
    ⟨10, 13, false, ((mkRat (426311) 500000))⟩,
    ⟨11, 6, true, ((mkRat (225503) 1000000))⟩,
    ⟨12, 5, true, ((mkRat (58159) 500000))⟩,
    ⟨13, 4, true, ((mkRat (224307) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (320079) 1000000))⟩,
    ⟨15, 13, true, ((mkRat (176327) 500000))⟩,
    ⟨16, 4, false, ((mkRat (663921) 1000000))⟩,
    ⟨17, 6, false, ((mkRat (191199) 250000))⟩,
    ⟨18, 3, false, ((mkRat (4263) 20000))⟩,
    ⟨18, 5, false, ((mkRat (214319) 1000000))⟩,
    ⟨18, 8, true, ((mkRat (449957) 500000))⟩,
    ⟨19, 12, true, ((mkRat (108597) 250000))⟩,
    ⟨20, 7, false, ((mkRat (420577) 500000))⟩,
    ⟨21, 2, false, ((mkRat (399429) 1000000))⟩,
    ⟨22, 9, true, ((mkRat (449641) 1000000))⟩,
    ⟨24, 11, true, ((mkRat (709743) 1000000))⟩],
    [((mkRat (436101) 1000000), (mkRat (953391) 1000000)), ((mkRat (108449) 250000), (mkRat (893753) 1000000)), ((mkRat (52021) 500000), (mkRat (399429) 1000000)), ((mkRat (97519) 1000000), (mkRat (4263) 20000)), ((mkRat (224307) 1000000), (mkRat (663921) 1000000)), ((mkRat (58159) 500000), (mkRat (214319) 1000000)), ((mkRat (225503) 1000000), (mkRat (191199) 250000)), ((mkRat (320079) 1000000), (mkRat (420577) 500000)), ((mkRat (449957) 500000), 1), ((mkRat (449641) 1000000), (mkRat (2203) 2500)), ((mkRat (105491) 250000), (mkRat (440171) 500000)), ((mkRat (709743) 1000000), 1), ((mkRat (108597) 250000), (mkRat (440171) 500000)), ((mkRat (176327) 500000), (mkRat (426311) 500000))]⟩⟩

def bittt_node_rpmpmmpppmmmpStage0Input : Box := [((mkRat (163579) 500000), 1), ((mkRat (163579) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (180509) 1000000), (mkRat (159443) 200000)), ((mkRat (21957) 200000), (mkRat (639943) 1000000)), ((mkRat (103303) 500000), (mkRat (164691) 200000)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (206091) 500000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (420671) 1000000), (mkRat (441077) 500000)), ((mkRat (170757) 500000), (mkRat (427447) 500000))]

def bittt_node_rpmpmmpppmmmpStage0Facts0 : List SFact := (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))

def bittt_node_rpmpmmpppmmmpStage0SignData1 : List SignStep := (bittt_node_rpmpmmpppmmmpStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmpStage0Facts1 : List SFact := bittt_node_rpmpmmpppmmmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpStage0Facts0
theorem bittt_node_rpmpmmpppmmmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpStage0Input bittt_node_rpmpmmpppmmmpStage0Facts0 bittt_node_rpmpmmpppmmmpStage0SignData1 = some bittt_node_rpmpmmpppmmmpStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage0SignData2 : List SignStep := (bittt_node_rpmpmmpppmmmpStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmpStage0Facts2 : List SFact := bittt_node_rpmpmmpppmmmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpStage0Facts1
theorem bittt_node_rpmpmmpppmmmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpStage0Input bittt_node_rpmpmmpppmmmpStage0Facts1 bittt_node_rpmpmmpppmmmpStage0SignData2 = some bittt_node_rpmpmmpppmmmpStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage0SignData3 : List SignStep := (bittt_node_rpmpmmpppmmmpStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmpStage0Facts3 : List SFact := bittt_node_rpmpmmpppmmmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpStage0Facts2
theorem bittt_node_rpmpmmpppmmmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpStage0Input bittt_node_rpmpmmpppmmmpStage0Facts2 bittt_node_rpmpmmpppmmmpStage0SignData3 = some bittt_node_rpmpmmpppmmmpStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage0SignData4 : List SignStep := (bittt_node_rpmpmmpppmmmpStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmpStage0Facts4 : List SFact := bittt_node_rpmpmmpppmmmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpStage0Facts3
theorem bittt_node_rpmpmmpppmmmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpStage0Input bittt_node_rpmpmmpppmmmpStage0Facts3 bittt_node_rpmpmmpppmmmpStage0SignData4 = some bittt_node_rpmpmmpppmmmpStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage0SignData5 : List SignStep := (bittt_node_rpmpmmpppmmmpStage0.signs.drop 32).take 2
def bittt_node_rpmpmmpppmmmpStage0Facts5 : List SFact := bittt_node_rpmpmmpppmmmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpStage0Facts4
theorem bittt_node_rpmpmmpppmmmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpStage0Input bittt_node_rpmpmmpppmmmpStage0Facts4 bittt_node_rpmpmmpppmmmpStage0SignData5 = some bittt_node_rpmpmmpppmmmpStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpStage0Input bittt_node_rpmpmmpppmmmpStage0Facts0 bittt_node_rpmpmmpppmmmpStage0.signs = some bittt_node_rpmpmmpppmmmpStage0Facts5 := by
  let chunks := bittt_node_rpmpmmpppmmmpStage0SignData1 ++ (bittt_node_rpmpmmpppmmmpStage0SignData2 ++ (bittt_node_rpmpmmpppmmmpStage0SignData3 ++ (bittt_node_rpmpmmpppmmmpStage0SignData4 ++ (bittt_node_rpmpmmpppmmmpStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmpStage0Input bittt_node_rpmpmmpppmmmpStage0Facts0 steps = some bittt_node_rpmpmmpppmmmpStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmpStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpStage0Signs4_checked (bittt_node_rpmpmmpppmmmpStage0Signs5_checked)))))

theorem bittt_node_rpmpmmpppmmmpStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpStage0Input bittt_node_rpmpmmpppmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpStage0Input bittt_node_rpmpmmpppmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpStage0Input bittt_node_rpmpmmpppmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpStage0Input bittt_node_rpmpmmpppmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpStage0Input bittt_node_rpmpmmpppmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpStage0Input bittt_node_rpmpmmpppmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpStage0Seeds6_checked :
    (listSlice bittt_node_rpmpmmpppmmmpStage0.area.seeds (48,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpStage0Input bittt_node_rpmpmmpppmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpStage0Seeds_checked : bittt_node_rpmpmmpppmmmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpStage0Input bittt_node_rpmpmmpppmmmpStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmpStage0Seeds0_checked, bittt_node_rpmpmmpppmmmpStage0Seeds1_checked, bittt_node_rpmpmmpppmmmpStage0Seeds2_checked, bittt_node_rpmpmmpppmmmpStage0Seeds3_checked, bittt_node_rpmpmmpppmmmpStage0Seeds4_checked, bittt_node_rpmpmmpppmmmpStage0Seeds5_checked, bittt_node_rpmpmmpppmmmpStage0Seeds6_checked]

def bittt_node_rpmpmmpppmmmpStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (279) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨26, false, ((mkRat (907) 1000))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨247, false, ((mkRat (5496292633) 6250000000))⟩,
    ⟨345, false, ((mkRat (684904251499) 907000000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨457, false, ((mkRat (19927823611) 25000000000))⟩,
    ⟨45, false, ((mkRat (619351) 1000000))⟩,
    ⟨49, false, ((mkRat (97093) 125000))⟩,
    ⟨46, false, ((mkRat (73843) 125000))⟩,
    ⟨45, true, ((mkRat (34497) 200000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨134, true, ((mkRat (125763) 1000000))⟩,
    ⟨46, true, ((mkRat (24891) 200000))⟩,
    ⟨357, true, ((mkRat (73051) 500000))⟩,
    ⟨245, true, ((mkRat (24571) 250000))⟩,
    ⟨257, true, ((mkRat (59469) 500000))⟩,
    ⟨359, true, ((mkRat (24091) 250000))⟩,
    ⟨24, true, ((mkRat (363769) 1000000))⟩,
    ⟨345, false, ((mkRat (362933) 500000))⟩,
    ⟨37, true, ((mkRat (166051) 500000))⟩,
    ⟨39, true, ((mkRat (70591) 250000))⟩,
    ⟨13, true, ((mkRat (363769) 1000000))⟩,
    ⟨359, true, ((mkRat (3513) 31250))⟩,
    ⟨245, false, ((mkRat (355159) 500000))⟩,
    ⟨26, false, ((mkRat (831169) 1000000))⟩,
    ⟨367, true, ((mkRat (143897) 1000000))⟩,
    ⟨46, true, ((mkRat (129473) 1000000))⟩,
    ⟨467, true, ((mkRat (124663) 1000000))⟩,
    ⟨239, true, ((mkRat (48411) 500000))⟩,
    ⟨247, true, ((mkRat (156003) 500000))⟩,
    ⟨39, true, ((mkRat (18651) 62500))⟩,
    ⟨78, true, ((mkRat (133321) 1000000))⟩,
    ⟨257, true, ((mkRat (127299) 1000000))⟩,
    ⟨27, true, ((mkRat (313299) 1000000))⟩,
    ⟨359, true, ((mkRat (116411) 1000000))⟩,
    ⟨26, false, ((mkRat (51759) 62500))⟩,
    ⟨678, true, ((mkRat (97827) 1000000))⟩,
    ⟨39, true, ((mkRat (302411) 1000000))⟩,
    ⟨368, true, ((mkRat (144189) 1000000))⟩,
    ⟨359, true, ((mkRat (23389) 200000))⟩,
    ⟨568, true, ((mkRat (49653) 500000))⟩,
    ⟨39, true, ((mkRat (60589) 200000))⟩,
    ⟨458, true, ((mkRat (142653) 500000))⟩,
    ⟨359, true, ((mkRat (23401) 200000))⟩,
    ⟨39, true, ((mkRat (60601) 200000))⟩,
    ⟨359, true, ((mkRat (29253) 250000))⟩,
    ⟨39, true, ((mkRat (75753) 250000))⟩,
    ⟨359, true, ((mkRat (117013) 1000000))⟩,
    ⟨39, true, ((mkRat (303013) 1000000))⟩]
theorem bittt_node_rpmpmmpppmmmpStage0Records_eq : bittt_node_rpmpmmpppmmmpStage0Records = bittt_node_rpmpmmpppmmmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmpStage0Area0_checked :
    bittt_node_rpmpmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpStage0Input bittt_node_rpmpmmpppmmmpStage0Facts5 bittt_node_rpmpmmpppmmmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpStage0Area1_checked :
    bittt_node_rpmpmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpStage0Input bittt_node_rpmpmmpppmmmpStage0Facts5 bittt_node_rpmpmmpppmmmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpStage0Area2_checked :
    bittt_node_rpmpmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpStage0Input bittt_node_rpmpmmpppmmmpStage0Facts5 bittt_node_rpmpmmpppmmmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpStage0Area3_checked :
    bittt_node_rpmpmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpStage0Input bittt_node_rpmpmmpppmmmpStage0Facts5 bittt_node_rpmpmmpppmmmpStage0Records (36,7) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpStage0Area_checked :
    bittt_node_rpmpmmpppmmmpStage0.area.check .bittt bittt_node_rpmpmmpppmmmpStage0Input bittt_node_rpmpmmpppmmmpStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 7)] bittt_node_rpmpmmpppmmmpStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpppmmmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmpStage0Area0_checked, bittt_node_rpmpmmpppmmmpStage0Area1_checked, bittt_node_rpmpmmpppmmmpStage0Area2_checked, bittt_node_rpmpmmpppmmmpStage0Area3_checked]

theorem bittt_node_rpmpmmpppmmmpStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmmmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmpStage0Input bittt_node_rpmpmmpppmmmpStage0Facts5 bittt_node_rpmpmmpppmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmpppmmmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmpStage0Input bittt_node_rpmpmmpppmmmpStage0Facts5 bittt_node_rpmpmmpppmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmpppmmmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmpStage0Input bittt_node_rpmpmmpppmmmpStage0Facts5 bittt_node_rpmpmmpppmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpStage0Factors3_checked :
    (listSlice bittt_node_rpmpmmpppmmmpStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmpStage0Input bittt_node_rpmpmmpppmmmpStage0Facts5 bittt_node_rpmpmmpppmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpStage0Factors4_checked :
    (listSlice bittt_node_rpmpmmpppmmmpStage0.coordinate.factors (32,2)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmpStage0Input bittt_node_rpmpmmpppmmmpStage0Facts5 bittt_node_rpmpmmpppmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpStage0Factors_checked : bittt_node_rpmpmmpppmmmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmpStage0Input bittt_node_rpmpmmpppmmmpStage0Facts5 bittt_node_rpmpmmpppmmmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmpStage0Factors0_checked, bittt_node_rpmpmmpppmmmpStage0Factors1_checked, bittt_node_rpmpmmpppmmmpStage0Factors2_checked, bittt_node_rpmpmmpppmmmpStage0Factors3_checked, bittt_node_rpmpmmpppmmmpStage0Factors4_checked]

def bittt_node_rpmpmmpppmmmpStage0CutData1 : List Cut := (bittt_node_rpmpmmpppmmmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppmmmpStage0CutBox1 : Box := [((mkRat (363769) 1000000), 1), ((mkRat (363769) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (180509) 1000000), (mkRat (159443) 200000)), ((mkRat (21957) 200000), (mkRat (638467) 1000000)), ((mkRat (103303) 500000), (mkRat (164691) 200000)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (206091) 500000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (420671) 1000000), (mkRat (441077) 500000)), ((mkRat (170757) 500000), (mkRat (427447) 500000))]
theorem bittt_node_rpmpmmpppmmmpStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage0Input bittt_node_rpmpmmpppmmmpStage0CutData1 = some bittt_node_rpmpmmpppmmmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage0CutData2 : List Cut := (bittt_node_rpmpmmpppmmmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpppmmmpStage0CutBox2 : Box := [((mkRat (363769) 1000000), 1), ((mkRat (363769) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (269847) 1000000)), ((mkRat (49107) 250000), (mkRat (159443) 200000)), ((mkRat (21957) 200000), (mkRat (638467) 1000000)), ((mkRat (103303) 500000), (mkRat (817659) 1000000)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (413491) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (420671) 1000000), (mkRat (441077) 500000)), ((mkRat (68427) 200000), (mkRat (427447) 500000))]
theorem bittt_node_rpmpmmpppmmmpStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage0CutBox1 bittt_node_rpmpmmpppmmmpStage0CutData2 = some bittt_node_rpmpmmpppmmmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage0CutData3 : List Cut := (bittt_node_rpmpmmpppmmmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpppmmmpStage0CutBox3 : Box := [((mkRat (363769) 1000000), 1), ((mkRat (363769) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (269847) 1000000)), ((mkRat (49107) 250000), (mkRat (159443) 200000)), ((mkRat (21957) 200000), (mkRat (221403) 1000000)), ((mkRat (103303) 500000), (mkRat (817659) 1000000)), ((mkRat (298207) 1000000), (mkRat (44059) 50000)), ((mkRat (886277) 1000000), 1), ((mkRat (80647) 200000), (mkRat (11027) 12500)), ((mkRat (413491) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (211633) 500000), (mkRat (441077) 500000)), ((mkRat (68427) 200000), (mkRat (427447) 500000))]
theorem bittt_node_rpmpmmpppmmmpStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage0CutBox2 bittt_node_rpmpmmpppmmmpStage0CutData3 = some bittt_node_rpmpmmpppmmmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage0CutData4 : List Cut := (bittt_node_rpmpmmpppmmmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpppmmmpStage0CutBox4 : Box := [((mkRat (363769) 1000000), (mkRat (979049) 1000000)), ((mkRat (363769) 1000000), (mkRat (45077) 50000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (269847) 1000000)), ((mkRat (49107) 250000), (mkRat (705457) 1000000)), ((mkRat (21957) 200000), (mkRat (221403) 1000000)), ((mkRat (103303) 500000), (mkRat (817659) 1000000)), ((mkRat (298207) 1000000), (mkRat (44059) 50000)), ((mkRat (886277) 1000000), 1), ((mkRat (16581) 40000), (mkRat (11027) 12500)), ((mkRat (413491) 1000000), (mkRat (441077) 500000)), ((mkRat (7029) 10000), 1), ((mkRat (211633) 500000), (mkRat (441077) 500000)), ((mkRat (68427) 200000), (mkRat (427447) 500000))]
theorem bittt_node_rpmpmmpppmmmpStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage0CutBox3 bittt_node_rpmpmmpppmmmpStage0CutData4 = some bittt_node_rpmpmmpppmmmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage0CutData5 : List Cut := (bittt_node_rpmpmmpppmmmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpppmmmpStage0CutBox5 : Box := [((mkRat (363769) 1000000), (mkRat (979049) 1000000)), ((mkRat (26253) 62500), (mkRat (45077) 50000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (269847) 1000000)), ((mkRat (49107) 250000), (mkRat (705457) 1000000)), ((mkRat (111267) 1000000), (mkRat (221403) 1000000)), ((mkRat (105637) 500000), (mkRat (817659) 1000000)), ((mkRat (30947) 100000), (mkRat (44059) 50000)), ((mkRat (886277) 1000000), 1), ((mkRat (16581) 40000), (mkRat (11027) 12500)), ((mkRat (413491) 1000000), (mkRat (441077) 500000)), ((mkRat (7029) 10000), 1), ((mkRat (211633) 500000), (mkRat (441077) 500000)), ((mkRat (68427) 200000), (mkRat (213639) 250000))]
theorem bittt_node_rpmpmmpppmmmpStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage0CutBox4 bittt_node_rpmpmmpppmmmpStage0CutData5 = some bittt_node_rpmpmmpppmmmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage0CutData6 : List Cut := (bittt_node_rpmpmmpppmmmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpppmmmpStage0CutBox6 : Box := [((mkRat (363769) 1000000), (mkRat (979049) 1000000)), ((mkRat (26253) 62500), (mkRat (45077) 50000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (22279) 100000)), ((mkRat (217209) 1000000), (mkRat (84887) 125000)), ((mkRat (111267) 1000000), (mkRat (218703) 1000000)), ((mkRat (105637) 500000), (mkRat (817659) 1000000)), ((mkRat (30947) 100000), (mkRat (44059) 50000)), ((mkRat (886277) 1000000), 1), ((mkRat (16581) 40000), (mkRat (11027) 12500)), ((mkRat (413491) 1000000), (mkRat (441077) 500000)), ((mkRat (7029) 10000), 1), ((mkRat (211633) 500000), (mkRat (441077) 500000)), ((mkRat (42797) 125000), (mkRat (213639) 250000))]
theorem bittt_node_rpmpmmpppmmmpStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage0CutBox5 bittt_node_rpmpmmpppmmmpStage0CutData6 = some bittt_node_rpmpmmpppmmmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage0CutData7 : List Cut := (bittt_node_rpmpmmpppmmmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpppmmmpStage0CutBox7 : Box := [((mkRat (26253) 62500), (mkRat (979049) 1000000)), ((mkRat (26253) 62500), (mkRat (45077) 50000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (22279) 100000)), ((mkRat (217209) 1000000), (mkRat (84887) 125000)), ((mkRat (111267) 1000000), (mkRat (218703) 1000000)), ((mkRat (105637) 500000), (mkRat (787063) 1000000)), ((mkRat (30947) 100000), (mkRat (848277) 1000000)), ((mkRat (222589) 250000), 1), ((mkRat (16581) 40000), (mkRat (11027) 12500)), ((mkRat (413491) 1000000), (mkRat (441077) 500000)), ((mkRat (7029) 10000), 1), ((mkRat (427257) 1000000), (mkRat (441077) 500000)), ((mkRat (42797) 125000), (mkRat (213639) 250000))]
theorem bittt_node_rpmpmmpppmmmpStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage0CutBox6 bittt_node_rpmpmmpppmmmpStage0CutData7 = some bittt_node_rpmpmmpppmmmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage0CutData8 : List Cut := (bittt_node_rpmpmmpppmmmpStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpppmmmpStage0CutBox8 : Box := [((mkRat (26253) 62500), (mkRat (979049) 1000000)), ((mkRat (26253) 62500), (mkRat (449059) 500000)), ((mkRat (25789) 250000), (mkRat (91249) 226750)), ((mkRat (9499) 100000), (mkRat (22279) 100000)), ((mkRat (217209) 1000000), (mkRat (84887) 125000)), ((mkRat (111267) 1000000), (mkRat (218703) 1000000)), ((mkRat (105637) 500000), (mkRat (787063) 1000000)), ((mkRat (30947) 100000), (mkRat (848277) 1000000)), ((mkRat (222589) 250000), 1), ((mkRat (444499) 1000000), (mkRat (11027) 12500)), ((mkRat (413491) 1000000), (mkRat (880617) 1000000)), ((mkRat (7029) 10000), 1), ((mkRat (427257) 1000000), (mkRat (441077) 500000)), ((mkRat (42797) 125000), (mkRat (213639) 250000))]
theorem bittt_node_rpmpmmpppmmmpStage0Cut8_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage0CutBox7 bittt_node_rpmpmmpppmmmpStage0CutData8 = some bittt_node_rpmpmmpppmmmpStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage0CutData9 : List Cut := (bittt_node_rpmpmmpppmmmpStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpppmmmpStage0CutBox9 : Box := [((mkRat (26253) 62500), (mkRat (479623) 500000)), ((mkRat (212617) 500000), (mkRat (449059) 500000)), ((mkRat (25789) 250000), (mkRat (91249) 226750)), ((mkRat (9499) 100000), (mkRat (22279) 100000)), ((mkRat (217209) 1000000), (mkRat (84887) 125000)), ((mkRat (111267) 1000000), (mkRat (218703) 1000000)), ((mkRat (105637) 500000), (mkRat (787063) 1000000)), ((mkRat (310649) 1000000), (mkRat (848277) 1000000)), ((mkRat (222589) 250000), 1), ((mkRat (444499) 1000000), (mkRat (110203) 125000)), ((mkRat (83203) 200000), (mkRat (880617) 1000000)), ((mkRat (7029) 10000), 1), ((mkRat (427257) 1000000), (mkRat (441077) 500000)), ((mkRat (42797) 125000), (mkRat (213639) 250000))]
theorem bittt_node_rpmpmmpppmmmpStage0Cut9_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage0CutBox8 bittt_node_rpmpmmpppmmmpStage0CutData9 = some bittt_node_rpmpmmpppmmmpStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage0CutData10 : List Cut := (bittt_node_rpmpmmpppmmmpStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpppmmmpStage0CutBox10 : Box := [((mkRat (26253) 62500), (mkRat (479623) 500000)), ((mkRat (212617) 500000), (mkRat (449059) 500000)), ((mkRat (25789) 250000), (mkRat (91249) 226750)), ((mkRat (9499) 100000), (mkRat (22279) 100000)), ((mkRat (55509) 250000), (mkRat (84887) 125000)), ((mkRat (57703) 500000), (mkRat (218703) 1000000)), ((mkRat (110249) 500000), (mkRat (787063) 1000000)), ((mkRat (310649) 1000000), (mkRat (848277) 1000000)), ((mkRat (222589) 250000), 1), ((mkRat (444499) 1000000), (mkRat (110203) 125000)), ((mkRat (83203) 200000), (mkRat (880617) 1000000)), ((mkRat (7029) 10000), 1), ((mkRat (427257) 1000000), (mkRat (176107) 200000)), ((mkRat (42797) 125000), (mkRat (426889) 500000))]
theorem bittt_node_rpmpmmpppmmmpStage0Cut10_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage0CutBox9 bittt_node_rpmpmmpppmmmpStage0CutData10 = some bittt_node_rpmpmmpppmmmpStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage0CutData11 : List Cut := (bittt_node_rpmpmmpppmmmpStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmpppmmmpStage0CutBox11 : Box := [((mkRat (26253) 62500), (mkRat (479623) 500000)), ((mkRat (212617) 500000), (mkRat (449059) 500000)), ((mkRat (25789) 250000), (mkRat (91249) 226750)), ((mkRat (9499) 100000), (mkRat (53611) 250000)), ((mkRat (55509) 250000), (mkRat (167019) 250000)), ((mkRat (57703) 500000), (mkRat (10827) 50000)), ((mkRat (110249) 500000), (mkRat (787063) 1000000)), ((mkRat (310649) 1000000), (mkRat (848277) 1000000)), ((mkRat (896531) 1000000), 1), ((mkRat (444499) 1000000), (mkRat (110203) 125000)), ((mkRat (83203) 200000), (mkRat (880617) 1000000)), ((mkRat (7029) 10000), 1), ((mkRat (427257) 1000000), (mkRat (176107) 200000)), ((mkRat (347087) 1000000), (mkRat (426889) 500000))]
theorem bittt_node_rpmpmmpppmmmpStage0Cut11_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage0CutBox10 bittt_node_rpmpmmpppmmmpStage0CutData11 = some bittt_node_rpmpmmpppmmmpStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage0CutData12 : List Cut := (bittt_node_rpmpmmpppmmmpStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmpppmmmpStage0CutBox12 : Box := [((mkRat (212617) 500000), (mkRat (479623) 500000)), ((mkRat (212617) 500000), (mkRat (449059) 500000)), ((mkRat (25789) 250000), (mkRat (100277) 250000)), ((mkRat (9499) 100000), (mkRat (53611) 250000)), ((mkRat (55509) 250000), (mkRat (167019) 250000)), ((mkRat (57703) 500000), (mkRat (10827) 50000)), ((mkRat (110249) 500000), (mkRat (193163) 250000)), ((mkRat (310649) 1000000), (mkRat (211459) 250000)), ((mkRat (896531) 1000000), 1), ((mkRat (444499) 1000000), (mkRat (110203) 125000)), ((mkRat (83203) 200000), (mkRat (880617) 1000000)), ((mkRat (7029) 10000), 1), ((mkRat (431389) 1000000), (mkRat (176107) 200000)), ((mkRat (347087) 1000000), (mkRat (426889) 500000))]
theorem bittt_node_rpmpmmpppmmmpStage0Cut12_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage0CutBox11 bittt_node_rpmpmmpppmmmpStage0CutData12 = some bittt_node_rpmpmmpppmmmpStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage0CutData13 : List Cut := (bittt_node_rpmpmmpppmmmpStage0.coordinate.updates.drop 60).take 4
def bittt_node_rpmpmmpppmmmpStage0CutBox13 : Box := [((mkRat (212617) 500000), (mkRat (479623) 500000)), ((mkRat (212617) 500000), (mkRat (449059) 500000)), ((mkRat (25789) 250000), (mkRat (100277) 250000)), ((mkRat (9499) 100000), (mkRat (53611) 250000)), ((mkRat (55509) 250000), (mkRat (167019) 250000)), ((mkRat (57703) 500000), (mkRat (10827) 50000)), ((mkRat (110249) 500000), (mkRat (193163) 250000)), ((mkRat (310649) 1000000), (mkRat (211459) 250000)), ((mkRat (896531) 1000000), 1), ((mkRat (448363) 1000000), (mkRat (881611) 1000000)), ((mkRat (83203) 200000), (mkRat (176107) 200000)), ((mkRat (17713) 25000), 1), ((mkRat (431389) 1000000), (mkRat (176107) 200000)), ((mkRat (347087) 1000000), (mkRat (426889) 500000))]
theorem bittt_node_rpmpmmpppmmmpStage0Cut13_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage0CutBox12 bittt_node_rpmpmmpppmmmpStage0CutData13 = some bittt_node_rpmpmmpppmmmpStage0CutBox13 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage0Input bittt_node_rpmpmmpppmmmpStage0.coordinate.updates = some bittt_node_rpmpmmpppmmmpStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppmmmpStage0CutData1 ++ (bittt_node_rpmpmmpppmmmpStage0CutData2 ++ (bittt_node_rpmpmmpppmmmpStage0CutData3 ++ (bittt_node_rpmpmmpppmmmpStage0CutData4 ++ (bittt_node_rpmpmmpppmmmpStage0CutData5 ++ (bittt_node_rpmpmmpppmmmpStage0CutData6 ++ (bittt_node_rpmpmmpppmmmpStage0CutData7 ++ (bittt_node_rpmpmmpppmmmpStage0CutData8 ++ (bittt_node_rpmpmmpppmmmpStage0CutData9 ++ (bittt_node_rpmpmmpppmmmpStage0CutData10 ++ (bittt_node_rpmpmmpppmmmpStage0CutData11 ++ (bittt_node_rpmpmmpppmmmpStage0CutData12 ++ (bittt_node_rpmpmmpppmmmpStage0CutData13))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpppmmmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppmmmpStage0CutBox13 = bittt_node_rpmpmmpppmmmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage0Input updates = some bittt_node_rpmpmmpppmmmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppmmmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpStage0Cut12_checked (bittt_node_rpmpmmpppmmmpStage0Cut13_checked))))))))))))))

theorem bittt_node_rpmpmmpppmmmpStage0Coordinate_checked :
    bittt_node_rpmpmmpppmmmpStage0.coordinate.check .bittt bittt_node_rpmpmmpppmmmpStage0Input bittt_node_rpmpmmpppmmmpStage0Facts5 bittt_node_rpmpmmpppmmmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmmmpStage0Factors_checked bittt_node_rpmpmmpppmmmpStage0Cuts_checked

theorem bittt_node_rpmpmmpppmmmpStage0_checked : bittt_node_rpmpmmpppmmmpStage0.check .bittt bittt_node_rpmpmmpppmmmpStage0Input (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmmmpStage0Signs_checked bittt_node_rpmpmmpppmmmpStage0Area_checked (bittt_node_rpmpmmpppmmmpStage0Records_eq ▸ bittt_node_rpmpmmpppmmmpStage0Coordinate_checked)

def bittt_node_rpmpmmpppmmmpStage1Input : Box := [((mkRat (212617) 500000), (mkRat (479623) 500000)), ((mkRat (212617) 500000), (mkRat (449059) 500000)), ((mkRat (25789) 250000), (mkRat (100277) 250000)), ((mkRat (9499) 100000), (mkRat (53611) 250000)), ((mkRat (55509) 250000), (mkRat (167019) 250000)), ((mkRat (57703) 500000), (mkRat (10827) 50000)), ((mkRat (110249) 500000), (mkRat (193163) 250000)), ((mkRat (310649) 1000000), (mkRat (211459) 250000)), ((mkRat (896531) 1000000), 1), ((mkRat (448363) 1000000), (mkRat (881611) 1000000)), ((mkRat (83203) 200000), (mkRat (176107) 200000)), ((mkRat (17713) 25000), 1), ((mkRat (431389) 1000000), (mkRat (176107) 200000)), ((mkRat (347087) 1000000), (mkRat (426889) 500000))]

def bittt_node_rpmpmmpppmmmpStage1Facts0 : List SFact := (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))

def bittt_node_rpmpmmpppmmmpStage1SignData1 : List SignStep := (bittt_node_rpmpmmpppmmmpStage1.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmpStage1Facts1 : List SFact := bittt_node_rpmpmmpppmmmpStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpStage1Facts0
theorem bittt_node_rpmpmmpppmmmpStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpStage1Input bittt_node_rpmpmmpppmmmpStage1Facts0 bittt_node_rpmpmmpppmmmpStage1SignData1 = some bittt_node_rpmpmmpppmmmpStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage1SignData2 : List SignStep := (bittt_node_rpmpmmpppmmmpStage1.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmpStage1Facts2 : List SFact := bittt_node_rpmpmmpppmmmpStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpStage1Facts1
theorem bittt_node_rpmpmmpppmmmpStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpStage1Input bittt_node_rpmpmmpppmmmpStage1Facts1 bittt_node_rpmpmmpppmmmpStage1SignData2 = some bittt_node_rpmpmmpppmmmpStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage1SignData3 : List SignStep := (bittt_node_rpmpmmpppmmmpStage1.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmpStage1Facts3 : List SFact := bittt_node_rpmpmmpppmmmpStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpStage1Facts2
theorem bittt_node_rpmpmmpppmmmpStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpStage1Input bittt_node_rpmpmmpppmmmpStage1Facts2 bittt_node_rpmpmmpppmmmpStage1SignData3 = some bittt_node_rpmpmmpppmmmpStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage1SignData4 : List SignStep := (bittt_node_rpmpmmpppmmmpStage1.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmpStage1Facts4 : List SFact := bittt_node_rpmpmmpppmmmpStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpStage1Facts3
theorem bittt_node_rpmpmmpppmmmpStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpStage1Input bittt_node_rpmpmmpppmmmpStage1Facts3 bittt_node_rpmpmmpppmmmpStage1SignData4 = some bittt_node_rpmpmmpppmmmpStage1Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage1SignData5 : List SignStep := (bittt_node_rpmpmmpppmmmpStage1.signs.drop 32).take 2
def bittt_node_rpmpmmpppmmmpStage1Facts5 : List SFact := bittt_node_rpmpmmpppmmmpStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpStage1Facts4
theorem bittt_node_rpmpmmpppmmmpStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpStage1Input bittt_node_rpmpmmpppmmmpStage1Facts4 bittt_node_rpmpmmpppmmmpStage1SignData5 = some bittt_node_rpmpmmpppmmmpStage1Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpStage1Input bittt_node_rpmpmmpppmmmpStage1Facts0 bittt_node_rpmpmmpppmmmpStage1.signs = some bittt_node_rpmpmmpppmmmpStage1Facts5 := by
  let chunks := bittt_node_rpmpmmpppmmmpStage1SignData1 ++ (bittt_node_rpmpmmpppmmmpStage1SignData2 ++ (bittt_node_rpmpmmpppmmmpStage1SignData3 ++ (bittt_node_rpmpmmpppmmmpStage1SignData4 ++ (bittt_node_rpmpmmpppmmmpStage1SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmpStage1Input bittt_node_rpmpmmpppmmmpStage1Facts0 steps = some bittt_node_rpmpmmpppmmmpStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmpStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpStage1Signs3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpStage1Signs4_checked (bittt_node_rpmpmmpppmmmpStage1Signs5_checked)))))

theorem bittt_node_rpmpmmpppmmmpStage1Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpStage1Input bittt_node_rpmpmmpppmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpStage1Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmpStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpStage1Input bittt_node_rpmpmmpppmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpStage1Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmpStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpStage1Input bittt_node_rpmpmmpppmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpStage1Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmpStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpStage1Input bittt_node_rpmpmmpppmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpStage1Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmpStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpStage1Input bittt_node_rpmpmmpppmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpStage1Seeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmpStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpStage1Input bittt_node_rpmpmmpppmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpStage1Seeds6_checked :
    (listSlice bittt_node_rpmpmmpppmmmpStage1.area.seeds (48,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpStage1Input bittt_node_rpmpmmpppmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpStage1Seeds_checked : bittt_node_rpmpmmpppmmmpStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpStage1Input bittt_node_rpmpmmpppmmmpStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmpStage1Seeds0_checked, bittt_node_rpmpmmpppmmmpStage1Seeds1_checked, bittt_node_rpmpmmpppmmmpStage1Seeds2_checked, bittt_node_rpmpmmpppmmmpStage1Seeds3_checked, bittt_node_rpmpmmpppmmmpStage1Seeds4_checked, bittt_node_rpmpmmpppmmmpStage1Seeds5_checked, bittt_node_rpmpmmpppmmmpStage1Seeds6_checked]

def bittt_node_rpmpmmpppmmmpStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (57124049753) 62500000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (176868702679) 250000000000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (13556095497) 125000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (21550884393) 125000000000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (152473562831) 500000000000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (479623) 500000))⟩,
    ⟨24, false, ((mkRat (449059) 500000))⟩,
    ⟨34, false, ((mkRat (24755030289) 25000000000))⟩,
    ⟨37, false, ((mkRat (197282112041) 250000000000))⟩,
    ⟨47, false, ((mkRat (95740999863) 100000000000))⟩,
    ⟨48, false, ((mkRat (2033081713) 2500000000))⟩,
    ⟨247, false, ((mkRat (216478185771) 250000000000))⟩,
    ⟨347, false, ((mkRat (14090191191) 20000000000))⟩,
    ⟨457, false, ((mkRat (392762783523) 500000000000))⟩,
    ⟨458, false, ((mkRat (69488839373) 100000000000))⟩,
    ⟨45, false, ((mkRat (309101) 500000))⟩,
    ⟨49, false, ((mkRat (77141) 100000))⟩,
    ⟨46, false, ((mkRat (58541) 100000))⟩,
    ⟨45, true, ((mkRat (191091) 1000000))⟩,
    ⟨134, true, ((mkRat (136427) 1000000))⟩,
    ⟨357, true, ((mkRat (73187) 500000))⟩,
    ⟨245, true, ((mkRat (54071) 500000))⟩,
    ⟨257, true, ((mkRat (124291) 1000000))⟩,
    ⟨245, true, ((mkRat (22171) 200000))⟩,
    ⟨359, true, ((mkRat (99791) 1000000))⟩,
    ⟨345, false, ((mkRat (706111) 1000000))⟩,
    ⟨37, true, ((mkRat (166187) 500000))⟩,
    ⟨39, true, ((mkRat (285791) 1000000))⟩,
    ⟨578, true, ((mkRat (126409) 1000000))⟩,
    ⟨359, true, ((mkRat (29199) 250000))⟩,
    ⟨46, true, ((mkRat (72773) 500000))⟩,
    ⟨467, true, ((mkRat (128151) 1000000))⟩,
    ⟨239, true, ((mkRat (102401) 1000000))⟩,
    ⟨39, true, ((mkRat (75699) 250000))⟩,
    ⟨78, true, ((mkRat (137267) 1000000))⟩,
    ⟨359, true, ((mkRat (24179) 200000))⟩,
    ⟨567, true, ((mkRat (41927) 250000))⟩,
    ⟨678, true, ((mkRat (3073) 31250))⟩,
    ⟨36, true, ((mkRat (148309) 500000))⟩,
    ⟨39, true, ((mkRat (61379) 200000))⟩,
    ⟨368, true, ((mkRat (76631) 500000))⟩,
    ⟨359, true, ((mkRat (121401) 1000000))⟩,
    ⟨568, true, ((mkRat (10073) 100000))⟩,
    ⟨39, true, ((mkRat (307401) 1000000))⟩,
    ⟨458, true, ((mkRat (28673) 100000))⟩,
    ⟨359, true, ((mkRat (121463) 1000000))⟩,
    ⟨39, true, ((mkRat (307463) 1000000))⟩,
    ⟨359, true, ((mkRat (121471) 1000000))⟩,
    ⟨39, true, ((mkRat (307471) 1000000))⟩,
    ⟨359, true, ((mkRat (1898) 15625))⟩,
    ⟨39, true, ((mkRat (19217) 62500))⟩]
theorem bittt_node_rpmpmmpppmmmpStage1Records_eq : bittt_node_rpmpmmpppmmmpStage1Records = bittt_node_rpmpmmpppmmmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmpStage1Area0_checked :
    bittt_node_rpmpmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpStage1Input bittt_node_rpmpmmpppmmmpStage1Facts5 bittt_node_rpmpmmpppmmmpStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpStage1Area1_checked :
    bittt_node_rpmpmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpStage1Input bittt_node_rpmpmmpppmmmpStage1Facts5 bittt_node_rpmpmmpppmmmpStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpStage1Area2_checked :
    bittt_node_rpmpmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpStage1Input bittt_node_rpmpmmpppmmmpStage1Facts5 bittt_node_rpmpmmpppmmmpStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpStage1Area_checked :
    bittt_node_rpmpmmpppmmmpStage1.area.check .bittt bittt_node_rpmpmmpppmmmpStage1Input bittt_node_rpmpmmpppmmmpStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmpStage1Records [(0, 12), (12, 12), (24, 12)] bittt_node_rpmpmmpppmmmpStage1Records_eq (by decide +kernel) bittt_node_rpmpmmpppmmmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmpStage1Area0_checked, bittt_node_rpmpmmpppmmmpStage1Area1_checked, bittt_node_rpmpmmpppmmmpStage1Area2_checked]

theorem bittt_node_rpmpmmpppmmmpStage1Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmmmpStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmpStage1Input bittt_node_rpmpmmpppmmmpStage1Facts5 bittt_node_rpmpmmpppmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpStage1Factors1_checked :
    (listSlice bittt_node_rpmpmmpppmmmpStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmpStage1Input bittt_node_rpmpmmpppmmmpStage1Facts5 bittt_node_rpmpmmpppmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpStage1Factors2_checked :
    (listSlice bittt_node_rpmpmmpppmmmpStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmpStage1Input bittt_node_rpmpmmpppmmmpStage1Facts5 bittt_node_rpmpmmpppmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpStage1Factors3_checked :
    (listSlice bittt_node_rpmpmmpppmmmpStage1.coordinate.factors (24,1)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmpStage1Input bittt_node_rpmpmmpppmmmpStage1Facts5 bittt_node_rpmpmmpppmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpStage1Factors_checked : bittt_node_rpmpmmpppmmmpStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmpStage1Input bittt_node_rpmpmmpppmmmpStage1Facts5 bittt_node_rpmpmmpppmmmpStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmpStage1Factors0_checked, bittt_node_rpmpmmpppmmmpStage1Factors1_checked, bittt_node_rpmpmmpppmmmpStage1Factors2_checked, bittt_node_rpmpmmpppmmmpStage1Factors3_checked]

def bittt_node_rpmpmmpppmmmpStage1CutData1 : List Cut := (bittt_node_rpmpmmpppmmmpStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppmmmpStage1CutBox1 : Box := [((mkRat (433679) 1000000), (mkRat (479623) 500000)), ((mkRat (212617) 500000), (mkRat (894243) 1000000)), ((mkRat (103549) 1000000), (mkRat (100277) 250000)), ((mkRat (96951) 1000000), (mkRat (53611) 250000)), ((mkRat (55509) 250000), (mkRat (167019) 250000)), ((mkRat (57703) 500000), (mkRat (10827) 50000)), ((mkRat (110249) 500000), (mkRat (193163) 250000)), ((mkRat (310649) 1000000), (mkRat (211459) 250000)), ((mkRat (896531) 1000000), 1), ((mkRat (448363) 1000000), (mkRat (881611) 1000000)), ((mkRat (83203) 200000), (mkRat (880473) 1000000)), ((mkRat (17713) 25000), 1), ((mkRat (431389) 1000000), (mkRat (176107) 200000)), ((mkRat (347087) 1000000), (mkRat (426889) 500000))]
theorem bittt_node_rpmpmmpppmmmpStage1Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage1Input bittt_node_rpmpmmpppmmmpStage1CutData1 = some bittt_node_rpmpmmpppmmmpStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage1CutData2 : List Cut := (bittt_node_rpmpmmpppmmmpStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpppmmmpStage1CutBox2 : Box := [((mkRat (433679) 1000000), (mkRat (119277) 125000)), ((mkRat (429481) 1000000), (mkRat (894243) 1000000)), ((mkRat (103549) 1000000), (mkRat (100277) 250000)), ((mkRat (96951) 1000000), (mkRat (53611) 250000)), ((mkRat (55509) 250000), (mkRat (167019) 250000)), ((mkRat (57703) 500000), (mkRat (10827) 50000)), ((mkRat (110249) 500000), (mkRat (193163) 250000)), ((mkRat (62399) 200000), (mkRat (211459) 250000)), ((mkRat (896531) 1000000), 1), ((mkRat (448363) 1000000), (mkRat (440653) 500000)), ((mkRat (13159) 31250), (mkRat (880473) 1000000)), ((mkRat (17713) 25000), 1), ((mkRat (431389) 1000000), (mkRat (176107) 200000)), ((mkRat (347087) 1000000), (mkRat (426889) 500000))]
theorem bittt_node_rpmpmmpppmmmpStage1Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage1CutBox1 bittt_node_rpmpmmpppmmmpStage1CutData2 = some bittt_node_rpmpmmpppmmmpStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage1CutData3 : List Cut := (bittt_node_rpmpmmpppmmmpStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpppmmmpStage1CutBox3 : Box := [((mkRat (433679) 1000000), (mkRat (119277) 125000)), ((mkRat (429481) 1000000), (mkRat (894243) 1000000)), ((mkRat (103549) 1000000), (mkRat (100277) 250000)), ((mkRat (96951) 1000000), (mkRat (53611) 250000)), ((mkRat (1397) 6250), (mkRat (167019) 250000)), ((mkRat (115991) 1000000), (mkRat (10827) 50000)), ((mkRat (223883) 1000000), (mkRat (193163) 250000)), ((mkRat (62399) 200000), (mkRat (211459) 250000)), ((mkRat (896531) 1000000), 1), ((mkRat (448363) 1000000), (mkRat (440653) 500000)), ((mkRat (13159) 31250), (mkRat (880473) 1000000)), ((mkRat (17713) 25000), 1), ((mkRat (431389) 1000000), (mkRat (440213) 500000)), ((mkRat (347087) 1000000), (mkRat (853059) 1000000))]
theorem bittt_node_rpmpmmpppmmmpStage1Cut3_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage1CutBox2 bittt_node_rpmpmmpppmmmpStage1CutData3 = some bittt_node_rpmpmmpppmmmpStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage1CutData4 : List Cut := (bittt_node_rpmpmmpppmmmpStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpppmmmpStage1CutBox4 : Box := [((mkRat (433679) 1000000), (mkRat (119277) 125000)), ((mkRat (429481) 1000000), (mkRat (894243) 1000000)), ((mkRat (103549) 1000000), (mkRat (100277) 250000)), ((mkRat (96951) 1000000), (mkRat (21361) 100000)), ((mkRat (1397) 6250), (mkRat (332319) 500000)), ((mkRat (115991) 1000000), (mkRat (10827) 50000)), ((mkRat (223883) 1000000), (mkRat (153359) 200000)), ((mkRat (1599) 5000), (mkRat (211459) 250000)), ((mkRat (896531) 1000000), 1), ((mkRat (448363) 1000000), (mkRat (440653) 500000)), ((mkRat (13159) 31250), (mkRat (880473) 1000000)), ((mkRat (17713) 25000), 1), ((mkRat (431389) 1000000), (mkRat (440213) 500000)), ((mkRat (352141) 1000000), (mkRat (853059) 1000000))]
theorem bittt_node_rpmpmmpppmmmpStage1Cut4_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage1CutBox3 bittt_node_rpmpmmpppmmmpStage1CutData4 = some bittt_node_rpmpmmpppmmmpStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage1CutData5 : List Cut := (bittt_node_rpmpmmpppmmmpStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpppmmmpStage1CutBox5 : Box := [((mkRat (433679) 1000000), (mkRat (119277) 125000)), ((mkRat (429481) 1000000), (mkRat (894243) 1000000)), ((mkRat (103549) 1000000), (mkRat (399807) 1000000)), ((mkRat (96951) 1000000), (mkRat (21361) 100000)), ((mkRat (1397) 6250), (mkRat (332319) 500000)), ((mkRat (115991) 1000000), (mkRat (214857) 1000000)), ((mkRat (223883) 1000000), (mkRat (153359) 200000)), ((mkRat (1599) 5000), (mkRat (13147) 15625)), ((mkRat (179801) 200000), 1), ((mkRat (448363) 1000000), (mkRat (440653) 500000)), ((mkRat (13159) 31250), (mkRat (880473) 1000000)), ((mkRat (17713) 25000), 1), ((mkRat (433597) 1000000), (mkRat (440213) 500000)), ((mkRat (352141) 1000000), (mkRat (853059) 1000000))]
theorem bittt_node_rpmpmmpppmmmpStage1Cut5_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage1CutBox4 bittt_node_rpmpmmpppmmmpStage1CutData5 = some bittt_node_rpmpmmpppmmmpStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage1CutData6 : List Cut := (bittt_node_rpmpmmpppmmmpStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpppmmmpStage1CutBox6 : Box := [((mkRat (108843) 250000), (mkRat (119277) 125000)), ((mkRat (429481) 1000000), (mkRat (894243) 1000000)), ((mkRat (51999) 500000), (mkRat (399807) 1000000)), ((mkRat (96951) 1000000), (mkRat (21361) 100000)), ((mkRat (1397) 6250), (mkRat (332319) 500000)), ((mkRat (115991) 1000000), (mkRat (214857) 1000000)), ((mkRat (223883) 1000000), (mkRat (153359) 200000)), ((mkRat (1599) 5000), (mkRat (13147) 15625)), ((mkRat (179801) 200000), 1), ((mkRat (449493) 1000000), (mkRat (440653) 500000)), ((mkRat (13159) 31250), (mkRat (440213) 500000)), ((mkRat (177323) 250000), 1), ((mkRat (433597) 1000000), (mkRat (440213) 500000)), ((mkRat (352141) 1000000), (mkRat (853059) 1000000))]
theorem bittt_node_rpmpmmpppmmmpStage1Cut6_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage1CutBox5 bittt_node_rpmpmmpppmmmpStage1CutData6 = some bittt_node_rpmpmmpppmmmpStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage1CutData7 : List Cut := (bittt_node_rpmpmmpppmmmpStage1.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpppmmmpStage1CutBox7 : Box := [((mkRat (108843) 250000), (mkRat (953653) 1000000)), ((mkRat (429481) 1000000), (mkRat (893869) 1000000)), ((mkRat (51999) 500000), (mkRat (399807) 1000000)), ((mkRat (48731) 500000), (mkRat (21361) 100000)), ((mkRat (1397) 6250), (mkRat (332319) 500000)), ((mkRat (115991) 1000000), (mkRat (214857) 1000000)), ((mkRat (223883) 1000000), (mkRat (153359) 200000)), ((mkRat (1599) 5000), (mkRat (13147) 15625)), ((mkRat (179801) 200000), 1), ((mkRat (449493) 1000000), (mkRat (881211) 1000000)), ((mkRat (13159) 31250), (mkRat (880357) 1000000)), ((mkRat (177323) 250000), 1), ((mkRat (433597) 1000000), (mkRat (440213) 500000)), ((mkRat (352141) 1000000), (mkRat (853059) 1000000))]
theorem bittt_node_rpmpmmpppmmmpStage1Cut7_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage1CutBox6 bittt_node_rpmpmmpppmmmpStage1CutData7 = some bittt_node_rpmpmmpppmmmpStage1CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage1CutData8 : List Cut := (bittt_node_rpmpmmpppmmmpStage1.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpppmmmpStage1CutBox8 : Box := [((mkRat (108843) 250000), (mkRat (953653) 1000000)), ((mkRat (216423) 500000), (mkRat (893869) 1000000)), ((mkRat (51999) 500000), (mkRat (399807) 1000000)), ((mkRat (48731) 500000), (mkRat (21361) 100000)), ((mkRat (1397) 6250), (mkRat (332319) 500000)), ((mkRat (115991) 1000000), (mkRat (214857) 1000000)), ((mkRat (225279) 1000000), (mkRat (153359) 200000)), ((mkRat (1599) 5000), (mkRat (13147) 15625)), ((mkRat (179801) 200000), 1), ((mkRat (449493) 1000000), (mkRat (881211) 1000000)), ((mkRat (421813) 1000000), (mkRat (880357) 1000000)), ((mkRat (177323) 250000), 1), ((mkRat (433597) 1000000), (mkRat (440171) 500000)), ((mkRat (352141) 1000000), (mkRat (852717) 1000000))]
theorem bittt_node_rpmpmmpppmmmpStage1Cut8_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage1CutBox7 bittt_node_rpmpmmpppmmmpStage1CutData8 = some bittt_node_rpmpmmpppmmmpStage1CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage1CutData9 : List Cut := (bittt_node_rpmpmmpppmmmpStage1.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpppmmmpStage1CutBox9 : Box := [((mkRat (108843) 250000), (mkRat (953653) 1000000)), ((mkRat (216423) 500000), (mkRat (893869) 1000000)), ((mkRat (51999) 500000), (mkRat (399807) 1000000)), ((mkRat (48731) 500000), (mkRat (21361) 100000)), ((mkRat (3502) 15625), (mkRat (332049) 500000)), ((mkRat (23249) 200000), (mkRat (214857) 1000000)), ((mkRat (225279) 1000000), (mkRat (153359) 200000)), ((mkRat (160023) 500000), (mkRat (13147) 15625)), ((mkRat (179801) 200000), 1), ((mkRat (449493) 1000000), (mkRat (881211) 1000000)), ((mkRat (421813) 1000000), (mkRat (880357) 1000000)), ((mkRat (177323) 250000), 1), ((mkRat (433597) 1000000), (mkRat (440171) 500000)), ((mkRat (70513) 200000), (mkRat (852717) 1000000))]
theorem bittt_node_rpmpmmpppmmmpStage1Cut9_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage1CutBox8 bittt_node_rpmpmmpppmmmpStage1CutData9 = some bittt_node_rpmpmmpppmmmpStage1CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage1CutData10 : List Cut := (bittt_node_rpmpmmpppmmmpStage1.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpppmmmpStage1CutBox10 : Box := [((mkRat (108843) 250000), (mkRat (953653) 1000000)), ((mkRat (216423) 500000), (mkRat (893869) 1000000)), ((mkRat (51999) 500000), (mkRat (399807) 1000000)), ((mkRat (48731) 500000), (mkRat (213253) 1000000)), ((mkRat (3502) 15625), (mkRat (332049) 500000)), ((mkRat (23249) 200000), (mkRat (107193) 500000)), ((mkRat (225279) 1000000), (mkRat (95643) 125000)), ((mkRat (160023) 500000), (mkRat (13147) 15625)), ((mkRat (899773) 1000000), 1), ((mkRat (449493) 1000000), (mkRat (881211) 1000000)), ((mkRat (421813) 1000000), (mkRat (880357) 1000000)), ((mkRat (177323) 250000), 1), ((mkRat (434269) 1000000), (mkRat (440171) 500000)), ((mkRat (70513) 200000), (mkRat (852717) 1000000))]
theorem bittt_node_rpmpmmpppmmmpStage1Cut10_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage1CutBox9 bittt_node_rpmpmmpppmmmpStage1CutData10 = some bittt_node_rpmpmmpppmmmpStage1CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage1CutData11 : List Cut := (bittt_node_rpmpmmpppmmmpStage1.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmpppmmmpStage1CutBox11 : Box := [((mkRat (108843) 250000), (mkRat (953653) 1000000)), ((mkRat (216423) 500000), (mkRat (893869) 1000000)), ((mkRat (51999) 500000), (mkRat (399467) 1000000)), ((mkRat (48731) 500000), (mkRat (213253) 1000000)), ((mkRat (3502) 15625), (mkRat (332049) 500000)), ((mkRat (23249) 200000), (mkRat (107193) 500000)), ((mkRat (225279) 1000000), (mkRat (95643) 125000)), ((mkRat (160023) 500000), (mkRat (210297) 250000)), ((mkRat (899773) 1000000), 1), ((mkRat (224807) 500000), (mkRat (881211) 1000000)), ((mkRat (421813) 1000000), (mkRat (440171) 500000)), ((mkRat (709701) 1000000), 1), ((mkRat (434269) 1000000), (mkRat (440171) 500000)), ((mkRat (70513) 200000), (mkRat (852717) 1000000))]
theorem bittt_node_rpmpmmpppmmmpStage1Cut11_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage1CutBox10 bittt_node_rpmpmmpppmmmpStage1CutData11 = some bittt_node_rpmpmmpppmmmpStage1CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage1CutData12 : List Cut := (bittt_node_rpmpmmpppmmmpStage1.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmpppmmmpStage1CutBox12 : Box := [((mkRat (436101) 1000000), (mkRat (953653) 1000000)), ((mkRat (216423) 500000), (mkRat (893753) 1000000)), ((mkRat (52021) 500000), (mkRat (399467) 1000000)), ((mkRat (97519) 1000000), (mkRat (213253) 1000000)), ((mkRat (3502) 15625), (mkRat (332049) 500000)), ((mkRat (23249) 200000), (mkRat (107193) 500000)), ((mkRat (225279) 1000000), (mkRat (95643) 125000)), ((mkRat (160023) 500000), (mkRat (210297) 250000)), ((mkRat (899773) 1000000), 1), ((mkRat (224807) 500000), (mkRat (2203) 2500)), ((mkRat (421813) 1000000), (mkRat (440171) 500000)), ((mkRat (709701) 1000000), 1), ((mkRat (434269) 1000000), (mkRat (440171) 500000)), ((mkRat (70513) 200000), (mkRat (852717) 1000000))]
theorem bittt_node_rpmpmmpppmmmpStage1Cut12_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage1CutBox11 bittt_node_rpmpmmpppmmmpStage1CutData12 = some bittt_node_rpmpmmpppmmmpStage1CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage1CutData13 : List Cut := (bittt_node_rpmpmmpppmmmpStage1.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmpppmmmpStage1CutBox13 : Box := [((mkRat (436101) 1000000), (mkRat (953391) 1000000)), ((mkRat (108449) 250000), (mkRat (893753) 1000000)), ((mkRat (52021) 500000), (mkRat (399467) 1000000)), ((mkRat (97519) 1000000), (mkRat (213253) 1000000)), ((mkRat (3502) 15625), (mkRat (332049) 500000)), ((mkRat (23249) 200000), (mkRat (107193) 500000)), ((mkRat (225503) 1000000), (mkRat (95643) 125000)), ((mkRat (160023) 500000), (mkRat (210297) 250000)), ((mkRat (899773) 1000000), 1), ((mkRat (224807) 500000), (mkRat (2203) 2500)), ((mkRat (105491) 250000), (mkRat (440171) 500000)), ((mkRat (709701) 1000000), 1), ((mkRat (434269) 1000000), (mkRat (440171) 500000)), ((mkRat (70513) 200000), (mkRat (426311) 500000))]
theorem bittt_node_rpmpmmpppmmmpStage1Cut13_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage1CutBox12 bittt_node_rpmpmmpppmmmpStage1CutData13 = some bittt_node_rpmpmmpppmmmpStage1CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage1CutData14 : List Cut := (bittt_node_rpmpmmpppmmmpStage1.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmpppmmmpStage1CutBox14 : Box := [((mkRat (436101) 1000000), (mkRat (953391) 1000000)), ((mkRat (108449) 250000), (mkRat (893753) 1000000)), ((mkRat (52021) 500000), (mkRat (399467) 1000000)), ((mkRat (97519) 1000000), (mkRat (213253) 1000000)), ((mkRat (224307) 1000000), (mkRat (663921) 1000000)), ((mkRat (58159) 500000), (mkRat (107193) 500000)), ((mkRat (225503) 1000000), (mkRat (95643) 125000)), ((mkRat (320079) 1000000), (mkRat (210297) 250000)), ((mkRat (899773) 1000000), 1), ((mkRat (224807) 500000), (mkRat (2203) 2500)), ((mkRat (105491) 250000), (mkRat (440171) 500000)), ((mkRat (709701) 1000000), 1), ((mkRat (434269) 1000000), (mkRat (440171) 500000)), ((mkRat (176327) 500000), (mkRat (426311) 500000))]
theorem bittt_node_rpmpmmpppmmmpStage1Cut14_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage1CutBox13 bittt_node_rpmpmmpppmmmpStage1CutData14 = some bittt_node_rpmpmmpppmmmpStage1CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage1CutData15 : List Cut := (bittt_node_rpmpmmpppmmmpStage1.coordinate.updates.drop 70).take 5
def bittt_node_rpmpmmpppmmmpStage1CutBox15 : Box := [((mkRat (436101) 1000000), (mkRat (953391) 1000000)), ((mkRat (108449) 250000), (mkRat (893753) 1000000)), ((mkRat (52021) 500000), (mkRat (399467) 1000000)), ((mkRat (97519) 1000000), (mkRat (4263) 20000)), ((mkRat (224307) 1000000), (mkRat (663921) 1000000)), ((mkRat (58159) 500000), (mkRat (214319) 1000000)), ((mkRat (225503) 1000000), (mkRat (191199) 250000)), ((mkRat (320079) 1000000), (mkRat (210297) 250000)), ((mkRat (449957) 500000), 1), ((mkRat (224807) 500000), (mkRat (2203) 2500)), ((mkRat (105491) 250000), (mkRat (440171) 500000)), ((mkRat (709701) 1000000), 1), ((mkRat (108597) 250000), (mkRat (440171) 500000)), ((mkRat (176327) 500000), (mkRat (426311) 500000))]
theorem bittt_node_rpmpmmpppmmmpStage1Cut15_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage1CutBox14 bittt_node_rpmpmmpppmmmpStage1CutData15 = some bittt_node_rpmpmmpppmmmpStage1CutBox15 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpStage1CutData16 : List Cut := (bittt_node_rpmpmmpppmmmpStage1.coordinate.updates.drop 75).take 4
def bittt_node_rpmpmmpppmmmpStage1CutBox16 : Box := [((mkRat (436101) 1000000), (mkRat (953391) 1000000)), ((mkRat (108449) 250000), (mkRat (893753) 1000000)), ((mkRat (52021) 500000), (mkRat (399429) 1000000)), ((mkRat (97519) 1000000), (mkRat (4263) 20000)), ((mkRat (224307) 1000000), (mkRat (663921) 1000000)), ((mkRat (58159) 500000), (mkRat (214319) 1000000)), ((mkRat (225503) 1000000), (mkRat (191199) 250000)), ((mkRat (320079) 1000000), (mkRat (420577) 500000)), ((mkRat (449957) 500000), 1), ((mkRat (449641) 1000000), (mkRat (2203) 2500)), ((mkRat (105491) 250000), (mkRat (440171) 500000)), ((mkRat (709743) 1000000), 1), ((mkRat (108597) 250000), (mkRat (440171) 500000)), ((mkRat (176327) 500000), (mkRat (426311) 500000))]
theorem bittt_node_rpmpmmpppmmmpStage1Cut16_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage1CutBox15 bittt_node_rpmpmmpppmmmpStage1CutData16 = some bittt_node_rpmpmmpppmmmpStage1CutBox16 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage1Input bittt_node_rpmpmmpppmmmpStage1.coordinate.updates = some bittt_node_rpmpmmpppmmmpStage1.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppmmmpStage1CutData1 ++ (bittt_node_rpmpmmpppmmmpStage1CutData2 ++ (bittt_node_rpmpmmpppmmmpStage1CutData3 ++ (bittt_node_rpmpmmpppmmmpStage1CutData4 ++ (bittt_node_rpmpmmpppmmmpStage1CutData5 ++ (bittt_node_rpmpmmpppmmmpStage1CutData6 ++ (bittt_node_rpmpmmpppmmmpStage1CutData7 ++ (bittt_node_rpmpmmpppmmmpStage1CutData8 ++ (bittt_node_rpmpmmpppmmmpStage1CutData9 ++ (bittt_node_rpmpmmpppmmmpStage1CutData10 ++ (bittt_node_rpmpmmpppmmmpStage1CutData11 ++ (bittt_node_rpmpmmpppmmmpStage1CutData12 ++ (bittt_node_rpmpmmpppmmmpStage1CutData13 ++ (bittt_node_rpmpmmpppmmmpStage1CutData14 ++ (bittt_node_rpmpmmpppmmmpStage1CutData15 ++ (bittt_node_rpmpmmpppmmmpStage1CutData16)))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpppmmmpStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppmmmpStage1CutBox16 = bittt_node_rpmpmmpppmmmpStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage1Input updates = some bittt_node_rpmpmmpppmmmpStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppmmmpStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpStage1Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpStage1Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpStage1Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpStage1Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpStage1Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpStage1Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpStage1Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpStage1Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpStage1Cut14_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpStage1Cut15_checked (bittt_node_rpmpmmpppmmmpStage1Cut16_checked)))))))))))))))))

theorem bittt_node_rpmpmmpppmmmpStage1Coordinate_checked :
    bittt_node_rpmpmmpppmmmpStage1.coordinate.check .bittt bittt_node_rpmpmmpppmmmpStage1Input bittt_node_rpmpmmpppmmmpStage1Facts5 bittt_node_rpmpmmpppmmmpStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmmmpStage1Factors_checked bittt_node_rpmpmmpppmmmpStage1Cuts_checked

theorem bittt_node_rpmpmmpppmmmpStage1_checked : bittt_node_rpmpmmpppmmmpStage1.check .bittt bittt_node_rpmpmmpppmmmpStage1Input (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmmmpStage1Signs_checked bittt_node_rpmpmmpppmmmpStage1Area_checked (bittt_node_rpmpmmpppmmmpStage1Records_eq ▸ bittt_node_rpmpmmpppmmmpStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
