module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmpmmpppmp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpppmpStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (4534341167) 113375000000)),
    .box (0, 3, 9) true ((mkRat (1529819173) 113375000000)),
    .box (0, 4, 5) false ((mkRat (18058139043) 226750000000)),
    .box (0, 4, 9) false ((mkRat (-4344731661) 56687500000)),
    .support ⟨(0, 1, 5), [], 7, ((1, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 6), [], 8, ((1, 6, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 4, 5), [], 7, ((4, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 4, ((0, 4, 6), false)⟩ 8 4 true,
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
    .line ⟨6, 8, 5, .triangle (0, 1, 2), 2, false⟩,
    .plucker ⟨6, 2, 3, 5, 9⟩ ((2, 6, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 8) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 7) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 8) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962204893) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [37, 22, 4], ⟨areaIndex (0, 4, 5), false, ((mkRat (619351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 8⟩), [1, 12, 2, 4, 38], ⟨areaIndex (0, 2, 5), true, ((mkRat (94043) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [3, 12, 4, 9, 38], ⟨areaIndex (0, 4, 5), true, ((mkRat (25199) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [38, 40, 4, 9, 3], ⟨areaIndex (0, 5, 8), false, ((mkRat (35039) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 7⟩), [23, 4, 22, 6, 37], ⟨areaIndex (3, 5, 7), true, ((mkRat (104693) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 8⟩), [24, 4, 22, 7, 37], ⟨areaIndex (3, 5, 8), true, ((mkRat (13843) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [24, 0, 16, 3, 39], ⟨areaIndex (1, 3, 4), true, ((mkRat (125763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 5, 6⟩), [21, 14, 2, 32, 43], ⟨areaIndex (2, 6, 8), true, ((mkRat (52221) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [46, 41, 3, 15, 0, 17, 33], ⟨areaIndex (2, 4, 5), true, ((mkRat (19683) 200000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 5), [3, 32, 22, 14, 4, 30, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (90849) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [47, 36, 14], ⟨areaIndex (0, 2, 6), false, ((mkRat (401279) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [24, 3, 38], ⟨areaIndex (0, 4, 8), true, ((mkRat (38713) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [44, 4, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (290693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [35, 48, 42, 41, 52, 18, 23], ⟨areaIndex (3, 5, 7), true, ((mkRat (129947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [50, 20, 10, 41, 8, 19, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (114553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, false⟩, [37, 22, 42, 4, 38, 51], ⟨areaIndex (0, 5, 8), false, ((mkRat (117323) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [38, 45, 12, 4, 3, 51], ⟨areaIndex (0, 4, 5), true, ((mkRat (257969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 2, true⟩, [38, 49, 14, 5, 34, 36], ⟨areaIndex (0, 2, 6), false, ((mkRat (11772) 15625))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [48, 41, 56], ⟨areaIndex (0, 2, 4), true, ((mkRat (450427) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [53, 4, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (315947) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [54, 4, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (300553) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [58], ⟨areaIndex (0, 1, 3), true, ((mkRat (450427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [35, 48, 56, 41, 59, 18, 23], ⟨areaIndex (3, 5, 7), true, ((mkRat (132433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [57, 20, 10, 41, 60, 19, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (5931) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [62, 4, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (318433) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [63, 4, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (15231) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [7, 0, 51, 61, 37], ⟨areaIndex (0, 1, 8), true, ((mkRat (135463) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [4, 66, 61, 12, 38], ⟨areaIndex (0, 1, 5), true, ((mkRat (71849) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [15, 41, 67], ⟨areaIndex (0, 1, 2), true, ((mkRat (330741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [35, 48, 56, 41, 64, 18, 23], ⟨areaIndex (3, 5, 7), true, ((mkRat (132677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [57, 20, 10, 41, 65, 19, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (59561) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [69, 4, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (318677) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [70, 4, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (152561) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [35, 48, 56, 41, 71, 18, 23], ⟨areaIndex (3, 5, 7), true, ((mkRat (132701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [57, 20, 10, 41, 72, 19, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (7449) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [73, 4, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (318701) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [74, 4, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (9537) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [35, 48, 56, 41, 75, 18, 23], ⟨areaIndex (3, 5, 7), true, ((mkRat (4147) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [57, 20, 10, 41, 76, 19, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (119191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 3, 7, false⟩, [55, 32, 14, 10, 75, 77, 26], ⟨areaIndex (3, 6, 7), true, ((mkRat (33769) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [78, 4, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (305191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [57, 20, 10, 41, 80, 19, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (14899) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [81, 4, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (38149) 125000))⟩⟩]⟩,
   ⟨[⟨.endpoint 2 (0, 2, 8) true, [((mkRat (-347) 500), []), (1, [1, 11])]⟩,
    ⟨.endpoint 68 (0, 1, 2) false, [((mkRat (-330741) 1000000), []), (1, [0, 1])]⟩,
    ⟨.endpoint 7 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 61 (0, 1, 3) false, [((mkRat (-450427) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 79 (3, 6, 7) false, [((mkRat (-33769) 250000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 14 (0, 6, 8) true, [((mkRat (-93) 1000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 5 (0, 3, 6) true, [((mkRat (-279) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 82 (0, 3, 9) true, [((mkRat (-38149) 125000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 56 (0, 4, 5) false, [((mkRat (-257969) 1000000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 49 (3, 6, 8) false, [((mkRat (-90849) 500000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 12 (0, 5, 8) true, [((mkRat (-279) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 29 (4, 5, 9) true, [((mkRat (-279) 1000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.endpoint 15 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 31 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 27 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 4 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 28 (4, 5, 8) true, [((mkRat (-279) 1000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩],
    [⟨0, 1, true, ((mkRat (347) 500))⟩,
    ⟨0, 11, true, ((mkRat (347) 500))⟩,
    ⟨1, 0, true, ((mkRat (330741) 1000000))⟩,
    ⟨2, 11, true, ((mkRat (146359) 200000))⟩,
    ⟨3, 0, true, ((mkRat (450427) 1000000))⟩,
    ⟨4, 6, false, ((mkRat (207209) 250000))⟩,
    ⟨5, 6, true, ((mkRat (214191) 1000000))⟩,
    ⟨6, 7, true, ((mkRat (298919) 1000000))⟩,
    ⟨7, 13, true, ((mkRat (172157) 500000))⟩,
    ⟨8, 4, true, ((mkRat (268179) 1000000))⟩,
    ⟨9, 6, false, ((mkRat (798757) 1000000))⟩,
    ⟨10, 4, true, ((mkRat (10113) 31250))⟩,
    ⟨11, 5, false, ((mkRat (604053) 1000000))⟩,
    ⟨11, 12, true, ((mkRat (221999) 500000))⟩,
    ⟨12, 0, true, ((mkRat (347) 500))⟩,
    ⟨13, 5, false, ((mkRat (72923) 125000))⟩,
    ⟨14, 13, false, ((mkRat (425931) 500000))⟩,
    ⟨15, 6, true, ((mkRat (221561) 1000000))⟩,
    ⟨16, 5, true, ((mkRat (15387) 125000))⟩,
    ⟨6, 7, true, ((mkRat (59921) 200000))⟩,
    ⟨7, 13, true, ((mkRat (346483) 1000000))⟩,
    ⟨9, 6, false, ((mkRat (31923) 40000))⟩,
    ⟨10, 4, true, ((mkRat (164513) 500000))⟩,
    ⟨11, 12, true, ((mkRat (451037) 1000000))⟩,
    ⟨13, 4, false, ((mkRat (24497) 31250))⟩,
    ⟨13, 5, false, ((mkRat (288987) 500000))⟩,
    ⟨17, 10, true, ((mkRat (102791) 250000))⟩,
    ⟨14, 13, false, ((mkRat (850947) 1000000))⟩,
    ⟨15, 6, true, ((mkRat (112043) 500000))⟩,
    ⟨16, 5, true, ((mkRat (123599) 1000000))⟩,
    ⟨6, 7, true, ((mkRat (299839) 1000000))⟩,
    ⟨7, 13, true, ((mkRat (173569) 500000))⟩,
    ⟨9, 6, false, ((mkRat (31881) 40000))⟩,
    ⟨10, 4, true, ((mkRat (329819) 1000000))⟩,
    ⟨11, 12, true, ((mkRat (56453) 125000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (329819) 1000000), (mkRat (24497) 31250)), ((mkRat (123599) 1000000), (mkRat (288987) 500000)), ((mkRat (112043) 500000), (mkRat (31881) 40000)), ((mkRat (299839) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (102791) 250000), (mkRat (441077) 500000)), ((mkRat (146359) 200000), 1), ((mkRat (56453) 125000), (mkRat (441077) 500000)), ((mkRat (173569) 500000), (mkRat (850947) 1000000))]⟩⟩

def bittt_node_rpmpmmpppmpStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (189569639) 9070000000)),
    .box (0, 3, 9) true ((mkRat (891064423) 113375000000)),
    .box (0, 4, 5) false ((mkRat (-5511727181) 56687500000)),
    .box (0, 4, 9) false ((mkRat (-24757679197) 226750000000)),
    .box (1, 5, 8) true ((mkRat (4590634257) 125000000000)),
    .support ⟨(0, 1, 5), [], 7, ((1, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 6), [], 8, ((1, 6, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 4, 5), [], 7, ((4, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 4, ((0, 4, 6), false)⟩ 8 4 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨6, 8, 5, .triangle (0, 1, 2), 2, false⟩,
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (266424189) 1000000000)),
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (345807677377) 500000000000)),
    .plucker ⟨6, 2, 3, 5, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 0, 1, 5, 9⟩ ((0, 8, 9), false),
    .plucker ⟨8, 0, 5, 6, 9⟩ ((6, 8, 9), false)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 8) false, ((mkRat (35668477) 125000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (347) 500))),
    (.cost (0, 2, 8) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [5, 6, 9], ((mkRat (823) 1000))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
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
    (.cost (3, 5, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 8) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (240440437) 250000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (162819413) 200000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (345807677377) 500000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [40, 20, 7], ⟨areaIndex (0, 4, 5), false, ((mkRat (619351) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [42, 25, 13], ⟨areaIndex (0, 3, 6), false, ((mkRat (294881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [7, 2, 0, 11, 42], ⟨areaIndex (0, 1, 5), true, ((mkRat (57229) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 8⟩), [3, 11, 5, 7, 42], ⟨areaIndex (0, 2, 5), true, ((mkRat (47043) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [17, 8, 27, 3, 41], ⟨areaIndex (2, 3, 8), true, ((mkRat (103127) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [23, 1, 15, 6, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (127609) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [50, 48, 6, 14, 1, 16, 37], ⟨areaIndex (2, 4, 5), true, ((mkRat (49297) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 8), [3, 35, 49, 10, 8, 19, 39], ⟨areaIndex (3, 5, 6), true, ((mkRat (47389) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 4 5), [4, 35, 51, 13, 48, 32, 45], ⟨areaIndex (2, 6, 8), true, ((mkRat (133141) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [53, 39, 13], ⟨areaIndex (0, 2, 6), false, ((mkRat (773859) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [52, 7, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (140389) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [54, 19, 10, 48, 9, 18, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (14419) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [42, 24, 11, 7, 40, 23], ⟨areaIndex (3, 4, 5), false, ((mkRat (9077) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 6, true⟩, [42, 24, 11, 7, 46, 25], ⟨areaIndex (3, 5, 6), false, ((mkRat (33467) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 2, true⟩, [42, 25, 13, 55, 38, 39], ⟨areaIndex (0, 2, 6), false, ((mkRat (652123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [57, 30, 52, 21, 0, 1, 47], ⟨areaIndex (0, 1, 6), true, ((mkRat (210971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [44, 35, 32, 30, 6, 7, 8], ⟨areaIndex (0, 3, 6), true, ((mkRat (291347) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [56, 7, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (37669) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 8⟩), [21, 35, 25, 30, 58], ⟨areaIndex (4, 6, 8), true, ((mkRat (103373) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [30, 63, 35], ⟨areaIndex (4, 5, 8), true, ((mkRat (289373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [59, 19, 10, 48, 62, 18, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (122713) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [65, 7, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (308713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [59, 19, 10, 48, 66, 18, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (123763) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [67, 7, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (309763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [59, 19, 10, 48, 68, 18, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (15489) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [69, 7, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (38739) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [59, 19, 10, 48, 70, 18, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (61967) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [71, 7, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (154967) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [59, 19, 10, 48, 72, 18, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (123937) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [73, 7, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (309937) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [29, 73, 36], ⟨areaIndex (3, 5, 8), true, ((mkRat (309937) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 8 (0, 3, 8) true, [((mkRat (-823) 1000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 15 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 14 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 64 (4, 5, 8) true, [((mkRat (-289373) 1000000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 63 (4, 6, 8) true, [((mkRat (-103373) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 60 (0, 1, 6) false, [((mkRat (-210971) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 34 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 30 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 35 (5, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [4, 11]), (1, [5, 6]), (-1, [5, 10]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 7 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 61 (0, 3, 6) true, [((mkRat (-291347) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 74 (0, 3, 9) true, [((mkRat (-309937) 1000000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 75 (3, 5, 8) false, [((mkRat (-309937) 1000000), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 25 (3, 6, 8) false, [((mkRat (-279) 1000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 11 (0, 5, 8) true, [((mkRat (-279) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 31 (4, 5, 9) true, [((mkRat (-279) 1000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (0, 2, 3, 8) [5, 6, 9] false), [((mkRat (-93) 91), []), (1, [1, 2]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [9] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 10]), (-1, [4, 11]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 22 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 33 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 28 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 46 (0, 3, 6) true, [((mkRat (294881) 500000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (0, 3, 7, 8) [5, 6, 9] false), [((mkRat (-93) 91), []), (-1, [2, 8]), (1, [8, 11]), (1, [9]), (-1, [9, 10])]⟩],
    [⟨0, 11, true, ((mkRat (430619) 500000))⟩,
    ⟨1, 0, false, ((mkRat (461271) 500000))⟩,
    ⟨2, 4, false, ((mkRat (23913) 31250))⟩,
    ⟨2, 5, false, ((mkRat (525271) 1000000))⟩,
    ⟨3, 10, true, ((mkRat (423183) 1000000))⟩,
    ⟨4, 7, false, ((mkRat (54313) 62500))⟩,
    ⟨5, 6, true, ((mkRat (57171) 250000))⟩,
    ⟨6, 13, false, ((mkRat (850871) 1000000))⟩,
    ⟨7, 6, true, ((mkRat (14657) 62500))⟩,
    ⟨8, 6, false, ((mkRat (152379) 200000))⟩,
    ⟨9, 5, true, ((mkRat (123673) 1000000))⟩,
    ⟨10, 7, true, ((mkRat (78289) 250000))⟩,
    ⟨11, 13, true, ((mkRat (175969) 500000))⟩,
    ⟨12, 4, false, ((mkRat (750409) 1000000))⟩,
    ⟨13, 6, false, ((mkRat (165947) 250000))⟩,
    ⟨14, 4, true, ((mkRat (41417) 125000))⟩,
    ⟨15, 12, true, ((mkRat (451933) 1000000))⟩,
    ⟨16, 1, false, ((mkRat (461271) 500000))⟩,
    ⟨17, 10, false, ((mkRat (108491) 125000))⟩,
    ⟨18, 4, false, ((mkRat (172549) 250000))⟩,
    ⟨19, 8, true, ((mkRat (605197) 1000000))⟩,
    ⟨20, 2, true, ((mkRat (12601) 125000))⟩,
    ⟨0, 11, true, ((mkRat (43283) 50000))⟩,
    ⟨21, 3, true, ((mkRat (12601) 125000))⟩,
    ⟨22, 9, true, ((mkRat (205543) 500000))⟩,
    ⟨23, 9, false, ((mkRat (54923) 62500))⟩,
    ⟨1, 0, false, ((mkRat (14318) 15625))⟩,
    ⟨2, 5, false, ((mkRat (486431) 1000000))⟩,
    ⟨3, 10, true, ((mkRat (431019) 1000000))⟩,
    ⟨4, 7, false, ((mkRat (432623) 500000))⟩,
    ⟨24, 12, false, ((mkRat (880457) 1000000))⟩,
    ⟨6, 13, false, ((mkRat (424617) 500000))⟩,
    ⟨7, 6, true, ((mkRat (242381) 1000000))⟩,
    ⟨9, 5, true, ((mkRat (126401) 1000000))⟩,
    ⟨10, 7, true, ((mkRat (15789) 50000))⟩,
    ⟨25, 7, false, ((mkRat (171377) 200000))⟩,
    ⟨11, 13, true, ((mkRat (71099) 200000))⟩,
    ⟨13, 6, false, ((mkRat (658147) 1000000))⟩,
    ⟨14, 4, true, ((mkRat (333481) 1000000))⟩,
    ⟨15, 12, true, ((mkRat (460331) 1000000))⟩,
    ⟨16, 1, false, ((mkRat (14318) 15625))⟩,
    ⟨26, 2, false, ((mkRat (397233) 1000000))⟩,
    ⟨26, 3, false, ((mkRat (397233) 1000000))⟩,
    ⟨17, 10, false, ((mkRat (34441) 40000))⟩,
    ⟨27, 10, false, ((mkRat (34411) 40000))⟩,
    ⟨18, 4, false, ((mkRat (170611) 250000))⟩,
    ⟨19, 8, true, ((mkRat (618983) 1000000))⟩,
    ⟨20, 2, true, ((mkRat (101489) 1000000))⟩,
    ⟨0, 11, true, ((mkRat (866743) 1000000))⟩,
    ⟨21, 3, true, ((mkRat (101489) 1000000))⟩,
    ⟨22, 9, true, ((mkRat (206001) 500000))⟩,
    ⟨23, 9, false, ((mkRat (219359) 250000))⟩,
    ⟨1, 0, false, ((mkRat (913473) 1000000))⟩,
    ⟨2, 5, false, ((mkRat (479551) 1000000))⟩,
    ⟨3, 10, true, ((mkRat (432731) 1000000))⟩,
    ⟨24, 12, false, ((mkRat (880147) 1000000))⟩,
    ⟨6, 13, false, ((mkRat (847547) 1000000))⟩,
    ⟨7, 6, true, ((mkRat (4919) 20000))⟩,
    ⟨9, 5, true, ((mkRat (31711) 250000))⟩,
    ⟨10, 7, true, ((mkRat (79077) 250000))⟩,
    ⟨25, 7, false, ((mkRat (532) 625))⟩,
    ⟨11, 13, true, ((mkRat (71331) 200000))⟩,
    ⟨13, 6, false, ((mkRat (656081) 1000000))⟩,
    ⟨14, 4, true, ((mkRat (333889) 1000000))⟩,
    ⟨15, 12, true, ((mkRat (115399) 250000))⟩,
    ⟨16, 1, false, ((mkRat (913473) 1000000))⟩,
    ⟨26, 2, false, ((mkRat (49597) 125000))⟩,
    ⟨26, 3, false, ((mkRat (49597) 125000))⟩,
    ⟨17, 10, false, ((mkRat (429041) 500000))⟩,
    ⟨18, 4, false, ((mkRat (10637) 15625))⟩,
    ⟨19, 8, true, ((mkRat (620563) 1000000))⟩],
    [((mkRat (347) 500), (mkRat (913473) 1000000)), ((mkRat (347) 500), (mkRat (913473) 1000000)), ((mkRat (101489) 1000000), (mkRat (49597) 125000)), ((mkRat (101489) 1000000), (mkRat (49597) 125000)), ((mkRat (333889) 1000000), (mkRat (10637) 15625)), ((mkRat (31711) 250000), (mkRat (479551) 1000000)), ((mkRat (4919) 20000), (mkRat (656081) 1000000)), ((mkRat (79077) 250000), (mkRat (532) 625)), ((mkRat (620563) 1000000), 1), ((mkRat (206001) 500000), (mkRat (219359) 250000)), ((mkRat (432731) 1000000), (mkRat (429041) 500000)), ((mkRat (866743) 1000000), 1), ((mkRat (115399) 250000), (mkRat (880147) 1000000)), ((mkRat (71331) 200000), (mkRat (847547) 1000000))]⟩⟩

def bittt_node_rpmpmmpppmpStage0Input : Box := [((mkRat (163579) 500000), 1), ((mkRat (163579) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (180509) 1000000), (mkRat (159443) 200000)), ((mkRat (21957) 200000), (mkRat (646457) 1000000)), ((mkRat (103303) 500000), (mkRat (26263) 31250)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (406399) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (420671) 1000000), (mkRat (441077) 500000)), ((mkRat (5336) 15625), (mkRat (427447) 500000))]

def bittt_node_rpmpmmpppmpStage0Facts0 : List SFact := (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))

def bittt_node_rpmpmmpppmpStage0SignData1 : List SignStep := (bittt_node_rpmpmmpppmpStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpppmpStage0Facts1 : List SFact := bittt_node_rpmpmmpppmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpStage0Facts0
theorem bittt_node_rpmpmmpppmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpStage0Input bittt_node_rpmpmmpppmpStage0Facts0 bittt_node_rpmpmmpppmpStage0SignData1 = some bittt_node_rpmpmmpppmpStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmpStage0SignData2 : List SignStep := (bittt_node_rpmpmmpppmpStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpppmpStage0Facts2 : List SFact := bittt_node_rpmpmmpppmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpStage0Facts1
theorem bittt_node_rpmpmmpppmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpStage0Input bittt_node_rpmpmmpppmpStage0Facts1 bittt_node_rpmpmmpppmpStage0SignData2 = some bittt_node_rpmpmmpppmpStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmpStage0SignData3 : List SignStep := (bittt_node_rpmpmmpppmpStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpppmpStage0Facts3 : List SFact := bittt_node_rpmpmmpppmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpStage0Facts2
theorem bittt_node_rpmpmmpppmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpStage0Input bittt_node_rpmpmmpppmpStage0Facts2 bittt_node_rpmpmmpppmpStage0SignData3 = some bittt_node_rpmpmmpppmpStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmpStage0SignData4 : List SignStep := (bittt_node_rpmpmmpppmpStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpppmpStage0Facts4 : List SFact := bittt_node_rpmpmmpppmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpStage0Facts3
theorem bittt_node_rpmpmmpppmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpStage0Input bittt_node_rpmpmmpppmpStage0Facts3 bittt_node_rpmpmmpppmpStage0SignData4 = some bittt_node_rpmpmmpppmpStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmpStage0SignData5 : List SignStep := (bittt_node_rpmpmmpppmpStage0.signs.drop 32).take 1
def bittt_node_rpmpmmpppmpStage0Facts5 : List SFact := bittt_node_rpmpmmpppmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpStage0Facts4
theorem bittt_node_rpmpmmpppmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpStage0Input bittt_node_rpmpmmpppmpStage0Facts4 bittt_node_rpmpmmpppmpStage0SignData5 = some bittt_node_rpmpmmpppmpStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpStage0Input bittt_node_rpmpmmpppmpStage0Facts0 bittt_node_rpmpmmpppmpStage0.signs = some bittt_node_rpmpmmpppmpStage0Facts5 := by
  let chunks := bittt_node_rpmpmmpppmpStage0SignData1 ++ (bittt_node_rpmpmmpppmpStage0SignData2 ++ (bittt_node_rpmpmmpppmpStage0SignData3 ++ (bittt_node_rpmpmmpppmpStage0SignData4 ++ (bittt_node_rpmpmmpppmpStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpppmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmpStage0Input bittt_node_rpmpmmpppmpStage0Facts0 steps = some bittt_node_rpmpmmpppmpStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmpStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmpStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmpStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmpppmpStage0Signs4_checked (bittt_node_rpmpmmpppmpStage0Signs5_checked)))))

theorem bittt_node_rpmpmmpppmpStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpStage0Input bittt_node_rpmpmmpppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpStage0Input bittt_node_rpmpmmpppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpStage0Input bittt_node_rpmpmmpppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpStage0Input bittt_node_rpmpmmpppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpStage0Input bittt_node_rpmpmmpppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpStage0Seeds_checked : bittt_node_rpmpmmpppmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpStage0Input bittt_node_rpmpmmpppmpStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmpStage0Seeds0_checked, bittt_node_rpmpmmpppmpStage0Seeds1_checked, bittt_node_rpmpmmpppmpStage0Seeds2_checked, bittt_node_rpmpmmpppmpStage0Seeds3_checked, bittt_node_rpmpmmpppmpStage0Seeds4_checked]

def bittt_node_rpmpmmpppmpStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨28, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (279) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨48, true, ((mkRat (93) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨258, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨28, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨38, false, ((mkRat (962204893) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨45, false, ((mkRat (619351) 1000000))⟩,
    ⟨25, true, ((mkRat (94043) 1000000))⟩,
    ⟨45, true, ((mkRat (25199) 100000))⟩,
    ⟨58, false, ((mkRat (35039) 50000))⟩,
    ⟨357, true, ((mkRat (104693) 1000000))⟩,
    ⟨358, true, ((mkRat (13843) 62500))⟩,
    ⟨134, true, ((mkRat (125763) 1000000))⟩,
    ⟨268, true, ((mkRat (52221) 500000))⟩,
    ⟨245, true, ((mkRat (19683) 200000))⟩,
    ⟨368, true, ((mkRat (90849) 500000))⟩,
    ⟨26, false, ((mkRat (401279) 500000))⟩,
    ⟨48, true, ((mkRat (38713) 250000))⟩,
    ⟨37, true, ((mkRat (290693) 1000000))⟩,
    ⟨357, true, ((mkRat (129947) 1000000))⟩,
    ⟨359, true, ((mkRat (114553) 1000000))⟩,
    ⟨58, false, ((mkRat (117323) 200000))⟩,
    ⟨45, true, ((mkRat (257969) 1000000))⟩,
    ⟨26, false, ((mkRat (11772) 15625))⟩,
    ⟨24, true, ((mkRat (450427) 1000000))⟩,
    ⟨37, true, ((mkRat (315947) 1000000))⟩,
    ⟨39, true, ((mkRat (300553) 1000000))⟩,
    ⟨13, true, ((mkRat (450427) 1000000))⟩,
    ⟨357, true, ((mkRat (132433) 1000000))⟩,
    ⟨359, true, ((mkRat (5931) 50000))⟩,
    ⟨37, true, ((mkRat (318433) 1000000))⟩,
    ⟨39, true, ((mkRat (15231) 50000))⟩,
    ⟨18, true, ((mkRat (135463) 1000000))⟩,
    ⟨15, true, ((mkRat (71849) 500000))⟩,
    ⟨12, true, ((mkRat (330741) 1000000))⟩,
    ⟨357, true, ((mkRat (132677) 1000000))⟩,
    ⟨359, true, ((mkRat (59561) 500000))⟩,
    ⟨37, true, ((mkRat (318677) 1000000))⟩,
    ⟨39, true, ((mkRat (152561) 500000))⟩,
    ⟨357, true, ((mkRat (132701) 1000000))⟩,
    ⟨359, true, ((mkRat (7449) 62500))⟩,
    ⟨37, true, ((mkRat (318701) 1000000))⟩,
    ⟨39, true, ((mkRat (9537) 31250))⟩,
    ⟨357, true, ((mkRat (4147) 31250))⟩,
    ⟨359, true, ((mkRat (119191) 1000000))⟩,
    ⟨367, true, ((mkRat (33769) 250000))⟩,
    ⟨39, true, ((mkRat (305191) 1000000))⟩,
    ⟨359, true, ((mkRat (14899) 125000))⟩,
    ⟨39, true, ((mkRat (38149) 125000))⟩]
theorem bittt_node_rpmpmmpppmpStage0Records_eq : bittt_node_rpmpmmpppmpStage0Records = bittt_node_rpmpmmpppmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmpStage0Area0_checked :
    bittt_node_rpmpmmpppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmpStage0Input bittt_node_rpmpmmpppmpStage0Facts5 bittt_node_rpmpmmpppmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpStage0Area1_checked :
    bittt_node_rpmpmmpppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmpStage0Input bittt_node_rpmpmmpppmpStage0Facts5 bittt_node_rpmpmmpppmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpStage0Area2_checked :
    bittt_node_rpmpmmpppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmpStage0Input bittt_node_rpmpmmpppmpStage0Facts5 bittt_node_rpmpmmpppmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpStage0Area3_checked :
    bittt_node_rpmpmmpppmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmpStage0Input bittt_node_rpmpmmpppmpStage0Facts5 bittt_node_rpmpmmpppmpStage0Records (36,7) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpStage0Area_checked :
    bittt_node_rpmpmmpppmpStage0.area.check .bittt bittt_node_rpmpmmpppmpStage0Input bittt_node_rpmpmmpppmpStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 7)] bittt_node_rpmpmmpppmpStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpppmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmpStage0Area0_checked, bittt_node_rpmpmmpppmpStage0Area1_checked, bittt_node_rpmpmmpppmpStage0Area2_checked, bittt_node_rpmpmmpppmpStage0Area3_checked]

theorem bittt_node_rpmpmmpppmpStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpStage0Input bittt_node_rpmpmmpppmpStage0Facts5 bittt_node_rpmpmmpppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmpppmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpStage0Input bittt_node_rpmpmmpppmpStage0Facts5 bittt_node_rpmpmmpppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmpppmpStage0.coordinate.factors (16,2)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpStage0Input bittt_node_rpmpmmpppmpStage0Facts5 bittt_node_rpmpmmpppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpStage0Factors_checked : bittt_node_rpmpmmpppmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpStage0Input bittt_node_rpmpmmpppmpStage0Facts5 bittt_node_rpmpmmpppmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmpStage0Factors0_checked, bittt_node_rpmpmmpppmpStage0Factors1_checked, bittt_node_rpmpmmpppmpStage0Factors2_checked]

def bittt_node_rpmpmmpppmpStage0CutData1 : List Cut := (bittt_node_rpmpmmpppmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppmpStage0CutBox1 : Box := [((mkRat (450427) 1000000), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (180509) 1000000), (mkRat (159443) 200000)), ((mkRat (21957) 200000), (mkRat (646457) 1000000)), ((mkRat (103303) 500000), (mkRat (26263) 31250)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (406399) 1000000), (mkRat (441077) 500000)), ((mkRat (146359) 200000), 1), ((mkRat (420671) 1000000), (mkRat (441077) 500000)), ((mkRat (5336) 15625), (mkRat (427447) 500000))]
theorem bittt_node_rpmpmmpppmpStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpStage0Input bittt_node_rpmpmmpppmpStage0CutData1 = some bittt_node_rpmpmmpppmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppmpStage0CutData2 : List Cut := (bittt_node_rpmpmmpppmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpppmpStage0CutBox2 : Box := [((mkRat (450427) 1000000), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (268179) 1000000), (mkRat (159443) 200000)), ((mkRat (21957) 200000), (mkRat (646457) 1000000)), ((mkRat (214191) 1000000), (mkRat (207209) 250000)), ((mkRat (298919) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (406399) 1000000), (mkRat (441077) 500000)), ((mkRat (146359) 200000), 1), ((mkRat (420671) 1000000), (mkRat (441077) 500000)), ((mkRat (172157) 500000), (mkRat (427447) 500000))]
theorem bittt_node_rpmpmmpppmpStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpStage0CutBox1 bittt_node_rpmpmmpppmpStage0CutData2 = some bittt_node_rpmpmmpppmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpppmpStage0CutData3 : List Cut := (bittt_node_rpmpmmpppmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpppmpStage0CutBox3 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (10113) 31250), (mkRat (159443) 200000)), ((mkRat (21957) 200000), (mkRat (604053) 1000000)), ((mkRat (214191) 1000000), (mkRat (798757) 1000000)), ((mkRat (298919) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (406399) 1000000), (mkRat (441077) 500000)), ((mkRat (146359) 200000), 1), ((mkRat (221999) 500000), (mkRat (441077) 500000)), ((mkRat (172157) 500000), (mkRat (427447) 500000))]
theorem bittt_node_rpmpmmpppmpStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpStage0CutBox2 bittt_node_rpmpmmpppmpStage0CutData3 = some bittt_node_rpmpmmpppmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpppmpStage0CutData4 : List Cut := (bittt_node_rpmpmmpppmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpppmpStage0CutBox4 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (10113) 31250), (mkRat (159443) 200000)), ((mkRat (15387) 125000), (mkRat (72923) 125000)), ((mkRat (221561) 1000000), (mkRat (798757) 1000000)), ((mkRat (59921) 200000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (406399) 1000000), (mkRat (441077) 500000)), ((mkRat (146359) 200000), 1), ((mkRat (221999) 500000), (mkRat (441077) 500000)), ((mkRat (172157) 500000), (mkRat (425931) 500000))]
theorem bittt_node_rpmpmmpppmpStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpStage0CutBox3 bittt_node_rpmpmmpppmpStage0CutData4 = some bittt_node_rpmpmmpppmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpppmpStage0CutData5 : List Cut := (bittt_node_rpmpmmpppmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpppmpStage0CutBox5 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (164513) 500000), (mkRat (24497) 31250)), ((mkRat (15387) 125000), (mkRat (72923) 125000)), ((mkRat (221561) 1000000), (mkRat (31923) 40000)), ((mkRat (59921) 200000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (406399) 1000000), (mkRat (441077) 500000)), ((mkRat (146359) 200000), 1), ((mkRat (451037) 1000000), (mkRat (441077) 500000)), ((mkRat (346483) 1000000), (mkRat (425931) 500000))]
theorem bittt_node_rpmpmmpppmpStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpStage0CutBox4 bittt_node_rpmpmmpppmpStage0CutData5 = some bittt_node_rpmpmmpppmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpppmpStage0CutData6 : List Cut := (bittt_node_rpmpmmpppmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpppmpStage0CutBox6 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (164513) 500000), (mkRat (24497) 31250)), ((mkRat (123599) 1000000), (mkRat (288987) 500000)), ((mkRat (112043) 500000), (mkRat (31923) 40000)), ((mkRat (59921) 200000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (102791) 250000), (mkRat (441077) 500000)), ((mkRat (146359) 200000), 1), ((mkRat (451037) 1000000), (mkRat (441077) 500000)), ((mkRat (346483) 1000000), (mkRat (850947) 1000000))]
theorem bittt_node_rpmpmmpppmpStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpStage0CutBox5 bittt_node_rpmpmmpppmpStage0CutData6 = some bittt_node_rpmpmmpppmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpppmpStage0CutData7 : List Cut := (bittt_node_rpmpmmpppmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpppmpStage0CutBox7 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (329819) 1000000), (mkRat (24497) 31250)), ((mkRat (123599) 1000000), (mkRat (288987) 500000)), ((mkRat (112043) 500000), (mkRat (31881) 40000)), ((mkRat (299839) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (102791) 250000), (mkRat (441077) 500000)), ((mkRat (146359) 200000), 1), ((mkRat (56453) 125000), (mkRat (441077) 500000)), ((mkRat (173569) 500000), (mkRat (850947) 1000000))]
theorem bittt_node_rpmpmmpppmpStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpStage0CutBox6 bittt_node_rpmpmmpppmpStage0CutData7 = some bittt_node_rpmpmmpppmpStage0CutBox7 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpStage0Input bittt_node_rpmpmmpppmpStage0.coordinate.updates = some bittt_node_rpmpmmpppmpStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppmpStage0CutData1 ++ (bittt_node_rpmpmmpppmpStage0CutData2 ++ (bittt_node_rpmpmmpppmpStage0CutData3 ++ (bittt_node_rpmpmmpppmpStage0CutData4 ++ (bittt_node_rpmpmmpppmpStage0CutData5 ++ (bittt_node_rpmpmmpppmpStage0CutData6 ++ (bittt_node_rpmpmmpppmpStage0CutData7))))))
  have hUpdates : chunks = bittt_node_rpmpmmpppmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppmpStage0CutBox7 = bittt_node_rpmpmmpppmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpStage0Input updates = some bittt_node_rpmpmmpppmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpStage0Cut6_checked (bittt_node_rpmpmmpppmpStage0Cut7_checked))))))))

theorem bittt_node_rpmpmmpppmpStage0Coordinate_checked :
    bittt_node_rpmpmmpppmpStage0.coordinate.check .bittt bittt_node_rpmpmmpppmpStage0Input bittt_node_rpmpmmpppmpStage0Facts5 bittt_node_rpmpmmpppmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmpStage0Factors_checked bittt_node_rpmpmmpppmpStage0Cuts_checked

theorem bittt_node_rpmpmmpppmpStage0_checked : bittt_node_rpmpmmpppmpStage0.check .bittt bittt_node_rpmpmmpppmpStage0Input (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmpStage0Signs_checked bittt_node_rpmpmmpppmpStage0Area_checked (bittt_node_rpmpmmpppmpStage0Records_eq ▸ bittt_node_rpmpmmpppmpStage0Coordinate_checked)

def bittt_node_rpmpmmpppmpStage1Input : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (329819) 1000000), (mkRat (24497) 31250)), ((mkRat (123599) 1000000), (mkRat (288987) 500000)), ((mkRat (112043) 500000), (mkRat (31881) 40000)), ((mkRat (299839) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (102791) 250000), (mkRat (441077) 500000)), ((mkRat (146359) 200000), 1), ((mkRat (56453) 125000), (mkRat (441077) 500000)), ((mkRat (173569) 500000), (mkRat (850947) 1000000))]

def bittt_node_rpmpmmpppmpStage1Facts0 : List SFact := (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))

def bittt_node_rpmpmmpppmpStage1SignData1 : List SignStep := (bittt_node_rpmpmmpppmpStage1.signs.drop 0).take 8
def bittt_node_rpmpmmpppmpStage1Facts1 : List SFact := bittt_node_rpmpmmpppmpStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpStage1Facts0
theorem bittt_node_rpmpmmpppmpStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpStage1Input bittt_node_rpmpmmpppmpStage1Facts0 bittt_node_rpmpmmpppmpStage1SignData1 = some bittt_node_rpmpmmpppmpStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmpStage1SignData2 : List SignStep := (bittt_node_rpmpmmpppmpStage1.signs.drop 8).take 8
def bittt_node_rpmpmmpppmpStage1Facts2 : List SFact := bittt_node_rpmpmmpppmpStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpStage1Facts1
theorem bittt_node_rpmpmmpppmpStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpStage1Input bittt_node_rpmpmmpppmpStage1Facts1 bittt_node_rpmpmmpppmpStage1SignData2 = some bittt_node_rpmpmmpppmpStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmpStage1SignData3 : List SignStep := (bittt_node_rpmpmmpppmpStage1.signs.drop 16).take 8
def bittt_node_rpmpmmpppmpStage1Facts3 : List SFact := bittt_node_rpmpmmpppmpStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpStage1Facts2
theorem bittt_node_rpmpmmpppmpStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpStage1Input bittt_node_rpmpmmpppmpStage1Facts2 bittt_node_rpmpmmpppmpStage1SignData3 = some bittt_node_rpmpmmpppmpStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmpStage1SignData4 : List SignStep := (bittt_node_rpmpmmpppmpStage1.signs.drop 24).take 8
def bittt_node_rpmpmmpppmpStage1Facts4 : List SFact := bittt_node_rpmpmmpppmpStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpStage1Facts3
theorem bittt_node_rpmpmmpppmpStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpStage1Input bittt_node_rpmpmmpppmpStage1Facts3 bittt_node_rpmpmmpppmpStage1SignData4 = some bittt_node_rpmpmmpppmpStage1Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmpStage1SignData5 : List SignStep := (bittt_node_rpmpmmpppmpStage1.signs.drop 32).take 5
def bittt_node_rpmpmmpppmpStage1Facts5 : List SFact := bittt_node_rpmpmmpppmpStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpStage1Facts4
theorem bittt_node_rpmpmmpppmpStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpStage1Input bittt_node_rpmpmmpppmpStage1Facts4 bittt_node_rpmpmmpppmpStage1SignData5 = some bittt_node_rpmpmmpppmpStage1Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpStage1Input bittt_node_rpmpmmpppmpStage1Facts0 bittt_node_rpmpmmpppmpStage1.signs = some bittt_node_rpmpmmpppmpStage1Facts5 := by
  let chunks := bittt_node_rpmpmmpppmpStage1SignData1 ++ (bittt_node_rpmpmmpppmpStage1SignData2 ++ (bittt_node_rpmpmmpppmpStage1SignData3 ++ (bittt_node_rpmpmmpppmpStage1SignData4 ++ (bittt_node_rpmpmmpppmpStage1SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpppmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmpStage1Input bittt_node_rpmpmmpppmpStage1Facts0 steps = some bittt_node_rpmpmmpppmpStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmpStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmpStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmpStage1Signs3_checked (replaySigns_compose bittt_node_rpmpmmpppmpStage1Signs4_checked (bittt_node_rpmpmmpppmpStage1Signs5_checked)))))

theorem bittt_node_rpmpmmpppmpStage1Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpStage1Input bittt_node_rpmpmmpppmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpStage1Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmpStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpStage1Input bittt_node_rpmpmmpppmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpStage1Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmpStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpStage1Input bittt_node_rpmpmmpppmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpStage1Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmpStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpStage1Input bittt_node_rpmpmmpppmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpStage1Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmpStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpStage1Input bittt_node_rpmpmmpppmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpStage1Seeds5_checked :
    (listSlice bittt_node_rpmpmmpppmpStage1.area.seeds (40,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpStage1Input bittt_node_rpmpmmpppmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpStage1Seeds_checked : bittt_node_rpmpmmpppmpStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpStage1Input bittt_node_rpmpmmpppmpStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmpStage1Seeds0_checked, bittt_node_rpmpmmpppmpStage1Seeds1_checked, bittt_node_rpmpmmpppmpStage1Seeds2_checked, bittt_node_rpmpmmpppmpStage1Seeds3_checked, bittt_node_rpmpmmpppmpStage1Seeds4_checked, bittt_node_rpmpmmpppmpStage1Seeds5_checked]

def bittt_node_rpmpmmpppmpStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨18, true, ((mkRat (35668477) 125000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨28, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (823) 1000))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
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
    ⟨358, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨28, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (240440437) 250000000))⟩,
    ⟨48, false, ((mkRat (162819413) 200000000))⟩,
    ⟨458, false, ((mkRat (345807677377) 500000000000))⟩,
    ⟨45, false, ((mkRat (619351) 1000000))⟩,
    ⟨36, false, ((mkRat (294881) 500000))⟩,
    ⟨15, true, ((mkRat (57229) 250000))⟩,
    ⟨25, true, ((mkRat (47043) 500000))⟩,
    ⟨238, true, ((mkRat (103127) 1000000))⟩,
    ⟨134, true, ((mkRat (127609) 1000000))⟩,
    ⟨245, true, ((mkRat (49297) 500000))⟩,
    ⟨356, true, ((mkRat (47389) 500000))⟩,
    ⟨268, true, ((mkRat (133141) 1000000))⟩,
    ⟨26, false, ((mkRat (773859) 1000000))⟩,
    ⟨36, true, ((mkRat (140389) 500000))⟩,
    ⟨359, true, ((mkRat (14419) 125000))⟩,
    ⟨345, false, ((mkRat (9077) 15625))⟩,
    ⟨356, false, ((mkRat (33467) 100000))⟩,
    ⟨26, false, ((mkRat (652123) 1000000))⟩,
    ⟨16, true, ((mkRat (210971) 1000000))⟩,
    ⟨36, true, ((mkRat (291347) 1000000))⟩,
    ⟨39, true, ((mkRat (37669) 125000))⟩,
    ⟨468, true, ((mkRat (103373) 1000000))⟩,
    ⟨458, true, ((mkRat (289373) 1000000))⟩,
    ⟨359, true, ((mkRat (122713) 1000000))⟩,
    ⟨39, true, ((mkRat (308713) 1000000))⟩,
    ⟨359, true, ((mkRat (123763) 1000000))⟩,
    ⟨39, true, ((mkRat (309763) 1000000))⟩,
    ⟨359, true, ((mkRat (15489) 125000))⟩,
    ⟨39, true, ((mkRat (38739) 125000))⟩,
    ⟨359, true, ((mkRat (61967) 500000))⟩,
    ⟨39, true, ((mkRat (154967) 500000))⟩,
    ⟨359, true, ((mkRat (123937) 1000000))⟩,
    ⟨39, true, ((mkRat (309937) 1000000))⟩,
    ⟨358, true, ((mkRat (309937) 1000000))⟩]
theorem bittt_node_rpmpmmpppmpStage1Records_eq : bittt_node_rpmpmmpppmpStage1Records = bittt_node_rpmpmmpppmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmpStage1Area0_checked :
    bittt_node_rpmpmmpppmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmpStage1Input bittt_node_rpmpmmpppmpStage1Facts5 bittt_node_rpmpmmpppmpStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpStage1Area1_checked :
    bittt_node_rpmpmmpppmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmpStage1Input bittt_node_rpmpmmpppmpStage1Facts5 bittt_node_rpmpmmpppmpStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpStage1Area2_checked :
    bittt_node_rpmpmmpppmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmpStage1Input bittt_node_rpmpmmpppmpStage1Facts5 bittt_node_rpmpmmpppmpStage1Records (24,7) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpStage1Area_checked :
    bittt_node_rpmpmmpppmpStage1.area.check .bittt bittt_node_rpmpmmpppmpStage1Input bittt_node_rpmpmmpppmpStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmpStage1Records [(0, 12), (12, 12), (24, 7)] bittt_node_rpmpmmpppmpStage1Records_eq (by decide +kernel) bittt_node_rpmpmmpppmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmpStage1Area0_checked, bittt_node_rpmpmmpppmpStage1Area1_checked, bittt_node_rpmpmmpppmpStage1Area2_checked]

theorem bittt_node_rpmpmmpppmpStage1Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmpStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpStage1Input bittt_node_rpmpmmpppmpStage1Facts5 bittt_node_rpmpmmpppmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpStage1Factors1_checked :
    (listSlice bittt_node_rpmpmmpppmpStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpStage1Input bittt_node_rpmpmmpppmpStage1Facts5 bittt_node_rpmpmmpppmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpStage1Factors2_checked :
    (listSlice bittt_node_rpmpmmpppmpStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpStage1Input bittt_node_rpmpmmpppmpStage1Facts5 bittt_node_rpmpmmpppmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpStage1Factors3_checked :
    (listSlice bittt_node_rpmpmmpppmpStage1.coordinate.factors (24,4)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpStage1Input bittt_node_rpmpmmpppmpStage1Facts5 bittt_node_rpmpmmpppmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpStage1Factors_checked : bittt_node_rpmpmmpppmpStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpStage1Input bittt_node_rpmpmmpppmpStage1Facts5 bittt_node_rpmpmmpppmpStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmpStage1Factors0_checked, bittt_node_rpmpmmpppmpStage1Factors1_checked, bittt_node_rpmpmmpppmpStage1Factors2_checked, bittt_node_rpmpmmpppmpStage1Factors3_checked]

def bittt_node_rpmpmmpppmpStage1CutData1 : List Cut := (bittt_node_rpmpmmpppmpStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppmpStage1CutBox1 : Box := [((mkRat (347) 500), (mkRat (461271) 500000)), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (329819) 1000000), (mkRat (23913) 31250)), ((mkRat (123599) 1000000), (mkRat (525271) 1000000)), ((mkRat (112043) 500000), (mkRat (31881) 40000)), ((mkRat (299839) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (423183) 1000000), (mkRat (441077) 500000)), ((mkRat (430619) 500000), 1), ((mkRat (56453) 125000), (mkRat (441077) 500000)), ((mkRat (173569) 500000), (mkRat (850947) 1000000))]
theorem bittt_node_rpmpmmpppmpStage1Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpStage1Input bittt_node_rpmpmmpppmpStage1CutData1 = some bittt_node_rpmpmmpppmpStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppmpStage1CutData2 : List Cut := (bittt_node_rpmpmmpppmpStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpppmpStage1CutBox2 : Box := [((mkRat (347) 500), (mkRat (461271) 500000)), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (329819) 1000000), (mkRat (23913) 31250)), ((mkRat (123599) 1000000), (mkRat (525271) 1000000)), ((mkRat (14657) 62500), (mkRat (152379) 200000)), ((mkRat (299839) 1000000), (mkRat (54313) 62500)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (423183) 1000000), (mkRat (441077) 500000)), ((mkRat (430619) 500000), 1), ((mkRat (56453) 125000), (mkRat (441077) 500000)), ((mkRat (173569) 500000), (mkRat (850871) 1000000))]
theorem bittt_node_rpmpmmpppmpStage1Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpStage1CutBox1 bittt_node_rpmpmmpppmpStage1CutData2 = some bittt_node_rpmpmmpppmpStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpppmpStage1CutData3 : List Cut := (bittt_node_rpmpmmpppmpStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpppmpStage1CutBox3 : Box := [((mkRat (347) 500), (mkRat (461271) 500000)), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (329819) 1000000), (mkRat (750409) 1000000)), ((mkRat (123673) 1000000), (mkRat (525271) 1000000)), ((mkRat (14657) 62500), (mkRat (165947) 250000)), ((mkRat (78289) 250000), (mkRat (54313) 62500)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (423183) 1000000), (mkRat (441077) 500000)), ((mkRat (430619) 500000), 1), ((mkRat (56453) 125000), (mkRat (441077) 500000)), ((mkRat (175969) 500000), (mkRat (850871) 1000000))]
theorem bittt_node_rpmpmmpppmpStage1Cut3_checked : fastRefineBox (bittt_node_rpmpmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpStage1CutBox2 bittt_node_rpmpmmpppmpStage1CutData3 = some bittt_node_rpmpmmpppmpStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpppmpStage1CutData4 : List Cut := (bittt_node_rpmpmmpppmpStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpppmpStage1CutBox4 : Box := [((mkRat (347) 500), (mkRat (461271) 500000)), ((mkRat (347) 500), (mkRat (461271) 500000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (41417) 125000), (mkRat (172549) 250000)), ((mkRat (123673) 1000000), (mkRat (525271) 1000000)), ((mkRat (14657) 62500), (mkRat (165947) 250000)), ((mkRat (78289) 250000), (mkRat (54313) 62500)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (423183) 1000000), (mkRat (108491) 125000)), ((mkRat (430619) 500000), 1), ((mkRat (451933) 1000000), (mkRat (441077) 500000)), ((mkRat (175969) 500000), (mkRat (850871) 1000000))]
theorem bittt_node_rpmpmmpppmpStage1Cut4_checked : fastRefineBox (bittt_node_rpmpmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpStage1CutBox3 bittt_node_rpmpmmpppmpStage1CutData4 = some bittt_node_rpmpmmpppmpStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpppmpStage1CutData5 : List Cut := (bittt_node_rpmpmmpppmpStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpppmpStage1CutBox5 : Box := [((mkRat (347) 500), (mkRat (461271) 500000)), ((mkRat (347) 500), (mkRat (461271) 500000)), ((mkRat (12601) 125000), (mkRat (91249) 226750)), ((mkRat (12601) 125000), (mkRat (91249) 226750)), ((mkRat (41417) 125000), (mkRat (172549) 250000)), ((mkRat (123673) 1000000), (mkRat (525271) 1000000)), ((mkRat (14657) 62500), (mkRat (165947) 250000)), ((mkRat (78289) 250000), (mkRat (54313) 62500)), ((mkRat (605197) 1000000), 1), ((mkRat (205543) 500000), (mkRat (11027) 12500)), ((mkRat (423183) 1000000), (mkRat (108491) 125000)), ((mkRat (43283) 50000), 1), ((mkRat (451933) 1000000), (mkRat (441077) 500000)), ((mkRat (175969) 500000), (mkRat (850871) 1000000))]
theorem bittt_node_rpmpmmpppmpStage1Cut5_checked : fastRefineBox (bittt_node_rpmpmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpStage1CutBox4 bittt_node_rpmpmmpppmpStage1CutData5 = some bittt_node_rpmpmmpppmpStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpppmpStage1CutData6 : List Cut := (bittt_node_rpmpmmpppmpStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpppmpStage1CutBox6 : Box := [((mkRat (347) 500), (mkRat (14318) 15625)), ((mkRat (347) 500), (mkRat (461271) 500000)), ((mkRat (12601) 125000), (mkRat (91249) 226750)), ((mkRat (12601) 125000), (mkRat (91249) 226750)), ((mkRat (41417) 125000), (mkRat (172549) 250000)), ((mkRat (123673) 1000000), (mkRat (486431) 1000000)), ((mkRat (14657) 62500), (mkRat (165947) 250000)), ((mkRat (78289) 250000), (mkRat (432623) 500000)), ((mkRat (605197) 1000000), 1), ((mkRat (205543) 500000), (mkRat (54923) 62500)), ((mkRat (431019) 1000000), (mkRat (108491) 125000)), ((mkRat (43283) 50000), 1), ((mkRat (451933) 1000000), (mkRat (441077) 500000)), ((mkRat (175969) 500000), (mkRat (850871) 1000000))]
theorem bittt_node_rpmpmmpppmpStage1Cut6_checked : fastRefineBox (bittt_node_rpmpmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpStage1CutBox5 bittt_node_rpmpmmpppmpStage1CutData6 = some bittt_node_rpmpmmpppmpStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpppmpStage1CutData7 : List Cut := (bittt_node_rpmpmmpppmpStage1.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpppmpStage1CutBox7 : Box := [((mkRat (347) 500), (mkRat (14318) 15625)), ((mkRat (347) 500), (mkRat (461271) 500000)), ((mkRat (12601) 125000), (mkRat (91249) 226750)), ((mkRat (12601) 125000), (mkRat (91249) 226750)), ((mkRat (41417) 125000), (mkRat (172549) 250000)), ((mkRat (126401) 1000000), (mkRat (486431) 1000000)), ((mkRat (242381) 1000000), (mkRat (165947) 250000)), ((mkRat (15789) 50000), (mkRat (432623) 500000)), ((mkRat (605197) 1000000), 1), ((mkRat (205543) 500000), (mkRat (54923) 62500)), ((mkRat (431019) 1000000), (mkRat (108491) 125000)), ((mkRat (43283) 50000), 1), ((mkRat (451933) 1000000), (mkRat (880457) 1000000)), ((mkRat (175969) 500000), (mkRat (424617) 500000))]
theorem bittt_node_rpmpmmpppmpStage1Cut7_checked : fastRefineBox (bittt_node_rpmpmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpStage1CutBox6 bittt_node_rpmpmmpppmpStage1CutData7 = some bittt_node_rpmpmmpppmpStage1CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpppmpStage1CutData8 : List Cut := (bittt_node_rpmpmmpppmpStage1.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpppmpStage1CutBox8 : Box := [((mkRat (347) 500), (mkRat (14318) 15625)), ((mkRat (347) 500), (mkRat (461271) 500000)), ((mkRat (12601) 125000), (mkRat (91249) 226750)), ((mkRat (12601) 125000), (mkRat (91249) 226750)), ((mkRat (333481) 1000000), (mkRat (172549) 250000)), ((mkRat (126401) 1000000), (mkRat (486431) 1000000)), ((mkRat (242381) 1000000), (mkRat (658147) 1000000)), ((mkRat (15789) 50000), (mkRat (171377) 200000)), ((mkRat (605197) 1000000), 1), ((mkRat (205543) 500000), (mkRat (54923) 62500)), ((mkRat (431019) 1000000), (mkRat (108491) 125000)), ((mkRat (43283) 50000), 1), ((mkRat (460331) 1000000), (mkRat (880457) 1000000)), ((mkRat (71099) 200000), (mkRat (424617) 500000))]
theorem bittt_node_rpmpmmpppmpStage1Cut8_checked : fastRefineBox (bittt_node_rpmpmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpStage1CutBox7 bittt_node_rpmpmmpppmpStage1CutData8 = some bittt_node_rpmpmmpppmpStage1CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpppmpStage1CutData9 : List Cut := (bittt_node_rpmpmmpppmpStage1.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpppmpStage1CutBox9 : Box := [((mkRat (347) 500), (mkRat (14318) 15625)), ((mkRat (347) 500), (mkRat (14318) 15625)), ((mkRat (12601) 125000), (mkRat (397233) 1000000)), ((mkRat (12601) 125000), (mkRat (397233) 1000000)), ((mkRat (333481) 1000000), (mkRat (172549) 250000)), ((mkRat (126401) 1000000), (mkRat (486431) 1000000)), ((mkRat (242381) 1000000), (mkRat (658147) 1000000)), ((mkRat (15789) 50000), (mkRat (171377) 200000)), ((mkRat (605197) 1000000), 1), ((mkRat (205543) 500000), (mkRat (54923) 62500)), ((mkRat (431019) 1000000), (mkRat (34411) 40000)), ((mkRat (43283) 50000), 1), ((mkRat (460331) 1000000), (mkRat (880457) 1000000)), ((mkRat (71099) 200000), (mkRat (424617) 500000))]
theorem bittt_node_rpmpmmpppmpStage1Cut9_checked : fastRefineBox (bittt_node_rpmpmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpStage1CutBox8 bittt_node_rpmpmmpppmpStage1CutData9 = some bittt_node_rpmpmmpppmpStage1CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpppmpStage1CutData10 : List Cut := (bittt_node_rpmpmmpppmpStage1.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpppmpStage1CutBox10 : Box := [((mkRat (347) 500), (mkRat (14318) 15625)), ((mkRat (347) 500), (mkRat (14318) 15625)), ((mkRat (101489) 1000000), (mkRat (397233) 1000000)), ((mkRat (101489) 1000000), (mkRat (397233) 1000000)), ((mkRat (333481) 1000000), (mkRat (170611) 250000)), ((mkRat (126401) 1000000), (mkRat (486431) 1000000)), ((mkRat (242381) 1000000), (mkRat (658147) 1000000)), ((mkRat (15789) 50000), (mkRat (171377) 200000)), ((mkRat (618983) 1000000), 1), ((mkRat (205543) 500000), (mkRat (54923) 62500)), ((mkRat (431019) 1000000), (mkRat (34411) 40000)), ((mkRat (866743) 1000000), 1), ((mkRat (460331) 1000000), (mkRat (880457) 1000000)), ((mkRat (71099) 200000), (mkRat (424617) 500000))]
theorem bittt_node_rpmpmmpppmpStage1Cut10_checked : fastRefineBox (bittt_node_rpmpmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpStage1CutBox9 bittt_node_rpmpmmpppmpStage1CutData10 = some bittt_node_rpmpmmpppmpStage1CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpppmpStage1CutData11 : List Cut := (bittt_node_rpmpmmpppmpStage1.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmpppmpStage1CutBox11 : Box := [((mkRat (347) 500), (mkRat (913473) 1000000)), ((mkRat (347) 500), (mkRat (14318) 15625)), ((mkRat (101489) 1000000), (mkRat (397233) 1000000)), ((mkRat (101489) 1000000), (mkRat (397233) 1000000)), ((mkRat (333481) 1000000), (mkRat (170611) 250000)), ((mkRat (126401) 1000000), (mkRat (479551) 1000000)), ((mkRat (242381) 1000000), (mkRat (658147) 1000000)), ((mkRat (15789) 50000), (mkRat (171377) 200000)), ((mkRat (618983) 1000000), 1), ((mkRat (206001) 500000), (mkRat (219359) 250000)), ((mkRat (432731) 1000000), (mkRat (34411) 40000)), ((mkRat (866743) 1000000), 1), ((mkRat (460331) 1000000), (mkRat (880457) 1000000)), ((mkRat (71099) 200000), (mkRat (424617) 500000))]
theorem bittt_node_rpmpmmpppmpStage1Cut11_checked : fastRefineBox (bittt_node_rpmpmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpStage1CutBox10 bittt_node_rpmpmmpppmpStage1CutData11 = some bittt_node_rpmpmmpppmpStage1CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmpppmpStage1CutData12 : List Cut := (bittt_node_rpmpmmpppmpStage1.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmpppmpStage1CutBox12 : Box := [((mkRat (347) 500), (mkRat (913473) 1000000)), ((mkRat (347) 500), (mkRat (14318) 15625)), ((mkRat (101489) 1000000), (mkRat (397233) 1000000)), ((mkRat (101489) 1000000), (mkRat (397233) 1000000)), ((mkRat (333481) 1000000), (mkRat (170611) 250000)), ((mkRat (31711) 250000), (mkRat (479551) 1000000)), ((mkRat (4919) 20000), (mkRat (658147) 1000000)), ((mkRat (79077) 250000), (mkRat (171377) 200000)), ((mkRat (618983) 1000000), 1), ((mkRat (206001) 500000), (mkRat (219359) 250000)), ((mkRat (432731) 1000000), (mkRat (34411) 40000)), ((mkRat (866743) 1000000), 1), ((mkRat (460331) 1000000), (mkRat (880147) 1000000)), ((mkRat (71099) 200000), (mkRat (847547) 1000000))]
theorem bittt_node_rpmpmmpppmpStage1Cut12_checked : fastRefineBox (bittt_node_rpmpmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpStage1CutBox11 bittt_node_rpmpmmpppmpStage1CutData12 = some bittt_node_rpmpmmpppmpStage1CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmpppmpStage1CutData13 : List Cut := (bittt_node_rpmpmmpppmpStage1.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmpppmpStage1CutBox13 : Box := [((mkRat (347) 500), (mkRat (913473) 1000000)), ((mkRat (347) 500), (mkRat (14318) 15625)), ((mkRat (101489) 1000000), (mkRat (397233) 1000000)), ((mkRat (101489) 1000000), (mkRat (397233) 1000000)), ((mkRat (333889) 1000000), (mkRat (170611) 250000)), ((mkRat (31711) 250000), (mkRat (479551) 1000000)), ((mkRat (4919) 20000), (mkRat (656081) 1000000)), ((mkRat (79077) 250000), (mkRat (532) 625)), ((mkRat (618983) 1000000), 1), ((mkRat (206001) 500000), (mkRat (219359) 250000)), ((mkRat (432731) 1000000), (mkRat (34411) 40000)), ((mkRat (866743) 1000000), 1), ((mkRat (115399) 250000), (mkRat (880147) 1000000)), ((mkRat (71331) 200000), (mkRat (847547) 1000000))]
theorem bittt_node_rpmpmmpppmpStage1Cut13_checked : fastRefineBox (bittt_node_rpmpmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpStage1CutBox12 bittt_node_rpmpmmpppmpStage1CutData13 = some bittt_node_rpmpmmpppmpStage1CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmpppmpStage1CutData14 : List Cut := (bittt_node_rpmpmmpppmpStage1.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmpppmpStage1CutBox14 : Box := [((mkRat (347) 500), (mkRat (913473) 1000000)), ((mkRat (347) 500), (mkRat (913473) 1000000)), ((mkRat (101489) 1000000), (mkRat (49597) 125000)), ((mkRat (101489) 1000000), (mkRat (49597) 125000)), ((mkRat (333889) 1000000), (mkRat (10637) 15625)), ((mkRat (31711) 250000), (mkRat (479551) 1000000)), ((mkRat (4919) 20000), (mkRat (656081) 1000000)), ((mkRat (79077) 250000), (mkRat (532) 625)), ((mkRat (618983) 1000000), 1), ((mkRat (206001) 500000), (mkRat (219359) 250000)), ((mkRat (432731) 1000000), (mkRat (429041) 500000)), ((mkRat (866743) 1000000), 1), ((mkRat (115399) 250000), (mkRat (880147) 1000000)), ((mkRat (71331) 200000), (mkRat (847547) 1000000))]
theorem bittt_node_rpmpmmpppmpStage1Cut14_checked : fastRefineBox (bittt_node_rpmpmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpStage1CutBox13 bittt_node_rpmpmmpppmpStage1CutData14 = some bittt_node_rpmpmmpppmpStage1CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmpppmpStage1CutData15 : List Cut := (bittt_node_rpmpmmpppmpStage1.coordinate.updates.drop 70).take 1
def bittt_node_rpmpmmpppmpStage1CutBox15 : Box := [((mkRat (347) 500), (mkRat (913473) 1000000)), ((mkRat (347) 500), (mkRat (913473) 1000000)), ((mkRat (101489) 1000000), (mkRat (49597) 125000)), ((mkRat (101489) 1000000), (mkRat (49597) 125000)), ((mkRat (333889) 1000000), (mkRat (10637) 15625)), ((mkRat (31711) 250000), (mkRat (479551) 1000000)), ((mkRat (4919) 20000), (mkRat (656081) 1000000)), ((mkRat (79077) 250000), (mkRat (532) 625)), ((mkRat (620563) 1000000), 1), ((mkRat (206001) 500000), (mkRat (219359) 250000)), ((mkRat (432731) 1000000), (mkRat (429041) 500000)), ((mkRat (866743) 1000000), 1), ((mkRat (115399) 250000), (mkRat (880147) 1000000)), ((mkRat (71331) 200000), (mkRat (847547) 1000000))]
theorem bittt_node_rpmpmmpppmpStage1Cut15_checked : fastRefineBox (bittt_node_rpmpmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpStage1CutBox14 bittt_node_rpmpmmpppmpStage1CutData15 = some bittt_node_rpmpmmpppmpStage1CutBox15 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpStage1Input bittt_node_rpmpmmpppmpStage1.coordinate.updates = some bittt_node_rpmpmmpppmpStage1.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppmpStage1CutData1 ++ (bittt_node_rpmpmmpppmpStage1CutData2 ++ (bittt_node_rpmpmmpppmpStage1CutData3 ++ (bittt_node_rpmpmmpppmpStage1CutData4 ++ (bittt_node_rpmpmmpppmpStage1CutData5 ++ (bittt_node_rpmpmmpppmpStage1CutData6 ++ (bittt_node_rpmpmmpppmpStage1CutData7 ++ (bittt_node_rpmpmmpppmpStage1CutData8 ++ (bittt_node_rpmpmmpppmpStage1CutData9 ++ (bittt_node_rpmpmmpppmpStage1CutData10 ++ (bittt_node_rpmpmmpppmpStage1CutData11 ++ (bittt_node_rpmpmmpppmpStage1CutData12 ++ (bittt_node_rpmpmmpppmpStage1CutData13 ++ (bittt_node_rpmpmmpppmpStage1CutData14 ++ (bittt_node_rpmpmmpppmpStage1CutData15))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpppmpStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppmpStage1CutBox15 = bittt_node_rpmpmmpppmpStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpStage1Input updates = some bittt_node_rpmpmmpppmpStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppmpStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpStage1Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpStage1Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpStage1Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpStage1Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpStage1Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpStage1Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpStage1Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpStage1Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpStage1Cut14_checked (bittt_node_rpmpmmpppmpStage1Cut15_checked))))))))))))))))

theorem bittt_node_rpmpmmpppmpStage1Coordinate_checked :
    bittt_node_rpmpmmpppmpStage1.coordinate.check .bittt bittt_node_rpmpmmpppmpStage1Input bittt_node_rpmpmmpppmpStage1Facts5 bittt_node_rpmpmmpppmpStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmpStage1Factors_checked bittt_node_rpmpmmpppmpStage1Cuts_checked

theorem bittt_node_rpmpmmpppmpStage1_checked : bittt_node_rpmpmmpppmpStage1.check .bittt bittt_node_rpmpmmpppmpStage1Input (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmpStage1Signs_checked bittt_node_rpmpmmpppmpStage1Area_checked (bittt_node_rpmpmmpppmpStage1Records_eq ▸ bittt_node_rpmpmmpppmpStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
