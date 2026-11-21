module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppmmmmppmmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmmmppmmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (-1924641637) 25000000000)),
    .box (0, 4, 6) false ((mkRat (-4094973409) 62500000000)),
    .box (0, 4, 9) false ((mkRat (-6331587227) 62500000000)),
    .box (1, 5, 7) true ((mkRat (973211049) 50000000000)),
    .box (1, 5, 8) true ((mkRat (872636787) 100000000000)),
    .box (1, 6, 7) true ((mkRat (-324761909) 12500000000)),
    .box (1, 6, 8) true ((mkRat (-1745419741) 50000000000)),
    .box (1, 7, 9) false ((mkRat (867837699) 12500000000)),
    .box (1, 8, 9) false ((mkRat (1995066417) 50000000000)),
    .box (2, 5, 7) false ((mkRat (219308351) 4000000000)),
    .box (3, 5, 8) false ((mkRat (-1843025791) 50000000000)),
    .box (4, 5, 7) true ((mkRat (-1116866887) 31250000000)),
    .box (4, 6, 7) true ((mkRat (4358720301) 125000000000)),
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 6, 7), [], 2, ((2, 5, 6), false)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 2, ((2, 6, 8), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 5, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨6, 8, 5, .triangle (0, 1, 2), 5, true⟩,
    .capacity ⟨(2, 3, 7), [6], 9, ((2, 7, 9), true)⟩ true ((mkRat (139446882273) 250000000000)),
    .capacity ⟨(2, 3, 8), [6], 9, ((2, 8, 9), true)⟩ true ((mkRat (16264842819) 25000000000)),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨2, 0, 6, 7, 9⟩ ((2, 6, 9), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨5, 0, 7, 8, 9⟩ ((5, 8, 9), false),
    .plucker ⟨7, 0, 2, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 2, 6, 9⟩ ((6, 8, 9), true)],
    ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (332773) 781250))),
    (.floor (0, 1, 8) false, ((mkRat (8338063) 25000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (167141) 500000))),
    (.floor (0, 2, 5) true, ((mkRat (53965316093) 500000000000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 9) true, ((mkRat (56965162761) 500000000000))),
    (.floor (0, 3, 4) true, ((mkRat (27478548013) 31250000000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 8) true, ((mkRat (5225004029) 15625000000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 8) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (2, 5, 7) false [9], ((mkRat (279) 1000))),
    (.cost (2, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 5, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (5, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (430417481417) 500000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (478541) 500000))),
    (.cap (0, 1, 8) false .box, ((mkRat (210666668807) 250000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (137229801401) 500000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (899437) 1000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (396325221369) 500000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (899437) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (49497774791) 50000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (3542488147) 5000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (255569841) 312500000))),
    (.cap (0, 3, 8) true .box, ((mkRat (2375794099) 2500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (80102585411) 100000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (443131399) 500000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (388947) 500000))),
    (.cap (1, 3, 8) true .box, ((mkRat (20650343537) 25000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (369037262333) 500000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (139446882273) 250000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (437343286077) 500000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (783293) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (351156520533) 500000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (35115808483) 50000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [24, 7, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (29393) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 9), [42, 9, 22], ⟨areaIndex (0, 2, 7), true, ((mkRat (29993) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [68, 51, 22], ⟨areaIndex (0, 3, 9), false, ((mkRat (39489) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [82, 49, 12], ⟨areaIndex (0, 6, 9), false, ((mkRat (6966) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [10, 21, 13, 17, 69], ⟨areaIndex (0, 4, 7), true, ((mkRat (1449) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [13, 19, 11, 21, 69], ⟨areaIndex (0, 5, 7), true, ((mkRat (95219) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [23, 2, 24, 0, 59], ⟨areaIndex (1, 3, 5), true, ((mkRat (105117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [26, 1, 30, 0, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (13423) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 9⟩), [37, 0, 27, 5, 82], ⟨areaIndex (1, 2, 3), true, ((mkRat (20009) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [87, 11, 86, 10, 60], ⟨areaIndex (3, 4, 5), true, ((mkRat (127879) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [45, 0, 87, 15, 66], ⟨areaIndex (1, 3, 9), true, ((mkRat (4773) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [37, 10, 45, 5, 82], ⟨areaIndex (2, 3, 4), true, ((mkRat (16079) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [37, 10, 45, 5, 74], ⟨areaIndex (0, 3, 9), true, ((mkRat (86027) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [89, 12, 46, 10, 67], ⟨areaIndex (3, 4, 6), true, ((mkRat (132207) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [44, 13, 50, 10, 69], ⟨areaIndex (3, 4, 7), true, ((mkRat (1449) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 7⟩), [47, 12, 46, 13, 67], ⟨areaIndex (3, 6, 7), true, ((mkRat (127719) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [48, 12, 46, 14, 67], ⟨areaIndex (3, 6, 8), true, ((mkRat (127719) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [44, 1, 30, 10, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (134481) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [50, 3, 32, 13, 72], ⟨areaIndex (0, 7, 8), true, ((mkRat (133893) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 5 6 7), [54, 5, 39, 11, 38, 12, 68], ⟨areaIndex (2, 5, 6), true, ((mkRat (4759) 50000))⟩⟩,
    ⟨.relation (.six 0 3 2 7 8 9), [41, 92, 58, 5, 43, 13, 69], ⟨areaIndex (2, 7, 9), true, ((mkRat (27673) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [88, 16, 33, 1, 24, 10, 63], ⟨areaIndex (1, 3, 5), true, ((mkRat (152869) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 9), [88, 22, 37, 3, 90, 81, 68], ⟨areaIndex (1, 2, 9), true, ((mkRat (216727) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 8 9), [25, 22, 43, 3, 102, 98, 64], ⟨areaIndex (1, 8, 9), true, ((mkRat (125819) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 9), [91, 22, 45, 81, 37, 84, 68], ⟨areaIndex (2, 4, 9), true, ((mkRat (178683) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 8 9), [36, 22, 43, 13, 37, 98, 64], ⟨areaIndex (3, 8, 9), true, ((mkRat (20161) 125000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 7 9), [81, 90, 100, 0, 22, 88, 72], ⟨areaIndex (0, 2, 9), true, ((mkRat (86917) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [98, 90, 58, 0, 22, 26, 72], ⟨areaIndex (0, 8, 9), true, ((mkRat (33189) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [97, 7, 10, 24, 1, 33, 60], ⟨areaIndex (2, 4, 5), true, ((mkRat (127719) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 9), [45, 7, 18, 33, 92, 108, 66], ⟨areaIndex (2, 5, 9), true, ((mkRat (26633) 200000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [10, 40, 45, 8, 18, 34, 82], ⟨areaIndex (2, 4, 6), true, ((mkRat (23023) 125000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 7 8), [50, 8, 98, 34, 14, 39, 68], ⟨areaIndex (2, 6, 8), true, ((mkRat (1309) 12500))⟩⟩,
    ⟨.relation (.six 2 7 0 3 5 6), [11, 39, 46, 81, 12, 38, 75], ⟨areaIndex (0, 5, 6), true, ((mkRat (71521) 500000))⟩⟩,
    ⟨.relation (.six 2 9 0 3 7 8), [13, 43, 50, 106, 98, 37, 69], ⟨areaIndex (2, 7, 9), true, ((mkRat (124237) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 7 9), [81, 45, 113, 10, 22, 91, 78], ⟨areaIndex (0, 2, 9), true, ((mkRat (248493) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [20, 45, 57, 10, 107, 93, 79], ⟨areaIndex (0, 6, 9), true, ((mkRat (178373) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [20, 45, 57, 10, 107, 93, 83], ⟨areaIndex (3, 4, 8), true, ((mkRat (56199) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [98, 45, 58, 10, 22, 116, 78], ⟨areaIndex (0, 8, 9), true, ((mkRat (171377) 1000000))⟩⟩,
    ⟨.relation (.six 3 7 0 2 8 9), [43, 13, 117, 35, 114, 50, 65], ⟨areaIndex (3, 7, 9), true, ((mkRat (37653) 250000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [1, 105, 30, 92, 4, 45, 70], ⟨areaIndex (1, 3, 9), true, ((mkRat (97399) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 5), [101, 17, 11, 30, 2, 116, 60], ⟨areaIndex (4, 5, 8), true, ((mkRat (98977) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 3 7 9), [118, 17, 22, 116, 92, 53, 68], ⟨areaIndex (4, 8, 9), true, ((mkRat (24493) 200000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [0, 52, 97, 115, 1, 49, 66], ⟨areaIndex (1, 6, 9), true, ((mkRat (24541) 250000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 7 8), [13, 57, 50, 115, 98, 49, 69], ⟨areaIndex (6, 7, 9), true, ((mkRat (3939) 40000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 58, 26, 22, 4, 118, 69], ⟨areaIndex (1, 7, 9), true, ((mkRat (74039) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [10, 58, 116, 22, 17, 118, 69], ⟨areaIndex (4, 7, 9), true, ((mkRat (157767) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [91, 62, 66], ⟨areaIndex (0, 2, 4), false, ((mkRat (862441) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 7, 9)), [113, 114, 22], ⟨areaIndex (0, 2, 7), true, ((mkRat (46573) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [43, 114, 117], ⟨areaIndex (0, 2, 8), true, ((mkRat (51287) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [94, 10, 68], ⟨areaIndex (0, 4, 7), true, ((mkRat (35129) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [45, 10, 82], ⟨areaIndex (0, 4, 9), true, ((mkRat (340489) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [46, 12, 112], ⟨areaIndex (0, 3, 5), true, ((mkRat (164521) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [49, 12, 115], ⟨areaIndex (0, 3, 9), true, ((mkRat (364373) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [118, 68, 22], ⟨areaIndex (0, 3, 9), false, ((mkRat (143553) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [105, 132, 117], ⟨areaIndex (0, 3, 8), true, ((mkRat (348519) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [120, 16, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (284977) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [22, 115, 123], ⟨areaIndex (0, 6, 7), true, ((mkRat (46231) 125000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [117, 115, 57], ⟨areaIndex (0, 6, 8), true, ((mkRat (1771) 4000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [105, 119, 103], ⟨areaIndex (1, 3, 8), true, ((mkRat (192253) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [124, 122, 123], ⟨areaIndex (1, 6, 7), true, ((mkRat (344717) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [34, 110, 93], ⟨areaIndex (2, 3, 4), true, ((mkRat (409391) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [34, 99, 46], ⟨areaIndex (2, 3, 5), true, ((mkRat (14059) 50000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 7)), [34, 39, 95], ⟨areaIndex (2, 3, 7), true, ((mkRat (313719) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 8)), [34, 111, 96], ⟨areaIndex (2, 3, 8), true, ((mkRat (325439) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 5, 7, 9)), [113, 109, 56], ⟨areaIndex (2, 5, 7), true, ((mkRat (175201) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [45, 118, 125], ⟨areaIndex (3, 4, 7), true, ((mkRat (401379) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [45, 105, 121], ⟨areaIndex (3, 4, 8), true, ((mkRat (376753) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [125, 52, 123], ⟨areaIndex (4, 6, 7), true, ((mkRat (174621) 500000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [56, 55, 123], ⟨areaIndex (5, 6, 7), true, ((mkRat (11379) 40000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 1, 4, 9, 3) false)) ⟨areaIndex (0, 1, 3), areaIndex (0, 3, 9), areaIndex (0, 1, 9), (mkRat (1023) 1000)⟩, [0, 133], ⟨areaIndex (0, 1, 9), true, ((mkRat (38057) 125000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 9, 8, 7, 3) false)) ⟨areaIndex (2, 3, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (1023) 1000)⟩, [37, 75], ⟨areaIndex (2, 7, 9), true, ((mkRat (31719) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [59, 24, 7, 2, 10, 97, 140], ⟨areaIndex (3, 4, 5), true, ((mkRat (30581) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 2, false⟩, [60, 101, 131, 2, 80, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (110089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [60, 101, 131, 2, 129, 29, 145], ⟨areaIndex (4, 5, 7), true, ((mkRat (8211) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [60, 101, 131, 2, 135, 30, 146], ⟨areaIndex (4, 5, 8), true, ((mkRat (30247) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [60, 101, 131, 2, 130, 31, 45], ⟨areaIndex (4, 5, 9), true, ((mkRat (132529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [126, 108, 16, 152, 13, 142, 145], ⟨areaIndex (3, 5, 7), true, ((mkRat (47653) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [126, 108, 16, 152, 134, 143, 146], ⟨areaIndex (3, 5, 8), true, ((mkRat (387019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [126, 108, 16, 152, 132, 37, 45], ⟨areaIndex (3, 5, 9), true, ((mkRat (38311) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [65, 43, 117, 114, 13, 142, 50], ⟨areaIndex (3, 7, 9), true, ((mkRat (197197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [66, 151, 16, 131, 5, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (23969) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [66, 151, 16, 131, 66], ⟨areaIndex (0, 3, 5), false, ((mkRat (163077) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [66, 151, 16, 131, 66], ⟨areaIndex (3, 4, 5), false, ((mkRat (283957) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [66, 151, 16, 131, 98, 50, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (20621) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [161, 46, 112, 12, 0, 101], ⟨areaIndex (1, 3, 6), true, ((mkRat (60369) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [161, 46, 112, 12, 10, 151], ⟨areaIndex (3, 4, 6), true, ((mkRat (160243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [161, 46, 112, 12, 13, 156], ⟨areaIndex (3, 6, 7), true, ((mkRat (30659) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [161, 46, 112, 12, 134, 157], ⟨areaIndex (3, 6, 8), true, ((mkRat (77277) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [161, 46, 112, 12, 130, 45, 155], ⟨areaIndex (4, 6, 9), true, ((mkRat (837) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [161, 46, 112, 12, 98, 50, 163], ⟨areaIndex (6, 7, 8), true, ((mkRat (10027) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 2, false⟩, [68, 166, 136, 12, 5, 127], ⟨areaIndex (0, 2, 6), true, ((mkRat (47509) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 3, 4, true⟩, [68, 166, 136, 12, 66, 145], ⟨areaIndex (3, 4, 6), false, ((mkRat (192023) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [68, 159, 22, 132, 68], ⟨areaIndex (0, 3, 9), false, ((mkRat (527627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [68, 159, 22, 132, 4, 138, 32], ⟨areaIndex (1, 8, 9), true, ((mkRat (11509) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 2, 3, true⟩, [68, 159, 22, 132, 62, 75], ⟨areaIndex (2, 3, 9), false, ((mkRat (426041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [68, 159, 22, 132, 135, 146, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (171557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 5, 8, true⟩, [68, 159, 22, 132, 19, 157, 163], ⟨areaIndex (5, 8, 9), true, ((mkRat (16367) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 5, true⟩, [69, 167, 137, 12, 131, 19], ⟨areaIndex (0, 5, 6), true, ((mkRat (203) 1250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [69, 167, 137, 12, 1, 97, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (4493) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [69, 105, 117, 132, 1, 97, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (314) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 9, false⟩, [172, 49, 115, 12, 172], ⟨areaIndex (0, 6, 9), false, ((mkRat (341627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 3, 7, false⟩, [172, 49, 115, 12, 13, 159], ⟨areaIndex (3, 6, 7), true, ((mkRat (157083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 2, 6, false⟩, [70, 154, 19, 16, 170, 110, 111], ⟨areaIndex (2, 5, 6), true, ((mkRat (1664) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 7, 9, true⟩, [70, 154, 19, 16, 22, 125, 58], ⟨areaIndex (5, 7, 9), true, ((mkRat (100519) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 8, 9, false⟩, [75, 181, 39, 34, 43, 105, 58], ⟨areaIndex (6, 8, 9), true, ((mkRat (20877) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 9), 6, 4, 5, false⟩, [174, 49, 40, 34, 108, 151, 155], ⟨areaIndex (4, 5, 6), true, ((mkRat (154293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 6, 7, false⟩, [77, 175, 43, 104, 39, 147, 169], ⟨areaIndex (6, 7, 9), true, ((mkRat (125081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [78, 125, 159, 45, 164, 178, 139], ⟨areaIndex (1, 6, 9), true, ((mkRat (36247) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [78, 125, 159, 45, 141, 108, 144], ⟨areaIndex (2, 5, 9), true, ((mkRat (191679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 5, 6, false⟩, [78, 125, 159, 45, 46, 185, 148], ⟨areaIndex (5, 6, 9), true, ((mkRat (27113) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [108, 160, 16], ⟨areaIndex (0, 2, 4), true, ((mkRat (85141) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 9), [150, 114, 22], ⟨areaIndex (0, 2, 7), true, ((mkRat (468369) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [66, 165, 12], ⟨areaIndex (0, 4, 6), false, ((mkRat (736713) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [46, 12, 177], ⟨areaIndex (0, 3, 5), true, ((mkRat (871) 2500))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [68, 181, 12], ⟨areaIndex (0, 6, 7), false, ((mkRat (567741) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [153, 16, 85], ⟨areaIndex (0, 4, 7), true, ((mkRat (352439) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [154, 16, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (67447) 200000))⟩⟩,
    ⟨.relation (.fan (0, 6, 7) 9), [22, 115, 186], ⟨areaIndex (0, 6, 7), true, ((mkRat (198227) 500000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 9), [117, 115, 184], ⟨areaIndex (0, 6, 8), true, ((mkRat (90827) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [43, 102, 173], ⟨areaIndex (1, 2, 8), true, ((mkRat (493871) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [105, 119, 173], ⟨areaIndex (1, 3, 8), true, ((mkRat (442831) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [34, 182, 46], ⟨areaIndex (2, 3, 5), true, ((mkRat (18281) 62500))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 6), [34, 39, 181], ⟨areaIndex (2, 3, 7), true, ((mkRat (343083) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 6), [34, 111, 167], ⟨areaIndex (2, 3, 8), true, ((mkRat (176137) 500000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 9), [150, 188, 183], ⟨areaIndex (2, 5, 7), true, ((mkRat (209537) 500000))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [43, 188, 176], ⟨areaIndex (2, 5, 8), true, ((mkRat (83123) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [45, 105, 175], ⟨areaIndex (3, 4, 8), true, ((mkRat (85169) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [159, 158, 183], ⟨areaIndex (3, 5, 7), true, ((mkRat (5637) 12500))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [175, 168, 184], ⟨areaIndex (4, 6, 8), true, ((mkRat (204931) 500000))⟩⟩,
    ⟨.relation (.fan (5, 6, 7) 9), [183, 189, 186], ⟨areaIndex (5, 6, 7), true, ((mkRat (72233) 200000))⟩⟩,
    ⟨.relation (.fan (5, 6, 8) 9), [176, 189, 184], ⟨areaIndex (5, 6, 8), true, ((mkRat (185443) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [193, 1, 16, 0, 66], ⟨areaIndex (0, 1, 5), true, ((mkRat (48963) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 6, 7⟩), [5, 197, 191, 12, 68], ⟨areaIndex (0, 2, 6), true, ((mkRat (12293) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [10, 197, 12, 195, 68], ⟨areaIndex (0, 4, 6), true, ((mkRat (23317) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [10, 98, 13, 196, 69], ⟨areaIndex (0, 4, 7), true, ((mkRat (74033) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 9⟩), [37, 0, 119, 5, 172], ⟨areaIndex (1, 2, 3), true, ((mkRat (192071) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [45, 0, 97, 132, 66], ⟨areaIndex (1, 3, 9), true, ((mkRat (22939) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [37, 10, 45, 5, 172], ⟨areaIndex (2, 3, 4), true, ((mkRat (481357) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [45, 13, 159, 10, 172], ⟨areaIndex (3, 4, 7), true, ((mkRat (225481) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [78, 172, 45, 13, 10], ⟨areaIndex (3, 7, 9), false, ((mkRat (348019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 7⟩), [207, 12, 46, 13, 161], ⟨areaIndex (3, 6, 7), true, ((mkRat (163237) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [206, 1, 30, 10, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (15153) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 5⟩), [217, 28, 108, 221, 162], ⟨areaIndex (1, 2, 4), true, ((mkRat (112903) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [50, 214, 53, 13, 78], ⟨areaIndex (0, 7, 8), true, ((mkRat (35229) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 8, 9⟩), [202, 58, 150, 50, 219], ⟨areaIndex (2, 7, 8), true, ((mkRat (25117) 200000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [222, 193, 28, 5, 24, 10, 60], ⟨areaIndex (2, 4, 5), true, ((mkRat (135579) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 5 6 7), [209, 5, 39, 193, 204, 12, 68], ⟨areaIndex (2, 5, 6), true, ((mkRat (16043) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [215, 16, 201, 1, 24, 10, 126], ⟨areaIndex (1, 3, 5), true, ((mkRat (167783) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 9), [217, 117, 45, 128, 37, 196, 69], ⟨areaIndex (2, 4, 9), true, ((mkRat (59001) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [218, 211, 214, 227, 13, 28, 66], ⟨areaIndex (1, 5, 7), true, ((mkRat (172543) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 9), [0, 40, 216, 212, 149, 34, 172], ⟨areaIndex (1, 2, 6), true, ((mkRat (98683) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [10, 40, 45, 212, 130, 34, 172], ⟨areaIndex (2, 4, 6), true, ((mkRat (232337) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 7 8), [50, 212, 223, 34, 134, 39, 68], ⟨areaIndex (2, 6, 8), true, ((mkRat (13309) 125000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 5 6), [193, 39, 46, 191, 12, 204, 75], ⟨areaIndex (0, 5, 6), true, ((mkRat (51513) 250000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 4 9), [221, 43, 45, 199, 179, 203, 77], ⟨areaIndex (1, 3, 9), true, ((mkRat (121817) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [128, 45, 43, 10, 117, 217, 79], ⟨areaIndex (0, 2, 9), true, ((mkRat (30181) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [197, 45, 186, 10, 22, 165, 78], ⟨areaIndex (0, 6, 9), true, ((mkRat (115161) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [197, 45, 186, 10, 22, 165, 180], ⟨areaIndex (3, 4, 7), true, ((mkRat (473493) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [198, 45, 184, 10, 117, 165, 180], ⟨areaIndex (3, 4, 8), true, ((mkRat (472689) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [223, 45, 58, 10, 22, 238, 78], ⟨areaIndex (0, 8, 9), true, ((mkRat (197691) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 2 7 8 9), [224, 45, 58, 217, 43, 237, 79], ⟨areaIndex (2, 7, 9), true, ((mkRat (14307) 100000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 4 5), [190, 46, 225, 12, 16, 34, 171], ⟨areaIndex (0, 2, 5), true, ((mkRat (68911) 500000))⟩⟩,
    ⟨.relation (.six 4 8 0 6 7 9), [186, 196, 22, 208, 236, 53, 194], ⟨areaIndex (4, 8, 9), true, ((mkRat (44791) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 58, 200, 22, 4, 159, 69], ⟨areaIndex (1, 7, 9), true, ((mkRat (9023) 50000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [10, 58, 238, 22, 196, 159, 69], ⟨areaIndex (4, 7, 9), true, ((mkRat (12643) 62500))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [10, 184, 165, 239, 12, 242, 192], ⟨areaIndex (3, 8, 9), true, ((mkRat (190207) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 3)), [215, 62, 60], ⟨areaIndex (0, 1, 2), false, ((mkRat (4237) 5000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [217, 62, 66], ⟨areaIndex (0, 2, 4), false, ((mkRat (783059) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 7)), [202, 62, 68], ⟨areaIndex (0, 2, 7), false, ((mkRat (749201) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 8)), [203, 62, 69], ⟨areaIndex (0, 2, 8), false, ((mkRat (109063) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [225, 241, 16], ⟨areaIndex (0, 2, 4), true, ((mkRat (366401) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 7, 9)), [240, 235, 22], ⟨areaIndex (0, 2, 7), true, ((mkRat (13447) 25000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [43, 235, 239], ⟨areaIndex (0, 2, 8), true, ((mkRat (592501) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [237, 10, 68], ⟨areaIndex (0, 4, 7), true, ((mkRat (534983) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [238, 10, 69], ⟨areaIndex (0, 4, 8), true, ((mkRat (100421) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [45, 10, 172], ⟨areaIndex (0, 4, 9), true, ((mkRat (222343) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [46, 12, 233], ⟨areaIndex (0, 3, 5), true, ((mkRat (98013) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [49, 12, 236], ⟨areaIndex (0, 3, 9), true, ((mkRat (208161) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [159, 257, 22], ⟨areaIndex (0, 3, 7), true, ((mkRat (706519) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [68, 257, 22], ⟨areaIndex (3, 7, 9), false, ((mkRat (154251) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [245, 257, 239], ⟨areaIndex (0, 3, 8), true, ((mkRat (40211) 50000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [22, 236, 186], ⟨areaIndex (0, 6, 7), true, ((mkRat (448403) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [239, 236, 184], ⟨areaIndex (0, 6, 8), true, ((mkRat (266199) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [243, 187, 186], ⟨areaIndex (1, 6, 7), true, ((mkRat (450529) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [34, 231, 165], ⟨areaIndex (2, 3, 4), true, ((mkRat (24279) 50000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [34, 226, 46], ⟨areaIndex (2, 3, 5), true, ((mkRat (39293) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 7)), [34, 39, 220], ⟨areaIndex (2, 3, 7), true, ((mkRat (349237) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 5, 7, 9)), [240, 188, 183], ⟨areaIndex (2, 5, 7), true, ((mkRat (108817) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [45, 159, 244], ⟨areaIndex (3, 4, 7), true, ((mkRat (98497) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [245, 158, 176], ⟨areaIndex (3, 5, 8), true, ((mkRat (474387) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [244, 168, 186], ⟨areaIndex (4, 6, 7), true, ((mkRat (461289) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [242, 168, 184], ⟨areaIndex (4, 6, 8), true, ((mkRat (417469) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 7, 8, 9, 2) true)) ⟨areaIndex (2, 3, 7), areaIndex (2, 3, 9), areaIndex (3, 7, 9), (mkRat (1023) 1000)⟩, [259, 174], ⟨areaIndex (2, 3, 7), false, ((mkRat (132169) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [246, 24, 241, 211, 10, 221, 264], ⟨areaIndex (3, 4, 5), true, ((mkRat (54001) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [246, 24, 241, 211, 257, 234, 37], ⟨areaIndex (3, 5, 9), true, ((mkRat (86151) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [246, 24, 241, 211, 213, 178, 231], ⟨areaIndex (4, 5, 6), true, ((mkRat (33009) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [60, 227, 256, 211, 253, 29, 268], ⟨areaIndex (4, 5, 7), true, ((mkRat (52839) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [60, 227, 256, 211, 254, 30, 238], ⟨areaIndex (4, 5, 8), true, ((mkRat (185963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [60, 227, 256, 211, 255, 179, 45], ⟨areaIndex (4, 5, 9), true, ((mkRat (157717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 2, 4, false⟩, [249, 43, 239, 235, 250, 77], ⟨areaIndex (2, 4, 9), false, ((mkRat (48327) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [249, 43, 239, 235, 258, 266, 50], ⟨areaIndex (3, 7, 9), true, ((mkRat (54113) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 6, 7, false⟩, [249, 43, 239, 235, 261, 39, 169], ⟨areaIndex (6, 7, 9), true, ((mkRat (133397) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [66, 273, 16, 256, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (102027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [66, 273, 16, 256, 5, 250], ⟨areaIndex (0, 2, 5), true, ((mkRat (76921) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [66, 273, 16, 256, 66], ⟨areaIndex (0, 3, 5), false, ((mkRat (626951) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [66, 273, 16, 256, 66], ⟨areaIndex (3, 4, 5), false, ((mkRat (63113) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 8, false⟩, [66, 273, 16, 256, 70, 79], ⟨areaIndex (4, 5, 8), false, ((mkRat (474523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [66, 273, 16, 256, 223, 50, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (26517) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 5, false⟩, [284, 46, 233, 12, 284], ⟨areaIndex (0, 5, 6), false, ((mkRat (440951) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 8, false⟩, [284, 46, 233, 12, 69, 19], ⟨areaIndex (0, 6, 8), false, ((mkRat (163647) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [284, 46, 233, 12, 0, 227], ⟨areaIndex (1, 3, 6), true, ((mkRat (63917) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [284, 46, 233, 12, 10, 273], ⟨areaIndex (3, 4, 6), true, ((mkRat (85243) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [284, 46, 233, 12, 258, 207], ⟨areaIndex (3, 6, 7), true, ((mkRat (10731) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [284, 46, 233, 12, 260, 269], ⟨areaIndex (3, 6, 8), true, ((mkRat (5927) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [284, 46, 233, 12, 255, 45, 278], ⟨areaIndex (4, 6, 9), true, ((mkRat (154767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [284, 46, 233, 12, 223, 50, 287], ⟨areaIndex (6, 7, 8), true, ((mkRat (51023) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 3, 4, true⟩, [68, 292, 261, 12, 66, 268], ⟨areaIndex (3, 4, 6), false, ((mkRat (278597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 3, 7, true⟩, [68, 292, 261, 12, 68], ⟨areaIndex (3, 6, 7), false, ((mkRat (276421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 2, true⟩, [68, 280, 22, 257, 62, 248], ⟨areaIndex (0, 2, 9), false, ((mkRat (248463) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [68, 280, 22, 257, 68], ⟨areaIndex (0, 3, 9), false, ((mkRat (127093) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 7, false⟩, [68, 280, 22, 257, 68], ⟨areaIndex (0, 7, 9), false, ((mkRat (3701) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 2, 3, true⟩, [68, 280, 22, 257, 62, 272], ⟨areaIndex (2, 3, 9), false, ((mkRat (200637) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 3, 8, true⟩, [68, 280, 22, 257, 69, 50], ⟨areaIndex (3, 8, 9), false, ((mkRat (311139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 5, true⟩, [69, 293, 262, 12, 256, 19], ⟨areaIndex (0, 5, 6), true, ((mkRat (228741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [69, 293, 262, 12, 1, 221, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (12579) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [69, 245, 239, 257, 1, 221, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (4207) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 2, true⟩, [299, 49, 236, 12, 62, 298], ⟨areaIndex (0, 2, 6), false, ((mkRat (30523) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 7, false⟩, [299, 49, 236, 12, 68, 300], ⟨areaIndex (0, 6, 7), false, ((mkRat (69057) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 7, true⟩, [192, 275, 303, 16, 248, 76, 39], ⟨areaIndex (2, 5, 7), false, ((mkRat (724417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 9, true⟩, [192, 275, 303, 16, 298, 279, 40], ⟨areaIndex (2, 5, 9), false, ((mkRat (52277) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 7, 9, true⟩, [70, 277, 19, 16, 22, 244, 58], ⟨areaIndex (5, 7, 9), true, ((mkRat (13211) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 9, 4, 7, true⟩, [307, 281, 22, 236, 253, 270], ⟨areaIndex (4, 7, 9), true, ((mkRat (20683) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 9, 4, 8, true⟩, [307, 281, 22, 236, 254, 271, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (55539) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 9, 5, 8, true⟩, [307, 281, 22, 236, 19, 210, 287], ⟨areaIndex (5, 8, 9), true, ((mkRat (145227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 1, 5, false⟩, [272, 292, 39, 34, 24, 227, 229], ⟨areaIndex (1, 5, 6), true, ((mkRat (120147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 2, 5, true⟩, [272, 292, 39, 34, 265, 267], ⟨areaIndex (2, 5, 6), true, ((mkRat (26373) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 4, 5, false⟩, [272, 292, 39, 34, 225, 273, 276], ⟨areaIndex (4, 5, 6), true, ((mkRat (43139) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 8, 9, false⟩, [272, 292, 39, 34, 43, 245, 58], ⟨areaIndex (6, 8, 9), true, ((mkRat (110099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 6, 7, false⟩, [77, 312, 43, 228, 39, 270, 295], ⟨areaIndex (6, 7, 9), true, ((mkRat (34863) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [78, 311, 280, 45, 290, 304, 263], ⟨areaIndex (1, 6, 9), true, ((mkRat (169393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 5, 6, false⟩, [78, 311, 280, 45, 46, 316, 209], ⟨areaIndex (5, 6, 9), true, ((mkRat (153029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [79, 312, 245, 45, 265, 225, 205], ⟨areaIndex (2, 5, 9), true, ((mkRat (229207) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [314, 282, 303], ⟨areaIndex (0, 1, 6), true, ((mkRat (90183) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [225, 283, 16], ⟨areaIndex (0, 2, 4), true, ((mkRat (382421) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [66, 291, 12], ⟨areaIndex (0, 4, 6), false, ((mkRat (72647) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [46, 12, 303], ⟨areaIndex (0, 3, 5), true, ((mkRat (414741) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [280, 257, 22], ⟨areaIndex (0, 3, 7), true, ((mkRat (362887) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [293, 12, 262], ⟨areaIndex (0, 3, 8), true, ((mkRat (407531) 500000))⟩⟩,
    ⟨.relation (.fan (0, 6, 7) 9), [22, 236, 318], ⟨areaIndex (0, 6, 7), true, ((mkRat (231387) 500000))⟩⟩,
    ⟨.relation (.fan (0, 6, 7) 9), [307, 22, 318], ⟨areaIndex (0, 6, 9), false, ((mkRat (80001) 250000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 9), [239, 236, 317], ⟨areaIndex (0, 6, 8), true, ((mkRat (8408) 15625))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [34, 230, 290], ⟨areaIndex (1, 2, 3), true, ((mkRat (2091) 5000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [34, 315, 46], ⟨areaIndex (2, 3, 5), true, ((mkRat (63573) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 6), [34, 39, 292], ⟨areaIndex (2, 3, 7), true, ((mkRat (5589) 15625))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 6), [34, 232, 293], ⟨areaIndex (2, 3, 8), true, ((mkRat (24321) 62500))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [43, 321, 313], ⟨areaIndex (2, 5, 8), true, ((mkRat (233717) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [45, 280, 311], ⟨areaIndex (3, 4, 7), true, ((mkRat (258141) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [45, 245, 312], ⟨areaIndex (3, 4, 8), true, ((mkRat (505363) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [280, 274, 310], ⟨areaIndex (3, 5, 7), true, ((mkRat (247221) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [312, 294, 317], ⟨areaIndex (4, 6, 8), true, ((mkRat (243511) 500000))⟩⟩,
    ⟨.relation (.fan (5, 6, 7) 9), [310, 320, 318], ⟨areaIndex (5, 6, 7), true, ((mkRat (398169) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 6, 8) 9), [313, 320, 317], ⟨areaIndex (5, 6, 8), true, ((mkRat (81671) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [257, 1, 255, 0, 66], ⟨areaIndex (0, 1, 9), true, ((mkRat (175427) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 6, 7⟩), [5, 328, 251, 12, 68], ⟨areaIndex (0, 2, 6), true, ((mkRat (11379) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [37, 10, 45, 5, 299], ⟨areaIndex (2, 3, 4), true, ((mkRat (499589) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [337, 1, 30, 10, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (80381) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 5⟩), [344, 28, 225, 345, 285], ⟨areaIndex (1, 2, 4), true, ((mkRat (135189) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 6, 8⟩), [316, 30, 339, 28, 286], ⟨areaIndex (1, 4, 6), true, ((mkRat (32317) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [227, 16, 28, 325, 285], ⟨areaIndex (0, 1, 5), true, ((mkRat (107297) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [46, 328, 12, 340, 288], ⟨areaIndex (3, 6, 7), true, ((mkRat (181579) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [46, 328, 12, 340, 297], ⟨areaIndex (0, 5, 6), true, ((mkRat (144829) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 8⟩), [46, 330, 12, 341, 288], ⟨areaIndex (3, 6, 8), true, ((mkRat (199617) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [50, 253, 53, 326, 78], ⟨areaIndex (0, 7, 8), true, ((mkRat (41737) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 7⟩), [294, 22, 255, 318, 329], ⟨areaIndex (4, 7, 9), true, ((mkRat (59691) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 8⟩), [294, 239, 255, 317, 329], ⟨areaIndex (4, 8, 9), true, ((mkRat (248607) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 3, 7, 8⟩), [37, 58, 43, 280, 302], ⟨areaIndex (2, 7, 9), true, ((mkRat (148091) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [346, 325, 28, 5, 24, 10, 60], ⟨areaIndex (2, 4, 5), true, ((mkRat (76531) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [331, 16, 332, 1, 24, 10, 247], ⟨areaIndex (1, 3, 5), true, ((mkRat (3837) 20000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 9), [344, 22, 45, 251, 37, 253, 68], ⟨areaIndex (2, 4, 9), true, ((mkRat (150243) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 6 8 9), [351, 22, 317, 326, 49, 352, 307], ⟨areaIndex (3, 8, 9), true, ((mkRat (103173) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [336, 348, 253, 357, 326, 28, 66], ⟨areaIndex (1, 5, 7), true, ((mkRat (227817) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [337, 348, 254, 357, 327, 28, 66], ⟨areaIndex (1, 5, 8), true, ((mkRat (52297) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [10, 40, 45, 343, 255, 34, 299], ⟨areaIndex (2, 4, 6), true, ((mkRat (16439) 62500))⟩⟩,
    ⟨.relation (.six 2 6 0 3 7 8), [50, 343, 352, 34, 327, 39, 68], ⟨areaIndex (2, 6, 8), true, ((mkRat (12461) 100000))⟩⟩,
    ⟨.relation (.six 2 7 0 1 6 9), [322, 355, 319, 251, 342, 39, 329], ⟨areaIndex (1, 2, 7), true, ((mkRat (148841) 250000))⟩⟩,
    ⟨.relation (.six 2 8 0 1 6 9), [322, 43, 319, 252, 342, 363, 329], ⟨areaIndex (1, 2, 8), true, ((mkRat (290653) 500000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 4 9), [299, 77, 10, 43, 45, 252, 255], ⟨areaIndex (2, 3, 8), false, ((mkRat (587663) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 4 9), [345, 43, 45, 365, 305, 334, 77], ⟨areaIndex (1, 3, 9), true, ((mkRat (28071) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [252, 45, 43, 10, 239, 344, 79], ⟨areaIndex (0, 2, 9), true, ((mkRat (167761) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [328, 45, 318, 10, 22, 291, 78], ⟨areaIndex (0, 6, 9), true, ((mkRat (258453) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [328, 45, 318, 10, 22, 291, 329], ⟨areaIndex (3, 4, 7), true, ((mkRat (567227) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [330, 45, 317, 10, 239, 291, 329], ⟨areaIndex (3, 4, 8), true, ((mkRat (564241) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [352, 45, 58, 10, 22, 371, 78], ⟨areaIndex (0, 8, 9), true, ((mkRat (106631) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 4 5), [323, 46, 356, 12, 16, 34, 296], ⟨areaIndex (0, 2, 5), true, ((mkRat (209797) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 5 7), [24, 349, 360, 34, 364, 46, 308], ⟨areaIndex (1, 3, 6), true, ((mkRat (12899) 100000))⟩⟩,
    ⟨.relation (.six 4 6 1 2 5 8), [24, 339, 335, 347, 361, 362, 71], ⟨areaIndex (4, 5, 6), true, ((mkRat (90683) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 6), [10, 318, 291, 22, 12, 353, 324], ⟨areaIndex (3, 7, 9), true, ((mkRat (110591) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 5 6 8), [350, 58, 341, 22, 19, 318, 289], ⟨areaIndex (5, 7, 9), true, ((mkRat (59491) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 354, 345, 372, 1, 359, 66], ⟨areaIndex (1, 8, 9), true, ((mkRat (228301) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [10, 317, 291, 372, 12, 354, 324], ⟨areaIndex (3, 8, 9), true, ((mkRat (6723) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 3)), [331, 62, 60], ⟨areaIndex (0, 1, 2), false, ((mkRat (406671) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [24, 373, 348], ⟨areaIndex (0, 1, 2), true, ((mkRat (205047) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [357, 325, 348], ⟨areaIndex (0, 1, 3), true, ((mkRat (22309) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [314, 348, 350], ⟨areaIndex (0, 1, 6), true, ((mkRat (258551) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [361, 348, 19], ⟨areaIndex (0, 1, 8), true, ((mkRat (81897) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [344, 62, 66], ⟨areaIndex (0, 2, 4), false, ((mkRat (764827) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 7)), [333, 62, 68], ⟨areaIndex (0, 2, 7), false, ((mkRat (183647) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 9)), [37, 368, 299], ⟨areaIndex (0, 2, 3), true, ((mkRat (2123) 20000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [363, 306, 289], ⟨areaIndex (0, 2, 8), false, ((mkRat (104401) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [370, 10, 68], ⟨areaIndex (0, 4, 7), true, ((mkRat (628717) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [371, 10, 69], ⟨areaIndex (0, 4, 8), true, ((mkRat (123309) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [45, 10, 299], ⟨areaIndex (0, 4, 9), true, ((mkRat (463941) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [46, 12, 350], ⟨areaIndex (0, 3, 5), true, ((mkRat (237829) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [338, 68, 392], ⟨areaIndex (0, 5, 7), true, ((mkRat (38069) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [49, 12, 369], ⟨areaIndex (0, 3, 9), true, ((mkRat (444453) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [376, 394, 22], ⟨areaIndex (0, 3, 7), true, ((mkRat (151727) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [68, 394, 22], ⟨areaIndex (3, 7, 9), false, ((mkRat (280371) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [379, 394, 372], ⟨areaIndex (0, 3, 8), true, ((mkRat (872851) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [375, 16, 350], ⟨areaIndex (0, 4, 6), true, ((mkRat (70503) 125000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [22, 369, 318], ⟨areaIndex (0, 6, 7), true, ((mkRat (98181) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [372, 369, 317], ⟨areaIndex (0, 6, 8), true, ((mkRat (290907) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [289, 369, 317], ⟨areaIndex (0, 8, 9), false, ((mkRat (71509) 250000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [378, 319, 317], ⟨areaIndex (1, 6, 8), true, ((mkRat (507793) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [34, 362, 291], ⟨areaIndex (2, 3, 4), true, ((mkRat (52651) 100000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 7)), [34, 39, 349], ⟨areaIndex (2, 3, 7), true, ((mkRat (367579) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 8)), [34, 363, 351], ⟨areaIndex (2, 3, 8), true, ((mkRat (417227) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [376, 274, 377], ⟨areaIndex (3, 5, 7), true, ((mkRat (256233) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [354, 294, 317], ⟨areaIndex (4, 6, 8), true, ((mkRat (513473) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (9, 4, 1, 5, 2) true)) ⟨areaIndex (2, 4, 9), areaIndex (2, 5, 9), areaIndex (4, 5, 9), (mkRat (1023) 1000)⟩, [358, 309], ⟨areaIndex (4, 5, 9), true, ((mkRat (177643) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 7, 8, 9, 2) true)) ⟨areaIndex (2, 3, 7), areaIndex (2, 3, 9), areaIndex (3, 7, 9), (mkRat (1023) 1000)⟩, [396, 301], ⟨areaIndex (2, 3, 7), false, ((mkRat (28833) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [380, 24, 373, 348, 10, 345, 403], ⟨areaIndex (3, 4, 5), true, ((mkRat (291173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [380, 24, 373, 348, 394, 367, 37], ⟨areaIndex (3, 5, 9), true, ((mkRat (24177) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [380, 24, 373, 348, 398, 347, 362], ⟨areaIndex (4, 5, 6), true, ((mkRat (12289) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 2, false⟩, [60, 357, 392, 348, 381, 387], ⟨areaIndex (0, 2, 5), true, ((mkRat (215711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 8, false⟩, [60, 374, 12, 383, 352, 32, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (51483) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [385, 356, 16, 413, 397, 405, 371], ⟨areaIndex (3, 5, 8), true, ((mkRat (549873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [388, 43, 372, 368, 395, 404, 50], ⟨areaIndex (3, 7, 9), true, ((mkRat (237229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 6, 7, false⟩, [388, 43, 372, 368, 399, 39, 414], ⟨areaIndex (6, 7, 9), true, ((mkRat (14131) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [66, 410, 16, 392, 382, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (447) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [66, 410, 16, 392, 66], ⟨areaIndex (0, 3, 5), false, ((mkRat (605783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [66, 410, 16, 392, 66], ⟨areaIndex (0, 4, 5), false, ((mkRat (357) 1600))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 8, false⟩, [66, 410, 16, 392, 61, 73, 30], ⟨areaIndex (1, 5, 8), false, ((mkRat (39153) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 4, false⟩, [419, 46, 350, 12, 66, 420], ⟨areaIndex (0, 4, 6), false, ((mkRat (360127) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [419, 46, 350, 12, 382, 357], ⟨areaIndex (1, 3, 6), true, ((mkRat (139049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [419, 46, 350, 12, 10, 410], ⟨areaIndex (3, 4, 6), true, ((mkRat (179693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [419, 46, 350, 12, 395, 406], ⟨areaIndex (3, 6, 7), true, ((mkRat (195139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [419, 46, 350, 12, 397, 415], ⟨areaIndex (3, 6, 8), true, ((mkRat (218417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 9, false⟩, [419, 46, 350, 12, 394, 411], ⟨areaIndex (3, 6, 9), true, ((mkRat (3917) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [419, 46, 350, 12, 391, 45, 408], ⟨areaIndex (4, 6, 9), true, ((mkRat (162941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [68, 425, 399, 12, 10, 389], ⟨areaIndex (0, 4, 6), true, ((mkRat (59931) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 5, true⟩, [68, 425, 399, 12, 392, 393], ⟨areaIndex (0, 5, 6), true, ((mkRat (302833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 3, 7, true⟩, [68, 425, 399, 12, 68], ⟨areaIndex (3, 6, 7), false, ((mkRat (233919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 2, true⟩, [68, 416, 22, 394, 62, 386], ⟨areaIndex (0, 2, 9), false, ((mkRat (23459) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [68, 416, 22, 394, 68], ⟨areaIndex (0, 3, 9), false, ((mkRat (97519) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 7, false⟩, [68, 416, 22, 394, 68], ⟨areaIndex (0, 7, 9), false, ((mkRat (68071) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 2, true⟩, [433, 427, 369, 12, 62, 432], ⟨areaIndex (0, 2, 6), false, ((mkRat (271741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 3, true⟩, [433, 427, 369, 12, 433], ⟨areaIndex (0, 3, 6), false, ((mkRat (131217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 7, false⟩, [433, 427, 369, 12, 68, 434], ⟨areaIndex (0, 6, 7), false, ((mkRat (13089) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 8, false⟩, [433, 427, 369, 12, 69, 401], ⟨areaIndex (0, 6, 8), false, ((mkRat (158191) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 3, 7, false⟩, [433, 427, 369, 12, 395, 416], ⟨areaIndex (3, 6, 7), true, ((mkRat (39521) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 2, true⟩, [422, 412, 430, 16, 385, 435], ⟨areaIndex (0, 2, 5), false, ((mkRat (30773) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 9, 0, 3, true⟩, [437, 417, 22, 369, 436, 68], ⟨areaIndex (0, 3, 9), false, ((mkRat (47513) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 9, 1, 3, true⟩, [437, 417, 22, 369, 382, 423, 72], ⟨areaIndex (1, 3, 9), false, ((mkRat (212383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 9, 1, 8, true⟩, [437, 417, 22, 369, 384, 402, 32], ⟨areaIndex (1, 8, 9), true, ((mkRat (252099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 9, 3, 6, false⟩, [437, 417, 22, 369, 12, 431], ⟨areaIndex (3, 6, 9), false, ((mkRat (26033) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 9, 4, 8, true⟩, [437, 417, 22, 369, 390, 407, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (275713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 3, 8, false⟩, [438, 317, 372, 369, 397, 426], ⟨areaIndex (3, 8, 9), true, ((mkRat (225487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 8, 9, false⟩, [409, 439, 39, 34, 43, 446, 58], ⟨areaIndex (6, 8, 9), true, ((mkRat (29927) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 4, 8, false⟩, [366, 426, 363, 34, 77, 79], ⟨areaIndex (4, 6, 8), false, ((mkRat (160541) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [77, 445, 43, 358, 404, 370, 50], ⟨areaIndex (3, 7, 9), true, ((mkRat (122977) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 6, false⟩, [448, 447, 445, 428, 429, 400], ⟨areaIndex (0, 6, 9), true, ((mkRat (259347) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [357, 392, 418], ⟨areaIndex (0, 1, 3), true, ((mkRat (389629) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [46, 12, 430], ⟨areaIndex (0, 3, 5), true, ((mkRat (488833) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [449, 394, 22], ⟨areaIndex (0, 3, 7), true, ((mkRat (783407) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [426, 12, 400], ⟨areaIndex (0, 3, 8), true, ((mkRat (893231) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [427, 12, 450], ⟨areaIndex (0, 3, 9), true, ((mkRat (14071) 31250))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [446, 367, 443], ⟨areaIndex (1, 3, 8), true, ((mkRat (617941) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [34, 40, 427], ⟨areaIndex (2, 3, 9), true, ((mkRat (11357) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [452, 1, 16, 451, 66], ⟨areaIndex (0, 1, 5), true, ((mkRat (119129) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 5, 8⟩), [456, 28, 357, 30, 421], ⟨areaIndex (1, 3, 4), true, ((mkRat (192349) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [45, 451, 459, 455, 66], ⟨areaIndex (1, 3, 9), true, ((mkRat (80347) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [442, 66, 45, 451, 455], ⟨areaIndex (1, 3, 4), false, ((mkRat (30599) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 9⟩), [444, 60, 460, 12, 455], ⟨areaIndex (1, 3, 6), false, ((mkRat (3763) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 9⟩), [444, 66, 45, 12, 455], ⟨areaIndex (3, 4, 6), false, ((mkRat (104867) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [45, 453, 449, 10, 441], ⟨areaIndex (3, 4, 7), true, ((mkRat (304261) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [411, 12, 46, 455, 419], ⟨areaIndex (3, 6, 9), true, ((mkRat (98819) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [411, 12, 46, 455, 444], ⟨areaIndex (0, 3, 5), true, ((mkRat (4599) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [444, 419, 46, 455, 12], ⟨areaIndex (3, 5, 9), false, ((mkRat (228023) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 7, 9⟩), [449, 466, 411, 453, 441], ⟨areaIndex (3, 5, 7), true, ((mkRat (616497) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 6, 8, 9⟩), [446, 12, 465, 454, 441], ⟨areaIndex (3, 6, 8), true, ((mkRat (28739) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 5, 7⟩), [464, 357, 468, 459, 72], ⟨areaIndex (3, 4, 5), true, ((mkRat (151259) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 9⟩), [467, 462, 46, 460, 465], ⟨areaIndex (1, 3, 5), false, ((mkRat (141461) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 6, 9⟩), [457, 424, 34, 45, 444], ⟨areaIndex (2, 3, 4), true, ((mkRat (286503) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 5, 6, 9⟩), [457, 46, 34, 411, 444], ⟨areaIndex (2, 3, 5), true, ((mkRat (426311) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 9⟩), [463, 467, 45, 46, 465], ⟨areaIndex (3, 4, 5), false, ((mkRat (198217) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 6, 8, 9⟩), [45, 469, 424, 446, 444], ⟨areaIndex (3, 4, 8), true, ((mkRat (14861) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 5, 8⟩), [475, 28, 470, 30, 461], ⟨areaIndex (4, 5, 8), true, ((mkRat (272613) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 3, 5, 8⟩), [77, 474, 472, 476, 475], ⟨areaIndex (2, 4, 5), false, ((mkRat (129799) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 2, 3⟩), [473, 458, 24, 466, 440], ⟨areaIndex (1, 3, 5), true, ((mkRat (21173) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 2, 3⟩), [471, 440, 24, 466, 473], ⟨areaIndex (0, 1, 5), false, ((mkRat (25169) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 2, 4⟩), [477, 479, 24, 16, 28], ⟨areaIndex (0, 2, 5), false, ((mkRat (9381) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [478, 16, 28, 466, 479], ⟨areaIndex (3, 4, 5), true, ((mkRat (72663) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [474, 480, 473, 16, 466], ⟨areaIndex (2, 4, 5), false, ((mkRat (254491) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 2, 3, 4⟩), [473, 28, 481, 24, 471], ⟨areaIndex (2, 4, 5), true, ((mkRat (259559) 1000000))⟩⟩]⟩, .interval 483 482⟩

def bittt_node_rmpppmmmmppmmpEndInput : Box := [((mkRat (347) 500), (mkRat (478541) 500000)), ((mkRat (167141) 500000), (mkRat (899437) 1000000)), ((mkRat (5169) 50000), (mkRat (152573) 500000)), ((mkRat (97161) 1000000), (mkRat (24719) 62500)), ((mkRat (12437) 100000), (mkRat (62361) 125000)), ((mkRat (322873) 1000000), (mkRat (144271) 200000)), ((mkRat (78819) 250000), (mkRat (43543) 50000)), ((mkRat (125593) 1000000), (mkRat (631489) 1000000)), ((mkRat (1918) 3125), 1), ((mkRat (378723) 500000), (mkRat (440637) 500000)), ((mkRat (24029) 50000), (mkRat (440227) 500000)), ((mkRat (81749) 100000), 1), ((mkRat (82669) 200000), (mkRat (43231) 50000)), ((mkRat (340821) 1000000), (mkRat (788967) 1000000))]

def bittt_node_rmpppmmmmppmmpEndFacts0 : List SFact := (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))

def bittt_node_rmpppmmmmppmmpEndSignData1 : List SignStep := (bittt_node_rmpppmmmmppmmpEnd.signs.drop 0).take 8
def bittt_node_rmpppmmmmppmmpEndFacts1 : List SFact := bittt_node_rmpppmmmmppmmpEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmmpEndFacts0
theorem bittt_node_rmpppmmmmppmmpEndSigns1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts0 bittt_node_rmpppmmmmppmmpEndSignData1 = some bittt_node_rmpppmmmmppmmpEndFacts1 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmpEndSignData2 : List SignStep := (bittt_node_rmpppmmmmppmmpEnd.signs.drop 8).take 8
def bittt_node_rmpppmmmmppmmpEndFacts2 : List SFact := bittt_node_rmpppmmmmppmmpEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmmpEndFacts1
theorem bittt_node_rmpppmmmmppmmpEndSigns2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts1 bittt_node_rmpppmmmmppmmpEndSignData2 = some bittt_node_rmpppmmmmppmmpEndFacts2 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmpEndSignData3 : List SignStep := (bittt_node_rmpppmmmmppmmpEnd.signs.drop 16).take 8
def bittt_node_rmpppmmmmppmmpEndFacts3 : List SFact := bittt_node_rmpppmmmmppmmpEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmmpEndFacts2
theorem bittt_node_rmpppmmmmppmmpEndSigns3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts2 bittt_node_rmpppmmmmppmmpEndSignData3 = some bittt_node_rmpppmmmmppmmpEndFacts3 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmpEndSignData4 : List SignStep := (bittt_node_rmpppmmmmppmmpEnd.signs.drop 24).take 8
def bittt_node_rmpppmmmmppmmpEndFacts4 : List SFact := bittt_node_rmpppmmmmppmmpEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmmpEndFacts3
theorem bittt_node_rmpppmmmmppmmpEndSigns4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts3 bittt_node_rmpppmmmmppmmpEndSignData4 = some bittt_node_rmpppmmmmppmmpEndFacts4 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmpEndSignData5 : List SignStep := (bittt_node_rmpppmmmmppmmpEnd.signs.drop 32).take 8
def bittt_node_rmpppmmmmppmmpEndFacts5 : List SFact := bittt_node_rmpppmmmmppmmpEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmmpEndFacts4
theorem bittt_node_rmpppmmmmppmmpEndSigns5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts4 bittt_node_rmpppmmmmppmmpEndSignData5 = some bittt_node_rmpppmmmmppmmpEndFacts5 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmpEndSignData6 : List SignStep := (bittt_node_rmpppmmmmppmmpEnd.signs.drop 40).take 5
def bittt_node_rmpppmmmmppmmpEndFacts6 : List SFact := bittt_node_rmpppmmmmppmmpEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmmpEndFacts5
theorem bittt_node_rmpppmmmmppmmpEndSigns6_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts5 bittt_node_rmpppmmmmppmmpEndSignData6 = some bittt_node_rmpppmmmmppmmpEndFacts6 := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndSigns_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts0 bittt_node_rmpppmmmmppmmpEnd.signs = some bittt_node_rmpppmmmmppmmpEndFacts6 := by
  let chunks := bittt_node_rmpppmmmmppmmpEndSignData1 ++ (bittt_node_rmpppmmmmppmmpEndSignData2 ++ (bittt_node_rmpppmmmmppmmpEndSignData3 ++ (bittt_node_rmpppmmmmppmmpEndSignData4 ++ (bittt_node_rmpppmmmmppmmpEndSignData5 ++ (bittt_node_rmpppmmmmppmmpEndSignData6)))))
  have hSteps : chunks = bittt_node_rmpppmmmmppmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts0 steps = some bittt_node_rmpppmmmmppmmpEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmppmmpEndSigns1_checked (replaySigns_compose bittt_node_rmpppmmmmppmmpEndSigns2_checked (replaySigns_compose bittt_node_rmpppmmmmppmmpEndSigns3_checked (replaySigns_compose bittt_node_rmpppmmmmppmmpEndSigns4_checked (replaySigns_compose bittt_node_rmpppmmmmppmmpEndSigns5_checked (bittt_node_rmpppmmmmppmmpEndSigns6_checked))))))

theorem bittt_node_rmpppmmmmppmmpEndSeeds0_checked :
    (listSlice bittt_node_rmpppmmmmppmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndSeeds1_checked :
    (listSlice bittt_node_rmpppmmmmppmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndSeeds2_checked :
    (listSlice bittt_node_rmpppmmmmppmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndSeeds3_checked :
    (listSlice bittt_node_rmpppmmmmppmmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndSeeds4_checked :
    (listSlice bittt_node_rmpppmmmmppmmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndSeeds5_checked :
    (listSlice bittt_node_rmpppmmmmppmmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndSeeds6_checked :
    (listSlice bittt_node_rmpppmmmmppmmpEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndSeeds7_checked :
    (listSlice bittt_node_rmpppmmmmppmmpEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndSeeds8_checked :
    (listSlice bittt_node_rmpppmmmmppmmpEnd.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndSeeds9_checked :
    (listSlice bittt_node_rmpppmmmmppmmpEnd.area.seeds (72,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndSeeds_checked : bittt_node_rmpppmmmmppmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppmmpEndSeeds0_checked, bittt_node_rmpppmmmmppmmpEndSeeds1_checked, bittt_node_rmpppmmmmppmmpEndSeeds2_checked, bittt_node_rmpppmmmmppmmpEndSeeds3_checked, bittt_node_rmpppmmmmppmmpEndSeeds4_checked, bittt_node_rmpppmmmmppmmpEndSeeds5_checked, bittt_node_rmpppmmmmppmmpEndSeeds6_checked, bittt_node_rmpppmmmmppmmpEndSeeds7_checked, bittt_node_rmpppmmmmppmmpEndSeeds8_checked, bittt_node_rmpppmmmmppmmpEndSeeds9_checked]

def bittt_node_rmpppmmmmppmmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (332773) 781250))⟩,
    ⟨18, true, ((mkRat (8338063) 25000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (167141) 500000))⟩,
    ⟨25, true, ((mkRat (53965316093) 500000000000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨29, true, ((mkRat (56965162761) 500000000000))⟩,
    ⟨34, true, ((mkRat (27478548013) 31250000000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨128, true, ((mkRat (5225004029) 15625000000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨139, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (279) 1000))⟩,
    ⟨238, true, ((mkRat (279) 1000))⟩,
    ⟨239, true, ((mkRat (279) 1000))⟩,
    ⟨257, true, ((mkRat (279) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨279, true, ((mkRat (93) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨358, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (279) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (430417481417) 500000000000))⟩,
    ⟨13, false, ((mkRat (478541) 500000))⟩,
    ⟨18, false, ((mkRat (210666668807) 250000000000))⟩,
    ⟨23, false, ((mkRat (137229801401) 500000000000))⟩,
    ⟨24, false, ((mkRat (899437) 1000000))⟩,
    ⟨27, false, ((mkRat (396325221369) 500000000000))⟩,
    ⟨28, false, ((mkRat (899437) 1000000))⟩,
    ⟨34, false, ((mkRat (49497774791) 50000000000))⟩,
    ⟨35, false, ((mkRat (3542488147) 5000000000))⟩,
    ⟨37, false, ((mkRat (255569841) 312500000))⟩,
    ⟨38, false, ((mkRat (2375794099) 2500000000))⟩,
    ⟨48, false, ((mkRat (80102585411) 100000000000))⟩,
    ⟨128, false, ((mkRat (443131399) 500000000))⟩,
    ⟨137, false, ((mkRat (388947) 500000))⟩,
    ⟨138, false, ((mkRat (20650343537) 25000000000))⟩,
    ⟨234, false, ((mkRat (369037262333) 500000000000))⟩,
    ⟨237, false, ((mkRat (139446882273) 250000000000))⟩,
    ⟨247, false, ((mkRat (437343286077) 500000000000))⟩,
    ⟨248, false, ((mkRat (783293) 1000000))⟩,
    ⟨347, false, ((mkRat (351156520533) 500000000000))⟩,
    ⟨348, false, ((mkRat (35115808483) 50000000000))⟩,
    ⟨12, true, ((mkRat (29393) 100000))⟩,
    ⟨27, true, ((mkRat (29993) 100000))⟩,
    ⟨39, false, ((mkRat (39489) 62500))⟩,
    ⟨69, false, ((mkRat (6966) 15625))⟩,
    ⟨47, true, ((mkRat (1449) 5000))⟩,
    ⟨57, true, ((mkRat (95219) 1000000))⟩,
    ⟨135, true, ((mkRat (105117) 1000000))⟩,
    ⟨134, true, ((mkRat (13423) 125000))⟩,
    ⟨123, true, ((mkRat (20009) 62500))⟩,
    ⟨345, true, ((mkRat (127879) 1000000))⟩,
    ⟨139, true, ((mkRat (4773) 50000))⟩,
    ⟨234, true, ((mkRat (16079) 40000))⟩,
    ⟨39, true, ((mkRat (86027) 250000))⟩,
    ⟨346, true, ((mkRat (132207) 1000000))⟩,
    ⟨347, true, ((mkRat (1449) 5000))⟩,
    ⟨367, true, ((mkRat (127719) 1000000))⟩,
    ⟨368, true, ((mkRat (127719) 1000000))⟩,
    ⟨134, true, ((mkRat (134481) 1000000))⟩,
    ⟨78, true, ((mkRat (133893) 1000000))⟩,
    ⟨256, true, ((mkRat (4759) 50000))⟩,
    ⟨279, true, ((mkRat (27673) 250000))⟩,
    ⟨135, true, ((mkRat (152869) 1000000))⟩,
    ⟨129, true, ((mkRat (216727) 1000000))⟩,
    ⟨189, true, ((mkRat (125819) 1000000))⟩,
    ⟨249, true, ((mkRat (178683) 1000000))⟩,
    ⟨389, true, ((mkRat (20161) 125000))⟩,
    ⟨29, true, ((mkRat (86917) 500000))⟩,
    ⟨89, true, ((mkRat (33189) 250000))⟩,
    ⟨245, true, ((mkRat (127719) 1000000))⟩,
    ⟨259, true, ((mkRat (26633) 200000))⟩,
    ⟨246, true, ((mkRat (23023) 125000))⟩,
    ⟨268, true, ((mkRat (1309) 12500))⟩,
    ⟨56, true, ((mkRat (71521) 500000))⟩,
    ⟨279, true, ((mkRat (124237) 1000000))⟩,
    ⟨29, true, ((mkRat (248493) 1000000))⟩,
    ⟨69, true, ((mkRat (178373) 1000000))⟩,
    ⟨348, true, ((mkRat (56199) 200000))⟩,
    ⟨89, true, ((mkRat (171377) 1000000))⟩,
    ⟨379, true, ((mkRat (37653) 250000))⟩,
    ⟨139, true, ((mkRat (97399) 1000000))⟩,
    ⟨458, true, ((mkRat (98977) 1000000))⟩,
    ⟨489, true, ((mkRat (24493) 200000))⟩,
    ⟨169, true, ((mkRat (24541) 250000))⟩,
    ⟨679, true, ((mkRat (3939) 40000))⟩,
    ⟨179, true, ((mkRat (74039) 500000))⟩,
    ⟨479, true, ((mkRat (157767) 1000000))⟩,
    ⟨24, false, ((mkRat (862441) 1000000))⟩,
    ⟨27, true, ((mkRat (46573) 100000))⟩,
    ⟨28, true, ((mkRat (51287) 100000))⟩,
    ⟨47, true, ((mkRat (35129) 100000))⟩,
    ⟨49, true, ((mkRat (340489) 1000000))⟩,
    ⟨35, true, ((mkRat (164521) 500000))⟩,
    ⟨39, true, ((mkRat (364373) 1000000))⟩,
    ⟨39, false, ((mkRat (143553) 250000))⟩,
    ⟨38, true, ((mkRat (348519) 500000))⟩,
    ⟨48, true, ((mkRat (284977) 1000000))⟩,
    ⟨67, true, ((mkRat (46231) 125000))⟩,
    ⟨68, true, ((mkRat (1771) 4000))⟩,
    ⟨138, true, ((mkRat (192253) 500000))⟩,
    ⟨167, true, ((mkRat (344717) 1000000))⟩,
    ⟨234, true, ((mkRat (409391) 1000000))⟩,
    ⟨235, true, ((mkRat (14059) 50000))⟩,
    ⟨237, true, ((mkRat (313719) 1000000))⟩,
    ⟨238, true, ((mkRat (325439) 1000000))⟩,
    ⟨257, true, ((mkRat (175201) 500000))⟩,
    ⟨347, true, ((mkRat (401379) 1000000))⟩,
    ⟨348, true, ((mkRat (376753) 1000000))⟩,
    ⟨467, true, ((mkRat (174621) 500000))⟩,
    ⟨567, true, ((mkRat (11379) 40000))⟩,
    ⟨19, true, ((mkRat (38057) 125000))⟩,
    ⟨279, true, ((mkRat (31719) 250000))⟩,
    ⟨345, true, ((mkRat (30581) 125000))⟩,
    ⟨25, true, ((mkRat (110089) 1000000))⟩,
    ⟨457, true, ((mkRat (8211) 50000))⟩,
    ⟨458, true, ((mkRat (30247) 200000))⟩,
    ⟨459, true, ((mkRat (132529) 1000000))⟩,
    ⟨357, true, ((mkRat (47653) 125000))⟩,
    ⟨358, true, ((mkRat (387019) 1000000))⟩,
    ⟨359, true, ((mkRat (38311) 250000))⟩,
    ⟨379, true, ((mkRat (197197) 1000000))⟩,
    ⟨25, true, ((mkRat (23969) 200000))⟩,
    ⟨35, false, ((mkRat (163077) 250000))⟩,
    ⟨345, false, ((mkRat (283957) 500000))⟩,
    ⟨578, true, ((mkRat (20621) 200000))⟩,
    ⟨136, true, ((mkRat (60369) 500000))⟩,
    ⟨346, true, ((mkRat (160243) 1000000))⟩,
    ⟨367, true, ((mkRat (30659) 200000))⟩,
    ⟨368, true, ((mkRat (77277) 500000))⟩,
    ⟨469, true, ((mkRat (837) 6250))⟩,
    ⟨678, true, ((mkRat (10027) 100000))⟩,
    ⟨26, true, ((mkRat (47509) 500000))⟩,
    ⟨346, false, ((mkRat (192023) 500000))⟩,
    ⟨39, false, ((mkRat (527627) 1000000))⟩,
    ⟨189, true, ((mkRat (11509) 62500))⟩,
    ⟨239, false, ((mkRat (426041) 1000000))⟩,
    ⟨489, true, ((mkRat (171557) 1000000))⟩,
    ⟨589, true, ((mkRat (16367) 125000))⟩,
    ⟨56, true, ((mkRat (203) 1250))⟩,
    ⟨146, true, ((mkRat (4493) 40000))⟩,
    ⟨149, true, ((mkRat (314) 3125))⟩,
    ⟨69, false, ((mkRat (341627) 1000000))⟩,
    ⟨367, true, ((mkRat (157083) 1000000))⟩,
    ⟨256, true, ((mkRat (1664) 15625))⟩,
    ⟨579, true, ((mkRat (100519) 1000000))⟩,
    ⟨689, true, ((mkRat (20877) 200000))⟩,
    ⟨456, true, ((mkRat (154293) 1000000))⟩,
    ⟨679, true, ((mkRat (125081) 1000000))⟩,
    ⟨169, true, ((mkRat (36247) 250000))⟩,
    ⟨259, true, ((mkRat (191679) 1000000))⟩,
    ⟨569, true, ((mkRat (27113) 200000))⟩,
    ⟨24, true, ((mkRat (85141) 250000))⟩,
    ⟨27, true, ((mkRat (468369) 1000000))⟩,
    ⟨46, false, ((mkRat (736713) 1000000))⟩,
    ⟨35, true, ((mkRat (871) 2500))⟩,
    ⟨67, false, ((mkRat (567741) 1000000))⟩,
    ⟨47, true, ((mkRat (352439) 1000000))⟩,
    ⟨48, true, ((mkRat (67447) 200000))⟩,
    ⟨67, true, ((mkRat (198227) 500000))⟩,
    ⟨68, true, ((mkRat (90827) 200000))⟩,
    ⟨128, true, ((mkRat (493871) 1000000))⟩,
    ⟨138, true, ((mkRat (442831) 1000000))⟩,
    ⟨235, true, ((mkRat (18281) 62500))⟩,
    ⟨237, true, ((mkRat (343083) 1000000))⟩,
    ⟨238, true, ((mkRat (176137) 500000))⟩,
    ⟨257, true, ((mkRat (209537) 500000))⟩,
    ⟨258, true, ((mkRat (83123) 200000))⟩,
    ⟨348, true, ((mkRat (85169) 200000))⟩,
    ⟨357, true, ((mkRat (5637) 12500))⟩,
    ⟨468, true, ((mkRat (204931) 500000))⟩,
    ⟨567, true, ((mkRat (72233) 200000))⟩,
    ⟨568, true, ((mkRat (185443) 500000))⟩,
    ⟨15, true, ((mkRat (48963) 500000))⟩,
    ⟨26, true, ((mkRat (12293) 125000))⟩,
    ⟨46, true, ((mkRat (23317) 50000))⟩,
    ⟨47, true, ((mkRat (74033) 200000))⟩,
    ⟨123, true, ((mkRat (192071) 500000))⟩,
    ⟨139, true, ((mkRat (22939) 200000))⟩,
    ⟨234, true, ((mkRat (481357) 1000000))⟩,
    ⟨347, true, ((mkRat (225481) 500000))⟩,
    ⟨379, false, ((mkRat (348019) 1000000))⟩,
    ⟨367, true, ((mkRat (163237) 1000000))⟩,
    ⟨134, true, ((mkRat (15153) 100000))⟩,
    ⟨124, true, ((mkRat (112903) 1000000))⟩,
    ⟨78, true, ((mkRat (35229) 250000))⟩,
    ⟨278, true, ((mkRat (25117) 200000))⟩,
    ⟨245, true, ((mkRat (135579) 1000000))⟩,
    ⟨256, true, ((mkRat (16043) 125000))⟩,
    ⟨135, true, ((mkRat (167783) 1000000))⟩,
    ⟨249, true, ((mkRat (59001) 250000))⟩,
    ⟨157, true, ((mkRat (172543) 1000000))⟩,
    ⟨126, true, ((mkRat (98683) 500000))⟩,
    ⟨246, true, ((mkRat (232337) 1000000))⟩,
    ⟨268, true, ((mkRat (13309) 125000))⟩,
    ⟨56, true, ((mkRat (51513) 250000))⟩,
    ⟨139, true, ((mkRat (121817) 1000000))⟩,
    ⟨29, true, ((mkRat (30181) 100000))⟩,
    ⟨69, true, ((mkRat (115161) 500000))⟩,
    ⟨347, true, ((mkRat (473493) 1000000))⟩,
    ⟨348, true, ((mkRat (472689) 1000000))⟩,
    ⟨89, true, ((mkRat (197691) 1000000))⟩,
    ⟨279, true, ((mkRat (14307) 100000))⟩,
    ⟨25, true, ((mkRat (68911) 500000))⟩,
    ⟨489, true, ((mkRat (44791) 250000))⟩,
    ⟨179, true, ((mkRat (9023) 50000))⟩,
    ⟨479, true, ((mkRat (12643) 62500))⟩,
    ⟨389, true, ((mkRat (190207) 1000000))⟩,
    ⟨12, false, ((mkRat (4237) 5000))⟩,
    ⟨24, false, ((mkRat (783059) 1000000))⟩,
    ⟨27, false, ((mkRat (749201) 1000000))⟩,
    ⟨28, false, ((mkRat (109063) 125000))⟩,
    ⟨24, true, ((mkRat (366401) 1000000))⟩,
    ⟨27, true, ((mkRat (13447) 25000))⟩,
    ⟨28, true, ((mkRat (592501) 1000000))⟩,
    ⟨47, true, ((mkRat (534983) 1000000))⟩,
    ⟨48, true, ((mkRat (100421) 250000))⟩,
    ⟨49, true, ((mkRat (222343) 500000))⟩,
    ⟨35, true, ((mkRat (98013) 250000))⟩,
    ⟨39, true, ((mkRat (208161) 500000))⟩,
    ⟨37, true, ((mkRat (706519) 1000000))⟩,
    ⟨379, false, ((mkRat (154251) 500000))⟩,
    ⟨38, true, ((mkRat (40211) 50000))⟩,
    ⟨67, true, ((mkRat (448403) 1000000))⟩,
    ⟨68, true, ((mkRat (266199) 500000))⟩,
    ⟨167, true, ((mkRat (450529) 1000000))⟩,
    ⟨234, true, ((mkRat (24279) 50000))⟩,
    ⟨235, true, ((mkRat (39293) 125000))⟩,
    ⟨237, true, ((mkRat (349237) 1000000))⟩,
    ⟨257, true, ((mkRat (108817) 250000))⟩,
    ⟨347, true, ((mkRat (98497) 200000))⟩,
    ⟨358, true, ((mkRat (474387) 1000000))⟩,
    ⟨467, true, ((mkRat (461289) 1000000))⟩,
    ⟨468, true, ((mkRat (417469) 1000000))⟩,
    ⟨237, false, ((mkRat (132169) 250000))⟩,
    ⟨345, true, ((mkRat (54001) 200000))⟩,
    ⟨359, true, ((mkRat (86151) 500000))⟩,
    ⟨456, true, ((mkRat (33009) 200000))⟩,
    ⟨457, true, ((mkRat (52839) 250000))⟩,
    ⟨458, true, ((mkRat (185963) 1000000))⟩,
    ⟨459, true, ((mkRat (157717) 1000000))⟩,
    ⟨249, false, ((mkRat (48327) 100000))⟩,
    ⟨379, true, ((mkRat (54113) 250000))⟩,
    ⟨679, true, ((mkRat (133397) 1000000))⟩,
    ⟨15, true, ((mkRat (102027) 1000000))⟩,
    ⟨25, true, ((mkRat (76921) 500000))⟩,
    ⟨35, false, ((mkRat (626951) 1000000))⟩,
    ⟨345, false, ((mkRat (63113) 125000))⟩,
    ⟨458, false, ((mkRat (474523) 1000000))⟩,
    ⟨578, true, ((mkRat (26517) 250000))⟩,
    ⟨56, false, ((mkRat (440951) 1000000))⟩,
    ⟨68, false, ((mkRat (163647) 250000))⟩,
    ⟨136, true, ((mkRat (63917) 500000))⟩,
    ⟨346, true, ((mkRat (85243) 500000))⟩,
    ⟨367, true, ((mkRat (10731) 62500))⟩,
    ⟨368, true, ((mkRat (5927) 31250))⟩,
    ⟨469, true, ((mkRat (154767) 1000000))⟩,
    ⟨678, true, ((mkRat (51023) 500000))⟩,
    ⟨346, false, ((mkRat (278597) 1000000))⟩,
    ⟨367, false, ((mkRat (276421) 1000000))⟩,
    ⟨29, false, ((mkRat (248463) 500000))⟩,
    ⟨39, false, ((mkRat (127093) 250000))⟩,
    ⟨79, false, ((mkRat (3701) 20000))⟩,
    ⟨239, false, ((mkRat (200637) 500000))⟩,
    ⟨389, false, ((mkRat (311139) 1000000))⟩,
    ⟨56, true, ((mkRat (228741) 1000000))⟩,
    ⟨146, true, ((mkRat (12579) 100000))⟩,
    ⟨149, true, ((mkRat (4207) 40000))⟩,
    ⟨26, false, ((mkRat (30523) 100000))⟩,
    ⟨67, false, ((mkRat (69057) 125000))⟩,
    ⟨257, false, ((mkRat (724417) 1000000))⟩,
    ⟨259, false, ((mkRat (52277) 125000))⟩,
    ⟨579, true, ((mkRat (13211) 125000))⟩,
    ⟨479, true, ((mkRat (20683) 100000))⟩,
    ⟨489, true, ((mkRat (55539) 250000))⟩,
    ⟨589, true, ((mkRat (145227) 1000000))⟩,
    ⟨156, true, ((mkRat (120147) 1000000))⟩,
    ⟨256, true, ((mkRat (26373) 200000))⟩,
    ⟨456, true, ((mkRat (43139) 250000))⟩,
    ⟨689, true, ((mkRat (110099) 1000000))⟩,
    ⟨679, true, ((mkRat (34863) 250000))⟩,
    ⟨169, true, ((mkRat (169393) 1000000))⟩,
    ⟨569, true, ((mkRat (153029) 1000000))⟩,
    ⟨259, true, ((mkRat (229207) 1000000))⟩,
    ⟨16, true, ((mkRat (90183) 200000))⟩,
    ⟨24, true, ((mkRat (382421) 1000000))⟩,
    ⟨46, false, ((mkRat (72647) 100000))⟩,
    ⟨35, true, ((mkRat (414741) 1000000))⟩,
    ⟨37, true, ((mkRat (362887) 500000))⟩,
    ⟨38, true, ((mkRat (407531) 500000))⟩,
    ⟨67, true, ((mkRat (231387) 500000))⟩,
    ⟨69, false, ((mkRat (80001) 250000))⟩,
    ⟨68, true, ((mkRat (8408) 15625))⟩,
    ⟨123, true, ((mkRat (2091) 5000))⟩,
    ⟨235, true, ((mkRat (63573) 200000))⟩,
    ⟨237, true, ((mkRat (5589) 15625))⟩,
    ⟨238, true, ((mkRat (24321) 62500))⟩,
    ⟨258, true, ((mkRat (233717) 500000))⟩,
    ⟨347, true, ((mkRat (258141) 500000))⟩,
    ⟨348, true, ((mkRat (505363) 1000000))⟩,
    ⟨357, true, ((mkRat (247221) 500000))⟩,
    ⟨468, true, ((mkRat (243511) 500000))⟩,
    ⟨567, true, ((mkRat (398169) 1000000))⟩,
    ⟨568, true, ((mkRat (81671) 200000))⟩,
    ⟨19, true, ((mkRat (175427) 500000))⟩,
    ⟨26, true, ((mkRat (11379) 100000))⟩,
    ⟨234, true, ((mkRat (499589) 1000000))⟩,
    ⟨134, true, ((mkRat (80381) 500000))⟩,
    ⟨124, true, ((mkRat (135189) 1000000))⟩,
    ⟨146, true, ((mkRat (32317) 250000))⟩,
    ⟨15, true, ((mkRat (107297) 1000000))⟩,
    ⟨367, true, ((mkRat (181579) 1000000))⟩,
    ⟨56, true, ((mkRat (144829) 500000))⟩,
    ⟨368, true, ((mkRat (199617) 1000000))⟩,
    ⟨78, true, ((mkRat (41737) 250000))⟩,
    ⟨479, true, ((mkRat (59691) 250000))⟩,
    ⟨489, true, ((mkRat (248607) 1000000))⟩,
    ⟨279, true, ((mkRat (148091) 1000000))⟩,
    ⟨245, true, ((mkRat (76531) 500000))⟩,
    ⟨135, true, ((mkRat (3837) 20000))⟩,
    ⟨249, true, ((mkRat (150243) 500000))⟩,
    ⟨389, true, ((mkRat (103173) 500000))⟩,
    ⟨157, true, ((mkRat (227817) 1000000))⟩,
    ⟨158, true, ((mkRat (52297) 250000))⟩,
    ⟨246, true, ((mkRat (16439) 62500))⟩,
    ⟨268, true, ((mkRat (12461) 100000))⟩,
    ⟨127, true, ((mkRat (148841) 250000))⟩,
    ⟨128, true, ((mkRat (290653) 500000))⟩,
    ⟨238, false, ((mkRat (587663) 1000000))⟩,
    ⟨139, true, ((mkRat (28071) 200000))⟩,
    ⟨29, true, ((mkRat (167761) 500000))⟩,
    ⟨69, true, ((mkRat (258453) 1000000))⟩,
    ⟨347, true, ((mkRat (567227) 1000000))⟩,
    ⟨348, true, ((mkRat (564241) 1000000))⟩,
    ⟨89, true, ((mkRat (106631) 500000))⟩,
    ⟨25, true, ((mkRat (209797) 1000000))⟩,
    ⟨136, true, ((mkRat (12899) 100000))⟩,
    ⟨456, true, ((mkRat (90683) 500000))⟩,
    ⟨379, true, ((mkRat (110591) 500000))⟩,
    ⟨579, true, ((mkRat (59491) 500000))⟩,
    ⟨189, true, ((mkRat (228301) 1000000))⟩,
    ⟨389, true, ((mkRat (6723) 31250))⟩,
    ⟨12, false, ((mkRat (406671) 500000))⟩,
    ⟨12, true, ((mkRat (205047) 500000))⟩,
    ⟨13, true, ((mkRat (22309) 31250))⟩,
    ⟨16, true, ((mkRat (258551) 500000))⟩,
    ⟨18, true, ((mkRat (81897) 200000))⟩,
    ⟨24, false, ((mkRat (764827) 1000000))⟩,
    ⟨27, false, ((mkRat (183647) 250000))⟩,
    ⟨23, true, ((mkRat (2123) 20000))⟩,
    ⟨28, false, ((mkRat (104401) 125000))⟩,
    ⟨47, true, ((mkRat (628717) 1000000))⟩,
    ⟨48, true, ((mkRat (123309) 250000))⟩,
    ⟨49, true, ((mkRat (463941) 1000000))⟩,
    ⟨35, true, ((mkRat (237829) 500000))⟩,
    ⟨57, true, ((mkRat (38069) 250000))⟩,
    ⟨39, true, ((mkRat (444453) 1000000))⟩,
    ⟨37, true, ((mkRat (151727) 200000))⟩,
    ⟨379, false, ((mkRat (280371) 1000000))⟩,
    ⟨38, true, ((mkRat (872851) 1000000))⟩,
    ⟨46, true, ((mkRat (70503) 125000))⟩,
    ⟨67, true, ((mkRat (98181) 200000))⟩,
    ⟨68, true, ((mkRat (290907) 500000))⟩,
    ⟨89, false, ((mkRat (71509) 250000))⟩,
    ⟨168, true, ((mkRat (507793) 1000000))⟩,
    ⟨234, true, ((mkRat (52651) 100000))⟩,
    ⟨237, true, ((mkRat (367579) 1000000))⟩,
    ⟨238, true, ((mkRat (417227) 1000000))⟩,
    ⟨357, true, ((mkRat (256233) 500000))⟩,
    ⟨468, true, ((mkRat (513473) 1000000))⟩,
    ⟨459, true, ((mkRat (177643) 1000000))⟩,
    ⟨237, false, ((mkRat (28833) 62500))⟩,
    ⟨345, true, ((mkRat (291173) 1000000))⟩,
    ⟨359, true, ((mkRat (24177) 125000))⟩,
    ⟨456, true, ((mkRat (12289) 62500))⟩,
    ⟨25, true, ((mkRat (215711) 1000000))⟩,
    ⟨678, true, ((mkRat (51483) 500000))⟩,
    ⟨358, true, ((mkRat (549873) 1000000))⟩,
    ⟨379, true, ((mkRat (237229) 1000000))⟩,
    ⟨679, true, ((mkRat (14131) 100000))⟩,
    ⟨15, true, ((mkRat (447) 4000))⟩,
    ⟨35, false, ((mkRat (605783) 1000000))⟩,
    ⟨45, false, ((mkRat (357) 1600))⟩,
    ⟨158, false, ((mkRat (39153) 100000))⟩,
    ⟨46, false, ((mkRat (360127) 500000))⟩,
    ⟨136, true, ((mkRat (139049) 1000000))⟩,
    ⟨346, true, ((mkRat (179693) 1000000))⟩,
    ⟨367, true, ((mkRat (195139) 1000000))⟩,
    ⟨368, true, ((mkRat (218417) 1000000))⟩,
    ⟨369, true, ((mkRat (3917) 40000))⟩,
    ⟨469, true, ((mkRat (162941) 1000000))⟩,
    ⟨46, true, ((mkRat (59931) 100000))⟩,
    ⟨56, true, ((mkRat (302833) 1000000))⟩,
    ⟨367, false, ((mkRat (233919) 1000000))⟩,
    ⟨29, false, ((mkRat (23459) 50000))⟩,
    ⟨39, false, ((mkRat (97519) 200000))⟩,
    ⟨79, false, ((mkRat (68071) 500000))⟩,
    ⟨26, false, ((mkRat (271741) 1000000))⟩,
    ⟨36, false, ((mkRat (131217) 1000000))⟩,
    ⟨67, false, ((mkRat (13089) 25000))⟩,
    ⟨68, false, ((mkRat (158191) 250000))⟩,
    ⟨367, true, ((mkRat (39521) 200000))⟩,
    ⟨25, false, ((mkRat (30773) 62500))⟩,
    ⟨39, false, ((mkRat (47513) 100000))⟩,
    ⟨139, false, ((mkRat (212383) 1000000))⟩,
    ⟨189, true, ((mkRat (252099) 1000000))⟩,
    ⟨369, false, ((mkRat (26033) 250000))⟩,
    ⟨489, true, ((mkRat (275713) 1000000))⟩,
    ⟨389, true, ((mkRat (225487) 1000000))⟩,
    ⟨689, true, ((mkRat (29927) 250000))⟩,
    ⟨468, false, ((mkRat (160541) 250000))⟩,
    ⟨379, true, ((mkRat (122977) 500000))⟩,
    ⟨69, true, ((mkRat (259347) 1000000))⟩,
    ⟨13, true, ((mkRat (389629) 500000))⟩,
    ⟨35, true, ((mkRat (488833) 1000000))⟩,
    ⟨37, true, ((mkRat (783407) 1000000))⟩,
    ⟨38, true, ((mkRat (893231) 1000000))⟩,
    ⟨39, true, ((mkRat (14071) 31250))⟩,
    ⟨138, true, ((mkRat (617941) 1000000))⟩,
    ⟨239, true, ((mkRat (11357) 40000))⟩,
    ⟨15, true, ((mkRat (119129) 1000000))⟩,
    ⟨134, true, ((mkRat (192349) 1000000))⟩,
    ⟨139, true, ((mkRat (80347) 500000))⟩,
    ⟨134, false, ((mkRat (30599) 100000))⟩,
    ⟨136, false, ((mkRat (3763) 20000))⟩,
    ⟨346, false, ((mkRat (104867) 500000))⟩,
    ⟨347, true, ((mkRat (304261) 500000))⟩,
    ⟨369, true, ((mkRat (98819) 1000000))⟩,
    ⟨35, true, ((mkRat (4599) 8000))⟩,
    ⟨359, false, ((mkRat (228023) 1000000))⟩,
    ⟨357, true, ((mkRat (616497) 1000000))⟩,
    ⟨368, true, ((mkRat (28739) 125000))⟩,
    ⟨345, true, ((mkRat (151259) 500000))⟩,
    ⟨135, false, ((mkRat (141461) 500000))⟩,
    ⟨234, true, ((mkRat (286503) 500000))⟩,
    ⟨235, true, ((mkRat (426311) 1000000))⟩,
    ⟨345, false, ((mkRat (198217) 500000))⟩,
    ⟨348, true, ((mkRat (14861) 25000))⟩,
    ⟨458, true, ((mkRat (272613) 1000000))⟩,
    ⟨245, false, ((mkRat (129799) 500000))⟩,
    ⟨135, true, ((mkRat (21173) 100000))⟩,
    ⟨15, false, ((mkRat (25169) 125000))⟩,
    ⟨25, false, ((mkRat (9381) 20000))⟩,
    ⟨345, true, ((mkRat (72663) 200000))⟩,
    ⟨245, false, ((mkRat (254491) 1000000))⟩,
    ⟨245, true, ((mkRat (259559) 1000000))⟩]
theorem bittt_node_rmpppmmmmppmmpEndRecords_eq : bittt_node_rmpppmmmmppmmpEndRecords = bittt_node_rmpppmmmmppmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmppmmpEndArea0_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 bittt_node_rmpppmmmmppmmpEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndArea1_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 bittt_node_rmpppmmmmppmmpEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndArea2_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 bittt_node_rmpppmmmmppmmpEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndArea3_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 bittt_node_rmpppmmmmppmmpEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndArea4_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 bittt_node_rmpppmmmmppmmpEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndArea5_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 bittt_node_rmpppmmmmppmmpEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndArea6_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 bittt_node_rmpppmmmmppmmpEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndArea7_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 bittt_node_rmpppmmmmppmmpEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndArea8_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 bittt_node_rmpppmmmmppmmpEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndArea9_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 bittt_node_rmpppmmmmppmmpEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndArea10_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 bittt_node_rmpppmmmmppmmpEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndArea11_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 bittt_node_rmpppmmmmppmmpEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndArea12_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 bittt_node_rmpppmmmmppmmpEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndArea13_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 bittt_node_rmpppmmmmppmmpEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndArea14_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 bittt_node_rmpppmmmmppmmpEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndArea15_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 bittt_node_rmpppmmmmppmmpEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndArea16_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 bittt_node_rmpppmmmmppmmpEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndArea17_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 bittt_node_rmpppmmmmppmmpEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndArea18_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 bittt_node_rmpppmmmmppmmpEndRecords (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndArea19_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 bittt_node_rmpppmmmmppmmpEndRecords (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndArea20_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 bittt_node_rmpppmmmmppmmpEndRecords (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndArea21_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 bittt_node_rmpppmmmmppmmpEndRecords (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndArea22_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 bittt_node_rmpppmmmmppmmpEndRecords (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndArea23_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 bittt_node_rmpppmmmmppmmpEndRecords (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndArea24_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 bittt_node_rmpppmmmmppmmpEndRecords (288,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndArea25_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 bittt_node_rmpppmmmmppmmpEndRecords (300,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndArea26_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 bittt_node_rmpppmmmmppmmpEndRecords (312,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndArea27_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 bittt_node_rmpppmmmmppmmpEndRecords (324,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndArea28_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 bittt_node_rmpppmmmmppmmpEndRecords (336,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndArea29_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 bittt_node_rmpppmmmmppmmpEndRecords (348,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndArea30_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 bittt_node_rmpppmmmmppmmpEndRecords (360,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndArea31_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 bittt_node_rmpppmmmmppmmpEndRecords (372,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndArea32_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 bittt_node_rmpppmmmmppmmpEndRecords (384,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndArea33_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 bittt_node_rmpppmmmmppmmpEndRecords (396,8) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmpEndArea_checked :
    bittt_node_rmpppmmmmppmmpEnd.area.check .bittt bittt_node_rmpppmmmmppmmpEndInput bittt_node_rmpppmmmmppmmpEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmppmmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 8)] bittt_node_rmpppmmmmppmmpEndRecords_eq (by decide +kernel) bittt_node_rmpppmmmmppmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppmmpEndArea0_checked, bittt_node_rmpppmmmmppmmpEndArea1_checked, bittt_node_rmpppmmmmppmmpEndArea2_checked, bittt_node_rmpppmmmmppmmpEndArea3_checked, bittt_node_rmpppmmmmppmmpEndArea4_checked, bittt_node_rmpppmmmmppmmpEndArea5_checked, bittt_node_rmpppmmmmppmmpEndArea6_checked, bittt_node_rmpppmmmmppmmpEndArea7_checked, bittt_node_rmpppmmmmppmmpEndArea8_checked, bittt_node_rmpppmmmmppmmpEndArea9_checked, bittt_node_rmpppmmmmppmmpEndArea10_checked, bittt_node_rmpppmmmmppmmpEndArea11_checked, bittt_node_rmpppmmmmppmmpEndArea12_checked, bittt_node_rmpppmmmmppmmpEndArea13_checked, bittt_node_rmpppmmmmppmmpEndArea14_checked, bittt_node_rmpppmmmmppmmpEndArea15_checked, bittt_node_rmpppmmmmppmmpEndArea16_checked, bittt_node_rmpppmmmmppmmpEndArea17_checked, bittt_node_rmpppmmmmppmmpEndArea18_checked, bittt_node_rmpppmmmmppmmpEndArea19_checked, bittt_node_rmpppmmmmppmmpEndArea20_checked, bittt_node_rmpppmmmmppmmpEndArea21_checked, bittt_node_rmpppmmmmppmmpEndArea22_checked, bittt_node_rmpppmmmmppmmpEndArea23_checked, bittt_node_rmpppmmmmppmmpEndArea24_checked, bittt_node_rmpppmmmmppmmpEndArea25_checked, bittt_node_rmpppmmmmppmmpEndArea26_checked, bittt_node_rmpppmmmmppmmpEndArea27_checked, bittt_node_rmpppmmmmppmmpEndArea28_checked, bittt_node_rmpppmmmmppmmpEndArea29_checked, bittt_node_rmpppmmmmppmmpEndArea30_checked, bittt_node_rmpppmmmmppmmpEndArea31_checked, bittt_node_rmpppmmmmppmmpEndArea32_checked, bittt_node_rmpppmmmmppmmpEndArea33_checked]

theorem bittt_node_rmpppmmmmppmmpEnd_checked : bittt_node_rmpppmmmmppmmpEnd.check .bittt bittt_node_rmpppmmmmppmmpEndInput (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmpppmmmmppmmpEndSigns_checked bittt_node_rmpppmmmmppmmpEndArea_checked
  rw [← bittt_node_rmpppmmmmppmmpEndRecords_eq]
  decide +kernel

def bittt_node_rmpppmmmmppmmp : Branch :=
  .area bittt_node_rmpppmmmmppmmpEnd

theorem bittt_node_rmpppmmmmppmmp_checked : bittt_node_rmpppmmmmppmmp.check .bittt [((mkRat (347) 500), (mkRat (478541) 500000)), ((mkRat (167141) 500000), (mkRat (899437) 1000000)), ((mkRat (5169) 50000), (mkRat (152573) 500000)), ((mkRat (97161) 1000000), (mkRat (24719) 62500)), ((mkRat (12437) 100000), (mkRat (62361) 125000)), ((mkRat (322873) 1000000), (mkRat (144271) 200000)), ((mkRat (78819) 250000), (mkRat (43543) 50000)), ((mkRat (125593) 1000000), (mkRat (631489) 1000000)), ((mkRat (1918) 3125), 1), ((mkRat (378723) 500000), (mkRat (440637) 500000)), ((mkRat (24029) 50000), (mkRat (440227) 500000)), ((mkRat (81749) 100000), 1), ((mkRat (82669) 200000), (mkRat (43231) 50000)), ((mkRat (340821) 1000000), (mkRat (788967) 1000000))] (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  change bittt_node_rmpppmmmmppmmpEnd.check .bittt bittt_node_rmpppmmmmppmmpEndInput (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true
  rw [bittt_node_rmpppmmmmppmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
