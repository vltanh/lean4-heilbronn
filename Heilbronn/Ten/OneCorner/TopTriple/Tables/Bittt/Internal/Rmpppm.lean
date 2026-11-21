module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmpppm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (16795979453) 226750000000)),
    .box (0, 4, 9) false ((mkRat (3360340687) 45350000000)),
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨0, 1, 4, 5, 6⟩ ((0, 4, 6), false),
    .plucker ⟨1, 0, 3, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨1, 0, 3, 6, 8⟩ ((1, 6, 8), true),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 1, 3, 6, 7⟩ ((5, 6, 7), true),
    .plucker ⟨5, 1, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 1, 3, 6, 9⟩ ((5, 6, 9), true)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (805351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (22557383) 28343750)))], #[⟨.relation (.fan (0, 1, 3) 6), [29, 16, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (407) 500))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [32, 7, 9], ⟨areaIndex (3, 4, 5), false, ((mkRat (619351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [14, 7, 15, 6, 29], ⟨areaIndex (3, 4, 5), true, ((mkRat (51943) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [39, 8, 26, 6, 33], ⟨areaIndex (3, 4, 6), true, ((mkRat (108773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [24, 1, 18, 6, 35], ⟨areaIndex (1, 3, 4), true, ((mkRat (125763) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [11, 9, 20, 1, 12, 6, 31], ⟨areaIndex (1, 3, 5), true, ((mkRat (129833) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [41, 5, 6, 12, 1, 20, 29], ⟨areaIndex (2, 4, 5), true, ((mkRat (57791) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [41, 10, 6, 19, 1, 26, 29], ⟨areaIndex (4, 5, 6), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [23, 6, 34], ⟨areaIndex (0, 4, 7), true, ((mkRat (4547) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [44, 9, 10], ⟨areaIndex (0, 4, 6), true, ((mkRat (71071) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [37, 19, 10, 2, 6, 41, 40], ⟨areaIndex (3, 4, 5), true, ((mkRat (38807) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [32, 47, 9, 7, 32], ⟨areaIndex (0, 3, 5), false, ((mkRat (176079) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [48, 26, 10, 8, 0, 42], ⟨areaIndex (1, 3, 6), true, ((mkRat (108781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [48, 26, 10, 8, 6, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (3407) 25000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [29, 49, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (798219) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [21, 13, 49], ⟨areaIndex (1, 2, 3), true, ((mkRat (294781) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [20, 9, 43, 7, 38], ⟨areaIndex (0, 2, 5), true, ((mkRat (2349) 25000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [52, 9, 20, 1, 12, 6, 31], ⟨areaIndex (1, 3, 5), true, ((mkRat (1313) 10000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [41, 53, 6, 12, 1, 20, 29], ⟨areaIndex (2, 4, 5), true, ((mkRat (115703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [51, 19, 10, 2, 6, 41, 50], ⟨areaIndex (3, 4, 5), true, ((mkRat (209977) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [32, 56, 9, 7, 32], ⟨areaIndex (0, 3, 5), false, ((mkRat (344187) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [57, 26, 10, 8, 0, 54], ⟨areaIndex (1, 3, 6), true, ((mkRat (55749) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [57, 26, 10, 8, 6, 56], ⟨areaIndex (3, 4, 6), true, ((mkRat (14159) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [29, 58, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (397751) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [21, 13, 58], ⟨areaIndex (1, 2, 3), true, ((mkRat (148749) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [20, 9, 55, 7, 38], ⟨areaIndex (0, 2, 5), true, ((mkRat (47007) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [61, 9, 20, 1, 12, 6, 31], ⟨areaIndex (1, 3, 5), true, ((mkRat (131553) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [41, 62, 6, 12, 1, 20, 29], ⟨areaIndex (2, 4, 5), true, ((mkRat (115709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [60, 19, 10, 2, 6, 41, 59], ⟨areaIndex (3, 4, 5), true, ((mkRat (42177) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [32, 65, 9, 7, 32], ⟨areaIndex (0, 3, 5), false, ((mkRat (343733) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [66, 26, 10, 8, 0, 63], ⟨areaIndex (1, 3, 6), true, ((mkRat (349) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [66, 26, 10, 8, 6, 65], ⟨areaIndex (3, 4, 6), true, ((mkRat (1419) 10000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [29, 67, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (19883) 25000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [21, 13, 67], ⟨areaIndex (1, 2, 3), true, ((mkRat (3721) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [20, 9, 64, 7, 38], ⟨areaIndex (0, 2, 5), true, ((mkRat (94017) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [70, 9, 20, 1, 12, 6, 31], ⟨areaIndex (1, 3, 5), true, ((mkRat (13157) 100000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [41, 71, 6, 12, 1, 20, 29], ⟨areaIndex (2, 4, 5), true, ((mkRat (11571) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [12, 71, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (280017) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [73, 71, 9], ⟨areaIndex (0, 2, 4), true, ((mkRat (302727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [69, 19, 10, 2, 6, 41, 68], ⟨areaIndex (3, 4, 5), true, ((mkRat (210941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [32, 76, 9, 7, 32], ⟨areaIndex (0, 3, 5), false, ((mkRat (68741) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [77, 26, 10, 8, 0, 72], ⟨areaIndex (1, 3, 6), true, ((mkRat (111691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [77, 26, 10, 8, 6, 76], ⟨areaIndex (3, 4, 6), true, ((mkRat (141919) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [29, 78, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (795309) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [21, 13, 78], ⟨areaIndex (1, 2, 3), true, ((mkRat (297691) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [81, 9, 20, 1, 12, 6, 31], ⟨areaIndex (1, 3, 5), true, ((mkRat (131571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [29, 82, 7, 2, 45, 17, 23], ⟨areaIndex (4, 5, 7), true, ((mkRat (2727) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [80, 19, 10, 2, 6, 41, 79], ⟨areaIndex (3, 4, 5), true, ((mkRat (3296) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [32, 84, 9, 7, 32], ⟨areaIndex (0, 3, 5), false, ((mkRat (687407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 2, 3, true⟩, [32, 84, 9, 7, 30, 36], ⟨areaIndex (2, 3, 5), false, ((mkRat (25499) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [85, 26, 10, 8, 0, 82], ⟨areaIndex (1, 3, 6), true, ((mkRat (27923) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [85, 26, 10, 8, 6, 84], ⟨areaIndex (3, 4, 6), true, ((mkRat (887) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [85, 26, 10, 8, 45, 23, 83], ⟨areaIndex (4, 6, 7), true, ((mkRat (176573) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [29, 87, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (198827) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [90, 19, 10, 2, 6, 41, 88], ⟨areaIndex (3, 4, 5), true, ((mkRat (42189) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [32, 91, 9, 7, 32], ⟨areaIndex (0, 3, 5), false, ((mkRat (343703) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [86, 26, 22, 21, 4, 92], ⟨areaIndex (0, 3, 6), false, ((mkRat (47327) 100000))⟩⟩]⟩,
   ⟨[⟨.endpoint 75 (0, 2, 4) true, [((mkRat (-302727) 1000000), []), (1, [1])]⟩,
    ⟨.endpoint 74 (0, 1, 2) false, [((mkRat (-280017) 1000000), []), (1, [0, 1])]⟩,
    ⟨.endpoint 0 (0, 1, 3) false, [((mkRat (-347) 500), []), (1, [0])]⟩,
    ⟨.endpoint 71 (0, 2, 5) true, [((mkRat (-94017) 1000000), []), (1, [1, 5])]⟩,
    ⟨.endpoint 3 (0, 1, 6) false, [((mkRat (-279) 1000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 27 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 28 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 25 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 10 (0, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [5, 6])]⟩,
    ⟨.endpoint 7 (0, 3, 5) true, [((mkRat (-279) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 8 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 93 (0, 3, 6) true, [((mkRat (47327) 100000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 9 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 73 (2, 4, 5) true, [((mkRat (-11571) 100000), []), (1, [1]), (-1, [1, 5]), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 82 (1, 3, 5) false, [((mkRat (-131571) 1000000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 89 (4, 6, 7) true, [((mkRat (-176573) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 87 (1, 3, 6) false, [((mkRat (-27923) 250000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 46 (0, 4, 6) false, [((mkRat (-71071) 250000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.relation (.quad (1, 5, 2, 3) [6] false), [((mkRat (-449) 1000), []), (1, [0]), (-1, [0, 4]), (1, [1, 2]), (-1, [1, 5])]⟩,
    ⟨.relation (.quad (2, 3, 4, 5) [6] false), [((mkRat (551) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 3]), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 12 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩],
    [⟨0, 1, true, ((mkRat (302727) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (280017) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (347) 500))⟩,
    ⟨3, 5, true, ((mkRat (94017) 1000000))⟩,
    ⟨4, 6, true, ((mkRat (279) 1000))⟩,
    ⟨5, 12, false, ((mkRat (8989) 10000))⟩,
    ⟨6, 13, false, ((mkRat (449457) 500000))⟩,
    ⟨7, 12, true, ((mkRat (296621) 1000000))⟩,
    ⟨7, 13, true, ((mkRat (59327) 200000))⟩,
    ⟨8, 5, true, ((mkRat (112071) 1000000))⟩,
    ⟨9, 5, true, ((mkRat (287649) 1000000))⟩,
    ⟨10, 7, true, ((mkRat (118947) 1000000))⟩,
    ⟨11, 7, false, ((mkRat (419133) 500000))⟩,
    ⟨12, 4, true, ((mkRat (119751) 1000000))⟩,
    ⟨13, 4, false, ((mkRat (356199) 500000))⟩,
    ⟨14, 5, false, ((mkRat (796869) 1000000))⟩,
    ⟨15, 7, false, ((mkRat (207079) 250000))⟩,
    ⟨16, 7, false, ((mkRat (45099) 62500))⟩,
    ⟨17, 6, true, ((mkRat (147673) 500000))⟩,
    ⟨18, 4, false, ((mkRat (665773) 1000000))⟩,
    ⟨19, 4, false, ((mkRat (655099) 1000000))⟩,
    ⟨20, 4, false, ((mkRat (619351) 1000000))⟩,
    ⟨20, 5, false, ((mkRat (787249) 1000000))⟩,
    ⟨5, 12, false, ((mkRat (893611) 1000000))⟩,
    ⟨6, 13, false, ((mkRat (893621) 1000000))⟩,
    ⟨7, 12, true, ((mkRat (150957) 500000))⟩,
    ⟨7, 13, true, ((mkRat (75481) 250000))⟩,
    ⟨9, 5, true, ((mkRat (36267) 125000))⟩,
    ⟨10, 7, true, ((mkRat (120467) 1000000))⟩,
    ⟨12, 4, true, ((mkRat (59991) 500000))⟩,
    ⟨16, 7, false, ((mkRat (88977) 125000))⟩,
    ⟨17, 6, true, ((mkRat (295487) 1000000))⟩,
    ⟨20, 4, false, ((mkRat (19277) 31250))⟩,
    ⟨20, 5, false, ((mkRat (393509) 500000))⟩,
    ⟨5, 12, false, ((mkRat (444619) 500000))⟩,
    ⟨6, 13, false, ((mkRat (177849) 200000))⟩,
    ⟨7, 12, true, ((mkRat (30629) 100000))⟩,
    ⟨7, 13, true, ((mkRat (306297) 1000000))⟩,
    ⟨9, 5, true, ((mkRat (145079) 500000))⟩,
    ⟨10, 7, true, ((mkRat (753) 6250))⟩,
    ⟨16, 7, false, ((mkRat (177933) 250000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (19277) 31250)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (30629) 100000), (mkRat (444619) 500000)), ((mkRat (306297) 1000000), (mkRat (177849) 200000))]⟩⟩

def bittt_node_rmpppmStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (1461154189) 28343750000)),
    .box (0, 4, 6) false ((mkRat (-1028421991) 113375000000)),
    .box (0, 4, 9) false ((mkRat (2338291901) 45350000000)),
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨1, 0, 3, 6, 8⟩ ((1, 6, 8), true),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 1, 3, 6, 7⟩ ((5, 6, 7), true),
    .plucker ⟨5, 1, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 1, 3, 6, 9⟩ ((5, 6, 9), true)],
   ⟨[(.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000)))], #[]⟩,
   ⟨[⟨.endpoint 0 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 2 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 3 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 1 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩],
    [⟨0, 4, false, ((mkRat (308421) 500000))⟩,
    ⟨1, 12, false, ((mkRat (442811) 500000))⟩,
    ⟨2, 13, false, ((mkRat (885627) 1000000))⟩,
    ⟨3, 12, true, ((mkRat (77477) 250000))⟩,
    ⟨3, 13, true, ((mkRat (309913) 1000000))⟩,
    ⟨1, 12, false, ((mkRat (110329) 125000))⟩,
    ⟨2, 13, false, ((mkRat (176527) 200000))⟩,
    ⟨3, 12, true, ((mkRat (3129) 10000))⟩,
    ⟨3, 13, true, ((mkRat (312903) 1000000))⟩,
    ⟨1, 12, false, ((mkRat (441077) 500000))⟩,
    ⟨2, 13, false, ((mkRat (882153) 1000000))⟩,
    ⟨3, 12, true, ((mkRat (156691) 500000))⟩,
    ⟨3, 13, true, ((mkRat (313381) 1000000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmpppmStage0Input : Box := [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]

def bittt_node_rmpppmStage0Facts0 : List SFact := (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))

def bittt_node_rmpppmStage0SignData1 : List SignStep := (bittt_node_rmpppmStage0.signs.drop 0).take 8
def bittt_node_rmpppmStage0Facts1 : List SFact := bittt_node_rmpppmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmStage0Facts0
theorem bittt_node_rmpppmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmStage0Input bittt_node_rmpppmStage0Facts0 bittt_node_rmpppmStage0SignData1 = some bittt_node_rmpppmStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmStage0SignData2 : List SignStep := (bittt_node_rmpppmStage0.signs.drop 8).take 8
def bittt_node_rmpppmStage0Facts2 : List SFact := bittt_node_rmpppmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmStage0Facts1
theorem bittt_node_rmpppmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmStage0Input bittt_node_rmpppmStage0Facts1 bittt_node_rmpppmStage0SignData2 = some bittt_node_rmpppmStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmStage0SignData3 : List SignStep := (bittt_node_rmpppmStage0.signs.drop 16).take 8
def bittt_node_rmpppmStage0Facts3 : List SFact := bittt_node_rmpppmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmStage0Facts2
theorem bittt_node_rmpppmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmStage0Input bittt_node_rmpppmStage0Facts2 bittt_node_rmpppmStage0SignData3 = some bittt_node_rmpppmStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmStage0SignData4 : List SignStep := (bittt_node_rmpppmStage0.signs.drop 24).take 8
def bittt_node_rmpppmStage0Facts4 : List SFact := bittt_node_rmpppmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmStage0Facts3
theorem bittt_node_rmpppmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmStage0Input bittt_node_rmpppmStage0Facts3 bittt_node_rmpppmStage0SignData4 = some bittt_node_rmpppmStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmStage0SignData5 : List SignStep := (bittt_node_rmpppmStage0.signs.drop 32).take 1
def bittt_node_rmpppmStage0Facts5 : List SFact := bittt_node_rmpppmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmStage0Facts4
theorem bittt_node_rmpppmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmStage0Input bittt_node_rmpppmStage0Facts4 bittt_node_rmpppmStage0SignData5 = some bittt_node_rmpppmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmStage0Input bittt_node_rmpppmStage0Facts0 bittt_node_rmpppmStage0.signs = some bittt_node_rmpppmStage0Facts5 := by
  let chunks := bittt_node_rmpppmStage0SignData1 ++ (bittt_node_rmpppmStage0SignData2 ++ (bittt_node_rmpppmStage0SignData3 ++ (bittt_node_rmpppmStage0SignData4 ++ (bittt_node_rmpppmStage0SignData5))))
  have hSteps : chunks = bittt_node_rmpppmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmStage0Input bittt_node_rmpppmStage0Facts0 steps = some bittt_node_rmpppmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmStage0Signs4_checked (bittt_node_rmpppmStage0Signs5_checked)))))

theorem bittt_node_rmpppmStage0Seeds0_checked :
    (listSlice bittt_node_rmpppmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmStage0Input bittt_node_rmpppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmStage0Seeds1_checked :
    (listSlice bittt_node_rmpppmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmStage0Input bittt_node_rmpppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmStage0Seeds2_checked :
    (listSlice bittt_node_rmpppmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmStage0Input bittt_node_rmpppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmStage0Seeds3_checked :
    (listSlice bittt_node_rmpppmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmStage0Input bittt_node_rmpppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmStage0Seeds4_checked :
    (listSlice bittt_node_rmpppmStage0.area.seeds (32,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmStage0Input bittt_node_rmpppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmStage0Seeds_checked : bittt_node_rmpppmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmStage0Input bittt_node_rmpppmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmStage0Seeds0_checked, bittt_node_rmpppmStage0Seeds1_checked, bittt_node_rmpppmStage0Seeds2_checked, bittt_node_rmpppmStage0Seeds3_checked, bittt_node_rmpppmStage0Seeds4_checked]

def bittt_node_rmpppmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (93) 1000))⟩,
    ⟨135, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨35, false, ((mkRat (805351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨234, false, ((mkRat (22557383) 28343750))⟩,
    ⟨16, false, ((mkRat (407) 500))⟩,
    ⟨345, false, ((mkRat (619351) 1000000))⟩,
    ⟨345, true, ((mkRat (51943) 500000))⟩,
    ⟨346, true, ((mkRat (108773) 1000000))⟩,
    ⟨134, true, ((mkRat (125763) 1000000))⟩,
    ⟨135, true, ((mkRat (129833) 1000000))⟩,
    ⟨245, true, ((mkRat (57791) 500000))⟩,
    ⟨456, true, ((mkRat (24571) 250000))⟩,
    ⟨47, true, ((mkRat (4547) 15625))⟩,
    ⟨46, true, ((mkRat (71071) 250000))⟩,
    ⟨345, true, ((mkRat (38807) 200000))⟩,
    ⟨35, false, ((mkRat (176079) 250000))⟩,
    ⟨136, true, ((mkRat (108781) 1000000))⟩,
    ⟨346, true, ((mkRat (3407) 25000))⟩,
    ⟨16, false, ((mkRat (798219) 1000000))⟩,
    ⟨123, true, ((mkRat (294781) 1000000))⟩,
    ⟨25, true, ((mkRat (2349) 25000))⟩,
    ⟨135, true, ((mkRat (1313) 10000))⟩,
    ⟨245, true, ((mkRat (115703) 1000000))⟩,
    ⟨345, true, ((mkRat (209977) 1000000))⟩,
    ⟨35, false, ((mkRat (344187) 500000))⟩,
    ⟨136, true, ((mkRat (55749) 500000))⟩,
    ⟨346, true, ((mkRat (14159) 100000))⟩,
    ⟨16, false, ((mkRat (397751) 500000))⟩,
    ⟨123, true, ((mkRat (148749) 500000))⟩,
    ⟨25, true, ((mkRat (47007) 500000))⟩,
    ⟨135, true, ((mkRat (131553) 1000000))⟩,
    ⟨245, true, ((mkRat (115709) 1000000))⟩,
    ⟨345, true, ((mkRat (42177) 200000))⟩,
    ⟨35, false, ((mkRat (343733) 500000))⟩,
    ⟨136, true, ((mkRat (349) 3125))⟩,
    ⟨346, true, ((mkRat (1419) 10000))⟩,
    ⟨16, false, ((mkRat (19883) 25000))⟩,
    ⟨123, true, ((mkRat (3721) 12500))⟩,
    ⟨25, true, ((mkRat (94017) 1000000))⟩,
    ⟨135, true, ((mkRat (13157) 100000))⟩,
    ⟨245, true, ((mkRat (11571) 100000))⟩,
    ⟨12, true, ((mkRat (280017) 1000000))⟩,
    ⟨24, true, ((mkRat (302727) 1000000))⟩,
    ⟨345, true, ((mkRat (210941) 1000000))⟩,
    ⟨35, false, ((mkRat (68741) 100000))⟩,
    ⟨136, true, ((mkRat (111691) 1000000))⟩,
    ⟨346, true, ((mkRat (141919) 1000000))⟩,
    ⟨16, false, ((mkRat (795309) 1000000))⟩,
    ⟨123, true, ((mkRat (297691) 1000000))⟩,
    ⟨135, true, ((mkRat (131571) 1000000))⟩,
    ⟨457, true, ((mkRat (2727) 20000))⟩,
    ⟨345, true, ((mkRat (3296) 15625))⟩,
    ⟨35, false, ((mkRat (687407) 1000000))⟩,
    ⟨235, false, ((mkRat (25499) 40000))⟩,
    ⟨136, true, ((mkRat (27923) 250000))⟩,
    ⟨346, true, ((mkRat (887) 6250))⟩,
    ⟨467, true, ((mkRat (176573) 1000000))⟩,
    ⟨16, false, ((mkRat (198827) 250000))⟩,
    ⟨345, true, ((mkRat (42189) 200000))⟩,
    ⟨35, false, ((mkRat (343703) 500000))⟩,
    ⟨36, false, ((mkRat (47327) 100000))⟩]
theorem bittt_node_rmpppmStage0Records_eq : bittt_node_rmpppmStage0Records = bittt_node_rmpppmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmStage0Area0_checked :
    bittt_node_rmpppmStage0.area.checkSlice .bittt bittt_node_rmpppmStage0Input bittt_node_rmpppmStage0Facts5 bittt_node_rmpppmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmStage0Area1_checked :
    bittt_node_rmpppmStage0.area.checkSlice .bittt bittt_node_rmpppmStage0Input bittt_node_rmpppmStage0Facts5 bittt_node_rmpppmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmStage0Area2_checked :
    bittt_node_rmpppmStage0.area.checkSlice .bittt bittt_node_rmpppmStage0Input bittt_node_rmpppmStage0Facts5 bittt_node_rmpppmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmStage0Area3_checked :
    bittt_node_rmpppmStage0.area.checkSlice .bittt bittt_node_rmpppmStage0Input bittt_node_rmpppmStage0Facts5 bittt_node_rmpppmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmStage0Area4_checked :
    bittt_node_rmpppmStage0.area.checkSlice .bittt bittt_node_rmpppmStage0Input bittt_node_rmpppmStage0Facts5 bittt_node_rmpppmStage0Records (48,9) = true := by
  decide +kernel

theorem bittt_node_rmpppmStage0Area_checked :
    bittt_node_rmpppmStage0.area.check .bittt bittt_node_rmpppmStage0Input bittt_node_rmpppmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 9)] bittt_node_rmpppmStage0Records_eq (by decide +kernel) bittt_node_rmpppmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmStage0Area0_checked, bittt_node_rmpppmStage0Area1_checked, bittt_node_rmpppmStage0Area2_checked, bittt_node_rmpppmStage0Area3_checked, bittt_node_rmpppmStage0Area4_checked]

theorem bittt_node_rmpppmStage0Factors0_checked :
    (listSlice bittt_node_rmpppmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmStage0Input bittt_node_rmpppmStage0Facts5 bittt_node_rmpppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmStage0Factors1_checked :
    (listSlice bittt_node_rmpppmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmStage0Input bittt_node_rmpppmStage0Facts5 bittt_node_rmpppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmStage0Factors2_checked :
    (listSlice bittt_node_rmpppmStage0.coordinate.factors (16,5)).all (CoordinateFactor.check .bittt bittt_node_rmpppmStage0Input bittt_node_rmpppmStage0Facts5 bittt_node_rmpppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmStage0Factors_checked : bittt_node_rmpppmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmStage0Input bittt_node_rmpppmStage0Facts5 bittt_node_rmpppmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmStage0Factors0_checked, bittt_node_rmpppmStage0Factors1_checked, bittt_node_rmpppmStage0Factors2_checked]

def bittt_node_rmpppmStage0CutData1 : List Cut := (bittt_node_rmpppmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (94017) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]
theorem bittt_node_rmpppmStage0Cut1_checked : fastRefineBox (bittt_node_rmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmStage0Input bittt_node_rmpppmStage0CutData1 = some bittt_node_rmpppmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppmStage0CutData2 : List Cut := (bittt_node_rmpppmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmStage0CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (112071) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (296621) 1000000), (mkRat (8989) 10000)), ((mkRat (59327) 200000), (mkRat (449457) 500000))]
theorem bittt_node_rmpppmStage0Cut2_checked : fastRefineBox (bittt_node_rmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmStage0CutBox1 bittt_node_rmpppmStage0CutData2 = some bittt_node_rmpppmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmpppmStage0CutData3 : List Cut := (bittt_node_rmpppmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmStage0CutBox3 : Box := [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (119751) 1000000), (mkRat (356199) 500000)), ((mkRat (287649) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (118947) 1000000), (mkRat (419133) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (296621) 1000000), (mkRat (8989) 10000)), ((mkRat (59327) 200000), (mkRat (449457) 500000))]
theorem bittt_node_rmpppmStage0Cut3_checked : fastRefineBox (bittt_node_rmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmStage0CutBox2 bittt_node_rmpppmStage0CutData3 = some bittt_node_rmpppmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmpppmStage0CutData4 : List Cut := (bittt_node_rmpppmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmStage0CutBox4 : Box := [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (119751) 1000000), (mkRat (665773) 1000000)), ((mkRat (287649) 1000000), (mkRat (796869) 1000000)), ((mkRat (147673) 500000), (mkRat (907) 1000)), ((mkRat (118947) 1000000), (mkRat (45099) 62500)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (296621) 1000000), (mkRat (8989) 10000)), ((mkRat (59327) 200000), (mkRat (449457) 500000))]
theorem bittt_node_rmpppmStage0Cut4_checked : fastRefineBox (bittt_node_rmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmStage0CutBox3 bittt_node_rmpppmStage0CutData4 = some bittt_node_rmpppmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmpppmStage0CutData5 : List Cut := (bittt_node_rmpppmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmStage0CutBox5 : Box := [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (119751) 1000000), (mkRat (619351) 1000000)), ((mkRat (287649) 1000000), (mkRat (787249) 1000000)), ((mkRat (147673) 500000), (mkRat (907) 1000)), ((mkRat (118947) 1000000), (mkRat (45099) 62500)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (296621) 1000000), (mkRat (893611) 1000000)), ((mkRat (59327) 200000), (mkRat (893621) 1000000))]
theorem bittt_node_rmpppmStage0Cut5_checked : fastRefineBox (bittt_node_rmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmStage0CutBox4 bittt_node_rmpppmStage0CutData5 = some bittt_node_rmpppmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmpppmStage0CutData6 : List Cut := (bittt_node_rmpppmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmStage0CutBox6 : Box := [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (619351) 1000000)), ((mkRat (36267) 125000), (mkRat (787249) 1000000)), ((mkRat (147673) 500000), (mkRat (907) 1000)), ((mkRat (120467) 1000000), (mkRat (45099) 62500)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (150957) 500000), (mkRat (893611) 1000000)), ((mkRat (75481) 250000), (mkRat (893621) 1000000))]
theorem bittt_node_rmpppmStage0Cut6_checked : fastRefineBox (bittt_node_rmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmStage0CutBox5 bittt_node_rmpppmStage0CutData6 = some bittt_node_rmpppmStage0CutBox6 := by
  decide +kernel

def bittt_node_rmpppmStage0CutData7 : List Cut := (bittt_node_rmpppmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmStage0CutBox7 : Box := [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (19277) 31250)), ((mkRat (36267) 125000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (120467) 1000000), (mkRat (88977) 125000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (150957) 500000), (mkRat (444619) 500000)), ((mkRat (75481) 250000), (mkRat (893621) 1000000))]
theorem bittt_node_rmpppmStage0Cut7_checked : fastRefineBox (bittt_node_rmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmStage0CutBox6 bittt_node_rmpppmStage0CutData7 = some bittt_node_rmpppmStage0CutBox7 := by
  decide +kernel

def bittt_node_rmpppmStage0CutData8 : List Cut := (bittt_node_rmpppmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmStage0CutBox8 : Box := [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (19277) 31250)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (88977) 125000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (30629) 100000), (mkRat (444619) 500000)), ((mkRat (306297) 1000000), (mkRat (177849) 200000))]
theorem bittt_node_rmpppmStage0Cut8_checked : fastRefineBox (bittt_node_rmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmStage0CutBox7 bittt_node_rmpppmStage0CutData8 = some bittt_node_rmpppmStage0CutBox8 := by
  decide +kernel

def bittt_node_rmpppmStage0CutData9 : List Cut := (bittt_node_rmpppmStage0.coordinate.updates.drop 40).take 1
def bittt_node_rmpppmStage0CutBox9 : Box := [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (19277) 31250)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (30629) 100000), (mkRat (444619) 500000)), ((mkRat (306297) 1000000), (mkRat (177849) 200000))]
theorem bittt_node_rmpppmStage0Cut9_checked : fastRefineBox (bittt_node_rmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmStage0CutBox8 bittt_node_rmpppmStage0CutData9 = some bittt_node_rmpppmStage0CutBox9 := by
  decide +kernel

theorem bittt_node_rmpppmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmStage0Input bittt_node_rmpppmStage0.coordinate.updates = some bittt_node_rmpppmStage0.coordinate.final := by
  let chunks := bittt_node_rmpppmStage0CutData1 ++ (bittt_node_rmpppmStage0CutData2 ++ (bittt_node_rmpppmStage0CutData3 ++ (bittt_node_rmpppmStage0CutData4 ++ (bittt_node_rmpppmStage0CutData5 ++ (bittt_node_rmpppmStage0CutData6 ++ (bittt_node_rmpppmStage0CutData7 ++ (bittt_node_rmpppmStage0CutData8 ++ (bittt_node_rmpppmStage0CutData9))))))))
  have hUpdates : chunks = bittt_node_rmpppmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmStage0CutBox9 = bittt_node_rmpppmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmStage0Input updates = some bittt_node_rmpppmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmpppmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmpppmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmpppmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmpppmStage0Cut5_checked (fastRefineBox_compose bittt_node_rmpppmStage0Cut6_checked (fastRefineBox_compose bittt_node_rmpppmStage0Cut7_checked (fastRefineBox_compose bittt_node_rmpppmStage0Cut8_checked (bittt_node_rmpppmStage0Cut9_checked))))))))))

theorem bittt_node_rmpppmStage0Coordinate_checked :
    bittt_node_rmpppmStage0.coordinate.check .bittt bittt_node_rmpppmStage0Input bittt_node_rmpppmStage0Facts5 bittt_node_rmpppmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmStage0Factors_checked bittt_node_rmpppmStage0Cuts_checked

theorem bittt_node_rmpppmStage0_checked : bittt_node_rmpppmStage0.check .bittt bittt_node_rmpppmStage0Input (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmStage0Signs_checked bittt_node_rmpppmStage0Area_checked (bittt_node_rmpppmStage0Records_eq ▸ bittt_node_rmpppmStage0Coordinate_checked)

def bittt_node_rmpppmStage1Input : Box := [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (19277) 31250)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (30629) 100000), (mkRat (444619) 500000)), ((mkRat (306297) 1000000), (mkRat (177849) 200000))]

def bittt_node_rmpppmStage1Facts0 : List SFact := (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))

def bittt_node_rmpppmStage1SignData1 : List SignStep := (bittt_node_rmpppmStage1.signs.drop 0).take 8
def bittt_node_rmpppmStage1Facts1 : List SFact := bittt_node_rmpppmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmStage1Facts0
theorem bittt_node_rmpppmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmStage1Input bittt_node_rmpppmStage1Facts0 bittt_node_rmpppmStage1SignData1 = some bittt_node_rmpppmStage1Facts1 := by
  decide +kernel

def bittt_node_rmpppmStage1SignData2 : List SignStep := (bittt_node_rmpppmStage1.signs.drop 8).take 8
def bittt_node_rmpppmStage1Facts2 : List SFact := bittt_node_rmpppmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmStage1Facts1
theorem bittt_node_rmpppmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmStage1Input bittt_node_rmpppmStage1Facts1 bittt_node_rmpppmStage1SignData2 = some bittt_node_rmpppmStage1Facts2 := by
  decide +kernel

def bittt_node_rmpppmStage1SignData3 : List SignStep := (bittt_node_rmpppmStage1.signs.drop 16).take 8
def bittt_node_rmpppmStage1Facts3 : List SFact := bittt_node_rmpppmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmStage1Facts2
theorem bittt_node_rmpppmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmStage1Input bittt_node_rmpppmStage1Facts2 bittt_node_rmpppmStage1SignData3 = some bittt_node_rmpppmStage1Facts3 := by
  decide +kernel

def bittt_node_rmpppmStage1SignData4 : List SignStep := (bittt_node_rmpppmStage1.signs.drop 24).take 8
def bittt_node_rmpppmStage1Facts4 : List SFact := bittt_node_rmpppmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmStage1Facts3
theorem bittt_node_rmpppmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmStage1Input bittt_node_rmpppmStage1Facts3 bittt_node_rmpppmStage1SignData4 = some bittt_node_rmpppmStage1Facts4 := by
  decide +kernel

def bittt_node_rmpppmStage1SignData5 : List SignStep := (bittt_node_rmpppmStage1.signs.drop 32).take 1
def bittt_node_rmpppmStage1Facts5 : List SFact := bittt_node_rmpppmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmStage1Facts4
theorem bittt_node_rmpppmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmStage1Input bittt_node_rmpppmStage1Facts4 bittt_node_rmpppmStage1SignData5 = some bittt_node_rmpppmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmpppmStage1Input bittt_node_rmpppmStage1Facts0 bittt_node_rmpppmStage1.signs = some bittt_node_rmpppmStage1Facts5 := by
  let chunks := bittt_node_rmpppmStage1SignData1 ++ (bittt_node_rmpppmStage1SignData2 ++ (bittt_node_rmpppmStage1SignData3 ++ (bittt_node_rmpppmStage1SignData4 ++ (bittt_node_rmpppmStage1SignData5))))
  have hSteps : chunks = bittt_node_rmpppmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmStage1Input bittt_node_rmpppmStage1Facts0 steps = some bittt_node_rmpppmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmStage1Signs1_checked (replaySigns_compose bittt_node_rmpppmStage1Signs2_checked (replaySigns_compose bittt_node_rmpppmStage1Signs3_checked (replaySigns_compose bittt_node_rmpppmStage1Signs4_checked (bittt_node_rmpppmStage1Signs5_checked)))))

theorem bittt_node_rmpppmStage1Area_checked : bittt_node_rmpppmStage1.area.check .bittt bittt_node_rmpppmStage1Input bittt_node_rmpppmStage1Facts5 = true := by
  decide +kernel

theorem bittt_node_rmpppmStage1Factors0_checked :
    (listSlice bittt_node_rmpppmStage1.coordinate.factors (0,4)).all (CoordinateFactor.check .bittt bittt_node_rmpppmStage1Input bittt_node_rmpppmStage1Facts5 bittt_node_rmpppmStage1.area.records) = true := by
  decide +kernel

theorem bittt_node_rmpppmStage1Factors_checked : bittt_node_rmpppmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmStage1Input bittt_node_rmpppmStage1Facts5 bittt_node_rmpppmStage1.area.records) = true := by
  apply list_all_of_slices [(0, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmStage1Factors0_checked]

def bittt_node_rmpppmStage1CutData1 : List Cut := (bittt_node_rmpppmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmStage1CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (77477) 250000), (mkRat (442811) 500000)), ((mkRat (309913) 1000000), (mkRat (885627) 1000000))]
theorem bittt_node_rmpppmStage1Cut1_checked : fastRefineBox (bittt_node_rmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmStage1Input bittt_node_rmpppmStage1CutData1 = some bittt_node_rmpppmStage1CutBox1 := by
  decide +kernel

def bittt_node_rmpppmStage1CutData2 : List Cut := (bittt_node_rmpppmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmStage1CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (3129) 10000), (mkRat (441077) 500000)), ((mkRat (312903) 1000000), (mkRat (176527) 200000))]
theorem bittt_node_rmpppmStage1Cut2_checked : fastRefineBox (bittt_node_rmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmStage1CutBox1 bittt_node_rmpppmStage1CutData2 = some bittt_node_rmpppmStage1CutBox2 := by
  decide +kernel

def bittt_node_rmpppmStage1CutData3 : List Cut := (bittt_node_rmpppmStage1.coordinate.updates.drop 10).take 3
def bittt_node_rmpppmStage1CutBox3 : Box := [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmStage1Cut3_checked : fastRefineBox (bittt_node_rmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmStage1CutBox2 bittt_node_rmpppmStage1CutData3 = some bittt_node_rmpppmStage1CutBox3 := by
  decide +kernel

theorem bittt_node_rmpppmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmStage1Input bittt_node_rmpppmStage1.coordinate.updates = some bittt_node_rmpppmStage1.coordinate.final := by
  let chunks := bittt_node_rmpppmStage1CutData1 ++ (bittt_node_rmpppmStage1CutData2 ++ (bittt_node_rmpppmStage1CutData3))
  have hUpdates : chunks = bittt_node_rmpppmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmStage1CutBox3 = bittt_node_rmpppmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmStage1Input updates = some bittt_node_rmpppmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmStage1Cut1_checked (fastRefineBox_compose bittt_node_rmpppmStage1Cut2_checked (bittt_node_rmpppmStage1Cut3_checked))))

theorem bittt_node_rmpppmStage1Coordinate_checked :
    bittt_node_rmpppmStage1.coordinate.check .bittt bittt_node_rmpppmStage1Input bittt_node_rmpppmStage1Facts5 bittt_node_rmpppmStage1.area.records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmStage1Factors_checked bittt_node_rmpppmStage1Cuts_checked

theorem bittt_node_rmpppmStage1_checked : bittt_node_rmpppmStage1.check .bittt bittt_node_rmpppmStage1Input (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmStage1Signs_checked bittt_node_rmpppmStage1Area_checked (bittt_node_rmpppmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
