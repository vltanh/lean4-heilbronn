module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppppmmmmm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmmStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (1805795929) 22675000000)),
    .box (0, 3, 9) true ((mkRat (-4344833973) 56687500000)),
    .box (0, 4, 6) false ((mkRat (70844112) 1771484375)),
    .box (0, 4, 9) false ((mkRat (3059320347) 226750000000)),
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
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
    .plucker ⟨6, 1, 4, 5, 9⟩ ((1, 6, 9), true)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (56929) 200000))),
    (.floor (0, 2, 7) true, ((mkRat (11568029729) 100000000000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (481102307) 500000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [40, 25, 7], ⟨areaIndex (0, 3, 5), false, ((mkRat (619351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [7, 1, 0, 13, 42], ⟨areaIndex (0, 1, 5), true, ((mkRat (94043) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [3, 13, 4, 7, 42], ⟨areaIndex (0, 2, 5), true, ((mkRat (23429) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [5, 13, 6, 7, 42], ⟨areaIndex (0, 3, 5), true, ((mkRat (251991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [43, 42, 6, 7, 5], ⟨areaIndex (0, 5, 7), false, ((mkRat (35039) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [24, 5, 26, 2, 41], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [26, 7, 25, 9, 40], ⟨areaIndex (4, 5, 7), true, ((mkRat (13843) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 8⟩), [27, 7, 25, 10, 40], ⟨areaIndex (4, 5, 8), true, ((mkRat (104693) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 5, 6⟩), [23, 16, 1, 35, 47], ⟨areaIndex (1, 6, 7), true, ((mkRat (52221) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [17, 46, 19, 2, 18, 5, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (110023) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [2, 19, 48, 44, 5, 18, 39], ⟨areaIndex (1, 3, 5), true, ((mkRat (19683) 200000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 5), [5, 35, 25, 16, 7, 31, 43], ⟨areaIndex (4, 6, 7), true, ((mkRat (90849) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [51, 38, 16], ⟨areaIndex (0, 1, 6), false, ((mkRat (401279) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [52, 45, 7], ⟨areaIndex (0, 2, 4), true, ((mkRat (296739) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [26, 5, 42], ⟨areaIndex (0, 3, 7), true, ((mkRat (38713) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [50, 7, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (290693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [36, 53, 46, 44, 58, 20, 27], ⟨areaIndex (4, 5, 8), true, ((mkRat (129947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [55, 22, 12, 44, 11, 21, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (114553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [40, 25, 7, 46, 57, 42], ⟨areaIndex (0, 5, 7), false, ((mkRat (117323) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [42, 49, 13, 7, 56, 4], ⟨areaIndex (0, 2, 5), true, ((mkRat (97223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [42, 49, 13, 7, 5, 57], ⟨areaIndex (0, 3, 5), true, ((mkRat (257969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [42, 54, 16, 8, 37, 38], ⟨areaIndex (0, 1, 6), false, ((mkRat (11772) 15625))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [53, 63, 44], ⟨areaIndex (0, 1, 3), true, ((mkRat (450427) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [52, 62, 7], ⟨areaIndex (0, 2, 4), true, ((mkRat (150123) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [59, 7, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (315947) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [60, 7, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (300553) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [66, 13, 4, 7, 42], ⟨areaIndex (0, 2, 5), true, ((mkRat (98239) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [17, 63, 19, 2, 18, 5, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (110579) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [70, 69, 7], ⟨areaIndex (0, 2, 4), true, ((mkRat (150909) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [36, 53, 63, 44, 67, 20, 27], ⟨areaIndex (4, 5, 8), true, ((mkRat (132433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [64, 22, 12, 44, 68, 21, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (5931) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [42, 49, 13, 7, 71, 4], ⟨areaIndex (0, 2, 5), true, ((mkRat (19739) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [70, 74, 7], ⟨areaIndex (0, 2, 4), true, ((mkRat (151137) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [72, 7, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (318433) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [73, 7, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (15231) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [75, 13, 4, 7, 42], ⟨areaIndex (0, 2, 5), true, ((mkRat (98827) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [70, 78, 7], ⟨areaIndex (0, 2, 4), true, ((mkRat (151203) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [36, 53, 63, 44, 76, 20, 27], ⟨areaIndex (4, 5, 8), true, ((mkRat (132677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [64, 22, 12, 44, 77, 21, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (59561) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [42, 49, 13, 7, 79, 4], ⟨areaIndex (0, 2, 5), true, ((mkRat (49433) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [70, 82, 7], ⟨areaIndex (0, 2, 4), true, ((mkRat (60489) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [80, 7, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (318677) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [81, 7, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (152561) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [83, 13, 4, 7, 42], ⟨areaIndex (0, 2, 5), true, ((mkRat (98877) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [70, 86, 7], ⟨areaIndex (0, 2, 4), true, ((mkRat (37807) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [36, 53, 63, 44, 84, 20, 27], ⟨areaIndex (4, 5, 8), true, ((mkRat (132701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [64, 22, 12, 44, 85, 21, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (7449) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [42, 49, 13, 7, 87, 4], ⟨areaIndex (0, 2, 5), true, ((mkRat (309) 3125))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [70, 90, 7], ⟨areaIndex (0, 2, 4), true, ((mkRat (302459) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [88, 7, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (318701) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [89, 7, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (9537) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [91, 13, 4, 7, 42], ⟨areaIndex (0, 2, 5), true, ((mkRat (98881) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [70, 94, 7], ⟨areaIndex (0, 2, 4), true, ((mkRat (15123) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [36, 53, 63, 44, 92, 20, 27], ⟨areaIndex (4, 5, 8), true, ((mkRat (4147) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [64, 22, 12, 44, 93, 21, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (119191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 4, 8, true⟩, [61, 35, 16, 12, 92, 96, 34], ⟨areaIndex (4, 6, 8), true, ((mkRat (33769) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [97, 7, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (305191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [64, 22, 12, 44, 99, 21, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (14899) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [100, 7, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (38149) 125000))⟩⟩]⟩,
   ⟨[⟨.endpoint 95 (0, 2, 4) true, [((mkRat (-15123) 50000), []), (1, [1])]⟩,
    ⟨.endpoint 65 (0, 1, 3) false, [((mkRat (-450427) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 9 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 1 (0, 1, 7) false, [((mkRat (-347) 500), []), (1, [0, 8])]⟩,
    ⟨.endpoint 98 (4, 6, 8) true, [((mkRat (-33769) 250000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 13 (0, 5, 7) false, [((mkRat (-279) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 16 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 8 (0, 4, 6) false, [((mkRat (-279) 1000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 101 (0, 4, 9) false, [((mkRat (-38149) 125000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 54 (4, 6, 7) true, [((mkRat (-90849) 500000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 30 (3, 5, 9) false, [((mkRat (-279) 1000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.endpoint 18 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 32 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 28 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 7 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 29 (3, 5, 7) false, [((mkRat (-279) 1000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩],
    [⟨0, 1, true, ((mkRat (15123) 50000))⟩,
    ⟨1, 0, true, ((mkRat (450427) 1000000))⟩,
    ⟨2, 8, true, ((mkRat (146359) 200000))⟩,
    ⟨3, 0, true, ((mkRat (347) 500))⟩,
    ⟨4, 7, false, ((mkRat (165767) 200000))⟩,
    ⟨5, 5, true, ((mkRat (323617) 1000000))⟩,
    ⟨6, 7, true, ((mkRat (13387) 62500))⟩,
    ⟨7, 6, true, ((mkRat (298919) 1000000))⟩,
    ⟨8, 12, true, ((mkRat (172157) 500000))⟩,
    ⟨9, 7, false, ((mkRat (199689) 250000))⟩,
    ⟨10, 4, false, ((mkRat (604051) 1000000))⟩,
    ⟨10, 13, true, ((mkRat (443999) 1000000))⟩,
    ⟨11, 4, false, ((mkRat (583383) 1000000))⟩,
    ⟨12, 12, false, ((mkRat (42593) 50000))⟩,
    ⟨13, 7, true, ((mkRat (221561) 1000000))⟩,
    ⟨14, 4, true, ((mkRat (15387) 125000))⟩,
    ⟨5, 5, true, ((mkRat (164513) 500000))⟩,
    ⟨7, 6, true, ((mkRat (59921) 200000))⟩,
    ⟨8, 12, true, ((mkRat (346483) 1000000))⟩,
    ⟨9, 7, false, ((mkRat (31923) 40000))⟩,
    ⟨10, 13, true, ((mkRat (451037) 1000000))⟩,
    ⟨11, 1, true, ((mkRat (322063) 1000000))⟩,
    ⟨11, 4, false, ((mkRat (288987) 500000))⟩,
    ⟨11, 5, false, ((mkRat (24497) 31250))⟩,
    ⟨15, 9, true, ((mkRat (102791) 250000))⟩,
    ⟨12, 12, false, ((mkRat (170189) 200000))⟩,
    ⟨13, 7, true, ((mkRat (112043) 500000))⟩,
    ⟨14, 4, true, ((mkRat (123599) 1000000))⟩,
    ⟨5, 5, true, ((mkRat (329819) 1000000))⟩,
    ⟨7, 6, true, ((mkRat (299839) 1000000))⟩,
    ⟨8, 12, true, ((mkRat (173569) 500000))⟩,
    ⟨9, 7, false, ((mkRat (31881) 40000))⟩,
    ⟨10, 13, true, ((mkRat (56453) 125000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (322063) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (123599) 1000000), (mkRat (288987) 500000)), ((mkRat (329819) 1000000), (mkRat (24497) 31250)), ((mkRat (299839) 1000000), (mkRat (907) 1000)), ((mkRat (112043) 500000), (mkRat (31881) 40000)), ((mkRat (146359) 200000), 1), ((mkRat (102791) 250000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (173569) 500000), (mkRat (170189) 200000)), ((mkRat (56453) 125000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmmppppmmmmmStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-5511727181) 56687500000)),
    .box (0, 3, 9) true ((mkRat (-4951572339) 45350000000)),
    .box (0, 4, 6) false ((mkRat (189569639) 9070000000)),
    .box (0, 4, 9) false ((mkRat (1782037597) 226750000000)),
    .box (2, 5, 7) false ((mkRat (22654262313) 250000000000)),
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨6, 7, 5, .triangle (0, 1, 2), 1, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (17290515329) 25000000000)),
    .plucker ⟨1, 0, 6, 7, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 1, 4, 5, 9⟩ ((1, 6, 9), true),
    .plucker ⟨7, 0, 3, 5, 9⟩ ((0, 7, 9), true),
    .plucker ⟨7, 0, 5, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨7, 2, 3, 5, 9⟩ ((2, 7, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 6, 9], ((mkRat (823) 1000))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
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
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (162820613) 200000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (240440437) 250000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (17290515329) 25000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [38, 18, 5], ⟨areaIndex (0, 3, 5), false, ((mkRat (619351) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [40, 28, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (294881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [5, 2, 1, 9, 40], ⟨areaIndex (0, 1, 5), true, ((mkRat (47043) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 4, 20, 3, 39], ⟨areaIndex (2, 3, 4), true, ((mkRat (15951) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [30, 1, 14, 6, 41], ⟨areaIndex (1, 4, 7), true, ((mkRat (103127) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 13, 46, 45, 4, 12, 37], ⟨areaIndex (1, 3, 5), true, ((mkRat (49297) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 4 7), [1, 33, 47, 8, 6, 16, 36], ⟨areaIndex (4, 5, 6), true, ((mkRat (47389) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 5), [0, 33, 48, 11, 45, 24, 43], ⟨areaIndex (1, 6, 7), true, ((mkRat (133141) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [50, 36, 11], ⟨areaIndex (0, 1, 6), false, ((mkRat (773859) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [49, 5, 8], ⟨areaIndex (0, 4, 6), true, ((mkRat (140389) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [51, 16, 8, 45, 7, 15, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (14419) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 4, 6, false⟩, [40, 27, 9, 5, 44, 28], ⟨areaIndex (4, 5, 6), false, ((mkRat (33467) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [40, 28, 11, 52, 35, 36], ⟨areaIndex (0, 1, 6), false, ((mkRat (652123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [42, 33, 24, 22, 4, 5, 6], ⟨areaIndex (0, 4, 6), true, ((mkRat (145673) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [53, 5, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (37669) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [19, 33, 22, 28, 54], ⟨areaIndex (3, 6, 7), true, ((mkRat (103373) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [22, 58, 33], ⟨areaIndex (3, 5, 7), true, ((mkRat (289373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [55, 16, 8, 45, 57, 15, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (122713) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [60, 5, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (308713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [55, 16, 8, 45, 61, 15, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (123763) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [62, 5, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (309763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [55, 16, 8, 45, 63, 15, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (15489) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [64, 5, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (38739) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [55, 16, 8, 45, 65, 15, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (61967) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [66, 5, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (154967) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [55, 16, 8, 45, 67, 15, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (123937) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [68, 5, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (309937) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [31, 68, 34], ⟨areaIndex (4, 5, 7), true, ((mkRat (309937) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 6 (0, 4, 7) false, [((mkRat (-823) 1000), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 17 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 12 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 59 (3, 5, 7) false, [((mkRat (-289373) 1000000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 58 (3, 6, 7) false, [((mkRat (-103373) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 26 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 22 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 33 (5, 6, 7) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [4, 9]), (-1, [5, 6]), (1, [5, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 5 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 9 (0, 5, 7) false, [((mkRat (-279) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 56 (0, 4, 6) false, [((mkRat (-145673) 500000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 69 (0, 4, 9) false, [((mkRat (-309937) 1000000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 70 (4, 5, 7) true, [((mkRat (-309937) 1000000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 28 (4, 6, 7) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 23 (3, 5, 9) false, [((mkRat (-279) 1000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.relation (.quad (0, 7, 8, 4) [5, 6, 9] false), [((mkRat (-93) 91), []), (-1, [3, 11]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [9] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 9]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 25 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 21 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 32 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 44 (0, 4, 6) false, [((mkRat (294881) 500000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 8, true, ((mkRat (430619) 500000))⟩,
    ⟨1, 1, false, ((mkRat (922543) 1000000))⟩,
    ⟨2, 1, true, ((mkRat (161597) 500000))⟩,
    ⟨2, 4, false, ((mkRat (525271) 1000000))⟩,
    ⟨2, 5, false, ((mkRat (23913) 31250))⟩,
    ⟨3, 9, true, ((mkRat (423183) 1000000))⟩,
    ⟨4, 6, false, ((mkRat (869009) 1000000))⟩,
    ⟨5, 12, false, ((mkRat (850869) 1000000))⟩,
    ⟨6, 7, true, ((mkRat (234511) 1000000))⟩,
    ⟨7, 7, false, ((mkRat (761901) 1000000))⟩,
    ⟨8, 4, true, ((mkRat (123673) 1000000))⟩,
    ⟨9, 5, true, ((mkRat (41417) 125000))⟩,
    ⟨10, 6, true, ((mkRat (62631) 200000))⟩,
    ⟨11, 12, true, ((mkRat (175969) 500000))⟩,
    ⟨12, 5, false, ((mkRat (750409) 1000000))⟩,
    ⟨13, 7, false, ((mkRat (66379) 100000))⟩,
    ⟨14, 13, true, ((mkRat (451933) 1000000))⟩,
    ⟨15, 9, false, ((mkRat (869663) 1000000))⟩,
    ⟨16, 5, false, ((mkRat (711787) 1000000))⟩,
    ⟨17, 11, true, ((mkRat (604973) 1000000))⟩,
    ⟨18, 2, true, ((mkRat (12601) 125000))⟩,
    ⟨0, 8, true, ((mkRat (215589) 250000))⟩,
    ⟨1, 1, false, ((mkRat (919509) 1000000))⟩,
    ⟨19, 10, false, ((mkRat (879041) 1000000))⟩,
    ⟨20, 10, true, ((mkRat (201639) 500000))⟩,
    ⟨2, 1, true, ((mkRat (162019) 500000))⟩,
    ⟨2, 4, false, ((mkRat (521843) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (431019) 1000000))⟩,
    ⟨4, 6, false, ((mkRat (17311) 20000))⟩,
    ⟨21, 13, false, ((mkRat (440843) 500000))⟩,
    ⟨5, 12, false, ((mkRat (849341) 1000000))⟩,
    ⟨6, 7, true, ((mkRat (242301) 1000000))⟩,
    ⟨8, 4, true, ((mkRat (61907) 500000))⟩,
    ⟨9, 5, true, ((mkRat (166183) 500000))⟩,
    ⟨10, 6, true, ((mkRat (313879) 1000000))⟩,
    ⟨22, 6, false, ((mkRat (428443) 500000))⟩,
    ⟨11, 12, true, ((mkRat (175983) 500000))⟩,
    ⟨13, 7, false, ((mkRat (165163) 250000))⟩,
    ⟨14, 13, true, ((mkRat (459049) 1000000))⟩,
    ⟨23, 3, false, ((mkRat (397233) 1000000))⟩,
    ⟨15, 9, false, ((mkRat (869201) 1000000))⟩,
    ⟨16, 5, false, ((mkRat (706571) 1000000))⟩,
    ⟨17, 11, true, ((mkRat (61329) 100000))⟩,
    ⟨18, 2, true, ((mkRat (5057) 50000))⟩,
    ⟨0, 8, true, ((mkRat (215771) 250000))⟩,
    ⟨1, 1, false, ((mkRat (918801) 1000000))⟩,
    ⟨19, 10, false, ((mkRat (219729) 250000))⟩,
    ⟨20, 10, true, ((mkRat (403393) 1000000))⟩,
    ⟨2, 1, true, ((mkRat (324749) 1000000))⟩,
    ⟨2, 4, false, ((mkRat (520423) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (107851) 250000))⟩,
    ⟨21, 13, false, ((mkRat (881667) 1000000))⟩,
    ⟨5, 12, false, ((mkRat (848323) 1000000))⟩,
    ⟨6, 7, true, ((mkRat (245049) 1000000))⟩,
    ⟨8, 4, true, ((mkRat (12391) 100000))⟩,
    ⟨9, 5, true, ((mkRat (66491) 200000))⟩,
    ⟨10, 6, true, ((mkRat (62827) 200000))⟩,
    ⟨22, 6, false, ((mkRat (170439) 200000))⟩,
    ⟨11, 12, true, ((mkRat (88157) 250000))⟩,
    ⟨13, 7, false, ((mkRat (660503) 1000000))⟩,
    ⟨14, 13, true, ((mkRat (459647) 1000000))⟩,
    ⟨23, 3, false, ((mkRat (39701) 100000))⟩,
    ⟨15, 9, false, ((mkRat (869183) 1000000))⟩,
    ⟨16, 5, false, ((mkRat (176571) 250000))⟩,
    ⟨17, 11, true, ((mkRat (306821) 500000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (324749) 1000000), (mkRat (918801) 1000000)), ((mkRat (5057) 50000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (39701) 100000)), ((mkRat (12391) 100000), (mkRat (520423) 1000000)), ((mkRat (66491) 200000), (mkRat (176571) 250000)), ((mkRat (62827) 200000), (mkRat (170439) 200000)), ((mkRat (245049) 1000000), (mkRat (660503) 1000000)), ((mkRat (215771) 250000), 1), ((mkRat (107851) 250000), (mkRat (869183) 1000000)), ((mkRat (403393) 1000000), (mkRat (219729) 250000)), ((mkRat (306821) 500000), 1), ((mkRat (88157) 250000), (mkRat (848323) 1000000)), ((mkRat (459647) 1000000), (mkRat (881667) 1000000))]⟩⟩

def bittt_node_rmmppppmmmmmStage0Input : Box := [((mkRat (327159) 1000000), 1), ((mkRat (56929) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54893) 500000), (mkRat (32323) 50000)), ((mkRat (180511) 1000000), (mkRat (398607) 500000)), ((mkRat (298209) 1000000), (mkRat (907) 1000)), ((mkRat (12913) 62500), (mkRat (420207) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (203201) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (68301) 200000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (882153) 1000000))]

def bittt_node_rmmppppmmmmmStage0Facts0 : List SFact := (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))

def bittt_node_rmmppppmmmmmStage0SignData1 : List SignStep := (bittt_node_rmmppppmmmmmStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmmmmStage0Facts1 : List SFact := bittt_node_rmmppppmmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmStage0Facts0
theorem bittt_node_rmmppppmmmmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmStage0Input bittt_node_rmmppppmmmmmStage0Facts0 bittt_node_rmmppppmmmmmStage0SignData1 = some bittt_node_rmmppppmmmmmStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmmStage0SignData2 : List SignStep := (bittt_node_rmmppppmmmmmStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmmmmStage0Facts2 : List SFact := bittt_node_rmmppppmmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmStage0Facts1
theorem bittt_node_rmmppppmmmmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmStage0Input bittt_node_rmmppppmmmmmStage0Facts1 bittt_node_rmmppppmmmmmStage0SignData2 = some bittt_node_rmmppppmmmmmStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmmStage0SignData3 : List SignStep := (bittt_node_rmmppppmmmmmStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmmmmStage0Facts3 : List SFact := bittt_node_rmmppppmmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmStage0Facts2
theorem bittt_node_rmmppppmmmmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmStage0Input bittt_node_rmmppppmmmmmStage0Facts2 bittt_node_rmmppppmmmmmStage0SignData3 = some bittt_node_rmmppppmmmmmStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmmStage0SignData4 : List SignStep := (bittt_node_rmmppppmmmmmStage0.signs.drop 24).take 7
def bittt_node_rmmppppmmmmmStage0Facts4 : List SFact := bittt_node_rmmppppmmmmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmStage0Facts3
theorem bittt_node_rmmppppmmmmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmStage0Input bittt_node_rmmppppmmmmmStage0Facts3 bittt_node_rmmppppmmmmmStage0SignData4 = some bittt_node_rmmppppmmmmmStage0Facts4 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmStage0Input bittt_node_rmmppppmmmmmStage0Facts0 bittt_node_rmmppppmmmmmStage0.signs = some bittt_node_rmmppppmmmmmStage0Facts4 := by
  let chunks := bittt_node_rmmppppmmmmmStage0SignData1 ++ (bittt_node_rmmppppmmmmmStage0SignData2 ++ (bittt_node_rmmppppmmmmmStage0SignData3 ++ (bittt_node_rmmppppmmmmmStage0SignData4)))
  have hSteps : chunks = bittt_node_rmmppppmmmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmmStage0Input bittt_node_rmmppppmmmmmStage0Facts0 steps = some bittt_node_rmmppppmmmmmStage0Facts4)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmmStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmmStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmmStage0Signs3_checked (bittt_node_rmmppppmmmmmStage0Signs4_checked))))

theorem bittt_node_rmmppppmmmmmStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmStage0Input bittt_node_rmmppppmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmStage0Input bittt_node_rmmppppmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmStage0Input bittt_node_rmmppppmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmStage0Input bittt_node_rmmppppmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmStage0Input bittt_node_rmmppppmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmmStage0.area.seeds (40,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmStage0Input bittt_node_rmmppppmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmStage0Seeds_checked : bittt_node_rmmppppmmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmStage0Input bittt_node_rmmppppmmmmmStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmmStage0Seeds0_checked, bittt_node_rmmppppmmmmmStage0Seeds1_checked, bittt_node_rmmppppmmmmmStage0Seeds2_checked, bittt_node_rmmppppmmmmmStage0Seeds3_checked, bittt_node_rmmppppmmmmmStage0Seeds4_checked, bittt_node_rmmppppmmmmmStage0Seeds5_checked]

def bittt_node_rmmppppmmmmmStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (56929) 200000))⟩,
    ⟨27, true, ((mkRat (11568029729) 100000000000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨37, true, ((mkRat (93) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (279) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨157, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨17, false, (1)⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨47, false, ((mkRat (481102307) 500000000))⟩,
    ⟨35, false, ((mkRat (619351) 1000000))⟩,
    ⟨15, true, ((mkRat (94043) 1000000))⟩,
    ⟨25, true, ((mkRat (23429) 250000))⟩,
    ⟨35, true, ((mkRat (251991) 1000000))⟩,
    ⟨57, false, ((mkRat (35039) 50000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨457, true, ((mkRat (13843) 62500))⟩,
    ⟨458, true, ((mkRat (104693) 1000000))⟩,
    ⟨167, true, ((mkRat (52221) 500000))⟩,
    ⟨245, true, ((mkRat (110023) 1000000))⟩,
    ⟨135, true, ((mkRat (19683) 200000))⟩,
    ⟨467, true, ((mkRat (90849) 500000))⟩,
    ⟨16, false, ((mkRat (401279) 500000))⟩,
    ⟨24, true, ((mkRat (296739) 1000000))⟩,
    ⟨37, true, ((mkRat (38713) 250000))⟩,
    ⟨48, true, ((mkRat (290693) 1000000))⟩,
    ⟨458, true, ((mkRat (129947) 1000000))⟩,
    ⟨459, true, ((mkRat (114553) 1000000))⟩,
    ⟨57, false, ((mkRat (117323) 200000))⟩,
    ⟨25, true, ((mkRat (97223) 1000000))⟩,
    ⟨35, true, ((mkRat (257969) 1000000))⟩,
    ⟨16, false, ((mkRat (11772) 15625))⟩,
    ⟨13, true, ((mkRat (450427) 1000000))⟩,
    ⟨24, true, ((mkRat (150123) 500000))⟩,
    ⟨48, true, ((mkRat (315947) 1000000))⟩,
    ⟨49, true, ((mkRat (300553) 1000000))⟩,
    ⟨25, true, ((mkRat (98239) 1000000))⟩,
    ⟨245, true, ((mkRat (110579) 1000000))⟩,
    ⟨24, true, ((mkRat (150909) 500000))⟩,
    ⟨458, true, ((mkRat (132433) 1000000))⟩,
    ⟨459, true, ((mkRat (5931) 50000))⟩,
    ⟨25, true, ((mkRat (19739) 200000))⟩,
    ⟨24, true, ((mkRat (151137) 500000))⟩,
    ⟨48, true, ((mkRat (318433) 1000000))⟩,
    ⟨49, true, ((mkRat (15231) 50000))⟩,
    ⟨25, true, ((mkRat (98827) 1000000))⟩,
    ⟨24, true, ((mkRat (151203) 500000))⟩,
    ⟨458, true, ((mkRat (132677) 1000000))⟩,
    ⟨459, true, ((mkRat (59561) 500000))⟩,
    ⟨25, true, ((mkRat (49433) 500000))⟩,
    ⟨24, true, ((mkRat (60489) 200000))⟩,
    ⟨48, true, ((mkRat (318677) 1000000))⟩,
    ⟨49, true, ((mkRat (152561) 500000))⟩,
    ⟨25, true, ((mkRat (98877) 1000000))⟩,
    ⟨24, true, ((mkRat (37807) 125000))⟩,
    ⟨458, true, ((mkRat (132701) 1000000))⟩,
    ⟨459, true, ((mkRat (7449) 62500))⟩,
    ⟨25, true, ((mkRat (309) 3125))⟩,
    ⟨24, true, ((mkRat (302459) 1000000))⟩,
    ⟨48, true, ((mkRat (318701) 1000000))⟩,
    ⟨49, true, ((mkRat (9537) 31250))⟩,
    ⟨25, true, ((mkRat (98881) 1000000))⟩,
    ⟨24, true, ((mkRat (15123) 50000))⟩,
    ⟨458, true, ((mkRat (4147) 31250))⟩,
    ⟨459, true, ((mkRat (119191) 1000000))⟩,
    ⟨468, true, ((mkRat (33769) 250000))⟩,
    ⟨49, true, ((mkRat (305191) 1000000))⟩,
    ⟨459, true, ((mkRat (14899) 125000))⟩,
    ⟨49, true, ((mkRat (38149) 125000))⟩]
theorem bittt_node_rmmppppmmmmmStage0Records_eq : bittt_node_rmmppppmmmmmStage0Records = bittt_node_rmmppppmmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmmStage0Area0_checked :
    bittt_node_rmmppppmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmmStage0Input bittt_node_rmmppppmmmmmStage0Facts4 bittt_node_rmmppppmmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmStage0Area1_checked :
    bittt_node_rmmppppmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmmStage0Input bittt_node_rmmppppmmmmmStage0Facts4 bittt_node_rmmppppmmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmStage0Area2_checked :
    bittt_node_rmmppppmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmmStage0Input bittt_node_rmmppppmmmmmStage0Facts4 bittt_node_rmmppppmmmmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmStage0Area3_checked :
    bittt_node_rmmppppmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmmStage0Input bittt_node_rmmppppmmmmmStage0Facts4 bittt_node_rmmppppmmmmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmStage0Area4_checked :
    bittt_node_rmmppppmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmmStage0Input bittt_node_rmmppppmmmmmStage0Facts4 bittt_node_rmmppppmmmmmStage0Records (48,11) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmStage0Area_checked :
    bittt_node_rmmppppmmmmmStage0.area.check .bittt bittt_node_rmmppppmmmmmStage0Input bittt_node_rmmppppmmmmmStage0Facts4 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 11)] bittt_node_rmmppppmmmmmStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmmStage0Area0_checked, bittt_node_rmmppppmmmmmStage0Area1_checked, bittt_node_rmmppppmmmmmStage0Area2_checked, bittt_node_rmmppppmmmmmStage0Area3_checked, bittt_node_rmmppppmmmmmStage0Area4_checked]

theorem bittt_node_rmmppppmmmmmStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmStage0Input bittt_node_rmmppppmmmmmStage0Facts4 bittt_node_rmmppppmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmStage0Input bittt_node_rmmppppmmmmmStage0Facts4 bittt_node_rmmppppmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmStage0Factors_checked : bittt_node_rmmppppmmmmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmStage0Input bittt_node_rmmppppmmmmmStage0Facts4 bittt_node_rmmppppmmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmmStage0Factors0_checked, bittt_node_rmmppppmmmmmStage0Factors1_checked]

def bittt_node_rmmppppmmmmmStage0CutData1 : List Cut := (bittt_node_rmmppppmmmmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmmStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (15123) 50000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54893) 500000), (mkRat (32323) 50000)), ((mkRat (180511) 1000000), (mkRat (398607) 500000)), ((mkRat (298209) 1000000), (mkRat (907) 1000)), ((mkRat (12913) 62500), (mkRat (165767) 200000)), ((mkRat (146359) 200000), 1), ((mkRat (203201) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (68301) 200000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmmStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmStage0Input bittt_node_rmmppppmmmmmStage0CutData1 = some bittt_node_rmmppppmmmmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmmStage0CutData2 : List Cut := (bittt_node_rmmppppmmmmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmmStage0CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (15123) 50000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54893) 500000), (mkRat (32323) 50000)), ((mkRat (323617) 1000000), (mkRat (398607) 500000)), ((mkRat (298919) 1000000), (mkRat (907) 1000)), ((mkRat (13387) 62500), (mkRat (199689) 250000)), ((mkRat (146359) 200000), 1), ((mkRat (203201) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (172157) 500000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmmStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmStage0CutBox1 bittt_node_rmmppppmmmmmStage0CutData2 = some bittt_node_rmmppppmmmmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmmStage0CutData3 : List Cut := (bittt_node_rmmppppmmmmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmmStage0CutBox3 : Box := [((mkRat (347) 500), 1), ((mkRat (15123) 50000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54893) 500000), (mkRat (583383) 1000000)), ((mkRat (323617) 1000000), (mkRat (398607) 500000)), ((mkRat (298919) 1000000), (mkRat (907) 1000)), ((mkRat (221561) 1000000), (mkRat (199689) 250000)), ((mkRat (146359) 200000), 1), ((mkRat (203201) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (172157) 500000), (mkRat (42593) 50000)), ((mkRat (443999) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmmStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmStage0CutBox2 bittt_node_rmmppppmmmmmStage0CutData3 = some bittt_node_rmmppppmmmmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmmStage0CutData4 : List Cut := (bittt_node_rmmppppmmmmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmmmStage0CutBox4 : Box := [((mkRat (347) 500), 1), ((mkRat (15123) 50000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (15387) 125000), (mkRat (583383) 1000000)), ((mkRat (164513) 500000), (mkRat (398607) 500000)), ((mkRat (59921) 200000), (mkRat (907) 1000)), ((mkRat (221561) 1000000), (mkRat (31923) 40000)), ((mkRat (146359) 200000), 1), ((mkRat (203201) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (346483) 1000000), (mkRat (42593) 50000)), ((mkRat (443999) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmmStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmStage0CutBox3 bittt_node_rmmppppmmmmmStage0CutData4 = some bittt_node_rmmppppmmmmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmmmStage0CutData5 : List Cut := (bittt_node_rmmppppmmmmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmmmmStage0CutBox5 : Box := [((mkRat (347) 500), 1), ((mkRat (322063) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (15387) 125000), (mkRat (288987) 500000)), ((mkRat (164513) 500000), (mkRat (24497) 31250)), ((mkRat (59921) 200000), (mkRat (907) 1000)), ((mkRat (221561) 1000000), (mkRat (31923) 40000)), ((mkRat (146359) 200000), 1), ((mkRat (102791) 250000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (346483) 1000000), (mkRat (42593) 50000)), ((mkRat (451037) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmmStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmStage0CutBox4 bittt_node_rmmppppmmmmmStage0CutData5 = some bittt_node_rmmppppmmmmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmmmmStage0CutData6 : List Cut := (bittt_node_rmmppppmmmmmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmmmmStage0CutBox6 : Box := [((mkRat (347) 500), 1), ((mkRat (322063) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (123599) 1000000), (mkRat (288987) 500000)), ((mkRat (329819) 1000000), (mkRat (24497) 31250)), ((mkRat (299839) 1000000), (mkRat (907) 1000)), ((mkRat (112043) 500000), (mkRat (31923) 40000)), ((mkRat (146359) 200000), 1), ((mkRat (102791) 250000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (346483) 1000000), (mkRat (170189) 200000)), ((mkRat (451037) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmmStage0Cut6_checked : fastRefineBox (bittt_node_rmmppppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmStage0CutBox5 bittt_node_rmmppppmmmmmStage0CutData6 = some bittt_node_rmmppppmmmmmStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmmmmStage0CutData7 : List Cut := (bittt_node_rmmppppmmmmmStage0.coordinate.updates.drop 30).take 3
def bittt_node_rmmppppmmmmmStage0CutBox7 : Box := [((mkRat (347) 500), 1), ((mkRat (322063) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (123599) 1000000), (mkRat (288987) 500000)), ((mkRat (329819) 1000000), (mkRat (24497) 31250)), ((mkRat (299839) 1000000), (mkRat (907) 1000)), ((mkRat (112043) 500000), (mkRat (31881) 40000)), ((mkRat (146359) 200000), 1), ((mkRat (102791) 250000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (173569) 500000), (mkRat (170189) 200000)), ((mkRat (56453) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmmStage0Cut7_checked : fastRefineBox (bittt_node_rmmppppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmStage0CutBox6 bittt_node_rmmppppmmmmmStage0CutData7 = some bittt_node_rmmppppmmmmmStage0CutBox7 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmStage0Input bittt_node_rmmppppmmmmmStage0.coordinate.updates = some bittt_node_rmmppppmmmmmStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmmStage0CutData1 ++ (bittt_node_rmmppppmmmmmStage0CutData2 ++ (bittt_node_rmmppppmmmmmStage0CutData3 ++ (bittt_node_rmmppppmmmmmStage0CutData4 ++ (bittt_node_rmmppppmmmmmStage0CutData5 ++ (bittt_node_rmmppppmmmmmStage0CutData6 ++ (bittt_node_rmmppppmmmmmStage0CutData7))))))
  have hUpdates : chunks = bittt_node_rmmppppmmmmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmmStage0CutBox7 = bittt_node_rmmppppmmmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmStage0Input updates = some bittt_node_rmmppppmmmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmStage0Cut6_checked (bittt_node_rmmppppmmmmmStage0Cut7_checked))))))))

theorem bittt_node_rmmppppmmmmmStage0Coordinate_checked :
    bittt_node_rmmppppmmmmmStage0.coordinate.check .bittt bittt_node_rmmppppmmmmmStage0Input bittt_node_rmmppppmmmmmStage0Facts4 bittt_node_rmmppppmmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmmStage0Factors_checked bittt_node_rmmppppmmmmmStage0Cuts_checked

theorem bittt_node_rmmppppmmmmmStage0_checked : bittt_node_rmmppppmmmmmStage0.check .bittt bittt_node_rmmppppmmmmmStage0Input (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmmStage0Signs_checked bittt_node_rmmppppmmmmmStage0Area_checked (bittt_node_rmmppppmmmmmStage0Records_eq ▸ bittt_node_rmmppppmmmmmStage0Coordinate_checked)

def bittt_node_rmmppppmmmmmStage1Input : Box := [((mkRat (347) 500), 1), ((mkRat (322063) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (123599) 1000000), (mkRat (288987) 500000)), ((mkRat (329819) 1000000), (mkRat (24497) 31250)), ((mkRat (299839) 1000000), (mkRat (907) 1000)), ((mkRat (112043) 500000), (mkRat (31881) 40000)), ((mkRat (146359) 200000), 1), ((mkRat (102791) 250000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (173569) 500000), (mkRat (170189) 200000)), ((mkRat (56453) 125000), (mkRat (882153) 1000000))]

def bittt_node_rmmppppmmmmmStage1Facts0 : List SFact := (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))

def bittt_node_rmmppppmmmmmStage1SignData1 : List SignStep := (bittt_node_rmmppppmmmmmStage1.signs.drop 0).take 8
def bittt_node_rmmppppmmmmmStage1Facts1 : List SFact := bittt_node_rmmppppmmmmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmStage1Facts0
theorem bittt_node_rmmppppmmmmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmStage1Input bittt_node_rmmppppmmmmmStage1Facts0 bittt_node_rmmppppmmmmmStage1SignData1 = some bittt_node_rmmppppmmmmmStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmmStage1SignData2 : List SignStep := (bittt_node_rmmppppmmmmmStage1.signs.drop 8).take 8
def bittt_node_rmmppppmmmmmStage1Facts2 : List SFact := bittt_node_rmmppppmmmmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmStage1Facts1
theorem bittt_node_rmmppppmmmmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmStage1Input bittt_node_rmmppppmmmmmStage1Facts1 bittt_node_rmmppppmmmmmStage1SignData2 = some bittt_node_rmmppppmmmmmStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmmStage1SignData3 : List SignStep := (bittt_node_rmmppppmmmmmStage1.signs.drop 16).take 8
def bittt_node_rmmppppmmmmmStage1Facts3 : List SFact := bittt_node_rmmppppmmmmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmStage1Facts2
theorem bittt_node_rmmppppmmmmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmStage1Input bittt_node_rmmppppmmmmmStage1Facts2 bittt_node_rmmppppmmmmmStage1SignData3 = some bittt_node_rmmppppmmmmmStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmmStage1SignData4 : List SignStep := (bittt_node_rmmppppmmmmmStage1.signs.drop 24).take 8
def bittt_node_rmmppppmmmmmStage1Facts4 : List SFact := bittt_node_rmmppppmmmmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmStage1Facts3
theorem bittt_node_rmmppppmmmmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmStage1Input bittt_node_rmmppppmmmmmStage1Facts3 bittt_node_rmmppppmmmmmStage1SignData4 = some bittt_node_rmmppppmmmmmStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmmStage1SignData5 : List SignStep := (bittt_node_rmmppppmmmmmStage1.signs.drop 32).take 3
def bittt_node_rmmppppmmmmmStage1Facts5 : List SFact := bittt_node_rmmppppmmmmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmStage1Facts4
theorem bittt_node_rmmppppmmmmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmStage1Input bittt_node_rmmppppmmmmmStage1Facts4 bittt_node_rmmppppmmmmmStage1SignData5 = some bittt_node_rmmppppmmmmmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmStage1Input bittt_node_rmmppppmmmmmStage1Facts0 bittt_node_rmmppppmmmmmStage1.signs = some bittt_node_rmmppppmmmmmStage1Facts5 := by
  let chunks := bittt_node_rmmppppmmmmmStage1SignData1 ++ (bittt_node_rmmppppmmmmmStage1SignData2 ++ (bittt_node_rmmppppmmmmmStage1SignData3 ++ (bittt_node_rmmppppmmmmmStage1SignData4 ++ (bittt_node_rmmppppmmmmmStage1SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmmStage1Input bittt_node_rmmppppmmmmmStage1Facts0 steps = some bittt_node_rmmppppmmmmmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmmStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmmStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmmStage1Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmmStage1Signs4_checked (bittt_node_rmmppppmmmmmStage1Signs5_checked)))))

theorem bittt_node_rmmppppmmmmmStage1Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmStage1Input bittt_node_rmmppppmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmStage1Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmStage1Input bittt_node_rmmppppmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmStage1Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmStage1Input bittt_node_rmmppppmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmStage1Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmStage1Input bittt_node_rmmppppmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmStage1Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmStage1Input bittt_node_rmmppppmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmStage1Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmmStage1.area.seeds (40,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmStage1Input bittt_node_rmmppppmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmStage1Seeds_checked : bittt_node_rmmppppmmmmmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmStage1Input bittt_node_rmmppppmmmmmStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmmStage1Seeds0_checked, bittt_node_rmmppppmmmmmStage1Seeds1_checked, bittt_node_rmmppppmmmmmStage1Seeds2_checked, bittt_node_rmmppppmmmmmStage1Seeds3_checked, bittt_node_rmmppppmmmmmStage1Seeds4_checked, bittt_node_rmmppppmmmmmStage1Seeds5_checked]

def bittt_node_rmmppppmmmmmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (823) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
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
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨17, false, (1)⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (162820613) 200000000))⟩,
    ⟨47, false, ((mkRat (240440437) 250000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨357, false, ((mkRat (17290515329) 25000000000))⟩,
    ⟨35, false, ((mkRat (619351) 1000000))⟩,
    ⟨46, false, ((mkRat (294881) 500000))⟩,
    ⟨15, true, ((mkRat (47043) 500000))⟩,
    ⟨234, true, ((mkRat (15951) 125000))⟩,
    ⟨147, true, ((mkRat (103127) 1000000))⟩,
    ⟨135, true, ((mkRat (49297) 500000))⟩,
    ⟨456, true, ((mkRat (47389) 500000))⟩,
    ⟨167, true, ((mkRat (133141) 1000000))⟩,
    ⟨16, false, ((mkRat (773859) 1000000))⟩,
    ⟨46, true, ((mkRat (140389) 500000))⟩,
    ⟨459, true, ((mkRat (14419) 125000))⟩,
    ⟨456, false, ((mkRat (33467) 100000))⟩,
    ⟨16, false, ((mkRat (652123) 1000000))⟩,
    ⟨46, true, ((mkRat (145673) 500000))⟩,
    ⟨49, true, ((mkRat (37669) 125000))⟩,
    ⟨367, true, ((mkRat (103373) 1000000))⟩,
    ⟨357, true, ((mkRat (289373) 1000000))⟩,
    ⟨459, true, ((mkRat (122713) 1000000))⟩,
    ⟨49, true, ((mkRat (308713) 1000000))⟩,
    ⟨459, true, ((mkRat (123763) 1000000))⟩,
    ⟨49, true, ((mkRat (309763) 1000000))⟩,
    ⟨459, true, ((mkRat (15489) 125000))⟩,
    ⟨49, true, ((mkRat (38739) 125000))⟩,
    ⟨459, true, ((mkRat (61967) 500000))⟩,
    ⟨49, true, ((mkRat (154967) 500000))⟩,
    ⟨459, true, ((mkRat (123937) 1000000))⟩,
    ⟨49, true, ((mkRat (309937) 1000000))⟩,
    ⟨457, true, ((mkRat (309937) 1000000))⟩]
theorem bittt_node_rmmppppmmmmmStage1Records_eq : bittt_node_rmmppppmmmmmStage1Records = bittt_node_rmmppppmmmmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmmStage1Area0_checked :
    bittt_node_rmmppppmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmmStage1Input bittt_node_rmmppppmmmmmStage1Facts5 bittt_node_rmmppppmmmmmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmStage1Area1_checked :
    bittt_node_rmmppppmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmmStage1Input bittt_node_rmmppppmmmmmStage1Facts5 bittt_node_rmmppppmmmmmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmStage1Area2_checked :
    bittt_node_rmmppppmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmmStage1Input bittt_node_rmmppppmmmmmStage1Facts5 bittt_node_rmmppppmmmmmStage1Records (24,4) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmStage1Area_checked :
    bittt_node_rmmppppmmmmmStage1.area.check .bittt bittt_node_rmmppppmmmmmStage1Input bittt_node_rmmppppmmmmmStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmmStage1Records [(0, 12), (12, 12), (24, 4)] bittt_node_rmmppppmmmmmStage1Records_eq (by decide +kernel) bittt_node_rmmppppmmmmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmmStage1Area0_checked, bittt_node_rmmppppmmmmmStage1Area1_checked, bittt_node_rmmppppmmmmmStage1Area2_checked]

theorem bittt_node_rmmppppmmmmmStage1Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmStage1Input bittt_node_rmmppppmmmmmStage1Facts5 bittt_node_rmmppppmmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmStage1Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmStage1Input bittt_node_rmmppppmmmmmStage1Facts5 bittt_node_rmmppppmmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmStage1Factors2_checked :
    (listSlice bittt_node_rmmppppmmmmmStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmStage1Input bittt_node_rmmppppmmmmmStage1Facts5 bittt_node_rmmppppmmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmStage1Factors_checked : bittt_node_rmmppppmmmmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmStage1Input bittt_node_rmmppppmmmmmStage1Facts5 bittt_node_rmmppppmmmmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmmStage1Factors0_checked, bittt_node_rmmppppmmmmmStage1Factors1_checked, bittt_node_rmmppppmmmmmStage1Factors2_checked]

def bittt_node_rmmppppmmmmmStage1CutData1 : List Cut := (bittt_node_rmmppppmmmmmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmmStage1CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (161597) 500000), (mkRat (922543) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (123599) 1000000), (mkRat (525271) 1000000)), ((mkRat (329819) 1000000), (mkRat (23913) 31250)), ((mkRat (299839) 1000000), (mkRat (907) 1000)), ((mkRat (112043) 500000), (mkRat (31881) 40000)), ((mkRat (430619) 500000), 1), ((mkRat (102791) 250000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (173569) 500000), (mkRat (170189) 200000)), ((mkRat (56453) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmmStage1Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmStage1Input bittt_node_rmmppppmmmmmStage1CutData1 = some bittt_node_rmmppppmmmmmStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmmStage1CutData2 : List Cut := (bittt_node_rmmppppmmmmmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmmStage1CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (161597) 500000), (mkRat (922543) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (123599) 1000000), (mkRat (525271) 1000000)), ((mkRat (329819) 1000000), (mkRat (23913) 31250)), ((mkRat (299839) 1000000), (mkRat (869009) 1000000)), ((mkRat (234511) 1000000), (mkRat (761901) 1000000)), ((mkRat (430619) 500000), 1), ((mkRat (423183) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (173569) 500000), (mkRat (850869) 1000000)), ((mkRat (56453) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmmStage1Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmStage1CutBox1 bittt_node_rmmppppmmmmmStage1CutData2 = some bittt_node_rmmppppmmmmmStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmmStage1CutData3 : List Cut := (bittt_node_rmmppppmmmmmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmmStage1CutBox3 : Box := [((mkRat (347) 500), 1), ((mkRat (161597) 500000), (mkRat (922543) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (123673) 1000000), (mkRat (525271) 1000000)), ((mkRat (41417) 125000), (mkRat (750409) 1000000)), ((mkRat (62631) 200000), (mkRat (869009) 1000000)), ((mkRat (234511) 1000000), (mkRat (761901) 1000000)), ((mkRat (430619) 500000), 1), ((mkRat (423183) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (175969) 500000), (mkRat (850869) 1000000)), ((mkRat (56453) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmmStage1Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmStage1CutBox2 bittt_node_rmmppppmmmmmStage1CutData3 = some bittt_node_rmmppppmmmmmStage1CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmmStage1CutData4 : List Cut := (bittt_node_rmmppppmmmmmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmmmStage1CutBox4 : Box := [((mkRat (347) 500), 1), ((mkRat (161597) 500000), (mkRat (922543) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (123673) 1000000), (mkRat (525271) 1000000)), ((mkRat (41417) 125000), (mkRat (711787) 1000000)), ((mkRat (62631) 200000), (mkRat (869009) 1000000)), ((mkRat (234511) 1000000), (mkRat (66379) 100000)), ((mkRat (430619) 500000), 1), ((mkRat (423183) 1000000), (mkRat (869663) 1000000)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (604973) 1000000), 1), ((mkRat (175969) 500000), (mkRat (850869) 1000000)), ((mkRat (451933) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmmStage1Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmStage1CutBox3 bittt_node_rmmppppmmmmmStage1CutData4 = some bittt_node_rmmppppmmmmmStage1CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmmmStage1CutData5 : List Cut := (bittt_node_rmmppppmmmmmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmmmmStage1CutBox5 : Box := [((mkRat (347) 500), 1), ((mkRat (161597) 500000), (mkRat (919509) 1000000)), ((mkRat (12601) 125000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (123673) 1000000), (mkRat (525271) 1000000)), ((mkRat (41417) 125000), (mkRat (711787) 1000000)), ((mkRat (62631) 200000), (mkRat (869009) 1000000)), ((mkRat (234511) 1000000), (mkRat (66379) 100000)), ((mkRat (215589) 250000), 1), ((mkRat (423183) 1000000), (mkRat (869663) 1000000)), ((mkRat (201639) 500000), (mkRat (879041) 1000000)), ((mkRat (604973) 1000000), 1), ((mkRat (175969) 500000), (mkRat (850869) 1000000)), ((mkRat (451933) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmmStage1Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmStage1CutBox4 bittt_node_rmmppppmmmmmStage1CutData5 = some bittt_node_rmmppppmmmmmStage1CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmmmmStage1CutData6 : List Cut := (bittt_node_rmmppppmmmmmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmmmmStage1CutBox6 : Box := [((mkRat (347) 500), 1), ((mkRat (162019) 500000), (mkRat (919509) 1000000)), ((mkRat (12601) 125000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (123673) 1000000), (mkRat (521843) 1000000)), ((mkRat (41417) 125000), (mkRat (711787) 1000000)), ((mkRat (62631) 200000), (mkRat (17311) 20000)), ((mkRat (234511) 1000000), (mkRat (66379) 100000)), ((mkRat (215589) 250000), 1), ((mkRat (431019) 1000000), (mkRat (869663) 1000000)), ((mkRat (201639) 500000), (mkRat (879041) 1000000)), ((mkRat (604973) 1000000), 1), ((mkRat (175969) 500000), (mkRat (850869) 1000000)), ((mkRat (451933) 1000000), (mkRat (440843) 500000))]
theorem bittt_node_rmmppppmmmmmStage1Cut6_checked : fastRefineBox (bittt_node_rmmppppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmStage1CutBox5 bittt_node_rmmppppmmmmmStage1CutData6 = some bittt_node_rmmppppmmmmmStage1CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmmmmStage1CutData7 : List Cut := (bittt_node_rmmppppmmmmmStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmmmmmStage1CutBox7 : Box := [((mkRat (347) 500), 1), ((mkRat (162019) 500000), (mkRat (919509) 1000000)), ((mkRat (12601) 125000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (61907) 500000), (mkRat (521843) 1000000)), ((mkRat (166183) 500000), (mkRat (711787) 1000000)), ((mkRat (313879) 1000000), (mkRat (17311) 20000)), ((mkRat (242301) 1000000), (mkRat (66379) 100000)), ((mkRat (215589) 250000), 1), ((mkRat (431019) 1000000), (mkRat (869663) 1000000)), ((mkRat (201639) 500000), (mkRat (879041) 1000000)), ((mkRat (604973) 1000000), 1), ((mkRat (175969) 500000), (mkRat (849341) 1000000)), ((mkRat (451933) 1000000), (mkRat (440843) 500000))]
theorem bittt_node_rmmppppmmmmmStage1Cut7_checked : fastRefineBox (bittt_node_rmmppppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmStage1CutBox6 bittt_node_rmmppppmmmmmStage1CutData7 = some bittt_node_rmmppppmmmmmStage1CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmmmmmStage1CutData8 : List Cut := (bittt_node_rmmppppmmmmmStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppmmmmmStage1CutBox8 : Box := [((mkRat (347) 500), 1), ((mkRat (162019) 500000), (mkRat (919509) 1000000)), ((mkRat (12601) 125000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (397233) 1000000)), ((mkRat (61907) 500000), (mkRat (521843) 1000000)), ((mkRat (166183) 500000), (mkRat (711787) 1000000)), ((mkRat (313879) 1000000), (mkRat (428443) 500000)), ((mkRat (242301) 1000000), (mkRat (165163) 250000)), ((mkRat (215589) 250000), 1), ((mkRat (431019) 1000000), (mkRat (869663) 1000000)), ((mkRat (201639) 500000), (mkRat (879041) 1000000)), ((mkRat (604973) 1000000), 1), ((mkRat (175983) 500000), (mkRat (849341) 1000000)), ((mkRat (459049) 1000000), (mkRat (440843) 500000))]
theorem bittt_node_rmmppppmmmmmStage1Cut8_checked : fastRefineBox (bittt_node_rmmppppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmStage1CutBox7 bittt_node_rmmppppmmmmmStage1CutData8 = some bittt_node_rmmppppmmmmmStage1CutBox8 := by
  decide +kernel

def bittt_node_rmmppppmmmmmStage1CutData9 : List Cut := (bittt_node_rmmppppmmmmmStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppmmmmmStage1CutBox9 : Box := [((mkRat (347) 500), 1), ((mkRat (162019) 500000), (mkRat (919509) 1000000)), ((mkRat (5057) 50000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (397233) 1000000)), ((mkRat (61907) 500000), (mkRat (521843) 1000000)), ((mkRat (166183) 500000), (mkRat (706571) 1000000)), ((mkRat (313879) 1000000), (mkRat (428443) 500000)), ((mkRat (242301) 1000000), (mkRat (165163) 250000)), ((mkRat (215771) 250000), 1), ((mkRat (431019) 1000000), (mkRat (869201) 1000000)), ((mkRat (201639) 500000), (mkRat (879041) 1000000)), ((mkRat (61329) 100000), 1), ((mkRat (175983) 500000), (mkRat (849341) 1000000)), ((mkRat (459049) 1000000), (mkRat (440843) 500000))]
theorem bittt_node_rmmppppmmmmmStage1Cut9_checked : fastRefineBox (bittt_node_rmmppppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmStage1CutBox8 bittt_node_rmmppppmmmmmStage1CutData9 = some bittt_node_rmmppppmmmmmStage1CutBox9 := by
  decide +kernel

def bittt_node_rmmppppmmmmmStage1CutData10 : List Cut := (bittt_node_rmmppppmmmmmStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmmppppmmmmmStage1CutBox10 : Box := [((mkRat (347) 500), 1), ((mkRat (324749) 1000000), (mkRat (918801) 1000000)), ((mkRat (5057) 50000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (397233) 1000000)), ((mkRat (61907) 500000), (mkRat (520423) 1000000)), ((mkRat (166183) 500000), (mkRat (706571) 1000000)), ((mkRat (313879) 1000000), (mkRat (428443) 500000)), ((mkRat (242301) 1000000), (mkRat (165163) 250000)), ((mkRat (215771) 250000), 1), ((mkRat (431019) 1000000), (mkRat (869201) 1000000)), ((mkRat (403393) 1000000), (mkRat (219729) 250000)), ((mkRat (61329) 100000), 1), ((mkRat (175983) 500000), (mkRat (849341) 1000000)), ((mkRat (459049) 1000000), (mkRat (440843) 500000))]
theorem bittt_node_rmmppppmmmmmStage1Cut10_checked : fastRefineBox (bittt_node_rmmppppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmStage1CutBox9 bittt_node_rmmppppmmmmmStage1CutData10 = some bittt_node_rmmppppmmmmmStage1CutBox10 := by
  decide +kernel

def bittt_node_rmmppppmmmmmStage1CutData11 : List Cut := (bittt_node_rmmppppmmmmmStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmmppppmmmmmStage1CutBox11 : Box := [((mkRat (347) 500), 1), ((mkRat (324749) 1000000), (mkRat (918801) 1000000)), ((mkRat (5057) 50000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (397233) 1000000)), ((mkRat (12391) 100000), (mkRat (520423) 1000000)), ((mkRat (166183) 500000), (mkRat (706571) 1000000)), ((mkRat (313879) 1000000), (mkRat (428443) 500000)), ((mkRat (245049) 1000000), (mkRat (165163) 250000)), ((mkRat (215771) 250000), 1), ((mkRat (107851) 250000), (mkRat (869201) 1000000)), ((mkRat (403393) 1000000), (mkRat (219729) 250000)), ((mkRat (61329) 100000), 1), ((mkRat (175983) 500000), (mkRat (848323) 1000000)), ((mkRat (459049) 1000000), (mkRat (881667) 1000000))]
theorem bittt_node_rmmppppmmmmmStage1Cut11_checked : fastRefineBox (bittt_node_rmmppppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmStage1CutBox10 bittt_node_rmmppppmmmmmStage1CutData11 = some bittt_node_rmmppppmmmmmStage1CutBox11 := by
  decide +kernel

def bittt_node_rmmppppmmmmmStage1CutData12 : List Cut := (bittt_node_rmmppppmmmmmStage1.coordinate.updates.drop 55).take 5
def bittt_node_rmmppppmmmmmStage1CutBox12 : Box := [((mkRat (347) 500), 1), ((mkRat (324749) 1000000), (mkRat (918801) 1000000)), ((mkRat (5057) 50000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (397233) 1000000)), ((mkRat (12391) 100000), (mkRat (520423) 1000000)), ((mkRat (66491) 200000), (mkRat (706571) 1000000)), ((mkRat (62827) 200000), (mkRat (170439) 200000)), ((mkRat (245049) 1000000), (mkRat (660503) 1000000)), ((mkRat (215771) 250000), 1), ((mkRat (107851) 250000), (mkRat (869201) 1000000)), ((mkRat (403393) 1000000), (mkRat (219729) 250000)), ((mkRat (61329) 100000), 1), ((mkRat (88157) 250000), (mkRat (848323) 1000000)), ((mkRat (459049) 1000000), (mkRat (881667) 1000000))]
theorem bittt_node_rmmppppmmmmmStage1Cut12_checked : fastRefineBox (bittt_node_rmmppppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmStage1CutBox11 bittt_node_rmmppppmmmmmStage1CutData12 = some bittt_node_rmmppppmmmmmStage1CutBox12 := by
  decide +kernel

def bittt_node_rmmppppmmmmmStage1CutData13 : List Cut := (bittt_node_rmmppppmmmmmStage1.coordinate.updates.drop 60).take 5
def bittt_node_rmmppppmmmmmStage1CutBox13 : Box := [((mkRat (347) 500), 1), ((mkRat (324749) 1000000), (mkRat (918801) 1000000)), ((mkRat (5057) 50000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (39701) 100000)), ((mkRat (12391) 100000), (mkRat (520423) 1000000)), ((mkRat (66491) 200000), (mkRat (176571) 250000)), ((mkRat (62827) 200000), (mkRat (170439) 200000)), ((mkRat (245049) 1000000), (mkRat (660503) 1000000)), ((mkRat (215771) 250000), 1), ((mkRat (107851) 250000), (mkRat (869183) 1000000)), ((mkRat (403393) 1000000), (mkRat (219729) 250000)), ((mkRat (306821) 500000), 1), ((mkRat (88157) 250000), (mkRat (848323) 1000000)), ((mkRat (459647) 1000000), (mkRat (881667) 1000000))]
theorem bittt_node_rmmppppmmmmmStage1Cut13_checked : fastRefineBox (bittt_node_rmmppppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmStage1CutBox12 bittt_node_rmmppppmmmmmStage1CutData13 = some bittt_node_rmmppppmmmmmStage1CutBox13 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmStage1Input bittt_node_rmmppppmmmmmStage1.coordinate.updates = some bittt_node_rmmppppmmmmmStage1.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmmStage1CutData1 ++ (bittt_node_rmmppppmmmmmStage1CutData2 ++ (bittt_node_rmmppppmmmmmStage1CutData3 ++ (bittt_node_rmmppppmmmmmStage1CutData4 ++ (bittt_node_rmmppppmmmmmStage1CutData5 ++ (bittt_node_rmmppppmmmmmStage1CutData6 ++ (bittt_node_rmmppppmmmmmStage1CutData7 ++ (bittt_node_rmmppppmmmmmStage1CutData8 ++ (bittt_node_rmmppppmmmmmStage1CutData9 ++ (bittt_node_rmmppppmmmmmStage1CutData10 ++ (bittt_node_rmmppppmmmmmStage1CutData11 ++ (bittt_node_rmmppppmmmmmStage1CutData12 ++ (bittt_node_rmmppppmmmmmStage1CutData13))))))))))))
  have hUpdates : chunks = bittt_node_rmmppppmmmmmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmmStage1CutBox13 = bittt_node_rmmppppmmmmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmStage1Input updates = some bittt_node_rmmppppmmmmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmmStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmStage1Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmStage1Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmStage1Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmStage1Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmStage1Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmStage1Cut7_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmStage1Cut8_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmStage1Cut9_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmStage1Cut10_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmStage1Cut11_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmStage1Cut12_checked (bittt_node_rmmppppmmmmmStage1Cut13_checked))))))))))))))

theorem bittt_node_rmmppppmmmmmStage1Coordinate_checked :
    bittt_node_rmmppppmmmmmStage1.coordinate.check .bittt bittt_node_rmmppppmmmmmStage1Input bittt_node_rmmppppmmmmmStage1Facts5 bittt_node_rmmppppmmmmmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmmStage1Factors_checked bittt_node_rmmppppmmmmmStage1Cuts_checked

theorem bittt_node_rmmppppmmmmmStage1_checked : bittt_node_rmmppppmmmmmStage1.check .bittt bittt_node_rmmppppmmmmmStage1Input (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmmStage1Signs_checked bittt_node_rmmppppmmmmmStage1Area_checked (bittt_node_rmmppppmmmmmStage1Records_eq ▸ bittt_node_rmmppppmmmmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
