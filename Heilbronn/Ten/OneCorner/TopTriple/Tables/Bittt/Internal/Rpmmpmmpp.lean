module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmmpmmpp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmmpmmppStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (1835739) 1133750000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 1, 5), [], 7, ((1, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 4, 5), [], 7, ((4, 5, 7), true)⟩ 3 7 true,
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
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 2, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨2, 0, 4, 6, 7⟩ ((2, 6, 7), false),
    .plucker ⟨2, 0, 4, 6, 8⟩ ((2, 6, 8), false),
    .plucker ⟨2, 0, 4, 6, 9⟩ ((2, 6, 9), false),
    .plucker ⟨5, 0, 4, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨5, 0, 4, 6, 8⟩ ((5, 6, 8), false),
    .plucker ⟨5, 0, 4, 6, 9⟩ ((5, 6, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (396925227) 500000000)))], #[⟨.relation (.fan (0, 2, 4) 6), [27, 20, 8], ⟨areaIndex (0, 2, 6), false, ((mkRat (407) 500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 4, 22, 1, 29], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 5⟩), [32, 7, 19, 4, 27], ⟨areaIndex (3, 4, 5), true, ((mkRat (56513) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [33, 8, 24, 4, 30], ⟨areaIndex (3, 4, 6), true, ((mkRat (111419) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [11, 5, 14, 1, 12, 4, 25], ⟨areaIndex (2, 4, 5), true, ((mkRat (129833) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [2], ⟨areaIndex (0, 1, 3), true, ((mkRat (347) 500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [27, 35, 7, 3, 6, 18, 23], ⟨areaIndex (3, 5, 9), true, ((mkRat (29287) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [31, 21, 9, 3, 4, 32, 34], ⟨areaIndex (3, 4, 5), true, ((mkRat (49019) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [28, 38, 7, 5, 36, 0], ⟨areaIndex (0, 1, 5), true, ((mkRat (204039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [28, 38, 7, 5, 28], ⟨areaIndex (0, 4, 5), false, ((mkRat (28091) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [40, 24, 9, 8, 2, 35], ⟨areaIndex (2, 4, 6), true, ((mkRat (109097) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [40, 24, 9, 8, 4, 38], ⟨areaIndex (3, 4, 6), true, ((mkRat (68473) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [40, 24, 9, 8, 6, 23, 37], ⟨areaIndex (3, 6, 9), true, ((mkRat (120829) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [12, 3, 39], ⟨areaIndex (0, 1, 2), true, ((mkRat (390039) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [27, 41, 8], ⟨areaIndex (0, 2, 6), false, ((mkRat (797903) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [37, 5, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (75787) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [41, 13, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (295097) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [47, 5, 14, 1, 12, 4, 25], ⟨areaIndex (2, 4, 5), true, ((mkRat (13133) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [28, 36, 26], ⟨areaIndex (1, 3, 4), false, ((mkRat (699773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [45, 21, 9, 3, 4, 32, 42], ⟨areaIndex (3, 4, 5), true, ((mkRat (210087) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [45, 21, 9, 3, 46, 18, 43], ⟨areaIndex (3, 5, 9), true, ((mkRat (120737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [28, 50, 7, 5, 28], ⟨areaIndex (0, 4, 5), false, ((mkRat (86033) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [52, 24, 9, 8, 2, 48], ⟨areaIndex (2, 4, 6), true, ((mkRat (697) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [52, 24, 9, 8, 4, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (141627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [52, 24, 9, 8, 46, 23, 51], ⟨areaIndex (3, 6, 9), true, ((mkRat (125143) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [27, 53, 8], ⟨areaIndex (0, 2, 6), false, ((mkRat (19887) 25000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [51, 5, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (306737) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [53, 13, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (3719) 12500))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [58, 5, 14, 1, 12, 4, 25], ⟨areaIndex (2, 4, 5), true, ((mkRat (26311) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [56, 21, 9, 3, 4, 32, 54], ⟨areaIndex (3, 4, 5), true, ((mkRat (210891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [56, 21, 9, 3, 57, 18, 55], ⟨areaIndex (3, 5, 9), true, ((mkRat (24349) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [28, 60, 7, 5, 28], ⟨areaIndex (0, 4, 5), false, ((mkRat (34373) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [62, 24, 9, 8, 2, 59], ⟨areaIndex (2, 4, 6), true, ((mkRat (111681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [62, 24, 9, 8, 4, 60], ⟨areaIndex (3, 4, 6), true, ((mkRat (70951) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [62, 24, 9, 8, 57, 23, 61], ⟨areaIndex (3, 6, 9), true, ((mkRat (125803) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [27, 63, 8], ⟨areaIndex (0, 2, 6), false, ((mkRat (795319) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [61, 5, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (61549) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [63, 13, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (297681) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [68, 5, 14, 1, 12, 4, 25], ⟨areaIndex (2, 4, 5), true, ((mkRat (13157) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [66, 21, 9, 3, 4, 32, 64], ⟨areaIndex (3, 4, 5), true, ((mkRat (10547) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [66, 21, 9, 3, 67, 18, 65], ⟨areaIndex (3, 5, 9), true, ((mkRat (60973) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [28, 70, 7, 5, 28], ⟨areaIndex (0, 4, 5), false, ((mkRat (687411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [28, 70, 7, 5, 26, 49], ⟨areaIndex (1, 4, 5), false, ((mkRat (71357) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [72, 24, 9, 8, 2, 69], ⟨areaIndex (2, 4, 6), true, ((mkRat (111691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [72, 24, 9, 8, 4, 70], ⟨areaIndex (3, 4, 6), true, ((mkRat (141919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [72, 24, 9, 8, 67, 23, 71], ⟨areaIndex (3, 6, 9), true, ((mkRat (125969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [73, 24, 16, 15, 36, 4, 5], ⟨areaIndex (0, 3, 6), true, ((mkRat (31229) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [27, 74, 8], ⟨areaIndex (0, 2, 6), false, ((mkRat (795309) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [71, 5, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (153973) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [74, 13, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (297691) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 6⟩), [77, 0, 8, 36, 28], ⟨areaIndex (0, 1, 6), true, ((mkRat (94401) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [80, 5, 14, 1, 12, 4, 25], ⟨areaIndex (2, 4, 5), true, ((mkRat (131571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [78, 21, 9, 3, 4, 32, 75], ⟨areaIndex (3, 4, 5), true, ((mkRat (3296) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [78, 21, 9, 3, 79, 18, 76], ⟨areaIndex (3, 5, 9), true, ((mkRat (12199) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [28, 83, 7, 5, 28], ⟨areaIndex (0, 4, 5), false, ((mkRat (687407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [85, 24, 9, 8, 2, 82], ⟨areaIndex (2, 4, 6), true, ((mkRat (27923) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [85, 24, 9, 8, 79, 23, 84], ⟨areaIndex (3, 6, 9), true, ((mkRat (63001) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [27, 86, 8], ⟨areaIndex (0, 2, 6), false, ((mkRat (198827) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [84, 5, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (30799) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [88, 21, 9, 3, 89, 18, 87], ⟨areaIndex (3, 5, 9), true, ((mkRat (121999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [85, 24, 9, 8, 89, 23, 90], ⟨areaIndex (3, 6, 9), true, ((mkRat (126009) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [90, 5, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (307999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [88, 21, 9, 3, 92, 18, 91], ⟨areaIndex (3, 5, 9), true, ((mkRat (122001) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [93, 5, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (308001) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 2 (0, 2, 4) true, [((mkRat (-347) 500), []), (1, [1])]⟩,
    ⟨.endpoint 44 (0, 1, 2) false, [((mkRat (-390039) 1000000), []), (1, [0, 1])]⟩,
    ⟨.endpoint 36 (0, 1, 3) false, [((mkRat (-347) 500), []), (1, [0])]⟩,
    ⟨.endpoint 39 (0, 1, 5) false, [((mkRat (-204039) 1000000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 12 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 14 (1, 4, 5) false, [((mkRat (-279) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 81 (0, 1, 6) false, [((mkRat (-94401) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 5 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 7 (0, 4, 5) false, [((mkRat (-279) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 8 (0, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 77 (0, 3, 6) true, [((mkRat (-31229) 100000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 94 (0, 3, 9) true, [((mkRat (-308001) 1000000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 82 (2, 4, 5) true, [((mkRat (-131571) 1000000), []), (1, [1]), (-1, [1, 5]), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 86 (2, 4, 6) true, [((mkRat (-27923) 250000), []), (1, [1]), (-1, [1, 7]), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.relation (.quad (1, 5, 9, 4) [6] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 13]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩],
    [⟨0, 1, true, ((mkRat (347) 500))⟩,
    ⟨1, 0, true, ((mkRat (390039) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (347) 500))⟩,
    ⟨3, 4, true, ((mkRat (204039) 1000000))⟩,
    ⟨4, 5, false, ((mkRat (702961) 1000000))⟩,
    ⟨5, 5, false, ((mkRat (30583) 50000))⟩,
    ⟨6, 6, true, ((mkRat (94401) 1000000))⟩,
    ⟨7, 5, true, ((mkRat (4479) 40000))⟩,
    ⟨8, 4, true, ((mkRat (289413) 1000000))⟩,
    ⟨9, 6, true, ((mkRat (60121) 500000))⟩,
    ⟨10, 7, true, ((mkRat (20217) 62500))⟩,
    ⟨11, 13, true, ((mkRat (67429) 200000))⟩,
    ⟨12, 4, false, ((mkRat (200379) 250000))⟩,
    ⟨13, 6, false, ((mkRat (21719) 31250))⟩,
    ⟨14, 12, true, ((mkRat (355497) 1000000))⟩,
    ⟨4, 4, false, ((mkRat (31801) 40000))⟩,
    ⟨5, 5, false, ((mkRat (37827) 62500))⟩,
    ⟨7, 5, true, ((mkRat (23983) 200000))⟩,
    ⟨8, 4, true, ((mkRat (36269) 125000))⟩,
    ⟨9, 6, true, ((mkRat (61541) 500000))⟩,
    ⟨10, 7, true, ((mkRat (40467) 125000))⟩,
    ⟨11, 13, true, ((mkRat (170531) 500000))⟩,
    ⟨13, 6, false, ((mkRat (694851) 1000000))⟩,
    ⟨14, 12, true, ((mkRat (90023) 250000))⟩,
    ⟨4, 4, false, ((mkRat (157417) 200000))⟩,
    ⟨5, 5, false, ((mkRat (299597) 500000))⟩,
    ⟨7, 5, true, ((mkRat (7499) 62500))⟩,
    ⟨9, 6, true, ((mkRat (123107) 1000000))⟩,
    ⟨11, 13, true, ((mkRat (341489) 1000000))⟩,
    ⟨14, 12, true, ((mkRat (180909) 500000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (36269) 125000), (mkRat (157417) 200000)), ((mkRat (7499) 62500), (mkRat (299597) 500000)), ((mkRat (123107) 1000000), (mkRat (694851) 1000000)), ((mkRat (40467) 125000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (180909) 500000), (mkRat (441077) 500000)), ((mkRat (341489) 1000000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rpmmpmmppStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-10002679101) 226750000000)),
    .box (0, 3, 9) true ((mkRat (765759899) 56687500000)),
    .box (0, 4, 9) false ((mkRat (-1546652403) 226750000000)),
    .support ⟨(0, 1, 5), [], 7, ((1, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 4, 5), [], 7, ((4, 5, 7), true)⟩ 3 7 true,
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
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 2, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨2, 0, 4, 6, 7⟩ ((2, 6, 7), false),
    .plucker ⟨2, 0, 4, 6, 8⟩ ((2, 6, 8), false),
    .plucker ⟨2, 0, 4, 6, 9⟩ ((2, 6, 9), false),
    .plucker ⟨5, 0, 4, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨5, 0, 4, 6, 8⟩ ((5, 6, 8), false),
    .plucker ⟨5, 0, 4, 6, 9⟩ ((5, 6, 9), false)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (120409) 250000))),
    (.floor (0, 1, 3) false, ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (96990811) 125000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (66356153) 113375000))),
    (.cap (1, 3, 4) true .box, ((mkRat (124226149) 226750000)))], #[⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 5, 21, 2, 28], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 5⟩), [32, 8, 19, 5, 26], ⟨areaIndex (3, 4, 5), true, ((mkRat (56513) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [19, 9, 23, 3, 29], ⟨areaIndex (2, 4, 6), true, ((mkRat (94327) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [33, 9, 23, 5, 29], ⟨areaIndex (3, 4, 6), true, ((mkRat (113993) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [11, 6, 14, 2, 12, 5, 24], ⟨areaIndex (2, 4, 5), true, ((mkRat (129833) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [8, 13, 23, 0, 9, 12, 30], ⟨areaIndex (0, 5, 6), true, ((mkRat (135641) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [34, 26, 9], ⟨areaIndex (0, 2, 6), false, ((mkRat (812673) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [23, 9, 37], ⟨areaIndex (0, 4, 5), true, ((mkRat (321641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [26, 36, 39, 4, 7, 18, 22], ⟨areaIndex (3, 5, 9), true, ((mkRat (29287) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [38, 20, 37, 4, 5, 32, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (198817) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [27, 41, 39, 6, 2, 3], ⟨areaIndex (0, 2, 5), true, ((mkRat (47639) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [27, 41, 39, 6, 27], ⟨areaIndex (0, 4, 5), false, ((mkRat (349767) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [43, 23, 37, 9, 3, 36], ⟨areaIndex (2, 4, 6), true, ((mkRat (4381) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [43, 23, 37, 9, 5, 41], ⟨areaIndex (3, 4, 6), true, ((mkRat (137847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [43, 23, 37, 9, 7, 22, 40], ⟨areaIndex (3, 6, 9), true, ((mkRat (60469) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [26, 44, 9], ⟨areaIndex (0, 2, 6), false, ((mkRat (31899) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [40, 6, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (75787) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [44, 13, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (11821) 40000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [49, 6, 14, 2, 12, 5, 24], ⟨areaIndex (2, 4, 5), true, ((mkRat (13137) 100000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [39, 13, 23, 0, 9, 12, 30], ⟨areaIndex (0, 5, 6), true, ((mkRat (8901) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [23, 9, 51], ⟨areaIndex (0, 4, 5), true, ((mkRat (10263) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [47, 20, 51, 42, 5, 32, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (6571) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [47, 20, 51, 42, 48, 18, 46], ⟨areaIndex (3, 5, 9), true, ((mkRat (30211) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [27, 53, 52, 6, 2, 3], ⟨areaIndex (0, 2, 5), true, ((mkRat (47957) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [27, 53, 52, 6, 27], ⟨areaIndex (0, 4, 5), false, ((mkRat (688079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [56, 23, 51, 9, 3, 50], ⟨areaIndex (2, 4, 6), true, ((mkRat (27889) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [56, 23, 51, 9, 5, 53], ⟨areaIndex (3, 4, 6), true, ((mkRat (141691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [56, 23, 51, 9, 48, 22, 54], ⟨areaIndex (3, 6, 9), true, ((mkRat (62583) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [26, 57, 9], ⟨areaIndex (0, 2, 6), false, ((mkRat (198861) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [54, 6, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (76711) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [57, 13, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (74389) 250000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [62, 6, 14, 2, 12, 5, 24], ⟨areaIndex (2, 4, 5), true, ((mkRat (131559) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [52, 13, 23, 0, 9, 12, 30], ⟨areaIndex (0, 5, 6), true, ((mkRat (143493) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [23, 9, 64], ⟨areaIndex (0, 4, 5), true, ((mkRat (329493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [60, 20, 64, 55, 5, 32, 58], ⟨areaIndex (3, 4, 5), true, ((mkRat (210961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [60, 20, 64, 55, 61, 18, 59], ⟨areaIndex (3, 5, 9), true, ((mkRat (3047) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [27, 66, 65, 6, 2, 3], ⟨areaIndex (0, 2, 5), true, ((mkRat (19203) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [27, 66, 65, 6, 27], ⟨areaIndex (0, 4, 5), false, ((mkRat (68739) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [69, 23, 64, 9, 3, 63], ⟨areaIndex (2, 4, 6), true, ((mkRat (111693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [69, 23, 64, 9, 5, 66], ⟨areaIndex (3, 4, 6), true, ((mkRat (70963) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [69, 23, 64, 9, 61, 22, 67], ⟨areaIndex (3, 6, 9), true, ((mkRat (125839) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [26, 70, 9], ⟨areaIndex (0, 2, 6), false, ((mkRat (795307) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [67, 6, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (7697) 25000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [70, 13, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (297693) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [75, 6, 14, 2, 12, 5, 24], ⟨areaIndex (2, 4, 5), true, ((mkRat (131571) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [65, 13, 23, 0, 9, 12, 30], ⟨areaIndex (0, 5, 6), true, ((mkRat (8979) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [23, 9, 77], ⟨areaIndex (0, 4, 5), true, ((mkRat (5151) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [73, 20, 77, 68, 5, 32, 71], ⟨areaIndex (3, 4, 5), true, ((mkRat (105503) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [73, 20, 77, 68, 74, 18, 72], ⟨areaIndex (3, 5, 9), true, ((mkRat (122091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [27, 79, 78, 6, 2, 3], ⟨areaIndex (0, 2, 5), true, ((mkRat (96031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [27, 79, 78, 6, 27], ⟨areaIndex (0, 4, 5), false, ((mkRat (137469) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [27, 79, 78, 6, 25, 31], ⟨areaIndex (1, 4, 5), false, ((mkRat (93101) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [82, 23, 77, 9, 3, 76], ⟨areaIndex (2, 4, 6), true, ((mkRat (55851) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [82, 23, 77, 9, 5, 79], ⟨areaIndex (3, 4, 6), true, ((mkRat (141941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [82, 23, 77, 9, 74, 22, 80], ⟨areaIndex (3, 6, 9), true, ((mkRat (12601) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [83, 23, 16, 15, 1, 5, 6], ⟨areaIndex (0, 3, 6), true, ((mkRat (361919) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [26, 84, 9], ⟨areaIndex (0, 2, 6), false, ((mkRat (397649) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [80, 6, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (308091) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [84, 13, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (148851) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [90, 6, 14, 2, 12, 5, 24], ⟨areaIndex (2, 4, 5), true, ((mkRat (32893) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [78, 13, 23, 0, 9, 12, 30], ⟨areaIndex (0, 5, 6), true, ((mkRat (143691) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [23, 9, 92], ⟨areaIndex (0, 4, 5), true, ((mkRat (329691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [88, 20, 92, 81, 5, 32, 85], ⟨areaIndex (3, 4, 5), true, ((mkRat (211009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [88, 20, 92, 81, 89, 18, 86], ⟨areaIndex (3, 5, 9), true, ((mkRat (61069) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [27, 94, 93, 6, 2, 3], ⟨areaIndex (0, 2, 5), true, ((mkRat (96033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [27, 94, 93, 6, 27], ⟨areaIndex (0, 4, 5), false, ((mkRat (343671) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [97, 23, 92, 9, 3, 91], ⟨areaIndex (2, 4, 6), true, ((mkRat (111703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [97, 23, 92, 9, 89, 22, 95], ⟨areaIndex (3, 6, 9), true, ((mkRat (25209) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [26, 98, 9], ⟨areaIndex (0, 2, 6), false, ((mkRat (795297) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [95, 6, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (154069) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [93, 13, 23, 0, 9, 12, 30], ⟨areaIndex (0, 5, 6), true, ((mkRat (28739) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [23, 9, 102], ⟨areaIndex (0, 4, 5), true, ((mkRat (65939) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [100, 20, 102, 96, 101, 18, 99], ⟨areaIndex (3, 5, 9), true, ((mkRat (122147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [27, 94, 103, 6, 2, 3], ⟨areaIndex (0, 2, 5), true, ((mkRat (48017) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [97, 23, 102, 9, 101, 22, 104], ⟨areaIndex (3, 6, 9), true, ((mkRat (31513) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [104, 6, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (308147) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [103, 13, 23, 0, 9, 12, 30], ⟨areaIndex (0, 5, 6), true, ((mkRat (8981) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [20, 105, 108], ⟨areaIndex (0, 2, 6), true, ((mkRat (33273) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [23, 9, 108], ⟨areaIndex (0, 4, 5), true, ((mkRat (10303) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [100, 20, 108, 105, 107, 18, 106], ⟨areaIndex (3, 5, 9), true, ((mkRat (122149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [97, 23, 108, 9, 107, 22, 111], ⟨areaIndex (3, 6, 9), true, ((mkRat (63027) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [111, 6, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (308149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [100, 20, 108, 105, 113, 18, 112], ⟨areaIndex (3, 5, 9), true, ((mkRat (2443) 20000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [114, 6, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (6163) 20000))⟩⟩]⟩,
   ⟨[⟨.endpoint 12 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 14 (1, 4, 5) false, [((mkRat (-279) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 109 (0, 2, 6) true, [((mkRat (-33273) 100000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 110 (0, 4, 5) false, [((mkRat (-10303) 31250), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 9 (0, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 87 (0, 3, 6) true, [((mkRat (-361919) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 115 (0, 3, 9) true, [((mkRat (-6163) 20000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 98 (2, 4, 6) true, [((mkRat (-111703) 1000000), []), (1, [1]), (-1, [1, 7]), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.relation (.quad (1, 5, 9, 4) [6] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 13]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.endpoint 6 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩],
    [⟨0, 4, false, ((mkRat (98377) 125000))⟩,
    ⟨1, 5, false, ((mkRat (299571) 500000))⟩,
    ⟨2, 7, true, ((mkRat (33273) 100000))⟩,
    ⟨3, 4, true, ((mkRat (170427) 500000))⟩,
    ⟨4, 6, true, ((mkRat (123943) 1000000))⟩,
    ⟨5, 7, true, ((mkRat (74689) 200000))⟩,
    ⟨6, 13, true, ((mkRat (341799) 1000000))⟩,
    ⟨7, 6, false, ((mkRat (133027) 200000))⟩,
    ⟨8, 12, true, ((mkRat (45229) 125000))⟩,
    ⟨0, 5, false, ((mkRat (283073) 500000))⟩,
    ⟨9, 5, true, ((mkRat (124699) 1000000))⟩,
    ⟨3, 4, true, ((mkRat (341293) 1000000))⟩,
    ⟨4, 6, true, ((mkRat (12773) 100000))⟩,
    ⟨5, 7, true, ((mkRat (373797) 1000000))⟩,
    ⟨7, 6, false, ((mkRat (166231) 250000))⟩,
    ⟨8, 12, true, ((mkRat (181891) 500000))⟩,
    ⟨0, 4, false, ((mkRat (782301) 1000000))⟩,
    ⟨0, 5, false, ((mkRat (565707) 1000000))⟩,
    ⟨9, 5, true, ((mkRat (6237) 50000))⟩,
    ⟨4, 6, true, ((mkRat (127763) 1000000))⟩,
    ⟨6, 13, true, ((mkRat (341981) 1000000))⟩,
    ⟨8, 12, true, ((mkRat (91203) 250000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (782301) 1000000)), ((mkRat (6237) 50000), (mkRat (565707) 1000000)), ((mkRat (127763) 1000000), (mkRat (166231) 250000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (91203) 250000), (mkRat (441077) 500000)), ((mkRat (341981) 1000000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rpmmpmmppStage0Input : Box := [((mkRat (170789) 500000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rpmmpmmppStage0Facts0 : List SFact := (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmmpmmppStage0SignData1 : List SignStep := (bittt_node_rpmmpmmppStage0.signs.drop 0).take 8
def bittt_node_rpmmpmmppStage0Facts1 : List SFact := bittt_node_rpmmpmmppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppStage0Facts0
theorem bittt_node_rpmmpmmppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmmppStage0Input bittt_node_rpmmpmmppStage0Facts0 bittt_node_rpmmpmmppStage0SignData1 = some bittt_node_rpmmpmmppStage0Facts1 := by
  decide +kernel

def bittt_node_rpmmpmmppStage0SignData2 : List SignStep := (bittt_node_rpmmpmmppStage0.signs.drop 8).take 8
def bittt_node_rpmmpmmppStage0Facts2 : List SFact := bittt_node_rpmmpmmppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppStage0Facts1
theorem bittt_node_rpmmpmmppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmmppStage0Input bittt_node_rpmmpmmppStage0Facts1 bittt_node_rpmmpmmppStage0SignData2 = some bittt_node_rpmmpmmppStage0Facts2 := by
  decide +kernel

def bittt_node_rpmmpmmppStage0SignData3 : List SignStep := (bittt_node_rpmmpmmppStage0.signs.drop 16).take 8
def bittt_node_rpmmpmmppStage0Facts3 : List SFact := bittt_node_rpmmpmmppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppStage0Facts2
theorem bittt_node_rpmmpmmppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmmppStage0Input bittt_node_rpmmpmmppStage0Facts2 bittt_node_rpmmpmmppStage0SignData3 = some bittt_node_rpmmpmmppStage0Facts3 := by
  decide +kernel

def bittt_node_rpmmpmmppStage0SignData4 : List SignStep := (bittt_node_rpmmpmmppStage0.signs.drop 24).take 8
def bittt_node_rpmmpmmppStage0Facts4 : List SFact := bittt_node_rpmmpmmppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppStage0Facts3
theorem bittt_node_rpmmpmmppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmmppStage0Input bittt_node_rpmmpmmppStage0Facts3 bittt_node_rpmmpmmppStage0SignData4 = some bittt_node_rpmmpmmppStage0Facts4 := by
  decide +kernel

def bittt_node_rpmmpmmppStage0SignData5 : List SignStep := (bittt_node_rpmmpmmppStage0.signs.drop 32).take 1
def bittt_node_rpmmpmmppStage0Facts5 : List SFact := bittt_node_rpmmpmmppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppStage0Facts4
theorem bittt_node_rpmmpmmppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmmppStage0Input bittt_node_rpmmpmmppStage0Facts4 bittt_node_rpmmpmmppStage0SignData5 = some bittt_node_rpmmpmmppStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmmpmmppStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmmppStage0Input bittt_node_rpmmpmmppStage0Facts0 bittt_node_rpmmpmmppStage0.signs = some bittt_node_rpmmpmmppStage0Facts5 := by
  let chunks := bittt_node_rpmmpmmppStage0SignData1 ++ (bittt_node_rpmmpmmppStage0SignData2 ++ (bittt_node_rpmmpmmppStage0SignData3 ++ (bittt_node_rpmmpmmppStage0SignData4 ++ (bittt_node_rpmmpmmppStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmmpmmppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmppStage0Input bittt_node_rpmmpmmppStage0Facts0 steps = some bittt_node_rpmmpmmppStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmmpmmppStage0Signs1_checked (replaySigns_compose bittt_node_rpmmpmmppStage0Signs2_checked (replaySigns_compose bittt_node_rpmmpmmppStage0Signs3_checked (replaySigns_compose bittt_node_rpmmpmmppStage0Signs4_checked (bittt_node_rpmmpmmppStage0Signs5_checked)))))

theorem bittt_node_rpmmpmmppStage0Seeds0_checked :
    (listSlice bittt_node_rpmmpmmppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppStage0Input bittt_node_rpmmpmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppStage0Seeds1_checked :
    (listSlice bittt_node_rpmmpmmppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppStage0Input bittt_node_rpmmpmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppStage0Seeds2_checked :
    (listSlice bittt_node_rpmmpmmppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppStage0Input bittt_node_rpmmpmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppStage0Seeds3_checked :
    (listSlice bittt_node_rpmmpmmppStage0.area.seeds (24,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppStage0Input bittt_node_rpmmpmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppStage0Seeds_checked : bittt_node_rpmmpmmppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppStage0Input bittt_node_rpmmpmmppStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppStage0Seeds0_checked, bittt_node_rpmmpmmppStage0Seeds1_checked, bittt_node_rpmmpmmppStage0Seeds2_checked, bittt_node_rpmmpmmppStage0Seeds3_checked]

def bittt_node_rpmmpmmppStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (279) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨245, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨45, false, ((mkRat (396925227) 500000000))⟩,
    ⟨26, false, ((mkRat (407) 500))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨345, true, ((mkRat (56513) 500000))⟩,
    ⟨346, true, ((mkRat (111419) 1000000))⟩,
    ⟨245, true, ((mkRat (129833) 1000000))⟩,
    ⟨13, true, ((mkRat (347) 500))⟩,
    ⟨359, true, ((mkRat (29287) 250000))⟩,
    ⟨345, true, ((mkRat (49019) 250000))⟩,
    ⟨15, true, ((mkRat (204039) 1000000))⟩,
    ⟨45, false, ((mkRat (28091) 40000))⟩,
    ⟨246, true, ((mkRat (109097) 1000000))⟩,
    ⟨346, true, ((mkRat (68473) 500000))⟩,
    ⟨369, true, ((mkRat (120829) 1000000))⟩,
    ⟨12, true, ((mkRat (390039) 1000000))⟩,
    ⟨26, false, ((mkRat (797903) 1000000))⟩,
    ⟨39, true, ((mkRat (75787) 250000))⟩,
    ⟨124, true, ((mkRat (295097) 1000000))⟩,
    ⟨245, true, ((mkRat (13133) 100000))⟩,
    ⟨134, false, ((mkRat (699773) 1000000))⟩,
    ⟨345, true, ((mkRat (210087) 1000000))⟩,
    ⟨359, true, ((mkRat (120737) 1000000))⟩,
    ⟨45, false, ((mkRat (86033) 125000))⟩,
    ⟨246, true, ((mkRat (697) 6250))⟩,
    ⟨346, true, ((mkRat (141627) 1000000))⟩,
    ⟨369, true, ((mkRat (125143) 1000000))⟩,
    ⟨26, false, ((mkRat (19887) 25000))⟩,
    ⟨39, true, ((mkRat (306737) 1000000))⟩,
    ⟨124, true, ((mkRat (3719) 12500))⟩,
    ⟨245, true, ((mkRat (26311) 200000))⟩,
    ⟨345, true, ((mkRat (210891) 1000000))⟩,
    ⟨359, true, ((mkRat (24349) 200000))⟩,
    ⟨45, false, ((mkRat (34373) 50000))⟩,
    ⟨246, true, ((mkRat (111681) 1000000))⟩,
    ⟨346, true, ((mkRat (70951) 500000))⟩,
    ⟨369, true, ((mkRat (125803) 1000000))⟩,
    ⟨26, false, ((mkRat (795319) 1000000))⟩,
    ⟨39, true, ((mkRat (61549) 200000))⟩,
    ⟨124, true, ((mkRat (297681) 1000000))⟩,
    ⟨245, true, ((mkRat (13157) 100000))⟩,
    ⟨345, true, ((mkRat (10547) 50000))⟩,
    ⟨359, true, ((mkRat (60973) 500000))⟩,
    ⟨45, false, ((mkRat (687411) 1000000))⟩,
    ⟨145, false, ((mkRat (71357) 125000))⟩,
    ⟨246, true, ((mkRat (111691) 1000000))⟩,
    ⟨346, true, ((mkRat (141919) 1000000))⟩,
    ⟨369, true, ((mkRat (125969) 1000000))⟩,
    ⟨36, true, ((mkRat (31229) 100000))⟩,
    ⟨26, false, ((mkRat (795309) 1000000))⟩,
    ⟨39, true, ((mkRat (153973) 500000))⟩,
    ⟨124, true, ((mkRat (297691) 1000000))⟩,
    ⟨16, true, ((mkRat (94401) 1000000))⟩,
    ⟨245, true, ((mkRat (131571) 1000000))⟩,
    ⟨345, true, ((mkRat (3296) 15625))⟩,
    ⟨359, true, ((mkRat (12199) 100000))⟩,
    ⟨45, false, ((mkRat (687407) 1000000))⟩,
    ⟨246, true, ((mkRat (27923) 250000))⟩,
    ⟨369, true, ((mkRat (63001) 500000))⟩,
    ⟨26, false, ((mkRat (198827) 250000))⟩,
    ⟨39, true, ((mkRat (30799) 100000))⟩,
    ⟨359, true, ((mkRat (121999) 1000000))⟩,
    ⟨369, true, ((mkRat (126009) 1000000))⟩,
    ⟨39, true, ((mkRat (307999) 1000000))⟩,
    ⟨359, true, ((mkRat (122001) 1000000))⟩,
    ⟨39, true, ((mkRat (308001) 1000000))⟩]
theorem bittt_node_rpmmpmmppStage0Records_eq : bittt_node_rpmmpmmppStage0Records = bittt_node_rpmmpmmppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmmppStage0Area0_checked :
    bittt_node_rpmmpmmppStage0.area.checkSlice .bittt bittt_node_rpmmpmmppStage0Input bittt_node_rpmmpmmppStage0Facts5 bittt_node_rpmmpmmppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppStage0Area1_checked :
    bittt_node_rpmmpmmppStage0.area.checkSlice .bittt bittt_node_rpmmpmmppStage0Input bittt_node_rpmmpmmppStage0Facts5 bittt_node_rpmmpmmppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppStage0Area2_checked :
    bittt_node_rpmmpmmppStage0.area.checkSlice .bittt bittt_node_rpmmpmmppStage0Input bittt_node_rpmmpmmppStage0Facts5 bittt_node_rpmmpmmppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppStage0Area3_checked :
    bittt_node_rpmmpmmppStage0.area.checkSlice .bittt bittt_node_rpmmpmmppStage0Input bittt_node_rpmmpmmppStage0Facts5 bittt_node_rpmmpmmppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppStage0Area4_checked :
    bittt_node_rpmmpmmppStage0.area.checkSlice .bittt bittt_node_rpmmpmmppStage0Input bittt_node_rpmmpmmppStage0Facts5 bittt_node_rpmmpmmppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppStage0Area5_checked :
    bittt_node_rpmmpmmppStage0.area.checkSlice .bittt bittt_node_rpmmpmmppStage0Input bittt_node_rpmmpmmppStage0Facts5 bittt_node_rpmmpmmppStage0Records (60,4) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppStage0Area_checked :
    bittt_node_rpmmpmmppStage0.area.check .bittt bittt_node_rpmmpmmppStage0Input bittt_node_rpmmpmmppStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmmppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 4)] bittt_node_rpmmpmmppStage0Records_eq (by decide +kernel) bittt_node_rpmmpmmppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppStage0Area0_checked, bittt_node_rpmmpmmppStage0Area1_checked, bittt_node_rpmmpmmppStage0Area2_checked, bittt_node_rpmmpmmppStage0Area3_checked, bittt_node_rpmmpmmppStage0Area4_checked, bittt_node_rpmmpmmppStage0Area5_checked]

theorem bittt_node_rpmmpmmppStage0Factors0_checked :
    (listSlice bittt_node_rpmmpmmppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppStage0Input bittt_node_rpmmpmmppStage0Facts5 bittt_node_rpmmpmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppStage0Factors1_checked :
    (listSlice bittt_node_rpmmpmmppStage0.coordinate.factors (8,7)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppStage0Input bittt_node_rpmmpmmppStage0Facts5 bittt_node_rpmmpmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppStage0Factors_checked : bittt_node_rpmmpmmppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppStage0Input bittt_node_rpmmpmmppStage0Facts5 bittt_node_rpmmpmmppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppStage0Factors0_checked, bittt_node_rpmmpmmppStage0Factors1_checked]

def bittt_node_rpmmpmmppStage0CutData1 : List Cut := (bittt_node_rpmmpmmppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmmpmmppStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (204039) 1000000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (702961) 1000000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmmppStage0Cut1_checked : fastRefineBox (bittt_node_rpmmpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppStage0Input bittt_node_rpmmpmmppStage0CutData1 = some bittt_node_rpmmpmmppStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmmpmmppStage0CutData2 : List Cut := (bittt_node_rpmmpmmppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmmpmmppStage0CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (289413) 1000000), (mkRat (401739) 500000)), ((mkRat (4479) 40000), (mkRat (30583) 50000)), ((mkRat (60121) 500000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmmppStage0Cut2_checked : fastRefineBox (bittt_node_rpmmpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppStage0CutBox1 bittt_node_rpmmpmmppStage0CutData2 = some bittt_node_rpmmpmmppStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmmpmmppStage0CutData3 : List Cut := (bittt_node_rpmmpmmppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmmpmmppStage0CutBox3 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (289413) 1000000), (mkRat (200379) 250000)), ((mkRat (4479) 40000), (mkRat (30583) 50000)), ((mkRat (60121) 500000), (mkRat (21719) 31250)), ((mkRat (20217) 62500), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (355497) 1000000), (mkRat (441077) 500000)), ((mkRat (67429) 200000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmmppStage0Cut3_checked : fastRefineBox (bittt_node_rpmmpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppStage0CutBox2 bittt_node_rpmmpmmppStage0CutData3 = some bittt_node_rpmmpmmppStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmmpmmppStage0CutData4 : List Cut := (bittt_node_rpmmpmmppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmmpmmppStage0CutBox4 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (36269) 125000), (mkRat (31801) 40000)), ((mkRat (23983) 200000), (mkRat (37827) 62500)), ((mkRat (61541) 500000), (mkRat (21719) 31250)), ((mkRat (20217) 62500), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (355497) 1000000), (mkRat (441077) 500000)), ((mkRat (67429) 200000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmmppStage0Cut4_checked : fastRefineBox (bittt_node_rpmmpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppStage0CutBox3 bittt_node_rpmmpmmppStage0CutData4 = some bittt_node_rpmmpmmppStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmmpmmppStage0CutData5 : List Cut := (bittt_node_rpmmpmmppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmmpmmppStage0CutBox5 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (36269) 125000), (mkRat (157417) 200000)), ((mkRat (23983) 200000), (mkRat (37827) 62500)), ((mkRat (61541) 500000), (mkRat (694851) 1000000)), ((mkRat (40467) 125000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (90023) 250000), (mkRat (441077) 500000)), ((mkRat (170531) 500000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmmppStage0Cut5_checked : fastRefineBox (bittt_node_rpmmpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppStage0CutBox4 bittt_node_rpmmpmmppStage0CutData5 = some bittt_node_rpmmpmmppStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmmpmmppStage0CutData6 : List Cut := (bittt_node_rpmmpmmppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmmpmmppStage0CutBox6 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (36269) 125000), (mkRat (157417) 200000)), ((mkRat (7499) 62500), (mkRat (299597) 500000)), ((mkRat (123107) 1000000), (mkRat (694851) 1000000)), ((mkRat (40467) 125000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (180909) 500000), (mkRat (441077) 500000)), ((mkRat (341489) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmmppStage0Cut6_checked : fastRefineBox (bittt_node_rpmmpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppStage0CutBox5 bittt_node_rpmmpmmppStage0CutData6 = some bittt_node_rpmmpmmppStage0CutBox6 := by
  decide +kernel

theorem bittt_node_rpmmpmmppStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppStage0Input bittt_node_rpmmpmmppStage0.coordinate.updates = some bittt_node_rpmmpmmppStage0.coordinate.final := by
  let chunks := bittt_node_rpmmpmmppStage0CutData1 ++ (bittt_node_rpmmpmmppStage0CutData2 ++ (bittt_node_rpmmpmmppStage0CutData3 ++ (bittt_node_rpmmpmmppStage0CutData4 ++ (bittt_node_rpmmpmmppStage0CutData5 ++ (bittt_node_rpmmpmmppStage0CutData6)))))
  have hUpdates : chunks = bittt_node_rpmmpmmppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmmpmmppStage0CutBox6 = bittt_node_rpmmpmmppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmmpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppStage0Input updates = some bittt_node_rpmmpmmppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmmpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmmpmmppStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmmpmmppStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmmpmmppStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmmpmmppStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmmpmmppStage0Cut5_checked (bittt_node_rpmmpmmppStage0Cut6_checked)))))))

theorem bittt_node_rpmmpmmppStage0Coordinate_checked :
    bittt_node_rpmmpmmppStage0.coordinate.check .bittt bittt_node_rpmmpmmppStage0Input bittt_node_rpmmpmmppStage0Facts5 bittt_node_rpmmpmmppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmmppStage0Factors_checked bittt_node_rpmmpmmppStage0Cuts_checked

theorem bittt_node_rpmmpmmppStage0_checked : bittt_node_rpmmpmmppStage0.check .bittt bittt_node_rpmmpmmppStage0Input (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmmppStage0Signs_checked bittt_node_rpmmpmmppStage0Area_checked (bittt_node_rpmmpmmppStage0Records_eq ▸ bittt_node_rpmmpmmppStage0Coordinate_checked)

def bittt_node_rpmmpmmppStage1Input : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (36269) 125000), (mkRat (157417) 200000)), ((mkRat (7499) 62500), (mkRat (299597) 500000)), ((mkRat (123107) 1000000), (mkRat (694851) 1000000)), ((mkRat (40467) 125000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (180909) 500000), (mkRat (441077) 500000)), ((mkRat (341489) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rpmmpmmppStage1Facts0 : List SFact := (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmmpmmppStage1SignData1 : List SignStep := (bittt_node_rpmmpmmppStage1.signs.drop 0).take 8
def bittt_node_rpmmpmmppStage1Facts1 : List SFact := bittt_node_rpmmpmmppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppStage1Facts0
theorem bittt_node_rpmmpmmppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmmppStage1Input bittt_node_rpmmpmmppStage1Facts0 bittt_node_rpmmpmmppStage1SignData1 = some bittt_node_rpmmpmmppStage1Facts1 := by
  decide +kernel

def bittt_node_rpmmpmmppStage1SignData2 : List SignStep := (bittt_node_rpmmpmmppStage1.signs.drop 8).take 8
def bittt_node_rpmmpmmppStage1Facts2 : List SFact := bittt_node_rpmmpmmppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppStage1Facts1
theorem bittt_node_rpmmpmmppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmmppStage1Input bittt_node_rpmmpmmppStage1Facts1 bittt_node_rpmmpmmppStage1SignData2 = some bittt_node_rpmmpmmppStage1Facts2 := by
  decide +kernel

def bittt_node_rpmmpmmppStage1SignData3 : List SignStep := (bittt_node_rpmmpmmppStage1.signs.drop 16).take 8
def bittt_node_rpmmpmmppStage1Facts3 : List SFact := bittt_node_rpmmpmmppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppStage1Facts2
theorem bittt_node_rpmmpmmppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmmppStage1Input bittt_node_rpmmpmmppStage1Facts2 bittt_node_rpmmpmmppStage1SignData3 = some bittt_node_rpmmpmmppStage1Facts3 := by
  decide +kernel

def bittt_node_rpmmpmmppStage1SignData4 : List SignStep := (bittt_node_rpmmpmmppStage1.signs.drop 24).take 8
def bittt_node_rpmmpmmppStage1Facts4 : List SFact := bittt_node_rpmmpmmppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppStage1Facts3
theorem bittt_node_rpmmpmmppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmmppStage1Input bittt_node_rpmmpmmppStage1Facts3 bittt_node_rpmmpmmppStage1SignData4 = some bittt_node_rpmmpmmppStage1Facts4 := by
  decide +kernel

def bittt_node_rpmmpmmppStage1SignData5 : List SignStep := (bittt_node_rpmmpmmppStage1.signs.drop 32).take 1
def bittt_node_rpmmpmmppStage1Facts5 : List SFact := bittt_node_rpmmpmmppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppStage1Facts4
theorem bittt_node_rpmmpmmppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmmppStage1Input bittt_node_rpmmpmmppStage1Facts4 bittt_node_rpmmpmmppStage1SignData5 = some bittt_node_rpmmpmmppStage1Facts5 := by
  decide +kernel

theorem bittt_node_rpmmpmmppStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmmppStage1Input bittt_node_rpmmpmmppStage1Facts0 bittt_node_rpmmpmmppStage1.signs = some bittt_node_rpmmpmmppStage1Facts5 := by
  let chunks := bittt_node_rpmmpmmppStage1SignData1 ++ (bittt_node_rpmmpmmppStage1SignData2 ++ (bittt_node_rpmmpmmppStage1SignData3 ++ (bittt_node_rpmmpmmppStage1SignData4 ++ (bittt_node_rpmmpmmppStage1SignData5))))
  have hSteps : chunks = bittt_node_rpmmpmmppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmppStage1Input bittt_node_rpmmpmmppStage1Facts0 steps = some bittt_node_rpmmpmmppStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rpmmpmmppStage1Signs1_checked (replaySigns_compose bittt_node_rpmmpmmppStage1Signs2_checked (replaySigns_compose bittt_node_rpmmpmmppStage1Signs3_checked (replaySigns_compose bittt_node_rpmmpmmppStage1Signs4_checked (bittt_node_rpmmpmmppStage1Signs5_checked)))))

theorem bittt_node_rpmmpmmppStage1Seeds0_checked :
    (listSlice bittt_node_rpmmpmmppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppStage1Input bittt_node_rpmmpmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppStage1Seeds1_checked :
    (listSlice bittt_node_rpmmpmmppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppStage1Input bittt_node_rpmmpmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppStage1Seeds2_checked :
    (listSlice bittt_node_rpmmpmmppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppStage1Input bittt_node_rpmmpmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppStage1Seeds3_checked :
    (listSlice bittt_node_rpmmpmmppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppStage1Input bittt_node_rpmmpmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppStage1Seeds_checked : bittt_node_rpmmpmmppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppStage1Input bittt_node_rpmmpmmppStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppStage1Seeds0_checked, bittt_node_rpmmpmmppStage1Seeds1_checked, bittt_node_rpmmpmmppStage1Seeds2_checked, bittt_node_rpmmpmmppStage1Seeds3_checked]

def bittt_node_rpmmpmmppStage1Records : Array Endpoint := #[⟨12, true, ((mkRat (120409) 250000))⟩,
    ⟨13, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (279) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨245, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨45, false, ((mkRat (96990811) 125000000))⟩,
    ⟨124, false, ((mkRat (66356153) 113375000))⟩,
    ⟨134, false, ((mkRat (124226149) 226750000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨345, true, ((mkRat (56513) 500000))⟩,
    ⟨246, true, ((mkRat (94327) 1000000))⟩,
    ⟨346, true, ((mkRat (113993) 1000000))⟩,
    ⟨245, true, ((mkRat (129833) 1000000))⟩,
    ⟨56, true, ((mkRat (135641) 1000000))⟩,
    ⟨26, false, ((mkRat (812673) 1000000))⟩,
    ⟨45, true, ((mkRat (321641) 1000000))⟩,
    ⟨359, true, ((mkRat (29287) 250000))⟩,
    ⟨345, true, ((mkRat (198817) 1000000))⟩,
    ⟨25, true, ((mkRat (47639) 500000))⟩,
    ⟨45, false, ((mkRat (349767) 500000))⟩,
    ⟨246, true, ((mkRat (4381) 40000))⟩,
    ⟨346, true, ((mkRat (137847) 1000000))⟩,
    ⟨369, true, ((mkRat (60469) 500000))⟩,
    ⟨26, false, ((mkRat (31899) 40000))⟩,
    ⟨39, true, ((mkRat (75787) 250000))⟩,
    ⟨124, true, ((mkRat (11821) 40000))⟩,
    ⟨245, true, ((mkRat (13137) 100000))⟩,
    ⟨56, true, ((mkRat (8901) 62500))⟩,
    ⟨45, true, ((mkRat (10263) 31250))⟩,
    ⟨345, true, ((mkRat (6571) 31250))⟩,
    ⟨359, true, ((mkRat (30211) 250000))⟩,
    ⟨25, true, ((mkRat (47957) 500000))⟩,
    ⟨45, false, ((mkRat (688079) 1000000))⟩,
    ⟨246, true, ((mkRat (27889) 250000))⟩,
    ⟨346, true, ((mkRat (141691) 1000000))⟩,
    ⟨369, true, ((mkRat (62583) 500000))⟩,
    ⟨26, false, ((mkRat (198861) 250000))⟩,
    ⟨39, true, ((mkRat (76711) 250000))⟩,
    ⟨124, true, ((mkRat (74389) 250000))⟩,
    ⟨245, true, ((mkRat (131559) 1000000))⟩,
    ⟨56, true, ((mkRat (143493) 1000000))⟩,
    ⟨45, true, ((mkRat (329493) 1000000))⟩,
    ⟨345, true, ((mkRat (210961) 1000000))⟩,
    ⟨359, true, ((mkRat (3047) 25000))⟩,
    ⟨25, true, ((mkRat (19203) 200000))⟩,
    ⟨45, false, ((mkRat (68739) 100000))⟩,
    ⟨246, true, ((mkRat (111693) 1000000))⟩,
    ⟨346, true, ((mkRat (70963) 500000))⟩,
    ⟨369, true, ((mkRat (125839) 1000000))⟩,
    ⟨26, false, ((mkRat (795307) 1000000))⟩,
    ⟨39, true, ((mkRat (7697) 25000))⟩,
    ⟨124, true, ((mkRat (297693) 1000000))⟩,
    ⟨245, true, ((mkRat (131571) 1000000))⟩,
    ⟨56, true, ((mkRat (8979) 62500))⟩,
    ⟨45, true, ((mkRat (5151) 15625))⟩,
    ⟨345, true, ((mkRat (105503) 500000))⟩,
    ⟨359, true, ((mkRat (122091) 1000000))⟩,
    ⟨25, true, ((mkRat (96031) 1000000))⟩,
    ⟨45, false, ((mkRat (137469) 200000))⟩,
    ⟨145, false, ((mkRat (93101) 200000))⟩,
    ⟨246, true, ((mkRat (55851) 500000))⟩,
    ⟨346, true, ((mkRat (141941) 1000000))⟩,
    ⟨369, true, ((mkRat (12601) 100000))⟩,
    ⟨36, true, ((mkRat (361919) 1000000))⟩,
    ⟨26, false, ((mkRat (397649) 500000))⟩,
    ⟨39, true, ((mkRat (308091) 1000000))⟩,
    ⟨124, true, ((mkRat (148851) 500000))⟩,
    ⟨245, true, ((mkRat (32893) 250000))⟩,
    ⟨56, true, ((mkRat (143691) 1000000))⟩,
    ⟨45, true, ((mkRat (329691) 1000000))⟩,
    ⟨345, true, ((mkRat (211009) 1000000))⟩,
    ⟨359, true, ((mkRat (61069) 500000))⟩,
    ⟨25, true, ((mkRat (96033) 1000000))⟩,
    ⟨45, false, ((mkRat (343671) 500000))⟩,
    ⟨246, true, ((mkRat (111703) 1000000))⟩,
    ⟨369, true, ((mkRat (25209) 200000))⟩,
    ⟨26, false, ((mkRat (795297) 1000000))⟩,
    ⟨39, true, ((mkRat (154069) 500000))⟩,
    ⟨56, true, ((mkRat (28739) 200000))⟩,
    ⟨45, true, ((mkRat (65939) 200000))⟩,
    ⟨359, true, ((mkRat (122147) 1000000))⟩,
    ⟨25, true, ((mkRat (48017) 500000))⟩,
    ⟨369, true, ((mkRat (31513) 250000))⟩,
    ⟨39, true, ((mkRat (308147) 1000000))⟩,
    ⟨56, true, ((mkRat (8981) 62500))⟩,
    ⟨26, true, ((mkRat (33273) 100000))⟩,
    ⟨45, true, ((mkRat (10303) 31250))⟩,
    ⟨359, true, ((mkRat (122149) 1000000))⟩,
    ⟨369, true, ((mkRat (63027) 500000))⟩,
    ⟨39, true, ((mkRat (308149) 1000000))⟩,
    ⟨359, true, ((mkRat (2443) 20000))⟩,
    ⟨39, true, ((mkRat (6163) 20000))⟩]
theorem bittt_node_rpmmpmmppStage1Records_eq : bittt_node_rpmmpmmppStage1Records = bittt_node_rpmmpmmppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmmppStage1Area0_checked :
    bittt_node_rpmmpmmppStage1.area.checkSlice .bittt bittt_node_rpmmpmmppStage1Input bittt_node_rpmmpmmppStage1Facts5 bittt_node_rpmmpmmppStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppStage1Area1_checked :
    bittt_node_rpmmpmmppStage1.area.checkSlice .bittt bittt_node_rpmmpmmppStage1Input bittt_node_rpmmpmmppStage1Facts5 bittt_node_rpmmpmmppStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppStage1Area2_checked :
    bittt_node_rpmmpmmppStage1.area.checkSlice .bittt bittt_node_rpmmpmmppStage1Input bittt_node_rpmmpmmppStage1Facts5 bittt_node_rpmmpmmppStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppStage1Area3_checked :
    bittt_node_rpmmpmmppStage1.area.checkSlice .bittt bittt_node_rpmmpmmppStage1Input bittt_node_rpmmpmmppStage1Facts5 bittt_node_rpmmpmmppStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppStage1Area4_checked :
    bittt_node_rpmmpmmppStage1.area.checkSlice .bittt bittt_node_rpmmpmmppStage1Input bittt_node_rpmmpmmppStage1Facts5 bittt_node_rpmmpmmppStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppStage1Area5_checked :
    bittt_node_rpmmpmmppStage1.area.checkSlice .bittt bittt_node_rpmmpmmppStage1Input bittt_node_rpmmpmmppStage1Facts5 bittt_node_rpmmpmmppStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppStage1Area6_checked :
    bittt_node_rpmmpmmppStage1.area.checkSlice .bittt bittt_node_rpmmpmmppStage1Input bittt_node_rpmmpmmppStage1Facts5 bittt_node_rpmmpmmppStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppStage1Area_checked :
    bittt_node_rpmmpmmppStage1.area.check .bittt bittt_node_rpmmpmmppStage1Input bittt_node_rpmmpmmppStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmmppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12)] bittt_node_rpmmpmmppStage1Records_eq (by decide +kernel) bittt_node_rpmmpmmppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppStage1Area0_checked, bittt_node_rpmmpmmppStage1Area1_checked, bittt_node_rpmmpmmppStage1Area2_checked, bittt_node_rpmmpmmppStage1Area3_checked, bittt_node_rpmmpmmppStage1Area4_checked, bittt_node_rpmmpmmppStage1Area5_checked, bittt_node_rpmmpmmppStage1Area6_checked]

theorem bittt_node_rpmmpmmppStage1Factors0_checked :
    (listSlice bittt_node_rpmmpmmppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppStage1Input bittt_node_rpmmpmmppStage1Facts5 bittt_node_rpmmpmmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppStage1Factors1_checked :
    (listSlice bittt_node_rpmmpmmppStage1.coordinate.factors (8,2)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppStage1Input bittt_node_rpmmpmmppStage1Facts5 bittt_node_rpmmpmmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppStage1Factors_checked : bittt_node_rpmmpmmppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppStage1Input bittt_node_rpmmpmmppStage1Facts5 bittt_node_rpmmpmmppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppStage1Factors0_checked, bittt_node_rpmmpmmppStage1Factors1_checked]

def bittt_node_rpmmpmmppStage1CutData1 : List Cut := (bittt_node_rpmmpmmppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmmpmmppStage1CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (170427) 500000), (mkRat (98377) 125000)), ((mkRat (7499) 62500), (mkRat (299571) 500000)), ((mkRat (123943) 1000000), (mkRat (694851) 1000000)), ((mkRat (33273) 100000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (180909) 500000), (mkRat (441077) 500000)), ((mkRat (341489) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmmppStage1Cut1_checked : fastRefineBox (bittt_node_rpmmpmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppStage1Input bittt_node_rpmmpmmppStage1CutData1 = some bittt_node_rpmmpmmppStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmmpmmppStage1CutData2 : List Cut := (bittt_node_rpmmpmmppStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmmpmmppStage1CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (170427) 500000), (mkRat (98377) 125000)), ((mkRat (7499) 62500), (mkRat (283073) 500000)), ((mkRat (123943) 1000000), (mkRat (133027) 200000)), ((mkRat (74689) 200000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (45229) 125000), (mkRat (441077) 500000)), ((mkRat (341799) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmmppStage1Cut2_checked : fastRefineBox (bittt_node_rpmmpmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppStage1CutBox1 bittt_node_rpmmpmmppStage1CutData2 = some bittt_node_rpmmpmmppStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmmpmmppStage1CutData3 : List Cut := (bittt_node_rpmmpmmppStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmmpmmppStage1CutBox3 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (98377) 125000)), ((mkRat (124699) 1000000), (mkRat (283073) 500000)), ((mkRat (12773) 100000), (mkRat (166231) 250000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (45229) 125000), (mkRat (441077) 500000)), ((mkRat (341799) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmmppStage1Cut3_checked : fastRefineBox (bittt_node_rpmmpmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppStage1CutBox2 bittt_node_rpmmpmmppStage1CutData3 = some bittt_node_rpmmpmmppStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmmpmmppStage1CutData4 : List Cut := (bittt_node_rpmmpmmppStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmmpmmppStage1CutBox4 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (782301) 1000000)), ((mkRat (6237) 50000), (mkRat (565707) 1000000)), ((mkRat (127763) 1000000), (mkRat (166231) 250000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (181891) 500000), (mkRat (441077) 500000)), ((mkRat (341799) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmmppStage1Cut4_checked : fastRefineBox (bittt_node_rpmmpmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppStage1CutBox3 bittt_node_rpmmpmmppStage1CutData4 = some bittt_node_rpmmpmmppStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmmpmmppStage1CutData5 : List Cut := (bittt_node_rpmmpmmppStage1.coordinate.updates.drop 20).take 2
def bittt_node_rpmmpmmppStage1CutBox5 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (782301) 1000000)), ((mkRat (6237) 50000), (mkRat (565707) 1000000)), ((mkRat (127763) 1000000), (mkRat (166231) 250000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (91203) 250000), (mkRat (441077) 500000)), ((mkRat (341981) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmmppStage1Cut5_checked : fastRefineBox (bittt_node_rpmmpmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppStage1CutBox4 bittt_node_rpmmpmmppStage1CutData5 = some bittt_node_rpmmpmmppStage1CutBox5 := by
  decide +kernel

theorem bittt_node_rpmmpmmppStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppStage1Input bittt_node_rpmmpmmppStage1.coordinate.updates = some bittt_node_rpmmpmmppStage1.coordinate.final := by
  let chunks := bittt_node_rpmmpmmppStage1CutData1 ++ (bittt_node_rpmmpmmppStage1CutData2 ++ (bittt_node_rpmmpmmppStage1CutData3 ++ (bittt_node_rpmmpmmppStage1CutData4 ++ (bittt_node_rpmmpmmppStage1CutData5))))
  have hUpdates : chunks = bittt_node_rpmmpmmppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmmpmmppStage1CutBox5 = bittt_node_rpmmpmmppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmmpmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppStage1Input updates = some bittt_node_rpmmpmmppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmmpmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmmpmmppStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmmpmmppStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmmpmmppStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmmpmmppStage1Cut4_checked (bittt_node_rpmmpmmppStage1Cut5_checked))))))

theorem bittt_node_rpmmpmmppStage1Coordinate_checked :
    bittt_node_rpmmpmmppStage1.coordinate.check .bittt bittt_node_rpmmpmmppStage1Input bittt_node_rpmmpmmppStage1Facts5 bittt_node_rpmmpmmppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmmppStage1Factors_checked bittt_node_rpmmpmmppStage1Cuts_checked

theorem bittt_node_rpmmpmmppStage1_checked : bittt_node_rpmmpmmppStage1.check .bittt bittt_node_rpmmpmmppStage1Input (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmmppStage1Signs_checked bittt_node_rpmmpmmppStage1Area_checked (bittt_node_rpmmpmmppStage1Records_eq ▸ bittt_node_rpmmpmmppStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
