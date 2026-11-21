module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppppmmp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmpStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-7634350899) 113375000000)),
    .box (0, 4, 6) false ((mkRat (2714052879) 56687500000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 1, 5), [], 8, ((1, 5, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 5, 7), [], 0, ((0, 3, 5), true)⟩ 0 2 true,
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
    .plucker ⟨0, 1, 5, 6, 8⟩ ((0, 6, 8), true),
    .plucker ⟨3, 0, 2, 5, 6⟩ ((0, 3, 6), true),
    .plucker ⟨6, 0, 1, 4, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 1, 4, 5, 7⟩ ((1, 6, 7), true),
    .plucker ⟨6, 1, 4, 5, 9⟩ ((1, 6, 9), true)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [5], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (418887898889) 500000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (356288537833) 453500000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 7, 8) true .box, ((mkRat (11825424497) 25000000000)))], #[⟨.relation (.fan (0, 3, 4) 6), [37, 18, 5], ⟨areaIndex (0, 4, 6), false, ((mkRat (805351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 8, 5, 7, 45], ⟨areaIndex (0, 3, 5), true, ((mkRat (26879) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [16, 4, 19, 2, 38], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [18, 46, 22, 4, 42], ⟨areaIndex (0, 3, 6), true, ((mkRat (111931) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [20, 48, 18, 6, 37], ⟨areaIndex (3, 6, 8), true, ((mkRat (48303) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [20, 0, 14, 4, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (125763) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [9, 20, 12, 17, 10, 19, 37], ⟨areaIndex (5, 7, 8), true, ((mkRat (65433) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [18, 37, 48], ⟨areaIndex (0, 4, 6), false, ((mkRat (39321) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [20, 4, 39], ⟨areaIndex (0, 4, 8), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [9, 10, 51], ⟨areaIndex (0, 7, 8), true, ((mkRat (158433) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [22, 49, 33], ⟨areaIndex (3, 5, 8), true, ((mkRat (141303) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [37, 17, 7, 46, 54, 26, 30], ⟨areaIndex (5, 7, 8), true, ((mkRat (156003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [39, 55, 10, 46, 4, 53], ⟨areaIndex (0, 4, 5), true, ((mkRat (24547) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 1, 4, true⟩, [39, 55, 10, 46, 0, 50, 14], ⟨areaIndex (1, 4, 5), true, ((mkRat (24041) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [52, 29, 8, 57, 4, 48], ⟨areaIndex (0, 3, 5), true, ((mkRat (113081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 4, true⟩, [41, 56, 10, 9, 37, 19, 20], ⟨areaIndex (3, 4, 5), false, ((mkRat (709313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 7, true⟩, [41, 56, 10, 9, 38, 44], ⟨areaIndex (3, 5, 7), false, ((mkRat (347581) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [60, 29, 22, 18, 4, 59], ⟨areaIndex (0, 3, 6), true, ((mkRat (62353) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 5, false⟩, [43, 31, 27, 21, 60, 61], ⟨areaIndex (3, 5, 9), false, ((mkRat (307657) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [37, 18, 62], ⟨areaIndex (0, 4, 6), false, ((mkRat (154729) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [9, 10, 56], ⟨areaIndex (0, 7, 8), true, ((mkRat (342003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 8, 62, 57, 64], ⟨areaIndex (0, 3, 5), true, ((mkRat (11657) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 10, 66, 53, 39], ⟨areaIndex (0, 4, 5), true, ((mkRat (99639) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [18, 66, 22, 4, 60], ⟨areaIndex (0, 3, 6), true, ((mkRat (125163) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [2, 58, 47, 1, 4, 13, 36], ⟨areaIndex (1, 3, 5), true, ((mkRat (49289) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [18, 37, 68], ⟨areaIndex (0, 4, 6), false, ((mkRat (193297) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [35, 69, 66, 1, 53, 14, 20], ⟨areaIndex (4, 5, 8), true, ((mkRat (58171) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [37, 17, 67, 66, 65, 26, 30], ⟨areaIndex (5, 7, 8), true, ((mkRat (163077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [70, 29, 8, 67, 4, 68], ⟨areaIndex (0, 3, 5), true, ((mkRat (29233) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [70, 29, 8, 67, 2, 47, 15], ⟨areaIndex (2, 3, 5), true, ((mkRat (4847) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [60, 29, 22, 18, 4, 73], ⟨areaIndex (0, 3, 6), true, ((mkRat (125211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 4, 8, true⟩, [63, 34, 25, 22, 20, 71, 32], ⟨areaIndex (4, 6, 8), true, ((mkRat (779) 6250))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [37, 18, 75], ⟨areaIndex (0, 4, 6), false, ((mkRat (38657) 50000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [9, 10, 72], ⟨areaIndex (0, 7, 8), true, ((mkRat (349077) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 8, 75, 67, 77], ⟨areaIndex (0, 3, 5), true, ((mkRat (23389) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 10, 79, 53, 39], ⟨areaIndex (0, 4, 5), true, ((mkRat (99699) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [18, 79, 22, 4, 60], ⟨areaIndex (0, 3, 6), true, ((mkRat (31303) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [50, 3, 4, 13, 0, 74, 35], ⟨areaIndex (2, 4, 5), true, ((mkRat (1973) 20000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [20, 3, 53, 74, 6, 82, 37], ⟨areaIndex (2, 5, 8), true, ((mkRat (110323) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [83, 3, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (296323) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [18, 37, 81], ⟨areaIndex (0, 4, 6), false, ((mkRat (773139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [37, 17, 80, 79, 78, 26, 30], ⟨areaIndex (5, 7, 8), true, ((mkRat (41267) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [85, 29, 8, 80, 4, 81], ⟨areaIndex (0, 3, 5), true, ((mkRat (23391) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [60, 29, 22, 18, 4, 87], ⟨areaIndex (0, 3, 6), true, ((mkRat (62607) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [37, 18, 88], ⟨areaIndex (0, 4, 6), false, ((mkRat (773137) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [9, 10, 86], ⟨areaIndex (0, 7, 8), true, ((mkRat (87767) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 8, 88, 80, 89], ⟨areaIndex (0, 3, 5), true, ((mkRat (29239) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 10, 91, 53, 39], ⟨areaIndex (0, 4, 5), true, ((mkRat (99701) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [69, 91, 1], ⟨areaIndex (0, 1, 3), true, ((mkRat (154267) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [29, 92, 8], ⟨areaIndex (0, 4, 6), true, ((mkRat (285701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [37, 17, 92, 91, 90, 26, 30], ⟨areaIndex (5, 7, 8), true, ((mkRat (165629) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [9, 10, 95], ⟨areaIndex (0, 7, 8), true, ((mkRat (351629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [37, 17, 92, 91, 96, 26, 30], ⟨areaIndex (5, 7, 8), true, ((mkRat (165787) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [9, 10, 97], ⟨areaIndex (0, 7, 8), true, ((mkRat (351787) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [37, 17, 92, 91, 98, 26, 30], ⟨areaIndex (5, 7, 8), true, ((mkRat (165831) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [9, 10, 99], ⟨areaIndex (0, 7, 8), true, ((mkRat (351831) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 7), [17, 100, 23, 53, 19, 10, 39], ⟨areaIndex (4, 5, 7), true, ((mkRat (17363) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 4, 7, true⟩, [63, 34, 25, 22, 19, 101, 31], ⟨areaIndex (4, 6, 7), true, ((mkRat (133299) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 84 (0, 2, 8) true, [((mkRat (-296323) 1000000), []), (1, [1, 11])]⟩,
    ⟨.endpoint 6 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 93 (0, 1, 3) false, [((mkRat (-154267) 500000), []), (1, [0])]⟩,
    ⟨.endpoint 76 (4, 6, 8) true, [((mkRat (-779) 6250), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 92 (0, 4, 5) false, [((mkRat (-99701) 1000000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 9 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 10 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 94 (0, 4, 6) false, [((mkRat (-285701) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 24 (3, 5, 9) false, [((mkRat (-279) 1000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.endpoint 11 (0, 6, 8) true, [((mkRat (-279) 1000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 88 (0, 3, 6) true, [((mkRat (-62607) 500000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.relation (.quad (1, 5, 3, 4) [6] false), [((mkRat (551) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [2, 3]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 13 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 23 (3, 5, 7) false, [((mkRat (-279) 1000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 28 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 22 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 102 (4, 6, 7) true, [((mkRat (-133299) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩],
    [⟨0, 1, true, ((mkRat (296323) 1000000))⟩,
    ⟨1, 11, true, ((mkRat (91407) 125000))⟩,
    ⟨2, 0, true, ((mkRat (154267) 500000))⟩,
    ⟨3, 7, false, ((mkRat (842059) 1000000))⟩,
    ⟨4, 4, true, ((mkRat (112327) 1000000))⟩,
    ⟨5, 5, true, ((mkRat (69243) 500000))⟩,
    ⟨6, 4, true, ((mkRat (74239) 500000))⟩,
    ⟨7, 6, true, ((mkRat (37359) 125000))⟩,
    ⟨8, 13, true, ((mkRat (214169) 500000))⟩,
    ⟨9, 6, true, ((mkRat (67147) 200000))⟩,
    ⟨10, 7, true, ((mkRat (156437) 1000000))⟩,
    ⟨11, 5, false, ((mkRat (781327) 1000000))⟩,
    ⟨12, 5, false, ((mkRat (379261) 500000))⟩,
    ⟨13, 9, true, ((mkRat (52581) 125000))⟩,
    ⟨14, 12, false, ((mkRat (426947) 500000))⟩,
    ⟨15, 7, true, ((mkRat (5299) 31250))⟩,
    ⟨5, 5, true, ((mkRat (2429) 15625))⟩,
    ⟨6, 4, true, ((mkRat (38819) 250000))⟩,
    ⟨16, 7, false, ((mkRat (210397) 250000))⟩,
    ⟨8, 13, true, ((mkRat (434087) 1000000))⟩,
    ⟨9, 6, true, ((mkRat (34693) 100000))⟩,
    ⟨12, 5, false, ((mkRat (187931) 250000))⟩,
    ⟨13, 9, true, ((mkRat (84657) 200000))⟩,
    ⟨14, 12, false, ((mkRat (853147) 1000000))⟩,
    ⟨15, 7, true, ((mkRat (209273) 1000000))⟩,
    ⟨5, 5, true, ((mkRat (79363) 500000))⟩,
    ⟨6, 4, true, ((mkRat (78293) 500000))⟩,
    ⟨16, 7, false, ((mkRat (830489) 1000000))⟩,
    ⟨8, 13, true, ((mkRat (217621) 500000))⟩,
    ⟨9, 6, true, ((mkRat (90709) 250000))⟩],
    [((mkRat (154267) 500000), 1), ((mkRat (296323) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (78293) 500000), (mkRat (32323) 50000)), ((mkRat (79363) 500000), (mkRat (187931) 250000)), ((mkRat (90709) 250000), (mkRat (907) 1000)), ((mkRat (209273) 1000000), (mkRat (830489) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (84657) 200000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (853147) 1000000)), ((mkRat (217621) 500000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmmppppmmpStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-20842312897) 226750000000)),
    .box (0, 4, 6) false ((mkRat (-6491772239) 226750000000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 1, 5), [], 8, ((1, 5, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 5, 7), [], 0, ((0, 3, 5), true)⟩ 0 2 true,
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
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (8319857403) 12500000000)),
    .plucker ⟨0, 1, 5, 6, 8⟩ ((0, 6, 8), true),
    .plucker ⟨3, 0, 2, 5, 6⟩ ((0, 3, 6), true),
    .plucker ⟨6, 0, 1, 4, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 1, 4, 5, 7⟩ ((1, 6, 7), true),
    .plucker ⟨6, 1, 4, 5, 9⟩ ((1, 6, 9), true),
    .plucker ⟨7, 0, 3, 5, 9⟩ ((0, 7, 9), true),
    .plucker ⟨7, 2, 3, 5, 9⟩ ((2, 7, 9), true),
    .plucker ⟨7, 3, 5, 6, 9⟩ ((6, 7, 9), true)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [5], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (101768399) 125000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (166085813201) 200000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (329104964391) 453500000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000)))], #[⟨.relation (.fan (0, 3, 4) 6), [40, 21, 5], ⟨areaIndex (0, 4, 6), false, ((mkRat (805351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 9, 5, 7, 47], ⟨areaIndex (0, 3, 5), true, ((mkRat (26879) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 4, 22, 2, 41], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [21, 48, 25, 4, 45], ⟨areaIndex (0, 3, 6), true, ((mkRat (121177) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [23, 50, 21, 6, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (12401) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [23, 0, 15, 4, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (127601) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [24, 8, 34, 4, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (9953) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [10, 23, 13, 20, 11, 22, 40], ⟨areaIndex (5, 7, 8), true, ((mkRat (65433) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [21, 40, 50], ⟨areaIndex (0, 4, 6), false, ((mkRat (388587) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [23, 4, 42], ⟨areaIndex (0, 4, 8), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [10, 11, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (158433) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [25, 51, 35], ⟨areaIndex (3, 5, 8), true, ((mkRat (35651) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [40, 20, 7, 48, 57, 28, 33], ⟨areaIndex (5, 7, 8), true, ((mkRat (156003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [42, 58, 11, 48, 4, 56], ⟨areaIndex (0, 4, 5), true, ((mkRat (24547) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 1, 4, true⟩, [42, 58, 11, 48, 0, 52, 15], ⟨areaIndex (1, 4, 5), true, ((mkRat (48171) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [55, 30, 9, 60, 4, 50], ⟨areaIndex (0, 3, 5), true, ((mkRat (23119) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 4, true⟩, [44, 59, 11, 10, 40, 22, 23], ⟨areaIndex (3, 4, 5), false, ((mkRat (353409) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [63, 30, 25, 21, 4, 62], ⟨areaIndex (0, 3, 6), true, ((mkRat (125477) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [40, 21, 64], ⟨areaIndex (0, 4, 6), false, ((mkRat (386437) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 9, 64, 60, 65], ⟨areaIndex (0, 3, 5), true, ((mkRat (7299) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 66, 56, 42], ⟨areaIndex (0, 4, 5), true, ((mkRat (49837) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [21, 66, 25, 4, 63], ⟨areaIndex (0, 3, 6), true, ((mkRat (125633) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [2, 61, 49, 1, 4, 14, 39], ⟨areaIndex (1, 3, 5), true, ((mkRat (49297) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [21, 40, 68], ⟨areaIndex (0, 4, 6), false, ((mkRat (386359) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [30, 67, 9], ⟨areaIndex (0, 4, 6), true, ((mkRat (142837) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [40, 21, 71, 68, 37, 38], ⟨areaIndex (0, 1, 6), false, ((mkRat (830459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [70, 30, 9, 67, 4, 68], ⟨areaIndex (0, 3, 5), true, ((mkRat (117069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [70, 30, 9, 67, 2, 49, 18], ⟨areaIndex (2, 3, 5), true, ((mkRat (96943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [63, 30, 25, 21, 4, 73], ⟨areaIndex (0, 3, 6), true, ((mkRat (125671) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [40, 21, 75], ⟨areaIndex (0, 4, 6), false, ((mkRat (19317) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 9, 75, 67, 76], ⟨areaIndex (0, 3, 5), true, ((mkRat (2927) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 77, 56, 42], ⟨areaIndex (0, 4, 5), true, ((mkRat (99721) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [21, 77, 25, 4, 63], ⟨areaIndex (0, 3, 6), true, ((mkRat (15709) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [52, 3, 4, 14, 0, 74, 37], ⟨areaIndex (2, 4, 5), true, ((mkRat (98821) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [23, 3, 56, 74, 6, 80, 40], ⟨areaIndex (2, 5, 8), true, ((mkRat (110443) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [81, 3, 11], ⟨areaIndex (0, 2, 8), true, ((mkRat (296443) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [21, 40, 79], ⟨areaIndex (0, 4, 6), false, ((mkRat (772679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [72, 17, 9, 1, 53, 16, 32], ⟨areaIndex (4, 5, 9), true, ((mkRat (104877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [83, 30, 9, 78, 4, 79], ⟨areaIndex (0, 3, 5), true, ((mkRat (3659) 31250))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [69, 85, 1], ⟨areaIndex (0, 1, 3), true, ((mkRat (154341) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [34, 84, 36], ⟨areaIndex (4, 5, 7), true, ((mkRat (290877) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 82 (0, 2, 8) true, [((mkRat (-296443) 1000000), []), (1, [1, 11])]⟩,
    ⟨.endpoint 86 (0, 1, 3) false, [((mkRat (-154341) 500000), []), (1, [0])]⟩,
    ⟨.endpoint 8 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 14 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 26 (3, 5, 7) false, [((mkRat (-279) 1000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 29 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 25 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 10 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 11 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 87 (4, 5, 7) true, [((mkRat (-290877) 1000000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 31 (4, 6, 7) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 27 (3, 5, 9) false, [((mkRat (-279) 1000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.endpoint 12 (0, 6, 8) true, [((mkRat (-279) 1000), []), (1, [6, 11]), (-1, [7, 10])]⟩],
    [⟨0, 1, true, ((mkRat (296443) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (154341) 500000))⟩,
    ⟨2, 8, true, ((mkRat (146673) 200000))⟩,
    ⟨3, 1, true, ((mkRat (74169) 250000))⟩,
    ⟨3, 5, false, ((mkRat (375207) 500000))⟩,
    ⟨4, 9, true, ((mkRat (211899) 500000))⟩,
    ⟨5, 12, false, ((mkRat (852997) 1000000))⟩,
    ⟨6, 7, true, ((mkRat (210513) 1000000))⟩,
    ⟨7, 5, true, ((mkRat (498) 3125))⟩,
    ⟨8, 4, true, ((mkRat (3921) 25000))⟩,
    ⟨9, 5, false, ((mkRat (750037) 1000000))⟩,
    ⟨10, 7, false, ((mkRat (131467) 200000))⟩,
    ⟨11, 13, true, ((mkRat (435467) 1000000))⟩,
    ⟨12, 6, true, ((mkRat (90833) 250000))⟩,
    ⟨2, 8, true, ((mkRat (733413) 1000000))⟩,
    ⟨3, 1, true, ((mkRat (148601) 500000))⟩,
    ⟨4, 9, true, ((mkRat (211949) 500000))⟩,
    ⟨5, 12, false, ((mkRat (106621) 125000))⟩,
    ⟨6, 7, true, ((mkRat (105309) 500000))⟩,
    ⟨7, 5, true, ((mkRat (39871) 250000))⟩,
    ⟨8, 4, true, ((mkRat (15689) 100000))⟩,
    ⟨9, 5, false, ((mkRat (187487) 250000))⟩,
    ⟨10, 7, false, ((mkRat (657271) 1000000))⟩,
    ⟨11, 13, true, ((mkRat (435511) 1000000))⟩,
    ⟨12, 6, true, ((mkRat (2907) 8000))⟩,
    ⟨3, 1, true, ((mkRat (59461) 200000))⟩,
    ⟨4, 9, true, ((mkRat (423917) 1000000))⟩,
    ⟨6, 7, true, ((mkRat (210639) 1000000))⟩,
    ⟨7, 5, true, ((mkRat (39877) 250000))⟩,
    ⟨8, 4, true, ((mkRat (1569) 10000))⟩,
    ⟨9, 5, false, ((mkRat (749931) 1000000))⟩],
    [((mkRat (154341) 500000), 1), ((mkRat (59461) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (1569) 10000), (mkRat (32323) 50000)), ((mkRat (39877) 250000), (mkRat (749931) 1000000)), ((mkRat (2907) 8000), (mkRat (907) 1000)), ((mkRat (210639) 1000000), (mkRat (657271) 1000000)), ((mkRat (733413) 1000000), 1), ((mkRat (423917) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (106621) 125000)), ((mkRat (435511) 1000000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmmppppmmpStage0Input : Box := [((mkRat (307607) 1000000), 1), ((mkRat (56929) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (52813) 500000), (mkRat (32323) 50000)), ((mkRat (27153) 200000), (mkRat (400687) 500000)), ((mkRat (146081) 500000), (mkRat (907) 1000)), ((mkRat (1133) 8000), (mkRat (105623) 125000)), ((mkRat (603343) 1000000), 1), ((mkRat (202473) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (53503) 62500)), ((mkRat (411829) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmmppppmmpStage0Facts0 : List SFact := (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmmppppmmpStage0SignData1 : List SignStep := (bittt_node_rmmppppmmpStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmpStage0Facts1 : List SFact := bittt_node_rmmppppmmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpStage0Facts0
theorem bittt_node_rmmppppmmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmpStage0Input bittt_node_rmmppppmmpStage0Facts0 bittt_node_rmmppppmmpStage0SignData1 = some bittt_node_rmmppppmmpStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmpStage0SignData2 : List SignStep := (bittt_node_rmmppppmmpStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmpStage0Facts2 : List SFact := bittt_node_rmmppppmmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpStage0Facts1
theorem bittt_node_rmmppppmmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmpStage0Input bittt_node_rmmppppmmpStage0Facts1 bittt_node_rmmppppmmpStage0SignData2 = some bittt_node_rmmppppmmpStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmpStage0SignData3 : List SignStep := (bittt_node_rmmppppmmpStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmpStage0Facts3 : List SFact := bittt_node_rmmppppmmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpStage0Facts2
theorem bittt_node_rmmppppmmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmpStage0Input bittt_node_rmmppppmmpStage0Facts2 bittt_node_rmmppppmmpStage0SignData3 = some bittt_node_rmmppppmmpStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmpStage0SignData4 : List SignStep := (bittt_node_rmmppppmmpStage0.signs.drop 24).take 7
def bittt_node_rmmppppmmpStage0Facts4 : List SFact := bittt_node_rmmppppmmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpStage0Facts3
theorem bittt_node_rmmppppmmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmpStage0Input bittt_node_rmmppppmmpStage0Facts3 bittt_node_rmmppppmmpStage0SignData4 = some bittt_node_rmmppppmmpStage0Facts4 := by
  decide +kernel

theorem bittt_node_rmmppppmmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmpStage0Input bittt_node_rmmppppmmpStage0Facts0 bittt_node_rmmppppmmpStage0.signs = some bittt_node_rmmppppmmpStage0Facts4 := by
  let chunks := bittt_node_rmmppppmmpStage0SignData1 ++ (bittt_node_rmmppppmmpStage0SignData2 ++ (bittt_node_rmmppppmmpStage0SignData3 ++ (bittt_node_rmmppppmmpStage0SignData4)))
  have hSteps : chunks = bittt_node_rmmppppmmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmpStage0Input bittt_node_rmmppppmmpStage0Facts0 steps = some bittt_node_rmmppppmmpStage0Facts4)
    hSteps (replaySigns_compose bittt_node_rmmppppmmpStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmpStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmpStage0Signs3_checked (bittt_node_rmmppppmmpStage0Signs4_checked))))

theorem bittt_node_rmmppppmmpStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpStage0Input bittt_node_rmmppppmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpStage0Input bittt_node_rmmppppmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpStage0Input bittt_node_rmmppppmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpStage0Input bittt_node_rmmppppmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpStage0Input bittt_node_rmmppppmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppmmpStage0.area.seeds (40,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpStage0Input bittt_node_rmmppppmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpStage0Seeds_checked : bittt_node_rmmppppmmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpStage0Input bittt_node_rmmppppmmpStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmpStage0Seeds0_checked, bittt_node_rmmppppmmpStage0Seeds1_checked, bittt_node_rmmppppmmpStage0Seeds2_checked, bittt_node_rmmppppmmpStage0Seeds3_checked, bittt_node_rmmppppmmpStage0Seeds4_checked, bittt_node_rmmppppmmpStage0Seeds5_checked]

def bittt_node_rmmppppmmpStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨78, false, ((mkRat (418887898889) 500000000000))⟩,
    ⟨345, false, ((mkRat (356288537833) 453500000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨378, false, ((mkRat (11825424497) 25000000000))⟩,
    ⟨46, false, ((mkRat (805351) 1000000))⟩,
    ⟨35, true, ((mkRat (26879) 250000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨36, true, ((mkRat (111931) 1000000))⟩,
    ⟨368, true, ((mkRat (48303) 500000))⟩,
    ⟨134, true, ((mkRat (125763) 1000000))⟩,
    ⟨578, true, ((mkRat (65433) 500000))⟩,
    ⟨46, false, ((mkRat (39321) 50000))⟩,
    ⟨48, true, ((mkRat (154313) 1000000))⟩,
    ⟨78, true, ((mkRat (158433) 500000))⟩,
    ⟨358, true, ((mkRat (141303) 500000))⟩,
    ⟨578, true, ((mkRat (156003) 1000000))⟩,
    ⟨45, true, ((mkRat (24547) 250000))⟩,
    ⟨145, true, ((mkRat (24041) 250000))⟩,
    ⟨35, true, ((mkRat (113081) 1000000))⟩,
    ⟨345, false, ((mkRat (709313) 1000000))⟩,
    ⟨357, false, ((mkRat (347581) 500000))⟩,
    ⟨36, true, ((mkRat (62353) 500000))⟩,
    ⟨359, false, ((mkRat (307657) 500000))⟩,
    ⟨46, false, ((mkRat (154729) 200000))⟩,
    ⟨78, true, ((mkRat (342003) 1000000))⟩,
    ⟨35, true, ((mkRat (11657) 100000))⟩,
    ⟨45, true, ((mkRat (99639) 1000000))⟩,
    ⟨36, true, ((mkRat (125163) 1000000))⟩,
    ⟨135, true, ((mkRat (49289) 500000))⟩,
    ⟨46, false, ((mkRat (193297) 250000))⟩,
    ⟨458, true, ((mkRat (58171) 500000))⟩,
    ⟨578, true, ((mkRat (163077) 1000000))⟩,
    ⟨35, true, ((mkRat (29233) 250000))⟩,
    ⟨235, true, ((mkRat (4847) 50000))⟩,
    ⟨36, true, ((mkRat (125211) 1000000))⟩,
    ⟨468, true, ((mkRat (779) 6250))⟩,
    ⟨46, false, ((mkRat (38657) 50000))⟩,
    ⟨78, true, ((mkRat (349077) 1000000))⟩,
    ⟨35, true, ((mkRat (23389) 200000))⟩,
    ⟨45, true, ((mkRat (99699) 1000000))⟩,
    ⟨36, true, ((mkRat (31303) 250000))⟩,
    ⟨245, true, ((mkRat (1973) 20000))⟩,
    ⟨258, true, ((mkRat (110323) 1000000))⟩,
    ⟨28, true, ((mkRat (296323) 1000000))⟩,
    ⟨46, false, ((mkRat (773139) 1000000))⟩,
    ⟨578, true, ((mkRat (41267) 250000))⟩,
    ⟨35, true, ((mkRat (23391) 200000))⟩,
    ⟨36, true, ((mkRat (62607) 500000))⟩,
    ⟨46, false, ((mkRat (773137) 1000000))⟩,
    ⟨78, true, ((mkRat (87767) 250000))⟩,
    ⟨35, true, ((mkRat (29239) 250000))⟩,
    ⟨45, true, ((mkRat (99701) 1000000))⟩,
    ⟨13, true, ((mkRat (154267) 500000))⟩,
    ⟨46, true, ((mkRat (285701) 1000000))⟩,
    ⟨578, true, ((mkRat (165629) 1000000))⟩,
    ⟨78, true, ((mkRat (351629) 1000000))⟩,
    ⟨578, true, ((mkRat (165787) 1000000))⟩,
    ⟨78, true, ((mkRat (351787) 1000000))⟩,
    ⟨578, true, ((mkRat (165831) 1000000))⟩,
    ⟨78, true, ((mkRat (351831) 1000000))⟩,
    ⟨457, true, ((mkRat (17363) 100000))⟩,
    ⟨467, true, ((mkRat (133299) 1000000))⟩]
theorem bittt_node_rmmppppmmpStage0Records_eq : bittt_node_rmmppppmmpStage0Records = bittt_node_rmmppppmmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmpStage0Area0_checked :
    bittt_node_rmmppppmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmpStage0Input bittt_node_rmmppppmmpStage0Facts4 bittt_node_rmmppppmmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpStage0Area1_checked :
    bittt_node_rmmppppmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmpStage0Input bittt_node_rmmppppmmpStage0Facts4 bittt_node_rmmppppmmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpStage0Area2_checked :
    bittt_node_rmmppppmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmpStage0Input bittt_node_rmmppppmmpStage0Facts4 bittt_node_rmmppppmmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpStage0Area3_checked :
    bittt_node_rmmppppmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmpStage0Input bittt_node_rmmppppmmpStage0Facts4 bittt_node_rmmppppmmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpStage0Area4_checked :
    bittt_node_rmmppppmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmpStage0Input bittt_node_rmmppppmmpStage0Facts4 bittt_node_rmmppppmmpStage0Records (48,10) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpStage0Area_checked :
    bittt_node_rmmppppmmpStage0.area.check .bittt bittt_node_rmmppppmmpStage0Input bittt_node_rmmppppmmpStage0Facts4 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 10)] bittt_node_rmmppppmmpStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmpStage0Area0_checked, bittt_node_rmmppppmmpStage0Area1_checked, bittt_node_rmmppppmmpStage0Area2_checked, bittt_node_rmmppppmmpStage0Area3_checked, bittt_node_rmmppppmmpStage0Area4_checked]

theorem bittt_node_rmmppppmmpStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmpStage0Input bittt_node_rmmppppmmpStage0Facts4 bittt_node_rmmppppmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmpStage0Input bittt_node_rmmppppmmpStage0Facts4 bittt_node_rmmppppmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpStage0Factors2_checked :
    (listSlice bittt_node_rmmppppmmpStage0.coordinate.factors (16,1)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmpStage0Input bittt_node_rmmppppmmpStage0Facts4 bittt_node_rmmppppmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpStage0Factors_checked : bittt_node_rmmppppmmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmpStage0Input bittt_node_rmmppppmmpStage0Facts4 bittt_node_rmmppppmmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmpStage0Factors0_checked, bittt_node_rmmppppmmpStage0Factors1_checked, bittt_node_rmmppppmmpStage0Factors2_checked]

def bittt_node_rmmppppmmpStage0CutData1 : List Cut := (bittt_node_rmmppppmmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmpStage0CutBox1 : Box := [((mkRat (154267) 500000), 1), ((mkRat (296323) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (112327) 1000000), (mkRat (32323) 50000)), ((mkRat (27153) 200000), (mkRat (400687) 500000)), ((mkRat (146081) 500000), (mkRat (907) 1000)), ((mkRat (1133) 8000), (mkRat (842059) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (202473) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (53503) 62500)), ((mkRat (411829) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmpStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpStage0Input bittt_node_rmmppppmmpStage0CutData1 = some bittt_node_rmmppppmmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmpStage0CutData2 : List Cut := (bittt_node_rmmppppmmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmpStage0CutBox2 : Box := [((mkRat (154267) 500000), 1), ((mkRat (296323) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (74239) 500000), (mkRat (32323) 50000)), ((mkRat (69243) 500000), (mkRat (400687) 500000)), ((mkRat (67147) 200000), (mkRat (907) 1000)), ((mkRat (1133) 8000), (mkRat (842059) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (202473) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (53503) 62500)), ((mkRat (214169) 500000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmpStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpStage0CutBox1 bittt_node_rmmppppmmpStage0CutData2 = some bittt_node_rmmppppmmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmpStage0CutData3 : List Cut := (bittt_node_rmmppppmmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmpStage0CutBox3 : Box := [((mkRat (154267) 500000), 1), ((mkRat (296323) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (74239) 500000), (mkRat (32323) 50000)), ((mkRat (69243) 500000), (mkRat (379261) 500000)), ((mkRat (67147) 200000), (mkRat (907) 1000)), ((mkRat (156437) 1000000), (mkRat (842059) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (52581) 125000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (426947) 500000)), ((mkRat (214169) 500000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmpStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpStage0CutBox2 bittt_node_rmmppppmmpStage0CutData3 = some bittt_node_rmmppppmmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmpStage0CutData4 : List Cut := (bittt_node_rmmppppmmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmpStage0CutBox4 : Box := [((mkRat (154267) 500000), 1), ((mkRat (296323) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (38819) 250000), (mkRat (32323) 50000)), ((mkRat (2429) 15625), (mkRat (379261) 500000)), ((mkRat (67147) 200000), (mkRat (907) 1000)), ((mkRat (5299) 31250), (mkRat (210397) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (52581) 125000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (426947) 500000)), ((mkRat (434087) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmpStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpStage0CutBox3 bittt_node_rmmppppmmpStage0CutData4 = some bittt_node_rmmppppmmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmpStage0CutData5 : List Cut := (bittt_node_rmmppppmmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmpStage0CutBox5 : Box := [((mkRat (154267) 500000), 1), ((mkRat (296323) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (38819) 250000), (mkRat (32323) 50000)), ((mkRat (2429) 15625), (mkRat (187931) 250000)), ((mkRat (34693) 100000), (mkRat (907) 1000)), ((mkRat (209273) 1000000), (mkRat (210397) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (84657) 200000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (853147) 1000000)), ((mkRat (434087) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmpStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpStage0CutBox4 bittt_node_rmmppppmmpStage0CutData5 = some bittt_node_rmmppppmmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmpStage0CutData6 : List Cut := (bittt_node_rmmppppmmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmpStage0CutBox6 : Box := [((mkRat (154267) 500000), 1), ((mkRat (296323) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (78293) 500000), (mkRat (32323) 50000)), ((mkRat (79363) 500000), (mkRat (187931) 250000)), ((mkRat (90709) 250000), (mkRat (907) 1000)), ((mkRat (209273) 1000000), (mkRat (830489) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (84657) 200000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (853147) 1000000)), ((mkRat (217621) 500000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmpStage0Cut6_checked : fastRefineBox (bittt_node_rmmppppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpStage0CutBox5 bittt_node_rmmppppmmpStage0CutData6 = some bittt_node_rmmppppmmpStage0CutBox6 := by
  decide +kernel

theorem bittt_node_rmmppppmmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpStage0Input bittt_node_rmmppppmmpStage0.coordinate.updates = some bittt_node_rmmppppmmpStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmmpStage0CutData1 ++ (bittt_node_rmmppppmmpStage0CutData2 ++ (bittt_node_rmmppppmmpStage0CutData3 ++ (bittt_node_rmmppppmmpStage0CutData4 ++ (bittt_node_rmmppppmmpStage0CutData5 ++ (bittt_node_rmmppppmmpStage0CutData6)))))
  have hUpdates : chunks = bittt_node_rmmppppmmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmpStage0CutBox6 = bittt_node_rmmppppmmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpStage0Input updates = some bittt_node_rmmppppmmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmpStage0Cut5_checked (bittt_node_rmmppppmmpStage0Cut6_checked)))))))

theorem bittt_node_rmmppppmmpStage0Coordinate_checked :
    bittt_node_rmmppppmmpStage0.coordinate.check .bittt bittt_node_rmmppppmmpStage0Input bittt_node_rmmppppmmpStage0Facts4 bittt_node_rmmppppmmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmpStage0Factors_checked bittt_node_rmmppppmmpStage0Cuts_checked

theorem bittt_node_rmmppppmmpStage0_checked : bittt_node_rmmppppmmpStage0.check .bittt bittt_node_rmmppppmmpStage0Input (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmpStage0Signs_checked bittt_node_rmmppppmmpStage0Area_checked (bittt_node_rmmppppmmpStage0Records_eq ▸ bittt_node_rmmppppmmpStage0Coordinate_checked)

def bittt_node_rmmppppmmpStage1Input : Box := [((mkRat (154267) 500000), 1), ((mkRat (296323) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (78293) 500000), (mkRat (32323) 50000)), ((mkRat (79363) 500000), (mkRat (187931) 250000)), ((mkRat (90709) 250000), (mkRat (907) 1000)), ((mkRat (209273) 1000000), (mkRat (830489) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (84657) 200000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (853147) 1000000)), ((mkRat (217621) 500000), (mkRat (882153) 1000000))]

def bittt_node_rmmppppmmpStage1Facts0 : List SFact := (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmmppppmmpStage1SignData1 : List SignStep := (bittt_node_rmmppppmmpStage1.signs.drop 0).take 8
def bittt_node_rmmppppmmpStage1Facts1 : List SFact := bittt_node_rmmppppmmpStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpStage1Facts0
theorem bittt_node_rmmppppmmpStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmpStage1Input bittt_node_rmmppppmmpStage1Facts0 bittt_node_rmmppppmmpStage1SignData1 = some bittt_node_rmmppppmmpStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmpStage1SignData2 : List SignStep := (bittt_node_rmmppppmmpStage1.signs.drop 8).take 8
def bittt_node_rmmppppmmpStage1Facts2 : List SFact := bittt_node_rmmppppmmpStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpStage1Facts1
theorem bittt_node_rmmppppmmpStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmpStage1Input bittt_node_rmmppppmmpStage1Facts1 bittt_node_rmmppppmmpStage1SignData2 = some bittt_node_rmmppppmmpStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmpStage1SignData3 : List SignStep := (bittt_node_rmmppppmmpStage1.signs.drop 16).take 8
def bittt_node_rmmppppmmpStage1Facts3 : List SFact := bittt_node_rmmppppmmpStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpStage1Facts2
theorem bittt_node_rmmppppmmpStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmpStage1Input bittt_node_rmmppppmmpStage1Facts2 bittt_node_rmmppppmmpStage1SignData3 = some bittt_node_rmmppppmmpStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmpStage1SignData4 : List SignStep := (bittt_node_rmmppppmmpStage1.signs.drop 24).take 8
def bittt_node_rmmppppmmpStage1Facts4 : List SFact := bittt_node_rmmppppmmpStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpStage1Facts3
theorem bittt_node_rmmppppmmpStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmpStage1Input bittt_node_rmmppppmmpStage1Facts3 bittt_node_rmmppppmmpStage1SignData4 = some bittt_node_rmmppppmmpStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmpStage1SignData5 : List SignStep := (bittt_node_rmmppppmmpStage1.signs.drop 32).take 3
def bittt_node_rmmppppmmpStage1Facts5 : List SFact := bittt_node_rmmppppmmpStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpStage1Facts4
theorem bittt_node_rmmppppmmpStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmpStage1Input bittt_node_rmmppppmmpStage1Facts4 bittt_node_rmmppppmmpStage1SignData5 = some bittt_node_rmmppppmmpStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmpStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmpStage1Input bittt_node_rmmppppmmpStage1Facts0 bittt_node_rmmppppmmpStage1.signs = some bittt_node_rmmppppmmpStage1Facts5 := by
  let chunks := bittt_node_rmmppppmmpStage1SignData1 ++ (bittt_node_rmmppppmmpStage1SignData2 ++ (bittt_node_rmmppppmmpStage1SignData3 ++ (bittt_node_rmmppppmmpStage1SignData4 ++ (bittt_node_rmmppppmmpStage1SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmpStage1Input bittt_node_rmmppppmmpStage1Facts0 steps = some bittt_node_rmmppppmmpStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmpStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmmpStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmmpStage1Signs3_checked (replaySigns_compose bittt_node_rmmppppmmpStage1Signs4_checked (bittt_node_rmmppppmmpStage1Signs5_checked)))))

theorem bittt_node_rmmppppmmpStage1Seeds0_checked :
    (listSlice bittt_node_rmmppppmmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpStage1Input bittt_node_rmmppppmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpStage1Seeds1_checked :
    (listSlice bittt_node_rmmppppmmpStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpStage1Input bittt_node_rmmppppmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpStage1Seeds2_checked :
    (listSlice bittt_node_rmmppppmmpStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpStage1Input bittt_node_rmmppppmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpStage1Seeds3_checked :
    (listSlice bittt_node_rmmppppmmpStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpStage1Input bittt_node_rmmppppmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpStage1Seeds4_checked :
    (listSlice bittt_node_rmmppppmmpStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpStage1Input bittt_node_rmmppppmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpStage1Seeds5_checked :
    (listSlice bittt_node_rmmppppmmpStage1.area.seeds (40,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpStage1Input bittt_node_rmmppppmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpStage1Seeds_checked : bittt_node_rmmppppmmpStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpStage1Input bittt_node_rmmppppmmpStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmpStage1Seeds0_checked, bittt_node_rmmppppmmpStage1Seeds1_checked, bittt_node_rmmppppmmpStage1Seeds2_checked, bittt_node_rmmppppmmpStage1Seeds3_checked, bittt_node_rmmppppmmpStage1Seeds4_checked, bittt_node_rmmppppmmpStage1Seeds5_checked]

def bittt_node_rmmppppmmpStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (101768399) 125000000))⟩,
    ⟨78, false, ((mkRat (166085813201) 200000000000))⟩,
    ⟨345, false, ((mkRat (329104964391) 453500000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨46, false, ((mkRat (805351) 1000000))⟩,
    ⟨35, true, ((mkRat (26879) 250000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨36, true, ((mkRat (121177) 1000000))⟩,
    ⟨368, true, ((mkRat (12401) 125000))⟩,
    ⟨134, true, ((mkRat (127601) 1000000))⟩,
    ⟨49, true, ((mkRat (9953) 50000))⟩,
    ⟨578, true, ((mkRat (65433) 500000))⟩,
    ⟨46, false, ((mkRat (388587) 500000))⟩,
    ⟨48, true, ((mkRat (154313) 1000000))⟩,
    ⟨78, true, ((mkRat (158433) 500000))⟩,
    ⟨358, true, ((mkRat (35651) 125000))⟩,
    ⟨578, true, ((mkRat (156003) 1000000))⟩,
    ⟨45, true, ((mkRat (24547) 250000))⟩,
    ⟨145, true, ((mkRat (48171) 500000))⟩,
    ⟨35, true, ((mkRat (23119) 200000))⟩,
    ⟨345, false, ((mkRat (353409) 500000))⟩,
    ⟨36, true, ((mkRat (125477) 1000000))⟩,
    ⟨46, false, ((mkRat (386437) 500000))⟩,
    ⟨35, true, ((mkRat (7299) 62500))⟩,
    ⟨45, true, ((mkRat (49837) 500000))⟩,
    ⟨36, true, ((mkRat (125633) 1000000))⟩,
    ⟨135, true, ((mkRat (49297) 500000))⟩,
    ⟨46, false, ((mkRat (386359) 500000))⟩,
    ⟨46, true, ((mkRat (142837) 500000))⟩,
    ⟨16, false, ((mkRat (830459) 1000000))⟩,
    ⟨35, true, ((mkRat (117069) 1000000))⟩,
    ⟨235, true, ((mkRat (96943) 1000000))⟩,
    ⟨36, true, ((mkRat (125671) 1000000))⟩,
    ⟨46, false, ((mkRat (19317) 25000))⟩,
    ⟨35, true, ((mkRat (2927) 25000))⟩,
    ⟨45, true, ((mkRat (99721) 1000000))⟩,
    ⟨36, true, ((mkRat (15709) 125000))⟩,
    ⟨245, true, ((mkRat (98821) 1000000))⟩,
    ⟨258, true, ((mkRat (110443) 1000000))⟩,
    ⟨28, true, ((mkRat (296443) 1000000))⟩,
    ⟨46, false, ((mkRat (772679) 1000000))⟩,
    ⟨459, true, ((mkRat (104877) 1000000))⟩,
    ⟨35, true, ((mkRat (3659) 31250))⟩,
    ⟨13, true, ((mkRat (154341) 500000))⟩,
    ⟨457, true, ((mkRat (290877) 1000000))⟩]
theorem bittt_node_rmmppppmmpStage1Records_eq : bittt_node_rmmppppmmpStage1Records = bittt_node_rmmppppmmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmpStage1Area0_checked :
    bittt_node_rmmppppmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmpStage1Input bittt_node_rmmppppmmpStage1Facts5 bittt_node_rmmppppmmpStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpStage1Area1_checked :
    bittt_node_rmmppppmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmpStage1Input bittt_node_rmmppppmmpStage1Facts5 bittt_node_rmmppppmmpStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpStage1Area2_checked :
    bittt_node_rmmppppmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmpStage1Input bittt_node_rmmppppmmpStage1Facts5 bittt_node_rmmppppmmpStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpStage1Area3_checked :
    bittt_node_rmmppppmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmpStage1Input bittt_node_rmmppppmmpStage1Facts5 bittt_node_rmmppppmmpStage1Records (36,5) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpStage1Area_checked :
    bittt_node_rmmppppmmpStage1.area.check .bittt bittt_node_rmmppppmmpStage1Input bittt_node_rmmppppmmpStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmpStage1Records [(0, 12), (12, 12), (24, 12), (36, 5)] bittt_node_rmmppppmmpStage1Records_eq (by decide +kernel) bittt_node_rmmppppmmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmpStage1Area0_checked, bittt_node_rmmppppmmpStage1Area1_checked, bittt_node_rmmppppmmpStage1Area2_checked, bittt_node_rmmppppmmpStage1Area3_checked]

theorem bittt_node_rmmppppmmpStage1Factors0_checked :
    (listSlice bittt_node_rmmppppmmpStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmpStage1Input bittt_node_rmmppppmmpStage1Facts5 bittt_node_rmmppppmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpStage1Factors1_checked :
    (listSlice bittt_node_rmmppppmmpStage1.coordinate.factors (8,5)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmpStage1Input bittt_node_rmmppppmmpStage1Facts5 bittt_node_rmmppppmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpStage1Factors_checked : bittt_node_rmmppppmmpStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmpStage1Input bittt_node_rmmppppmmpStage1Facts5 bittt_node_rmmppppmmpStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmpStage1Factors0_checked, bittt_node_rmmppppmmpStage1Factors1_checked]

def bittt_node_rmmppppmmpStage1CutData1 : List Cut := (bittt_node_rmmppppmmpStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmpStage1CutBox1 : Box := [((mkRat (154341) 500000), 1), ((mkRat (74169) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (78293) 500000), (mkRat (32323) 50000)), ((mkRat (79363) 500000), (mkRat (375207) 500000)), ((mkRat (90709) 250000), (mkRat (907) 1000)), ((mkRat (209273) 1000000), (mkRat (830489) 1000000)), ((mkRat (146673) 200000), 1), ((mkRat (84657) 200000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (853147) 1000000)), ((mkRat (217621) 500000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmpStage1Cut1_checked : fastRefineBox (bittt_node_rmmppppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpStage1Input bittt_node_rmmppppmmpStage1CutData1 = some bittt_node_rmmppppmmpStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmpStage1CutData2 : List Cut := (bittt_node_rmmppppmmpStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmpStage1CutBox2 : Box := [((mkRat (154341) 500000), 1), ((mkRat (74169) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (3921) 25000), (mkRat (32323) 50000)), ((mkRat (498) 3125), (mkRat (375207) 500000)), ((mkRat (90709) 250000), (mkRat (907) 1000)), ((mkRat (210513) 1000000), (mkRat (830489) 1000000)), ((mkRat (146673) 200000), 1), ((mkRat (211899) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (852997) 1000000)), ((mkRat (217621) 500000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmpStage1Cut2_checked : fastRefineBox (bittt_node_rmmppppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpStage1CutBox1 bittt_node_rmmppppmmpStage1CutData2 = some bittt_node_rmmppppmmpStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmpStage1CutData3 : List Cut := (bittt_node_rmmppppmmpStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmpStage1CutBox3 : Box := [((mkRat (154341) 500000), 1), ((mkRat (74169) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (3921) 25000), (mkRat (32323) 50000)), ((mkRat (498) 3125), (mkRat (750037) 1000000)), ((mkRat (90833) 250000), (mkRat (907) 1000)), ((mkRat (210513) 1000000), (mkRat (131467) 200000)), ((mkRat (733413) 1000000), 1), ((mkRat (211899) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (852997) 1000000)), ((mkRat (435467) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmpStage1Cut3_checked : fastRefineBox (bittt_node_rmmppppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpStage1CutBox2 bittt_node_rmmppppmmpStage1CutData3 = some bittt_node_rmmppppmmpStage1CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmpStage1CutData4 : List Cut := (bittt_node_rmmppppmmpStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmpStage1CutBox4 : Box := [((mkRat (154341) 500000), 1), ((mkRat (148601) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (3921) 25000), (mkRat (32323) 50000)), ((mkRat (39871) 250000), (mkRat (750037) 1000000)), ((mkRat (90833) 250000), (mkRat (907) 1000)), ((mkRat (105309) 500000), (mkRat (131467) 200000)), ((mkRat (733413) 1000000), 1), ((mkRat (211949) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (106621) 125000)), ((mkRat (435467) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmpStage1Cut4_checked : fastRefineBox (bittt_node_rmmppppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpStage1CutBox3 bittt_node_rmmppppmmpStage1CutData4 = some bittt_node_rmmppppmmpStage1CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmpStage1CutData5 : List Cut := (bittt_node_rmmppppmmpStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmpStage1CutBox5 : Box := [((mkRat (154341) 500000), 1), ((mkRat (148601) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (15689) 100000), (mkRat (32323) 50000)), ((mkRat (39871) 250000), (mkRat (187487) 250000)), ((mkRat (2907) 8000), (mkRat (907) 1000)), ((mkRat (105309) 500000), (mkRat (657271) 1000000)), ((mkRat (733413) 1000000), 1), ((mkRat (211949) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (106621) 125000)), ((mkRat (435511) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmpStage1Cut5_checked : fastRefineBox (bittt_node_rmmppppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpStage1CutBox4 bittt_node_rmmppppmmpStage1CutData5 = some bittt_node_rmmppppmmpStage1CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmpStage1CutData6 : List Cut := (bittt_node_rmmppppmmpStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmpStage1CutBox6 : Box := [((mkRat (154341) 500000), 1), ((mkRat (59461) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (1569) 10000), (mkRat (32323) 50000)), ((mkRat (39877) 250000), (mkRat (187487) 250000)), ((mkRat (2907) 8000), (mkRat (907) 1000)), ((mkRat (210639) 1000000), (mkRat (657271) 1000000)), ((mkRat (733413) 1000000), 1), ((mkRat (423917) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (106621) 125000)), ((mkRat (435511) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmpStage1Cut6_checked : fastRefineBox (bittt_node_rmmppppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpStage1CutBox5 bittt_node_rmmppppmmpStage1CutData6 = some bittt_node_rmmppppmmpStage1CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmpStage1CutData7 : List Cut := (bittt_node_rmmppppmmpStage1.coordinate.updates.drop 30).take 1
def bittt_node_rmmppppmmpStage1CutBox7 : Box := [((mkRat (154341) 500000), 1), ((mkRat (59461) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (1569) 10000), (mkRat (32323) 50000)), ((mkRat (39877) 250000), (mkRat (749931) 1000000)), ((mkRat (2907) 8000), (mkRat (907) 1000)), ((mkRat (210639) 1000000), (mkRat (657271) 1000000)), ((mkRat (733413) 1000000), 1), ((mkRat (423917) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (106621) 125000)), ((mkRat (435511) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmpStage1Cut7_checked : fastRefineBox (bittt_node_rmmppppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpStage1CutBox6 bittt_node_rmmppppmmpStage1CutData7 = some bittt_node_rmmppppmmpStage1CutBox7 := by
  decide +kernel

theorem bittt_node_rmmppppmmpStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpStage1Input bittt_node_rmmppppmmpStage1.coordinate.updates = some bittt_node_rmmppppmmpStage1.coordinate.final := by
  let chunks := bittt_node_rmmppppmmpStage1CutData1 ++ (bittt_node_rmmppppmmpStage1CutData2 ++ (bittt_node_rmmppppmmpStage1CutData3 ++ (bittt_node_rmmppppmmpStage1CutData4 ++ (bittt_node_rmmppppmmpStage1CutData5 ++ (bittt_node_rmmppppmmpStage1CutData6 ++ (bittt_node_rmmppppmmpStage1CutData7))))))
  have hUpdates : chunks = bittt_node_rmmppppmmpStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmpStage1CutBox7 = bittt_node_rmmppppmmpStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpStage1Input updates = some bittt_node_rmmppppmmpStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmpStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmpStage1Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmpStage1Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmpStage1Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmpStage1Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmpStage1Cut6_checked (bittt_node_rmmppppmmpStage1Cut7_checked))))))))

theorem bittt_node_rmmppppmmpStage1Coordinate_checked :
    bittt_node_rmmppppmmpStage1.coordinate.check .bittt bittt_node_rmmppppmmpStage1Input bittt_node_rmmppppmmpStage1Facts5 bittt_node_rmmppppmmpStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmpStage1Factors_checked bittt_node_rmmppppmmpStage1Cuts_checked

theorem bittt_node_rmmppppmmpStage1_checked : bittt_node_rmmppppmmpStage1.check .bittt bittt_node_rmmppppmmpStage1Input (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmpStage1Signs_checked bittt_node_rmmppppmmpStage1Area_checked (bittt_node_rmmppppmmpStage1Records_eq ▸ bittt_node_rmmppppmmpStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
