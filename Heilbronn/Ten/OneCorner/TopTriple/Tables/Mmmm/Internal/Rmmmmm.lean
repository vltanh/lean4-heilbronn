module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmmmm in the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rmmmmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (4512376511) 50000000000)),
    .box (0, 3, 8) true ((mkRat (-1945793121) 6250000000)),
    .box (0, 3, 9) true ((mkRat (-2240285613) 6250000000)),
    .box (0, 4, 6) false ((mkRat (45127052383) 500000000000)),
    .box (0, 4, 8) false ((mkRat (-96980054881) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-48003155567) 250000000000)),
    .box (1, 2, 8) true ((mkRat (-6469580279) 40000000000)),
    .box (1, 2, 9) true ((mkRat (988290331) 50000000000)),
    .box (1, 3, 8) true ((mkRat (9985691) 3125000000)),
    .box (2, 4, 8) false ((mkRat (-647739997) 40000000000)),
    .box (2, 7, 9) true ((mkRat (257490661) 6250000000)),
    .support ⟨(0, 1, 8), [], 7, ((1, 7, 8), false)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 6, 8), [], 7, ((6, 7, 8), false)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .plucker ⟨6, 0, 2, 3, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨9, 2, 3, 7, 8⟩ ((2, 8, 9), true)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (166876335021) 1000000000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (408503) 1000000))),
    (.floor (0, 2, 9) true, ((mkRat (10527530813) 50000000000))),
    (.floor (0, 3, 4) true, ((mkRat (23704284493) 25000000000))),
    (.floor (0, 3, 9) true, ((mkRat (2240285613) 6250000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (646117) 1000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (1984120273) 15625000000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (197942228729) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (7290949063) 8000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (31861570157) 50000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (155168387) 156250000))),
    (.cap (3, 4, 7) false .box, ((mkRat (161484171271) 200000000000)))], #[⟨.relation (.fan (0, 2, 7) 9), [17, 4, 11], ⟨areaIndex (0, 2, 7), true, ((mkRat (7931) 20000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [23, 6, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (146089) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [28, 23, 11], ⟨areaIndex (0, 3, 9), false, ((mkRat (539369) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 20, 23], ⟨areaIndex (4, 7, 9), false, ((mkRat (435421) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [20, 33, 23, 5, 31], ⟨areaIndex (0, 3, 9), true, ((mkRat (411769) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [18, 11, 23, 8, 28], ⟨areaIndex (4, 7, 9), true, ((mkRat (33577) 125000))⟩⟩,
    ⟨.relation (.six 0 2 3 4 7 9), [37, 2, 23, 3, 20, 32, 31], ⟨areaIndex (0, 2, 9), true, ((mkRat (21777) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 7, 9)), [17, 38, 11], ⟨areaIndex (0, 2, 7), true, ((mkRat (40377) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [18, 5, 28], ⟨areaIndex (0, 4, 7), true, ((mkRat (365401) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [20, 5, 34], ⟨areaIndex (0, 4, 9), true, ((mkRat (250901) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [23, 36, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (783769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 7, true⟩, [28, 23, 11, 36, 40, 18], ⟨areaIndex (4, 7, 9), true, ((mkRat (294541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, true⟩, [29, 25, 10, 7, 27, 34], ⟨areaIndex (0, 3, 6), false, ((mkRat (155909) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 4, 7, true⟩, [29, 25, 10, 7, 40, 43], ⟨areaIndex (4, 6, 7), true, ((mkRat (74821) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [31, 43, 23, 20, 2, 3, 39], ⟨areaIndex (0, 2, 9), true, ((mkRat (47563) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, false⟩, [31, 43, 23, 20, 5, 42], ⟨areaIndex (0, 3, 9), true, ((mkRat (417911) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 9), [17, 46, 11], ⟨areaIndex (0, 2, 7), true, ((mkRat (84763) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [23, 47, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (789911) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [20, 49, 23, 5, 31], ⟨areaIndex (0, 3, 9), true, ((mkRat (209309) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [31, 34, 20, 49, 5], ⟨areaIndex (3, 7, 9), false, ((mkRat (190913) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [22, 11, 49, 26, 51], ⟨areaIndex (0, 7, 8), true, ((mkRat (215047) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [5, 26, 20, 52, 41, 22, 34], ⟨areaIndex (4, 7, 8), true, ((mkRat (17943) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [23, 50, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (395309) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [31, 43, 23, 20, 2, 3, 48], ⟨areaIndex (0, 2, 9), true, ((mkRat (60031) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, false⟩, [31, 43, 23, 20, 5, 54], ⟨areaIndex (0, 3, 9), true, ((mkRat (4187) 10000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 9), [17, 55, 11], ⟨areaIndex (0, 2, 7), true, ((mkRat (106531) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [23, 56, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (7907) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [20, 58, 23, 5, 31], ⟨areaIndex (0, 3, 9), true, ((mkRat (418709) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [31, 34, 20, 58, 5], ⟨areaIndex (3, 7, 9), false, ((mkRat (381749) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 8, 9⟩), [53, 11, 40, 26, 35], ⟨areaIndex (0, 7, 8), true, ((mkRat (217407) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 6 7), [21, 0, 9, 12, 58, 13, 30], ⟨areaIndex (0, 3, 6), true, ((mkRat (101279) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [5, 26, 20, 61, 41, 22, 34], ⟨areaIndex (4, 7, 8), true, ((mkRat (57499) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [23, 59, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (790709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [31, 43, 23, 20, 2, 3, 57], ⟨areaIndex (0, 2, 9), true, ((mkRat (24039) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, false⟩, [31, 43, 23, 20, 5, 64], ⟨areaIndex (0, 3, 9), true, ((mkRat (41871) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 6, true⟩, [60, 26, 24, 22, 62, 9, 10], ⟨areaIndex (0, 6, 8), true, ((mkRat (11969) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 9), [17, 65, 11], ⟨areaIndex (0, 2, 7), true, ((mkRat (42639) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [23, 66, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (79071) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [31, 34, 20, 69, 5], ⟨areaIndex (3, 7, 9), false, ((mkRat (95437) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 8, 9⟩), [63, 11, 40, 26, 35], ⟨areaIndex (0, 7, 8), true, ((mkRat (108747) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 6 7), [21, 0, 9, 12, 69, 13, 30], ⟨areaIndex (0, 3, 6), true, ((mkRat (202559) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [5, 26, 20, 71, 41, 22, 34], ⟨areaIndex (4, 7, 8), true, ((mkRat (28751) 100000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [70, 24, 26], ⟨areaIndex (3, 7, 8), false, ((mkRat (48937) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [31, 43, 23, 20, 2, 3, 68], ⟨areaIndex (0, 2, 9), true, ((mkRat (12021) 50000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 9), [17, 75, 11], ⟨areaIndex (0, 2, 7), true, ((mkRat (21321) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 8, 9⟩), [73, 11, 40, 26, 35], ⟨areaIndex (0, 7, 8), true, ((mkRat (217497) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [5, 26, 20, 77, 41, 22, 34], ⟨areaIndex (4, 7, 8), true, ((mkRat (287511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [31, 43, 23, 20, 2, 3, 76], ⟨areaIndex (0, 2, 9), true, ((mkRat (30053) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 9), [17, 79, 11], ⟨areaIndex (0, 2, 7), true, ((mkRat (53303) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 6⟩), [16, 9, 21, 80, 28], ⟨areaIndex (2, 6, 7), true, ((mkRat (5222) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 6, 7⟩), [81, 0, 13, 80, 30], ⟨areaIndex (0, 2, 6), true, ((mkRat (48047) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 80 (0, 2, 7) true, [((mkRat (-53303) 125000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 69 (0, 3, 7) true, [((mkRat (-79071) 100000), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 15 (1, 4, 7) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 82 (0, 2, 6) true, [((mkRat (-48047) 500000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 21 (3, 6, 7) false, [((mkRat (-347) 500), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 45 (4, 6, 7) true, [((mkRat (-74821) 500000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 74 (3, 7, 8) true, [((mkRat (48937) 250000), []), (1, [2, 8]), (-1, [2, 10]), (-1, [8, 11]), (-1, [9]), (1, [9, 10]), (1, [11])]⟩,
    ⟨.endpoint 78 (4, 7, 8) false, [((mkRat (-287511) 1000000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 19 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 43 (4, 7, 9) false, [((mkRat (-294541) 1000000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 20 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 9 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 67 (0, 6, 8) false, [((mkRat (-11969) 100000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 10 (0, 6, 9) false, [((mkRat (-93) 1000), []), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.endpoint 11 (0, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 72 (0, 3, 6) true, [((mkRat (-202559) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 44 (0, 3, 6) true, [((mkRat (155909) 200000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 7 (0, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 41 (0, 4, 9) false, [((mkRat (-250901) 500000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 18 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 13 (1, 2, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 1]), (1, [0, 6]), (1, [1, 7])]⟩,
    ⟨.endpoint 14 (1, 4, 6) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 16 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩],
    [⟨0, 1, true, ((mkRat (53303) 125000))⟩,
    ⟨1, 9, true, ((mkRat (879341) 1000000))⟩,
    ⟨2, 0, false, ((mkRat (915153) 1000000))⟩,
    ⟨3, 7, true, ((mkRat (52407) 500000))⟩,
    ⟨4, 6, false, ((mkRat (113829) 500000))⟩,
    ⟨5, 7, false, ((mkRat (416733) 500000))⟩,
    ⟨6, 10, true, ((mkRat (291089) 500000))⟩,
    ⟨7, 11, false, ((mkRat (340017) 500000))⟩,
    ⟨8, 10, true, ((mkRat (365947) 500000))⟩,
    ⟨9, 13, false, ((mkRat (672211) 1000000))⟩,
    ⟨10, 12, true, ((mkRat (532721) 1000000))⟩,
    ⟨11, 7, true, ((mkRat (92001) 500000))⟩,
    ⟨12, 7, true, ((mkRat (96503) 500000))⟩,
    ⟨13, 7, true, ((mkRat (212237) 1000000))⟩,
    ⟨14, 12, true, ((mkRat (543361) 1000000))⟩,
    ⟨15, 7, true, ((mkRat (3329) 15625))⟩,
    ⟨16, 7, false, ((mkRat (415687) 500000))⟩,
    ⟨17, 6, true, ((mkRat (11461) 100000))⟩,
    ⟨18, 12, true, ((mkRat (277041) 500000))⟩,
    ⟨19, 3, true, ((mkRat (50811) 500000))⟩,
    ⟨20, 2, false, ((mkRat (227497) 1000000))⟩,
    ⟨20, 8, true, ((mkRat (218491) 250000))⟩,
    ⟨21, 7, true, ((mkRat (408507) 1000000))⟩,
    ⟨22, 7, false, ((mkRat (20461) 25000))⟩,
    ⟨4, 2, false, ((mkRat (43233) 200000))⟩,
    ⟨4, 9, true, ((mkRat (88527) 100000))⟩,
    ⟨7, 11, false, ((mkRat (679967) 1000000))⟩,
    ⟨8, 10, true, ((mkRat (732083) 1000000))⟩,
    ⟨8, 11, true, ((mkRat (64439) 125000))⟩,
    ⟨9, 13, false, ((mkRat (336071) 500000))⟩,
    ⟨10, 13, true, ((mkRat (515507) 1000000))⟩,
    ⟨17, 6, true, ((mkRat (134513) 1000000))⟩,
    ⟨18, 12, true, ((mkRat (138547) 250000))⟩,
    ⟨23, 1, true, ((mkRat (215113) 500000))⟩,
    ⟨24, 1, false, ((mkRat (916111) 1000000))⟩,
    ⟨2, 0, false, ((mkRat (456703) 500000))⟩,
    ⟨4, 2, false, ((mkRat (9907) 50000))⟩,
    ⟨4, 9, true, ((mkRat (180659) 200000))⟩],
    [((mkRat (408507) 1000000), (mkRat (456703) 500000)), ((mkRat (215113) 500000), (mkRat (916111) 1000000)), ((mkRat (20287) 200000), (mkRat (9907) 50000)), ((mkRat (50811) 500000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (134513) 1000000), (mkRat (113829) 500000)), ((mkRat (408507) 1000000), (mkRat (20461) 25000)), ((mkRat (218491) 250000), 1), ((mkRat (180659) 200000), 1), ((mkRat (732083) 1000000), (mkRat (112063) 125000)), ((mkRat (64439) 125000), (mkRat (679967) 1000000)), ((mkRat (138547) 250000), (mkRat (86189) 125000)), ((mkRat (515507) 1000000), (mkRat (336071) 500000))]⟩⟩

def mmmm_node_rmmmmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-9084971097) 25000000000)),
    .box (0, 3, 8) true ((mkRat (-2111741859) 6250000000)),
    .box (0, 3, 9) true ((mkRat (-2368044327) 6250000000)),
    .box (0, 4, 6) false ((mkRat (647642669) 12500000000)),
    .box (0, 4, 8) false ((mkRat (-288641536357) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-100292374141) 250000000000)),
    .box (0, 8, 9) true ((mkRat (91451495023) 1000000000000)),
    .box (1, 2, 8) true ((mkRat (-2376358863) 7812500000)),
    .box (1, 2, 9) true ((mkRat (-141678993539) 1000000000000)),
    .box (1, 3, 8) true ((mkRat (-62870039539) 500000000000)),
    .box (1, 3, 9) true ((mkRat (188395749) 125000000000)),
    .box (1, 7, 8) false ((mkRat (-22691470851) 250000000000)),
    .box (1, 7, 9) false ((mkRat (-660660759) 62500000000)),
    .box (2, 4, 6) true ((mkRat (414841611) 6250000000)),
    .box (2, 4, 8) false ((mkRat (-21359722867) 125000000000)),
    .box (2, 4, 9) false ((mkRat (7020659329) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (-182124370363) 500000000000)),
    .box (2, 6, 8) false ((mkRat (-25536238327) 125000000000)),
    .box (2, 6, 9) false ((mkRat (-58690080551) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (15267977417) 500000000000)),
    .box (2, 8, 9) true ((mkRat (20696527063) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-19732702531) 250000000000)),
    .box (3, 6, 9) false ((mkRat (15710660043) 500000000000)),
    .box (4, 6, 8) true ((mkRat (-6675446199) 125000000000)),
    .box (4, 6, 9) true ((mkRat (-5276080803) 250000000000)),
    .box (6, 7, 8) false ((mkRat (-1996173879) 50000000000)),
    .box (6, 7, 9) false ((mkRat (4205325753) 100000000000))],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (23872296097) 25000000000))),
    (.floor (0, 3, 9) true, ((mkRat (2368044327) 6250000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 3, 7) true .box, ((mkRat (45567473083) 50000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (80725102757) 100000000000)))], #[⟨.relation (.fan (0, 3, 7) 8), [20, 17, 6], ⟨areaIndex (0, 3, 8), false, ((mkRat (10787) 20000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [18, 4, 7], ⟨areaIndex (0, 3, 7), true, ((mkRat (750887) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [20, 18, 7], ⟨areaIndex (0, 3, 9), false, ((mkRat (10787) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [15, 23, 18, 3, 21], ⟨areaIndex (0, 3, 9), true, ((mkRat (416533) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [13, 3, 20], ⟨areaIndex (0, 4, 7), true, ((mkRat (368771) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [14, 3, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (694541) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [15, 3, 24], ⟨areaIndex (0, 4, 9), true, ((mkRat (508541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 7, true⟩, [20, 18, 7, 25, 26, 13], ⟨areaIndex (4, 7, 9), true, ((mkRat (29661) 100000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [3, 19, 15, 6, 28, 17, 24], ⟨areaIndex (4, 7, 8), true, ((mkRat (300447) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 11 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 13 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 10 (1, 4, 7) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 9 (1, 4, 6) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 16 (3, 6, 7) false, [((mkRat (-347) 500), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 1 (0, 1, 6) false, [((mkRat (-93) 1000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 17 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 30 (4, 7, 8) false, [((mkRat (-300447) 1000000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 14 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 12 (2, 3, 8) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 11]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 18 (3, 7, 9) true, [((mkRat (-279) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 29 (4, 7, 9) false, [((mkRat (-29661) 100000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 15 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 5 (0, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 27 (0, 4, 8) false, [((mkRat (-694541) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 28 (0, 4, 9) false, [((mkRat (-508541) 1000000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 8 (1, 2, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 1]), (1, [0, 6]), (1, [1, 7])]⟩],
    [⟨0, 1, true, ((mkRat (93873) 200000))⟩,
    ⟨0, 2, true, ((mkRat (25379) 250000))⟩,
    ⟨1, 3, true, ((mkRat (12727) 125000))⟩,
    ⟨2, 1, false, ((mkRat (228791) 250000))⟩,
    ⟨3, 3, false, ((mkRat (56897) 250000))⟩,
    ⟨3, 8, true, ((mkRat (218557) 250000))⟩,
    ⟨4, 0, false, ((mkRat (227023) 250000))⟩,
    ⟨5, 7, false, ((mkRat (408829) 500000))⟩,
    ⟨6, 6, false, ((mkRat (56897) 250000))⟩,
    ⟨6, 9, true, ((mkRat (56461) 62500))⟩,
    ⟨7, 0, true, ((mkRat (408633) 1000000))⟩,
    ⟨8, 10, false, ((mkRat (896493) 1000000))⟩,
    ⟨9, 11, false, ((mkRat (83187) 125000))⟩,
    ⟨10, 10, true, ((mkRat (746731) 1000000))⟩,
    ⟨10, 11, true, ((mkRat (128921) 250000))⟩,
    ⟨11, 1, false, ((mkRat (181677) 200000))⟩,
    ⟨12, 12, false, ((mkRat (689477) 1000000))⟩,
    ⟨13, 13, false, ((mkRat (669767) 1000000))⟩,
    ⟨14, 13, true, ((mkRat (128921) 250000))⟩,
    ⟨15, 6, true, ((mkRat (2103) 15625))⟩,
    ⟨16, 10, true, ((mkRat (149409) 200000))⟩,
    ⟨17, 12, true, ((mkRat (112209) 200000))⟩,
    ⟨0, 2, true, ((mkRat (102379) 1000000))⟩,
    ⟨1, 3, true, ((mkRat (25603) 250000))⟩,
    ⟨3, 3, false, ((mkRat (113423) 500000))⟩,
    ⟨3, 8, true, ((mkRat (437783) 500000))⟩,
    ⟨4, 0, false, ((mkRat (28377) 31250))⟩,
    ⟨18, 7, true, ((mkRat (408633) 1000000))⟩,
    ⟨5, 7, false, ((mkRat (814719) 1000000))⟩,
    ⟨6, 2, false, ((mkRat (198067) 1000000))⟩,
    ⟨6, 6, false, ((mkRat (113423) 500000))⟩,
    ⟨6, 9, true, ((mkRat (113039) 125000))⟩,
    ⟨7, 0, true, ((mkRat (409969) 1000000))⟩,
    ⟨8, 10, false, ((mkRat (896393) 1000000))⟩,
    ⟨9, 11, false, ((mkRat (665273) 1000000))⟩,
    ⟨10, 10, true, ((mkRat (186987) 250000))⟩,
    ⟨10, 11, true, ((mkRat (258411) 500000))⟩,
    ⟨11, 1, false, ((mkRat (4539) 5000))⟩,
    ⟨12, 12, false, ((mkRat (689179) 1000000))⟩,
    ⟨13, 13, false, ((mkRat (167387) 250000))⟩,
    ⟨14, 13, true, ((mkRat (258411) 500000))⟩,
    ⟨15, 6, true, ((mkRat (2107) 15625))⟩,
    ⟨17, 12, true, ((mkRat (561469) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (234769) 500000))⟩,
    ⟨0, 2, true, ((mkRat (20489) 200000))⟩,
    ⟨3, 3, false, ((mkRat (226789) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (875623) 1000000))⟩,
    ⟨4, 0, false, ((mkRat (907789) 1000000))⟩,
    ⟨18, 7, true, ((mkRat (409969) 1000000))⟩,
    ⟨5, 7, false, ((mkRat (808811) 1000000))⟩,
    ⟨6, 2, false, ((mkRat (197829) 1000000))⟩,
    ⟨6, 6, false, ((mkRat (226789) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (113077) 125000))⟩,
    ⟨7, 0, true, ((mkRat (51259) 125000))⟩,
    ⟨10, 10, true, ((mkRat (149599) 200000))⟩,
    ⟨10, 11, true, ((mkRat (516881) 1000000))⟩,
    ⟨11, 1, false, ((mkRat (453849) 500000))⟩,
    ⟨12, 12, false, ((mkRat (172289) 250000))⟩,
    ⟨14, 13, true, ((mkRat (64611) 125000))⟩,
    ⟨15, 6, true, ((mkRat (26997) 200000))⟩],
    [((mkRat (51259) 125000), (mkRat (907789) 1000000)), ((mkRat (234769) 500000), (mkRat (453849) 500000)), ((mkRat (20489) 200000), (mkRat (197829) 1000000)), ((mkRat (25603) 250000), (mkRat (226789) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (26997) 200000), (mkRat (226789) 1000000)), ((mkRat (409969) 1000000), (mkRat (808811) 1000000)), ((mkRat (875623) 1000000), 1), ((mkRat (113077) 125000), 1), ((mkRat (149599) 200000), (mkRat (896393) 1000000)), ((mkRat (516881) 1000000), (mkRat (665273) 1000000)), ((mkRat (561469) 1000000), (mkRat (172289) 250000)), ((mkRat (64611) 125000), (mkRat (167387) 250000))]⟩⟩

def mmmm_node_rmmmmmStage0Input : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103489) 1000000), (mkRat (851017) 1000000)), ((mkRat (20699) 200000), (mkRat (851027) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (9028) 15625), (mkRat (112063) 125000)), ((mkRat (20617) 40000), (mkRat (417011) 500000)), ((mkRat (18991) 50000), (mkRat (86189) 125000)), ((mkRat (25771) 50000), (mkRat (412477) 500000))]

def mmmm_node_rmmmmmStage0Facts0 : List SFact := (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))

def mmmm_node_rmmmmmStage0SignData1 : List SignStep := (mmmm_node_rmmmmmStage0.signs.drop 0).take 8
def mmmm_node_rmmmmmStage0Facts1 : List SFact := mmmm_node_rmmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmmStage0Facts0
theorem mmmm_node_rmmmmmStage0Signs1_checked :
    replaySigns .mmmm mmmm_node_rmmmmmStage0Input mmmm_node_rmmmmmStage0Facts0 mmmm_node_rmmmmmStage0SignData1 = some mmmm_node_rmmmmmStage0Facts1 := by
  decide +kernel

def mmmm_node_rmmmmmStage0SignData2 : List SignStep := (mmmm_node_rmmmmmStage0.signs.drop 8).take 8
def mmmm_node_rmmmmmStage0Facts2 : List SFact := mmmm_node_rmmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmmStage0Facts1
theorem mmmm_node_rmmmmmStage0Signs2_checked :
    replaySigns .mmmm mmmm_node_rmmmmmStage0Input mmmm_node_rmmmmmStage0Facts1 mmmm_node_rmmmmmStage0SignData2 = some mmmm_node_rmmmmmStage0Facts2 := by
  decide +kernel

def mmmm_node_rmmmmmStage0SignData3 : List SignStep := (mmmm_node_rmmmmmStage0.signs.drop 16).take 8
def mmmm_node_rmmmmmStage0Facts3 : List SFact := mmmm_node_rmmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmmStage0Facts2
theorem mmmm_node_rmmmmmStage0Signs3_checked :
    replaySigns .mmmm mmmm_node_rmmmmmStage0Input mmmm_node_rmmmmmStage0Facts2 mmmm_node_rmmmmmStage0SignData3 = some mmmm_node_rmmmmmStage0Facts3 := by
  decide +kernel

def mmmm_node_rmmmmmStage0SignData4 : List SignStep := (mmmm_node_rmmmmmStage0.signs.drop 24).take 1
def mmmm_node_rmmmmmStage0Facts4 : List SFact := mmmm_node_rmmmmmStage0SignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmmStage0Facts3
theorem mmmm_node_rmmmmmStage0Signs4_checked :
    replaySigns .mmmm mmmm_node_rmmmmmStage0Input mmmm_node_rmmmmmStage0Facts3 mmmm_node_rmmmmmStage0SignData4 = some mmmm_node_rmmmmmStage0Facts4 := by
  decide +kernel

theorem mmmm_node_rmmmmmStage0Signs_checked :
    replaySigns .mmmm mmmm_node_rmmmmmStage0Input mmmm_node_rmmmmmStage0Facts0 mmmm_node_rmmmmmStage0.signs = some mmmm_node_rmmmmmStage0Facts4 := by
  let chunks := mmmm_node_rmmmmmStage0SignData1 ++ (mmmm_node_rmmmmmStage0SignData2 ++ (mmmm_node_rmmmmmStage0SignData3 ++ (mmmm_node_rmmmmmStage0SignData4)))
  have hSteps : chunks = mmmm_node_rmmmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmmm mmmm_node_rmmmmmStage0Input mmmm_node_rmmmmmStage0Facts0 steps = some mmmm_node_rmmmmmStage0Facts4)
    hSteps (replaySigns_compose mmmm_node_rmmmmmStage0Signs1_checked (replaySigns_compose mmmm_node_rmmmmmStage0Signs2_checked (replaySigns_compose mmmm_node_rmmmmmStage0Signs3_checked (mmmm_node_rmmmmmStage0Signs4_checked))))

theorem mmmm_node_rmmmmmStage0Seeds0_checked :
    (listSlice mmmm_node_rmmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmmStage0Input mmmm_node_rmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmmStage0Seeds1_checked :
    (listSlice mmmm_node_rmmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmmStage0Input mmmm_node_rmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmmStage0Seeds2_checked :
    (listSlice mmmm_node_rmmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmmStage0Input mmmm_node_rmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmmStage0Seeds3_checked :
    (listSlice mmmm_node_rmmmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmmStage0Input mmmm_node_rmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmmStage0Seeds_checked : mmmm_node_rmmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmmStage0Input mmmm_node_rmmmmmStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmmStage0Seeds0_checked, mmmm_node_rmmmmmStage0Seeds1_checked, mmmm_node_rmmmmmStage0Seeds2_checked, mmmm_node_rmmmmmStage0Seeds3_checked]

def mmmm_node_rmmmmmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (166876335021) 1000000000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (408503) 1000000))⟩,
    ⟨29, true, ((mkRat (10527530813) 50000000000))⟩,
    ⟨34, true, ((mkRat (23704284493) 25000000000))⟩,
    ⟨39, true, ((mkRat (2240285613) 6250000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (646117) 1000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (1984120273) 15625000000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨279, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (347) 500))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (197942228729) 200000000000))⟩,
    ⟨37, false, ((mkRat (7290949063) 8000000000))⟩,
    ⟨49, false, ((mkRat (31861570157) 50000000000))⟩,
    ⟨127, false, ((mkRat (155168387) 156250000))⟩,
    ⟨347, false, ((mkRat (161484171271) 200000000000))⟩,
    ⟨27, true, ((mkRat (7931) 20000))⟩,
    ⟨37, true, ((mkRat (146089) 200000))⟩,
    ⟨39, false, ((mkRat (539369) 1000000))⟩,
    ⟨479, false, ((mkRat (435421) 1000000))⟩,
    ⟨39, true, ((mkRat (411769) 1000000))⟩,
    ⟨479, true, ((mkRat (33577) 125000))⟩,
    ⟨29, true, ((mkRat (21777) 100000))⟩,
    ⟨27, true, ((mkRat (40377) 100000))⟩,
    ⟨47, true, ((mkRat (365401) 500000))⟩,
    ⟨49, true, ((mkRat (250901) 500000))⟩,
    ⟨37, true, ((mkRat (783769) 1000000))⟩,
    ⟨479, true, ((mkRat (294541) 1000000))⟩,
    ⟨36, false, ((mkRat (155909) 200000))⟩,
    ⟨467, true, ((mkRat (74821) 500000))⟩,
    ⟨29, true, ((mkRat (47563) 200000))⟩,
    ⟨39, true, ((mkRat (417911) 1000000))⟩,
    ⟨27, true, ((mkRat (84763) 200000))⟩,
    ⟨37, true, ((mkRat (789911) 1000000))⟩,
    ⟨39, true, ((mkRat (209309) 500000))⟩,
    ⟨379, false, ((mkRat (190913) 500000))⟩,
    ⟨78, true, ((mkRat (215047) 1000000))⟩,
    ⟨478, true, ((mkRat (17943) 62500))⟩,
    ⟨37, true, ((mkRat (395309) 500000))⟩,
    ⟨29, true, ((mkRat (60031) 250000))⟩,
    ⟨39, true, ((mkRat (4187) 10000))⟩,
    ⟨27, true, ((mkRat (106531) 250000))⟩,
    ⟨37, true, ((mkRat (7907) 10000))⟩,
    ⟨39, true, ((mkRat (418709) 1000000))⟩,
    ⟨379, false, ((mkRat (381749) 1000000))⟩,
    ⟨78, true, ((mkRat (217407) 1000000))⟩,
    ⟨36, true, ((mkRat (101279) 500000))⟩,
    ⟨478, true, ((mkRat (57499) 200000))⟩,
    ⟨37, true, ((mkRat (790709) 1000000))⟩,
    ⟨29, true, ((mkRat (24039) 100000))⟩,
    ⟨39, true, ((mkRat (41871) 100000))⟩,
    ⟨68, true, ((mkRat (11969) 100000))⟩,
    ⟨27, true, ((mkRat (42639) 100000))⟩,
    ⟨37, true, ((mkRat (79071) 100000))⟩,
    ⟨379, false, ((mkRat (95437) 250000))⟩,
    ⟨78, true, ((mkRat (108747) 500000))⟩,
    ⟨36, true, ((mkRat (202559) 1000000))⟩,
    ⟨478, true, ((mkRat (28751) 100000))⟩,
    ⟨378, false, ((mkRat (48937) 250000))⟩,
    ⟨29, true, ((mkRat (12021) 50000))⟩,
    ⟨27, true, ((mkRat (21321) 50000))⟩,
    ⟨78, true, ((mkRat (217497) 1000000))⟩,
    ⟨478, true, ((mkRat (287511) 1000000))⟩,
    ⟨29, true, ((mkRat (30053) 125000))⟩,
    ⟨27, true, ((mkRat (53303) 125000))⟩,
    ⟨267, true, ((mkRat (5222) 15625))⟩,
    ⟨26, true, ((mkRat (48047) 500000))⟩]
theorem mmmm_node_rmmmmmStage0Records_eq : mmmm_node_rmmmmmStage0Records = mmmm_node_rmmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rmmmmmStage0Area0_checked :
    mmmm_node_rmmmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmmStage0Input mmmm_node_rmmmmmStage0Facts4 mmmm_node_rmmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmmStage0Area1_checked :
    mmmm_node_rmmmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmmStage0Input mmmm_node_rmmmmmStage0Facts4 mmmm_node_rmmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmmStage0Area2_checked :
    mmmm_node_rmmmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmmStage0Input mmmm_node_rmmmmmStage0Facts4 mmmm_node_rmmmmmStage0Records (24,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmmStage0Area3_checked :
    mmmm_node_rmmmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmmStage0Input mmmm_node_rmmmmmStage0Facts4 mmmm_node_rmmmmmStage0Records (36,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmmStage0Area4_checked :
    mmmm_node_rmmmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmmStage0Input mmmm_node_rmmmmmStage0Facts4 mmmm_node_rmmmmmStage0Records (48,3) = true := by
  decide +kernel

theorem mmmm_node_rmmmmmStage0Area_checked :
    mmmm_node_rmmmmmStage0.area.check .mmmm mmmm_node_rmmmmmStage0Input mmmm_node_rmmmmmStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rmmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 3)] mmmm_node_rmmmmmStage0Records_eq (by decide +kernel) mmmm_node_rmmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmmStage0Area0_checked, mmmm_node_rmmmmmStage0Area1_checked, mmmm_node_rmmmmmStage0Area2_checked, mmmm_node_rmmmmmStage0Area3_checked, mmmm_node_rmmmmmStage0Area4_checked]

theorem mmmm_node_rmmmmmStage0Factors0_checked :
    (listSlice mmmm_node_rmmmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmmmmStage0Input mmmm_node_rmmmmmStage0Facts4 mmmm_node_rmmmmmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmmmmStage0Factors1_checked :
    (listSlice mmmm_node_rmmmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmmmmStage0Input mmmm_node_rmmmmmStage0Facts4 mmmm_node_rmmmmmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmmmmStage0Factors2_checked :
    (listSlice mmmm_node_rmmmmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmmmmStage0Input mmmm_node_rmmmmmStage0Facts4 mmmm_node_rmmmmmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmmmmStage0Factors3_checked :
    (listSlice mmmm_node_rmmmmmStage0.coordinate.factors (24,1)).all (CoordinateFactor.check .mmmm mmmm_node_rmmmmmStage0Input mmmm_node_rmmmmmStage0Facts4 mmmm_node_rmmmmmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmmmmStage0Factors_checked : mmmm_node_rmmmmmStage0.coordinate.factors.all (CoordinateFactor.check .mmmm mmmm_node_rmmmmmStage0Input mmmm_node_rmmmmmStage0Facts4 mmmm_node_rmmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmmStage0Factors0_checked, mmmm_node_rmmmmmStage0Factors1_checked, mmmm_node_rmmmmmStage0Factors2_checked, mmmm_node_rmmmmmStage0Factors3_checked]

def mmmm_node_rmmmmmStage0CutData1 : List Cut := (mmmm_node_rmmmmmStage0.coordinate.updates.drop 0).take 5
def mmmm_node_rmmmmmStage0CutBox1 : Box := [((mkRat (408507) 1000000), (mkRat (915153) 1000000)), ((mkRat (53303) 125000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103489) 1000000), (mkRat (113829) 500000)), ((mkRat (52407) 500000), (mkRat (851027) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (879341) 1000000), 1), ((mkRat (9028) 15625), (mkRat (112063) 125000)), ((mkRat (20617) 40000), (mkRat (417011) 500000)), ((mkRat (18991) 50000), (mkRat (86189) 125000)), ((mkRat (25771) 50000), (mkRat (412477) 500000))]
theorem mmmm_node_rmmmmmStage0Cut1_checked : fastRefineBox (mmmm_node_rmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmmStage0Input mmmm_node_rmmmmmStage0CutData1 = some mmmm_node_rmmmmmStage0CutBox1 := by
  decide +kernel

def mmmm_node_rmmmmmStage0CutData2 : List Cut := (mmmm_node_rmmmmmStage0.coordinate.updates.drop 5).take 5
def mmmm_node_rmmmmmStage0CutBox2 : Box := [((mkRat (408507) 1000000), (mkRat (915153) 1000000)), ((mkRat (53303) 125000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103489) 1000000), (mkRat (113829) 500000)), ((mkRat (52407) 500000), (mkRat (416733) 500000)), ((mkRat (34951) 40000), 1), ((mkRat (879341) 1000000), 1), ((mkRat (365947) 500000), (mkRat (112063) 125000)), ((mkRat (20617) 40000), (mkRat (340017) 500000)), ((mkRat (18991) 50000), (mkRat (86189) 125000)), ((mkRat (25771) 50000), (mkRat (672211) 1000000))]
theorem mmmm_node_rmmmmmStage0Cut2_checked : fastRefineBox (mmmm_node_rmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmmStage0CutBox1 mmmm_node_rmmmmmStage0CutData2 = some mmmm_node_rmmmmmStage0CutBox2 := by
  decide +kernel

def mmmm_node_rmmmmmStage0CutData3 : List Cut := (mmmm_node_rmmmmmStage0.coordinate.updates.drop 10).take 5
def mmmm_node_rmmmmmStage0CutBox3 : Box := [((mkRat (408507) 1000000), (mkRat (915153) 1000000)), ((mkRat (53303) 125000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103489) 1000000), (mkRat (113829) 500000)), ((mkRat (212237) 1000000), (mkRat (416733) 500000)), ((mkRat (34951) 40000), 1), ((mkRat (879341) 1000000), 1), ((mkRat (365947) 500000), (mkRat (112063) 125000)), ((mkRat (20617) 40000), (mkRat (340017) 500000)), ((mkRat (543361) 1000000), (mkRat (86189) 125000)), ((mkRat (25771) 50000), (mkRat (672211) 1000000))]
theorem mmmm_node_rmmmmmStage0Cut3_checked : fastRefineBox (mmmm_node_rmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmmStage0CutBox2 mmmm_node_rmmmmmStage0CutData3 = some mmmm_node_rmmmmmStage0CutBox3 := by
  decide +kernel

def mmmm_node_rmmmmmStage0CutData4 : List Cut := (mmmm_node_rmmmmmStage0.coordinate.updates.drop 15).take 5
def mmmm_node_rmmmmmStage0CutBox4 : Box := [((mkRat (408507) 1000000), (mkRat (915153) 1000000)), ((mkRat (53303) 125000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (50811) 500000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (11461) 100000), (mkRat (113829) 500000)), ((mkRat (3329) 15625), (mkRat (415687) 500000)), ((mkRat (34951) 40000), 1), ((mkRat (879341) 1000000), 1), ((mkRat (365947) 500000), (mkRat (112063) 125000)), ((mkRat (20617) 40000), (mkRat (340017) 500000)), ((mkRat (277041) 500000), (mkRat (86189) 125000)), ((mkRat (25771) 50000), (mkRat (672211) 1000000))]
theorem mmmm_node_rmmmmmStage0Cut4_checked : fastRefineBox (mmmm_node_rmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmmStage0CutBox3 mmmm_node_rmmmmmStage0CutData4 = some mmmm_node_rmmmmmStage0CutBox4 := by
  decide +kernel

def mmmm_node_rmmmmmStage0CutData5 : List Cut := (mmmm_node_rmmmmmStage0.coordinate.updates.drop 20).take 5
def mmmm_node_rmmmmmStage0CutBox5 : Box := [((mkRat (408507) 1000000), (mkRat (915153) 1000000)), ((mkRat (53303) 125000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (43233) 200000)), ((mkRat (50811) 500000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (11461) 100000), (mkRat (113829) 500000)), ((mkRat (408507) 1000000), (mkRat (20461) 25000)), ((mkRat (218491) 250000), 1), ((mkRat (879341) 1000000), 1), ((mkRat (365947) 500000), (mkRat (112063) 125000)), ((mkRat (20617) 40000), (mkRat (340017) 500000)), ((mkRat (277041) 500000), (mkRat (86189) 125000)), ((mkRat (25771) 50000), (mkRat (672211) 1000000))]
theorem mmmm_node_rmmmmmStage0Cut5_checked : fastRefineBox (mmmm_node_rmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmmStage0CutBox4 mmmm_node_rmmmmmStage0CutData5 = some mmmm_node_rmmmmmStage0CutBox5 := by
  decide +kernel

def mmmm_node_rmmmmmStage0CutData6 : List Cut := (mmmm_node_rmmmmmStage0.coordinate.updates.drop 25).take 5
def mmmm_node_rmmmmmStage0CutBox6 : Box := [((mkRat (408507) 1000000), (mkRat (915153) 1000000)), ((mkRat (53303) 125000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (43233) 200000)), ((mkRat (50811) 500000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (11461) 100000), (mkRat (113829) 500000)), ((mkRat (408507) 1000000), (mkRat (20461) 25000)), ((mkRat (218491) 250000), 1), ((mkRat (88527) 100000), 1), ((mkRat (732083) 1000000), (mkRat (112063) 125000)), ((mkRat (64439) 125000), (mkRat (679967) 1000000)), ((mkRat (277041) 500000), (mkRat (86189) 125000)), ((mkRat (25771) 50000), (mkRat (336071) 500000))]
theorem mmmm_node_rmmmmmStage0Cut6_checked : fastRefineBox (mmmm_node_rmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmmStage0CutBox5 mmmm_node_rmmmmmStage0CutData6 = some mmmm_node_rmmmmmStage0CutBox6 := by
  decide +kernel

def mmmm_node_rmmmmmStage0CutData7 : List Cut := (mmmm_node_rmmmmmStage0.coordinate.updates.drop 30).take 5
def mmmm_node_rmmmmmStage0CutBox7 : Box := [((mkRat (408507) 1000000), (mkRat (915153) 1000000)), ((mkRat (215113) 500000), (mkRat (916111) 1000000)), ((mkRat (20287) 200000), (mkRat (43233) 200000)), ((mkRat (50811) 500000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (134513) 1000000), (mkRat (113829) 500000)), ((mkRat (408507) 1000000), (mkRat (20461) 25000)), ((mkRat (218491) 250000), 1), ((mkRat (88527) 100000), 1), ((mkRat (732083) 1000000), (mkRat (112063) 125000)), ((mkRat (64439) 125000), (mkRat (679967) 1000000)), ((mkRat (138547) 250000), (mkRat (86189) 125000)), ((mkRat (515507) 1000000), (mkRat (336071) 500000))]
theorem mmmm_node_rmmmmmStage0Cut7_checked : fastRefineBox (mmmm_node_rmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmmStage0CutBox6 mmmm_node_rmmmmmStage0CutData7 = some mmmm_node_rmmmmmStage0CutBox7 := by
  decide +kernel

def mmmm_node_rmmmmmStage0CutData8 : List Cut := (mmmm_node_rmmmmmStage0.coordinate.updates.drop 35).take 3
def mmmm_node_rmmmmmStage0CutBox8 : Box := [((mkRat (408507) 1000000), (mkRat (456703) 500000)), ((mkRat (215113) 500000), (mkRat (916111) 1000000)), ((mkRat (20287) 200000), (mkRat (9907) 50000)), ((mkRat (50811) 500000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (134513) 1000000), (mkRat (113829) 500000)), ((mkRat (408507) 1000000), (mkRat (20461) 25000)), ((mkRat (218491) 250000), 1), ((mkRat (180659) 200000), 1), ((mkRat (732083) 1000000), (mkRat (112063) 125000)), ((mkRat (64439) 125000), (mkRat (679967) 1000000)), ((mkRat (138547) 250000), (mkRat (86189) 125000)), ((mkRat (515507) 1000000), (mkRat (336071) 500000))]
theorem mmmm_node_rmmmmmStage0Cut8_checked : fastRefineBox (mmmm_node_rmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmmStage0CutBox7 mmmm_node_rmmmmmStage0CutData8 = some mmmm_node_rmmmmmStage0CutBox8 := by
  decide +kernel

theorem mmmm_node_rmmmmmStage0Cuts_checked :
    fastRefineBox (mmmm_node_rmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmmStage0Input mmmm_node_rmmmmmStage0.coordinate.updates = some mmmm_node_rmmmmmStage0.coordinate.final := by
  let chunks := mmmm_node_rmmmmmStage0CutData1 ++ (mmmm_node_rmmmmmStage0CutData2 ++ (mmmm_node_rmmmmmStage0CutData3 ++ (mmmm_node_rmmmmmStage0CutData4 ++ (mmmm_node_rmmmmmStage0CutData5 ++ (mmmm_node_rmmmmmStage0CutData6 ++ (mmmm_node_rmmmmmStage0CutData7 ++ (mmmm_node_rmmmmmStage0CutData8)))))))
  have hUpdates : chunks = mmmm_node_rmmmmmStage0.coordinate.updates := by rfl
  have hFinal : mmmm_node_rmmmmmStage0CutBox8 = mmmm_node_rmmmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmmm_node_rmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmmStage0Input updates = some mmmm_node_rmmmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmmm_node_rmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmmm_node_rmmmmmStage0Cut1_checked (fastRefineBox_compose mmmm_node_rmmmmmStage0Cut2_checked (fastRefineBox_compose mmmm_node_rmmmmmStage0Cut3_checked (fastRefineBox_compose mmmm_node_rmmmmmStage0Cut4_checked (fastRefineBox_compose mmmm_node_rmmmmmStage0Cut5_checked (fastRefineBox_compose mmmm_node_rmmmmmStage0Cut6_checked (fastRefineBox_compose mmmm_node_rmmmmmStage0Cut7_checked (mmmm_node_rmmmmmStage0Cut8_checked)))))))))

theorem mmmm_node_rmmmmmStage0Coordinate_checked :
    mmmm_node_rmmmmmStage0.coordinate.check .mmmm mmmm_node_rmmmmmStage0Input mmmm_node_rmmmmmStage0Facts4 mmmm_node_rmmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts mmmm_node_rmmmmmStage0Factors_checked mmmm_node_rmmmmmStage0Cuts_checked

theorem mmmm_node_rmmmmmStage0_checked : mmmm_node_rmmmmmStage0.check .mmmm mmmm_node_rmmmmmStage0Input (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))) = true := by
  exact Stage.check_of_parts mmmm_node_rmmmmmStage0Signs_checked mmmm_node_rmmmmmStage0Area_checked (mmmm_node_rmmmmmStage0Records_eq ▸ mmmm_node_rmmmmmStage0Coordinate_checked)

def mmmm_node_rmmmmmStage1Input : Box := [((mkRat (408507) 1000000), (mkRat (456703) 500000)), ((mkRat (215113) 500000), (mkRat (916111) 1000000)), ((mkRat (20287) 200000), (mkRat (9907) 50000)), ((mkRat (50811) 500000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (134513) 1000000), (mkRat (113829) 500000)), ((mkRat (408507) 1000000), (mkRat (20461) 25000)), ((mkRat (218491) 250000), 1), ((mkRat (180659) 200000), 1), ((mkRat (732083) 1000000), (mkRat (112063) 125000)), ((mkRat (64439) 125000), (mkRat (679967) 1000000)), ((mkRat (138547) 250000), (mkRat (86189) 125000)), ((mkRat (515507) 1000000), (mkRat (336071) 500000))]

def mmmm_node_rmmmmmStage1Facts0 : List SFact := (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))

def mmmm_node_rmmmmmStage1SignData1 : List SignStep := (mmmm_node_rmmmmmStage1.signs.drop 0).take 8
def mmmm_node_rmmmmmStage1Facts1 : List SFact := mmmm_node_rmmmmmStage1SignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmmStage1Facts0
theorem mmmm_node_rmmmmmStage1Signs1_checked :
    replaySigns .mmmm mmmm_node_rmmmmmStage1Input mmmm_node_rmmmmmStage1Facts0 mmmm_node_rmmmmmStage1SignData1 = some mmmm_node_rmmmmmStage1Facts1 := by
  decide +kernel

def mmmm_node_rmmmmmStage1SignData2 : List SignStep := (mmmm_node_rmmmmmStage1.signs.drop 8).take 8
def mmmm_node_rmmmmmStage1Facts2 : List SFact := mmmm_node_rmmmmmStage1SignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmmStage1Facts1
theorem mmmm_node_rmmmmmStage1Signs2_checked :
    replaySigns .mmmm mmmm_node_rmmmmmStage1Input mmmm_node_rmmmmmStage1Facts1 mmmm_node_rmmmmmStage1SignData2 = some mmmm_node_rmmmmmStage1Facts2 := by
  decide +kernel

def mmmm_node_rmmmmmStage1SignData3 : List SignStep := (mmmm_node_rmmmmmStage1.signs.drop 16).take 8
def mmmm_node_rmmmmmStage1Facts3 : List SFact := mmmm_node_rmmmmmStage1SignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmmStage1Facts2
theorem mmmm_node_rmmmmmStage1Signs3_checked :
    replaySigns .mmmm mmmm_node_rmmmmmStage1Input mmmm_node_rmmmmmStage1Facts2 mmmm_node_rmmmmmStage1SignData3 = some mmmm_node_rmmmmmStage1Facts3 := by
  decide +kernel

def mmmm_node_rmmmmmStage1SignData4 : List SignStep := (mmmm_node_rmmmmmStage1.signs.drop 24).take 3
def mmmm_node_rmmmmmStage1Facts4 : List SFact := mmmm_node_rmmmmmStage1SignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmmStage1Facts3
theorem mmmm_node_rmmmmmStage1Signs4_checked :
    replaySigns .mmmm mmmm_node_rmmmmmStage1Input mmmm_node_rmmmmmStage1Facts3 mmmm_node_rmmmmmStage1SignData4 = some mmmm_node_rmmmmmStage1Facts4 := by
  decide +kernel

theorem mmmm_node_rmmmmmStage1Signs_checked :
    replaySigns .mmmm mmmm_node_rmmmmmStage1Input mmmm_node_rmmmmmStage1Facts0 mmmm_node_rmmmmmStage1.signs = some mmmm_node_rmmmmmStage1Facts4 := by
  let chunks := mmmm_node_rmmmmmStage1SignData1 ++ (mmmm_node_rmmmmmStage1SignData2 ++ (mmmm_node_rmmmmmStage1SignData3 ++ (mmmm_node_rmmmmmStage1SignData4)))
  have hSteps : chunks = mmmm_node_rmmmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmmm mmmm_node_rmmmmmStage1Input mmmm_node_rmmmmmStage1Facts0 steps = some mmmm_node_rmmmmmStage1Facts4)
    hSteps (replaySigns_compose mmmm_node_rmmmmmStage1Signs1_checked (replaySigns_compose mmmm_node_rmmmmmStage1Signs2_checked (replaySigns_compose mmmm_node_rmmmmmStage1Signs3_checked (mmmm_node_rmmmmmStage1Signs4_checked))))

theorem mmmm_node_rmmmmmStage1Seeds0_checked :
    (listSlice mmmm_node_rmmmmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmmStage1Input mmmm_node_rmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmmStage1Seeds1_checked :
    (listSlice mmmm_node_rmmmmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmmStage1Input mmmm_node_rmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmmStage1Seeds2_checked :
    (listSlice mmmm_node_rmmmmmStage1.area.seeds (16,6)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmmStage1Input mmmm_node_rmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmmStage1Seeds_checked : mmmm_node_rmmmmmStage1.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmmStage1Input mmmm_node_rmmmmmStage1Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmmStage1Seeds0_checked, mmmm_node_rmmmmmStage1Seeds1_checked, mmmm_node_rmmmmmStage1Seeds2_checked]

def mmmm_node_rmmmmmStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (23872296097) 25000000000))⟩,
    ⟨39, true, ((mkRat (2368044327) 6250000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (347) 500))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨37, false, ((mkRat (45567473083) 50000000000))⟩,
    ⟨347, false, ((mkRat (80725102757) 100000000000))⟩,
    ⟨38, false, ((mkRat (10787) 20000))⟩,
    ⟨37, true, ((mkRat (750887) 1000000))⟩,
    ⟨39, false, ((mkRat (10787) 20000))⟩,
    ⟨39, true, ((mkRat (416533) 1000000))⟩,
    ⟨47, true, ((mkRat (368771) 500000))⟩,
    ⟨48, true, ((mkRat (694541) 1000000))⟩,
    ⟨49, true, ((mkRat (508541) 1000000))⟩,
    ⟨479, true, ((mkRat (29661) 100000))⟩,
    ⟨478, true, ((mkRat (300447) 1000000))⟩]
theorem mmmm_node_rmmmmmStage1Records_eq : mmmm_node_rmmmmmStage1Records = mmmm_node_rmmmmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rmmmmmStage1Area0_checked :
    mmmm_node_rmmmmmStage1.area.checkSlice .mmmm mmmm_node_rmmmmmStage1Input mmmm_node_rmmmmmStage1Facts4 mmmm_node_rmmmmmStage1Records (0,9) = true := by
  decide +kernel

theorem mmmm_node_rmmmmmStage1Area_checked :
    mmmm_node_rmmmmmStage1.area.check .mmmm mmmm_node_rmmmmmStage1Input mmmm_node_rmmmmmStage1Facts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rmmmmmStage1Records [(0, 9)] mmmm_node_rmmmmmStage1Records_eq (by decide +kernel) mmmm_node_rmmmmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmmStage1Area0_checked]

theorem mmmm_node_rmmmmmStage1Factors0_checked :
    (listSlice mmmm_node_rmmmmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmmmmStage1Input mmmm_node_rmmmmmStage1Facts4 mmmm_node_rmmmmmStage1Records) = true := by
  decide +kernel

theorem mmmm_node_rmmmmmStage1Factors1_checked :
    (listSlice mmmm_node_rmmmmmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmmmmStage1Input mmmm_node_rmmmmmStage1Facts4 mmmm_node_rmmmmmStage1Records) = true := by
  decide +kernel

theorem mmmm_node_rmmmmmStage1Factors2_checked :
    (listSlice mmmm_node_rmmmmmStage1.coordinate.factors (16,3)).all (CoordinateFactor.check .mmmm mmmm_node_rmmmmmStage1Input mmmm_node_rmmmmmStage1Facts4 mmmm_node_rmmmmmStage1Records) = true := by
  decide +kernel

theorem mmmm_node_rmmmmmStage1Factors_checked : mmmm_node_rmmmmmStage1.coordinate.factors.all (CoordinateFactor.check .mmmm mmmm_node_rmmmmmStage1Input mmmm_node_rmmmmmStage1Facts4 mmmm_node_rmmmmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmmStage1Factors0_checked, mmmm_node_rmmmmmStage1Factors1_checked, mmmm_node_rmmmmmStage1Factors2_checked]

def mmmm_node_rmmmmmStage1CutData1 : List Cut := (mmmm_node_rmmmmmStage1.coordinate.updates.drop 0).take 5
def mmmm_node_rmmmmmStage1CutBox1 : Box := [((mkRat (408507) 1000000), (mkRat (456703) 500000)), ((mkRat (93873) 200000), (mkRat (228791) 250000)), ((mkRat (25379) 250000), (mkRat (9907) 50000)), ((mkRat (12727) 125000), (mkRat (56897) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (134513) 1000000), (mkRat (113829) 500000)), ((mkRat (408507) 1000000), (mkRat (20461) 25000)), ((mkRat (218491) 250000), 1), ((mkRat (180659) 200000), 1), ((mkRat (732083) 1000000), (mkRat (112063) 125000)), ((mkRat (64439) 125000), (mkRat (679967) 1000000)), ((mkRat (138547) 250000), (mkRat (86189) 125000)), ((mkRat (515507) 1000000), (mkRat (336071) 500000))]
theorem mmmm_node_rmmmmmStage1Cut1_checked : fastRefineBox (mmmm_node_rmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmmStage1Input mmmm_node_rmmmmmStage1CutData1 = some mmmm_node_rmmmmmStage1CutBox1 := by
  decide +kernel

def mmmm_node_rmmmmmStage1CutData2 : List Cut := (mmmm_node_rmmmmmStage1.coordinate.updates.drop 5).take 5
def mmmm_node_rmmmmmStage1CutBox2 : Box := [((mkRat (408507) 1000000), (mkRat (227023) 250000)), ((mkRat (93873) 200000), (mkRat (228791) 250000)), ((mkRat (25379) 250000), (mkRat (9907) 50000)), ((mkRat (12727) 125000), (mkRat (56897) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (134513) 1000000), (mkRat (56897) 250000)), ((mkRat (408507) 1000000), (mkRat (408829) 500000)), ((mkRat (218557) 250000), 1), ((mkRat (56461) 62500), 1), ((mkRat (732083) 1000000), (mkRat (112063) 125000)), ((mkRat (64439) 125000), (mkRat (679967) 1000000)), ((mkRat (138547) 250000), (mkRat (86189) 125000)), ((mkRat (515507) 1000000), (mkRat (336071) 500000))]
theorem mmmm_node_rmmmmmStage1Cut2_checked : fastRefineBox (mmmm_node_rmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmmStage1CutBox1 mmmm_node_rmmmmmStage1CutData2 = some mmmm_node_rmmmmmStage1CutBox2 := by
  decide +kernel

def mmmm_node_rmmmmmStage1CutData3 : List Cut := (mmmm_node_rmmmmmStage1.coordinate.updates.drop 10).take 5
def mmmm_node_rmmmmmStage1CutBox3 : Box := [((mkRat (408633) 1000000), (mkRat (227023) 250000)), ((mkRat (93873) 200000), (mkRat (228791) 250000)), ((mkRat (25379) 250000), (mkRat (9907) 50000)), ((mkRat (12727) 125000), (mkRat (56897) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (134513) 1000000), (mkRat (56897) 250000)), ((mkRat (408507) 1000000), (mkRat (408829) 500000)), ((mkRat (218557) 250000), 1), ((mkRat (56461) 62500), 1), ((mkRat (746731) 1000000), (mkRat (896493) 1000000)), ((mkRat (128921) 250000), (mkRat (83187) 125000)), ((mkRat (138547) 250000), (mkRat (86189) 125000)), ((mkRat (515507) 1000000), (mkRat (336071) 500000))]
theorem mmmm_node_rmmmmmStage1Cut3_checked : fastRefineBox (mmmm_node_rmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmmStage1CutBox2 mmmm_node_rmmmmmStage1CutData3 = some mmmm_node_rmmmmmStage1CutBox3 := by
  decide +kernel

def mmmm_node_rmmmmmStage1CutData4 : List Cut := (mmmm_node_rmmmmmStage1.coordinate.updates.drop 15).take 5
def mmmm_node_rmmmmmStage1CutBox4 : Box := [((mkRat (408633) 1000000), (mkRat (227023) 250000)), ((mkRat (93873) 200000), (mkRat (181677) 200000)), ((mkRat (25379) 250000), (mkRat (9907) 50000)), ((mkRat (12727) 125000), (mkRat (56897) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (2103) 15625), (mkRat (56897) 250000)), ((mkRat (408507) 1000000), (mkRat (408829) 500000)), ((mkRat (218557) 250000), 1), ((mkRat (56461) 62500), 1), ((mkRat (746731) 1000000), (mkRat (896493) 1000000)), ((mkRat (128921) 250000), (mkRat (83187) 125000)), ((mkRat (138547) 250000), (mkRat (689477) 1000000)), ((mkRat (128921) 250000), (mkRat (669767) 1000000))]
theorem mmmm_node_rmmmmmStage1Cut4_checked : fastRefineBox (mmmm_node_rmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmmStage1CutBox3 mmmm_node_rmmmmmStage1CutData4 = some mmmm_node_rmmmmmStage1CutBox4 := by
  decide +kernel

def mmmm_node_rmmmmmStage1CutData5 : List Cut := (mmmm_node_rmmmmmStage1.coordinate.updates.drop 20).take 5
def mmmm_node_rmmmmmStage1CutBox5 : Box := [((mkRat (408633) 1000000), (mkRat (227023) 250000)), ((mkRat (93873) 200000), (mkRat (181677) 200000)), ((mkRat (102379) 1000000), (mkRat (9907) 50000)), ((mkRat (25603) 250000), (mkRat (113423) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (2103) 15625), (mkRat (56897) 250000)), ((mkRat (408507) 1000000), (mkRat (408829) 500000)), ((mkRat (218557) 250000), 1), ((mkRat (56461) 62500), 1), ((mkRat (149409) 200000), (mkRat (896493) 1000000)), ((mkRat (128921) 250000), (mkRat (83187) 125000)), ((mkRat (112209) 200000), (mkRat (689477) 1000000)), ((mkRat (128921) 250000), (mkRat (669767) 1000000))]
theorem mmmm_node_rmmmmmStage1Cut5_checked : fastRefineBox (mmmm_node_rmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmmStage1CutBox4 mmmm_node_rmmmmmStage1CutData5 = some mmmm_node_rmmmmmStage1CutBox5 := by
  decide +kernel

def mmmm_node_rmmmmmStage1CutData6 : List Cut := (mmmm_node_rmmmmmStage1.coordinate.updates.drop 25).take 5
def mmmm_node_rmmmmmStage1CutBox6 : Box := [((mkRat (408633) 1000000), (mkRat (28377) 31250)), ((mkRat (93873) 200000), (mkRat (181677) 200000)), ((mkRat (102379) 1000000), (mkRat (198067) 1000000)), ((mkRat (25603) 250000), (mkRat (113423) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (2103) 15625), (mkRat (56897) 250000)), ((mkRat (408633) 1000000), (mkRat (814719) 1000000)), ((mkRat (437783) 500000), 1), ((mkRat (56461) 62500), 1), ((mkRat (149409) 200000), (mkRat (896493) 1000000)), ((mkRat (128921) 250000), (mkRat (83187) 125000)), ((mkRat (112209) 200000), (mkRat (689477) 1000000)), ((mkRat (128921) 250000), (mkRat (669767) 1000000))]
theorem mmmm_node_rmmmmmStage1Cut6_checked : fastRefineBox (mmmm_node_rmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmmStage1CutBox5 mmmm_node_rmmmmmStage1CutData6 = some mmmm_node_rmmmmmStage1CutBox6 := by
  decide +kernel

def mmmm_node_rmmmmmStage1CutData7 : List Cut := (mmmm_node_rmmmmmStage1.coordinate.updates.drop 30).take 5
def mmmm_node_rmmmmmStage1CutBox7 : Box := [((mkRat (409969) 1000000), (mkRat (28377) 31250)), ((mkRat (93873) 200000), (mkRat (181677) 200000)), ((mkRat (102379) 1000000), (mkRat (198067) 1000000)), ((mkRat (25603) 250000), (mkRat (113423) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (2103) 15625), (mkRat (113423) 500000)), ((mkRat (408633) 1000000), (mkRat (814719) 1000000)), ((mkRat (437783) 500000), 1), ((mkRat (113039) 125000), 1), ((mkRat (149409) 200000), (mkRat (896393) 1000000)), ((mkRat (128921) 250000), (mkRat (665273) 1000000)), ((mkRat (112209) 200000), (mkRat (689477) 1000000)), ((mkRat (128921) 250000), (mkRat (669767) 1000000))]
theorem mmmm_node_rmmmmmStage1Cut7_checked : fastRefineBox (mmmm_node_rmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmmStage1CutBox6 mmmm_node_rmmmmmStage1CutData7 = some mmmm_node_rmmmmmStage1CutBox7 := by
  decide +kernel

def mmmm_node_rmmmmmStage1CutData8 : List Cut := (mmmm_node_rmmmmmStage1.coordinate.updates.drop 35).take 5
def mmmm_node_rmmmmmStage1CutBox8 : Box := [((mkRat (409969) 1000000), (mkRat (28377) 31250)), ((mkRat (93873) 200000), (mkRat (4539) 5000)), ((mkRat (102379) 1000000), (mkRat (198067) 1000000)), ((mkRat (25603) 250000), (mkRat (113423) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (2103) 15625), (mkRat (113423) 500000)), ((mkRat (408633) 1000000), (mkRat (814719) 1000000)), ((mkRat (437783) 500000), 1), ((mkRat (113039) 125000), 1), ((mkRat (186987) 250000), (mkRat (896393) 1000000)), ((mkRat (258411) 500000), (mkRat (665273) 1000000)), ((mkRat (112209) 200000), (mkRat (689179) 1000000)), ((mkRat (128921) 250000), (mkRat (167387) 250000))]
theorem mmmm_node_rmmmmmStage1Cut8_checked : fastRefineBox (mmmm_node_rmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmmStage1CutBox7 mmmm_node_rmmmmmStage1CutData8 = some mmmm_node_rmmmmmStage1CutBox8 := by
  decide +kernel

def mmmm_node_rmmmmmStage1CutData9 : List Cut := (mmmm_node_rmmmmmStage1.coordinate.updates.drop 40).take 5
def mmmm_node_rmmmmmStage1CutBox9 : Box := [((mkRat (409969) 1000000), (mkRat (28377) 31250)), ((mkRat (234769) 500000), (mkRat (4539) 5000)), ((mkRat (20489) 200000), (mkRat (198067) 1000000)), ((mkRat (25603) 250000), (mkRat (113423) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (2107) 15625), (mkRat (113423) 500000)), ((mkRat (408633) 1000000), (mkRat (814719) 1000000)), ((mkRat (437783) 500000), 1), ((mkRat (113039) 125000), 1), ((mkRat (186987) 250000), (mkRat (896393) 1000000)), ((mkRat (258411) 500000), (mkRat (665273) 1000000)), ((mkRat (561469) 1000000), (mkRat (689179) 1000000)), ((mkRat (258411) 500000), (mkRat (167387) 250000))]
theorem mmmm_node_rmmmmmStage1Cut9_checked : fastRefineBox (mmmm_node_rmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmmStage1CutBox8 mmmm_node_rmmmmmStage1CutData9 = some mmmm_node_rmmmmmStage1CutBox9 := by
  decide +kernel

def mmmm_node_rmmmmmStage1CutData10 : List Cut := (mmmm_node_rmmmmmStage1.coordinate.updates.drop 45).take 5
def mmmm_node_rmmmmmStage1CutBox10 : Box := [((mkRat (409969) 1000000), (mkRat (907789) 1000000)), ((mkRat (234769) 500000), (mkRat (4539) 5000)), ((mkRat (20489) 200000), (mkRat (198067) 1000000)), ((mkRat (25603) 250000), (mkRat (226789) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (2107) 15625), (mkRat (113423) 500000)), ((mkRat (409969) 1000000), (mkRat (808811) 1000000)), ((mkRat (875623) 1000000), 1), ((mkRat (113039) 125000), 1), ((mkRat (186987) 250000), (mkRat (896393) 1000000)), ((mkRat (258411) 500000), (mkRat (665273) 1000000)), ((mkRat (561469) 1000000), (mkRat (689179) 1000000)), ((mkRat (258411) 500000), (mkRat (167387) 250000))]
theorem mmmm_node_rmmmmmStage1Cut10_checked : fastRefineBox (mmmm_node_rmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmmStage1CutBox9 mmmm_node_rmmmmmStage1CutData10 = some mmmm_node_rmmmmmStage1CutBox10 := by
  decide +kernel

def mmmm_node_rmmmmmStage1CutData11 : List Cut := (mmmm_node_rmmmmmStage1.coordinate.updates.drop 50).take 5
def mmmm_node_rmmmmmStage1CutBox11 : Box := [((mkRat (51259) 125000), (mkRat (907789) 1000000)), ((mkRat (234769) 500000), (mkRat (4539) 5000)), ((mkRat (20489) 200000), (mkRat (197829) 1000000)), ((mkRat (25603) 250000), (mkRat (226789) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (2107) 15625), (mkRat (226789) 1000000)), ((mkRat (409969) 1000000), (mkRat (808811) 1000000)), ((mkRat (875623) 1000000), 1), ((mkRat (113077) 125000), 1), ((mkRat (149599) 200000), (mkRat (896393) 1000000)), ((mkRat (258411) 500000), (mkRat (665273) 1000000)), ((mkRat (561469) 1000000), (mkRat (689179) 1000000)), ((mkRat (258411) 500000), (mkRat (167387) 250000))]
theorem mmmm_node_rmmmmmStage1Cut11_checked : fastRefineBox (mmmm_node_rmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmmStage1CutBox10 mmmm_node_rmmmmmStage1CutData11 = some mmmm_node_rmmmmmStage1CutBox11 := by
  decide +kernel

def mmmm_node_rmmmmmStage1CutData12 : List Cut := (mmmm_node_rmmmmmStage1.coordinate.updates.drop 55).take 5
def mmmm_node_rmmmmmStage1CutBox12 : Box := [((mkRat (51259) 125000), (mkRat (907789) 1000000)), ((mkRat (234769) 500000), (mkRat (453849) 500000)), ((mkRat (20489) 200000), (mkRat (197829) 1000000)), ((mkRat (25603) 250000), (mkRat (226789) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (26997) 200000), (mkRat (226789) 1000000)), ((mkRat (409969) 1000000), (mkRat (808811) 1000000)), ((mkRat (875623) 1000000), 1), ((mkRat (113077) 125000), 1), ((mkRat (149599) 200000), (mkRat (896393) 1000000)), ((mkRat (516881) 1000000), (mkRat (665273) 1000000)), ((mkRat (561469) 1000000), (mkRat (172289) 250000)), ((mkRat (64611) 125000), (mkRat (167387) 250000))]
theorem mmmm_node_rmmmmmStage1Cut12_checked : fastRefineBox (mmmm_node_rmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmmStage1CutBox11 mmmm_node_rmmmmmStage1CutData12 = some mmmm_node_rmmmmmStage1CutBox12 := by
  decide +kernel

theorem mmmm_node_rmmmmmStage1Cuts_checked :
    fastRefineBox (mmmm_node_rmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmmStage1Input mmmm_node_rmmmmmStage1.coordinate.updates = some mmmm_node_rmmmmmStage1.coordinate.final := by
  let chunks := mmmm_node_rmmmmmStage1CutData1 ++ (mmmm_node_rmmmmmStage1CutData2 ++ (mmmm_node_rmmmmmStage1CutData3 ++ (mmmm_node_rmmmmmStage1CutData4 ++ (mmmm_node_rmmmmmStage1CutData5 ++ (mmmm_node_rmmmmmStage1CutData6 ++ (mmmm_node_rmmmmmStage1CutData7 ++ (mmmm_node_rmmmmmStage1CutData8 ++ (mmmm_node_rmmmmmStage1CutData9 ++ (mmmm_node_rmmmmmStage1CutData10 ++ (mmmm_node_rmmmmmStage1CutData11 ++ (mmmm_node_rmmmmmStage1CutData12)))))))))))
  have hUpdates : chunks = mmmm_node_rmmmmmStage1.coordinate.updates := by rfl
  have hFinal : mmmm_node_rmmmmmStage1CutBox12 = mmmm_node_rmmmmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmmm_node_rmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmmStage1Input updates = some mmmm_node_rmmmmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmmm_node_rmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose mmmm_node_rmmmmmStage1Cut1_checked (fastRefineBox_compose mmmm_node_rmmmmmStage1Cut2_checked (fastRefineBox_compose mmmm_node_rmmmmmStage1Cut3_checked (fastRefineBox_compose mmmm_node_rmmmmmStage1Cut4_checked (fastRefineBox_compose mmmm_node_rmmmmmStage1Cut5_checked (fastRefineBox_compose mmmm_node_rmmmmmStage1Cut6_checked (fastRefineBox_compose mmmm_node_rmmmmmStage1Cut7_checked (fastRefineBox_compose mmmm_node_rmmmmmStage1Cut8_checked (fastRefineBox_compose mmmm_node_rmmmmmStage1Cut9_checked (fastRefineBox_compose mmmm_node_rmmmmmStage1Cut10_checked (fastRefineBox_compose mmmm_node_rmmmmmStage1Cut11_checked (mmmm_node_rmmmmmStage1Cut12_checked)))))))))))))

theorem mmmm_node_rmmmmmStage1Coordinate_checked :
    mmmm_node_rmmmmmStage1.coordinate.check .mmmm mmmm_node_rmmmmmStage1Input mmmm_node_rmmmmmStage1Facts4 mmmm_node_rmmmmmStage1Records = true := by
  exact CoordinateStage.check_of_parts mmmm_node_rmmmmmStage1Factors_checked mmmm_node_rmmmmmStage1Cuts_checked

theorem mmmm_node_rmmmmmStage1_checked : mmmm_node_rmmmmmStage1.check .mmmm mmmm_node_rmmmmmStage1Input (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))) = true := by
  exact Stage.check_of_parts mmmm_node_rmmmmmStage1Signs_checked mmmm_node_rmmmmmStage1Area_checked (mmmm_node_rmmmmmStage1Records_eq ▸ mmmm_node_rmmmmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
