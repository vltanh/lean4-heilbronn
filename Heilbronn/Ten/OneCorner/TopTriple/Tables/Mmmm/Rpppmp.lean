module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpppmp of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rpppmpStage0 : Stage :=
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
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 8), [], 7, ((1, 7, 8), false)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .quadrilateral ⟨(0, 2, 3, 7), [6, 8], 9, ((0, 7, 9), true), ((mkRat (3155608887) 3125000000))⟩,
    .plucker ⟨0, 1, 7, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨6, 0, 1, 3, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 0, 1, 3, 9⟩ ((1, 6, 9), true),
    .plucker ⟨7, 0, 3, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (166876335021) 1000000000000))),
    (.floor (0, 1, 3) false, ((mkRat (408507) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (14277728157) 40000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (408503) 1000000))),
    (.floor (0, 3, 4) true, ((mkRat (23704284493) 25000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.floor (0, 4, 7) false, ((mkRat (646117) 1000000))),
    (.floor (0, 4, 8) false, ((mkRat (96980054881) 250000000000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (65224017) 312500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (197942228729) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (7290949063) 8000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (36454815217) 40000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (33768915839) 40000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (10334381209) 15625000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (179713) 200000))),
    (.cap (1, 3, 8) true .box, ((mkRat (10950098067) 15625000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (161484171271) 200000000000)))], #[⟨.relation (.fan (0, 3, 7) 8), [30, 23, 12], ⟨areaIndex (0, 3, 8), false, ((mkRat (725369) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [8, 11, 7, 12, 37], ⟨areaIndex (0, 6, 7), true, ((mkRat (100901) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [18, 1, 15, 6, 33], ⟨areaIndex (0, 3, 6), true, ((mkRat (190763) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [14, 38, 18, 3, 15, 9, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (26649) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [20, 13, 26, 8, 21, 12, 31], ⟨areaIndex (3, 8, 9), true, ((mkRat (108779) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [24, 1, 11, 14, 10, 15, 35], ⟨areaIndex (0, 4, 6), true, ((mkRat (50227) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [19, 6, 30], ⟨areaIndex (0, 4, 7), true, ((mkRat (365401) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [19, 6, 31], ⟨areaIndex (0, 3, 7), true, ((mkRat (1827) 2500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [20, 6, 32], ⟨areaIndex (0, 3, 8), true, ((mkRat (95737) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [18, 15, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (63849) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [21, 41, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (294779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [29, 18, 42, 39, 44, 19], ⟨areaIndex (3, 6, 7), true, ((mkRat (50609) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 3, true⟩, [30, 23, 12, 45, 1, 34], ⟨areaIndex (1, 3, 8), false, ((mkRat (673493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 3, 4, false⟩, [30, 23, 12, 45, 6, 36], ⟨areaIndex (3, 4, 8), false, ((mkRat (13647) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 7, true⟩, [37, 22, 11, 39, 44, 12], ⟨areaIndex (0, 6, 7), true, ((mkRat (59077) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 2, false⟩, [33, 18, 40, 15, 0, 4, 5], ⟨areaIndex (0, 2, 6), true, ((mkRat (591) 4000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, true⟩, [50, 26, 41, 21, 29, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (388031) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [44, 2, 43, 1, 29], ⟨areaIndex (0, 1, 7), true, ((mkRat (46289) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [23, 54, 16, 12, 30], ⟨areaIndex (1, 7, 8), true, ((mkRat (108607) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [46, 51, 18, 54, 15, 43, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (123) 800))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [47, 13, 26, 44, 21, 12, 31], ⟨areaIndex (3, 8, 9), true, ((mkRat (3567) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [21, 6, 53], ⟨areaIndex (0, 4, 9), true, ((mkRat (265109) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [18, 15, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (1359) 4000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [21, 57, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (18759) 62500))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [59, 51, 18, 54, 15, 43, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (156409) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [60, 13, 26, 44, 21, 12, 31], ⟨areaIndex (3, 8, 9), true, ((mkRat (114691) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [6, 27, 21, 12, 58, 23, 53], ⟨areaIndex (4, 7, 8), true, ((mkRat (156539) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [18, 15, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (342409) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [21, 62, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (300691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [50, 26, 62, 21, 19, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (144903) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [64, 51, 18, 54, 15, 43, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (156753) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [65, 13, 26, 44, 21, 12, 31], ⟨areaIndex (3, 8, 9), true, ((mkRat (114747) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [65, 6, 37], ⟨areaIndex (0, 4, 8), true, ((mkRat (523493) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [18, 15, 67], ⟨areaIndex (1, 3, 4), true, ((mkRat (342753) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [21, 68, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (300747) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [70, 51, 18, 54, 15, 43, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (78399) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [71, 13, 26, 44, 21, 12, 31], ⟨areaIndex (3, 8, 9), true, ((mkRat (114753) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [24, 1, 11, 70, 69, 15, 49], ⟨areaIndex (0, 4, 6), true, ((mkRat (288843) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [71, 6, 37], ⟨areaIndex (0, 4, 8), true, ((mkRat (523549) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [71, 6, 32], ⟨areaIndex (0, 3, 8), true, ((mkRat (80939) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [18, 15, 72], ⟨areaIndex (1, 3, 4), true, ((mkRat (171399) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [21, 73, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (300753) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [23, 73, 27], ⟨areaIndex (3, 7, 9), true, ((mkRat (300753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [29, 18, 74, 39, 76, 78], ⟨areaIndex (3, 6, 8), true, ((mkRat (23999) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [37, 80, 11, 39, 13, 79, 27], ⟨areaIndex (6, 7, 9), true, ((mkRat (29909) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [66, 25, 81], ⟨areaIndex (4, 6, 7), true, ((mkRat (357539) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [77, 51, 18, 54, 15, 43, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (39201) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [78, 13, 26, 44, 21, 12, 31], ⟨areaIndex (3, 8, 9), true, ((mkRat (57377) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [24, 1, 11, 77, 75, 15, 49], ⟨areaIndex (0, 4, 6), true, ((mkRat (288857) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [78, 6, 37], ⟨areaIndex (0, 4, 8), true, ((mkRat (104711) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [78, 6, 32], ⟨areaIndex (0, 3, 8), true, ((mkRat (404701) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [18, 15, 83], ⟨areaIndex (1, 3, 4), true, ((mkRat (85701) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [21, 84, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (150377) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [23, 84, 27], ⟨areaIndex (3, 7, 9), true, ((mkRat (150377) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [29, 18, 85, 39, 87, 89], ⟨areaIndex (3, 6, 8), true, ((mkRat (95997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 7, true⟩, [37, 91, 11, 39, 54, 16, 55], ⟨areaIndex (1, 6, 7), true, ((mkRat (43659) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 1, true⟩, [34, 48, 92, 15, 1, 54], ⟨areaIndex (0, 1, 6), true, ((mkRat (4299) 31250))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [88, 51, 18, 54, 15, 43, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (31361) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [24, 1, 11, 88, 86, 15, 49], ⟨areaIndex (0, 4, 6), true, ((mkRat (288859) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [18, 15, 94], ⟨areaIndex (1, 3, 4), true, ((mkRat (68561) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [96, 29, 28], ⟨areaIndex (0, 1, 3), false, ((mkRat (855623) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 97 (0, 1, 3) false, [((mkRat (855623) 1000000), []), (-1, [0])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 19 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 96 (1, 3, 4) true, [((mkRat (131439) 200000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 52 (0, 2, 6) true, [((mkRat (-591) 4000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 48 (3, 6, 7) false, [((mkRat (-50609) 250000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 82 (4, 6, 7) true, [((mkRat (-357539) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 93 (0, 1, 6) false, [((mkRat (-4299) 31250), []), (1, [0, 6])]⟩,
    ⟨.endpoint 63 (4, 7, 8) false, [((mkRat (-156539) 1000000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 89 (3, 4, 8) false, [((mkRat (-650377) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 90 (3, 7, 9) true, [((mkRat (-150377) 500000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 21 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 26 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 51 (0, 6, 7) true, [((mkRat (-59077) 500000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 15 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 95 (0, 4, 6) false, [((mkRat (-288859) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 24 (4, 6, 8) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 17 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 27 (7, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [8, 11]), (1, [8, 13]), (1, [9, 10]), (-1, [9, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 23 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩],
    [⟨0, 0, false, ((mkRat (855623) 1000000))⟩,
    ⟨1, 3, true, ((mkRat (27173) 250000))⟩,
    ⟨2, 2, false, ((mkRat (22137) 100000))⟩,
    ⟨2, 8, true, ((mkRat (440517) 500000))⟩,
    ⟨2, 9, true, ((mkRat (176013) 200000))⟩,
    ⟨3, 0, false, ((mkRat (821013) 1000000))⟩,
    ⟨4, 7, true, ((mkRat (80579) 500000))⟩,
    ⟨5, 6, false, ((mkRat (96839) 125000))⟩,
    ⟨6, 7, false, ((mkRat (599561) 1000000))⟩,
    ⟨7, 6, true, ((mkRat (83779) 500000))⟩,
    ⟨8, 11, false, ((mkRat (206093) 250000))⟩,
    ⟨9, 10, true, ((mkRat (308803) 500000))⟩,
    ⟨9, 11, true, ((mkRat (543203) 1000000))⟩,
    ⟨10, 12, false, ((mkRat (41581) 62500))⟩,
    ⟨11, 12, true, ((mkRat (192911) 500000))⟩,
    ⟨11, 13, true, ((mkRat (108641) 200000))⟩,
    ⟨12, 13, false, ((mkRat (820171) 1000000))⟩,
    ⟨13, 6, true, ((mkRat (260139) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (131807) 500000))⟩,
    ⟨15, 6, true, ((mkRat (317511) 1000000))⟩,
    ⟨16, 7, false, ((mkRat (599303) 1000000))⟩,
    ⟨17, 1, true, ((mkRat (420111) 1000000))⟩,
    ⟨1, 3, true, ((mkRat (56637) 500000))⟩,
    ⟨18, 1, false, ((mkRat (914383) 1000000))⟩,
    ⟨2, 2, false, ((mkRat (108673) 500000))⟩,
    ⟨2, 8, true, ((mkRat (55351) 62500))⟩,
    ⟨2, 9, true, ((mkRat (884089) 1000000))⟩,
    ⟨6, 7, false, ((mkRat (149197) 250000))⟩,
    ⟨8, 11, false, ((mkRat (164693) 200000))⟩,
    ⟨9, 10, true, ((mkRat (622187) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (272743) 500000))⟩,
    ⟨11, 12, true, ((mkRat (49279) 125000))⟩,
    ⟨11, 13, true, ((mkRat (545487) 1000000))⟩,
    ⟨12, 13, false, ((mkRat (163587) 200000))⟩,
    ⟨19, 11, false, ((mkRat (82081) 100000))⟩,
    ⟨13, 6, true, ((mkRat (175807) 500000))⟩,
    ⟨16, 7, false, ((mkRat (117851) 200000))⟩,
    ⟨17, 1, true, ((mkRat (427889) 1000000))⟩,
    ⟨17, 2, true, ((mkRat (101707) 1000000))⟩,
    ⟨18, 1, false, ((mkRat (912939) 1000000))⟩,
    ⟨2, 3, false, ((mkRat (7107) 31250))⟩,
    ⟨2, 8, true, ((mkRat (17717) 20000))⟩,
    ⟨2, 9, true, ((mkRat (884361) 1000000))⟩,
    ⟨3, 0, false, ((mkRat (164143) 200000))⟩,
    ⟨5, 6, false, ((mkRat (193661) 250000))⟩,
    ⟨20, 10, false, ((mkRat (896471) 1000000))⟩,
    ⟨9, 10, true, ((mkRat (312481) 500000))⟩,
    ⟨9, 11, true, ((mkRat (3411) 6250))⟩,
    ⟨10, 12, false, ((mkRat (332597) 500000))⟩,
    ⟨11, 12, true, ((mkRat (99131) 250000))⟩,
    ⟨11, 13, true, ((mkRat (3411) 6250))⟩,
    ⟨12, 13, false, ((mkRat (816451) 1000000))⟩,
    ⟨19, 11, false, ((mkRat (819803) 1000000))⟩,
    ⟨13, 6, true, ((mkRat (87919) 250000))⟩,
    ⟨14, 7, true, ((mkRat (131923) 500000))⟩,
    ⟨16, 7, false, ((mkRat (588917) 1000000))⟩],
    [((mkRat (408507) 1000000), (mkRat (164143) 200000)), ((mkRat (427889) 1000000), (mkRat (912939) 1000000)), ((mkRat (101707) 1000000), (mkRat (108673) 500000)), ((mkRat (56637) 500000), (mkRat (7107) 31250)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (87919) 250000), (mkRat (193661) 250000)), ((mkRat (131923) 500000), (mkRat (588917) 1000000)), ((mkRat (17717) 20000), 1), ((mkRat (884361) 1000000), 1), ((mkRat (312481) 500000), (mkRat (896471) 1000000)), ((mkRat (3411) 6250), (mkRat (819803) 1000000)), ((mkRat (99131) 250000), (mkRat (332597) 500000)), ((mkRat (3411) 6250), (mkRat (816451) 1000000))]⟩⟩

def mmmm_node_rpppmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-11935028147) 125000000000)),
    .box (0, 3, 8) true ((mkRat (-175457807017) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-100295686219) 250000000000)),
    .box (0, 4, 6) false ((mkRat (-6804441881) 31250000000)),
    .box (0, 4, 8) false ((mkRat (-13703722579) 31250000000)),
    .box (0, 4, 9) false ((mkRat (-6588857743) 31250000000)),
    .box (1, 2, 8) true ((mkRat (-52379709017) 200000000000)),
    .box (1, 2, 9) true ((mkRat (-14883210383) 200000000000)),
    .box (1, 3, 8) true ((mkRat (-51063848489) 500000000000)),
    .box (1, 3, 9) true ((mkRat (8926177661) 250000000000)),
    .box (1, 6, 7) true ((mkRat (1632946087) 125000000000)),
    .box (2, 4, 8) false ((mkRat (-107687083) 1250000000)),
    .box (2, 7, 9) true ((mkRat (-78948721) 6250000000)),
    .box (3, 6, 8) false ((mkRat (5165766007) 62500000000)),
    .box (4, 6, 8) true ((mkRat (11259308837) 125000000000)),
    .support ⟨(0, 1, 8), [], 7, ((1, 7, 8), false)⟩ 3 7 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .quadrilateral ⟨(0, 2, 3, 7), [6, 8], 9, ((0, 7, 9), true), ((mkRat (502943842897) 500000000000))⟩,
    .plucker ⟨0, 1, 7, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨6, 0, 1, 3, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 0, 1, 3, 9⟩ ((1, 6, 9), true),
    .plucker ⟨7, 0, 3, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), true),
    .capacity ⟨(1, 3, 8), [6], 9, ((1, 8, 9), true)⟩ true ((mkRat (1715833257) 2500000000)),
    .capacity ⟨(4, 6, 7), [9], 8, ((6, 7, 8), false)⟩ true ((mkRat (163191722951) 250000000000))],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (408507) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (7237518519) 20000000000))),
    (.floor (0, 3, 4) true, ((mkRat (14852660989) 15625000000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.cost (1, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (1, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [8], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) false [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (494239620641) 500000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (18198057081) 20000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (194030433383) 250000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (449912446043) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (652070767) 781250000))),
    (.cap (1, 3, 4) true .box, ((mkRat (413291677) 625000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (898293) 1000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (1715833257) 2500000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (514709124881) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (398269879359) 500000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (543755017699) 1000000000000))),
    (.cap (3, 6, 7) false .box, ((mkRat (145596227733) 250000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (1258707557) 3125000000)))], #[⟨.relation (.fan (0, 3, 7) 8), [23, 17, 6], ⟨areaIndex (0, 3, 8), false, ((mkRat (723903) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [33, 17, 21], ⟨areaIndex (3, 6, 8), false, ((mkRat (79277) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 7⟩), [16, 0, 8, 4, 28], ⟨areaIndex (0, 3, 6), true, ((mkRat (198727) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [14, 1, 10, 3, 26], ⟨areaIndex (1, 3, 4), true, ((mkRat (69767) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [14, 1, 10, 3, 27], ⟨areaIndex (0, 4, 8), true, ((mkRat (4403) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [15, 39, 20, 3, 32], ⟨areaIndex (0, 4, 9), true, ((mkRat (59471) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [15, 10, 20, 38, 32], ⟨areaIndex (1, 4, 9), true, ((mkRat (5369) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 7, 8⟩), [16, 5, 37, 21, 36], ⟨areaIndex (0, 6, 7), true, ((mkRat (28021) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 6⟩), [16, 2, 9, 42, 23], ⟨areaIndex (1, 6, 7), true, ((mkRat (196449) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [17, 42, 4, 21, 33], ⟨areaIndex (0, 7, 8), true, ((mkRat (64361) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 8⟩), [17, 43, 9, 21, 33], ⟨areaIndex (1, 7, 8), true, ((mkRat (71097) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 6, 7⟩), [14, 21, 17, 18, 34], ⟨areaIndex (3, 6, 8), true, ((mkRat (128837) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [14, 7, 20, 4, 15, 44, 25], ⟨areaIndex (3, 8, 9), true, ((mkRat (56933) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [21, 0, 44, 8, 5, 9, 29], ⟨areaIndex (0, 6, 7), true, ((mkRat (83417) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [4, 20, 17, 40, 44, 15, 35], ⟨areaIndex (4, 7, 9), true, ((mkRat (2129) 15625))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 7), [0, 21, 9, 5, 2, 46, 23], ⟨areaIndex (1, 6, 8), true, ((mkRat (6557) 40000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 20, 3, 11, 1, 47, 27], ⟨areaIndex (0, 8, 9), true, ((mkRat (207153) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [13, 3, 23], ⟨areaIndex (0, 4, 7), true, ((mkRat (734667) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [13, 3, 25], ⟨areaIndex (0, 3, 7), true, ((mkRat (148949) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [15, 3, 24], ⟨areaIndex (0, 4, 9), true, ((mkRat (33431) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [23, 37, 48], ⟨areaIndex (3, 6, 7), false, ((mkRat (272171) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [46, 37, 5], ⟨areaIndex (0, 3, 8), true, ((mkRat (105141) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [17, 23, 44], ⟨areaIndex (0, 3, 8), false, ((mkRat (688181) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [20, 54, 51], ⟨areaIndex (0, 4, 8), true, ((mkRat (567601) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [46, 8, 50], ⟨areaIndex (1, 3, 8), true, ((mkRat (192881) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [20, 41, 11], ⟨areaIndex (1, 4, 8), true, ((mkRat (14669) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [15, 47, 20], ⟨areaIndex (3, 4, 8), true, ((mkRat (149933) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [17, 46, 21], ⟨areaIndex (3, 6, 7), true, ((mkRat (314837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 3, true⟩, [23, 17, 44, 56, 0, 28], ⟨areaIndex (1, 3, 8), false, ((mkRat (39853) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 3, 4, false⟩, [23, 17, 44, 56, 3, 31], ⟨areaIndex (3, 4, 8), false, ((mkRat (252643) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [23, 17, 44, 56, 52, 13], ⟨areaIndex (4, 7, 8), true, ((mkRat (43317) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 7, true⟩, [57, 46, 5, 37, 2, 9, 45], ⟨areaIndex (1, 6, 7), true, ((mkRat (257891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 6, 8, false⟩, [25, 49, 7, 54, 5, 18, 21], ⟨areaIndex (6, 8, 9), true, ((mkRat (112223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 3, false⟩, [28, 62, 66, 8, 0, 53], ⟨areaIndex (0, 3, 6), true, ((mkRat (110139) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 8, false⟩, [63, 46, 50, 8, 30, 64], ⟨areaIndex (4, 6, 8), false, ((mkRat (218609) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 3, false⟩, [30, 20, 11, 41, 0, 3, 56], ⟨areaIndex (0, 3, 9), true, ((mkRat (127241) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 4, false⟩, [30, 20, 11, 41, 1, 26], ⟨areaIndex (0, 4, 9), false, ((mkRat (51623) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 3, 8, false⟩, [30, 20, 11, 41, 59, 61], ⟨areaIndex (3, 8, 9), true, ((mkRat (61941) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 3, 6, true⟩, [31, 65, 17, 61, 12, 62], ⟨areaIndex (3, 6, 8), true, ((mkRat (64691) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, true⟩, [64, 20, 72, 15, 22, 57], ⟨areaIndex (0, 3, 9), false, ((mkRat (30051) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [64, 20, 72, 15, 3, 58], ⟨areaIndex (0, 4, 9), true, ((mkRat (11177) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [64, 20, 72, 15, 38, 60], ⟨areaIndex (1, 4, 9), true, ((mkRat (59101) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 0, 7, true⟩, [55, 21, 17, 73, 53, 48], ⟨areaIndex (0, 7, 8), true, ((mkRat (155741) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [23, 68, 48], ⟨areaIndex (3, 6, 7), false, ((mkRat (522791) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 8), [23, 17, 77], ⟨areaIndex (0, 3, 8), false, ((mkRat (330581) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [20, 75, 51], ⟨areaIndex (0, 4, 8), true, ((mkRat (289789) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [20, 76, 11], ⟨areaIndex (1, 4, 8), true, ((mkRat (152101) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [15, 72, 20], ⟨areaIndex (3, 4, 8), true, ((mkRat (154941) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [17, 73, 21], ⟨areaIndex (3, 6, 7), true, ((mkRat (157691) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [20, 19, 67], ⟨areaIndex (4, 6, 8), true, ((mkRat (298223) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [53, 1, 52, 0, 22], ⟨areaIndex (0, 1, 7), true, ((mkRat (373683) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 7⟩), [83, 0, 8, 53, 28], ⟨areaIndex (0, 3, 6), true, ((mkRat (110263) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [82, 1, 81, 3, 26], ⟨areaIndex (1, 3, 4), true, ((mkRat (380979) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [15, 80, 20, 3, 64], ⟨areaIndex (0, 4, 9), true, ((mkRat (28163) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [15, 81, 20, 87, 64], ⟨areaIndex (1, 4, 9), true, ((mkRat (12611) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [13, 77, 17, 52, 23], ⟨areaIndex (4, 7, 8), true, ((mkRat (1551) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 8⟩), [17, 66, 9, 21, 78], ⟨areaIndex (1, 7, 8), true, ((mkRat (169333) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 6, 7⟩), [90, 5, 80, 21, 69], ⟨areaIndex (0, 7, 8), true, ((mkRat (4113) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 6, 7⟩), [82, 21, 17, 84, 34], ⟨areaIndex (3, 6, 8), true, ((mkRat (70203) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [15, 51, 20, 70, 71], ⟨areaIndex (3, 8, 9), true, ((mkRat (12901) 100000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [21, 0, 92, 8, 5, 9, 63], ⟨areaIndex (0, 6, 7), true, ((mkRat (184793) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [53, 20, 17, 88, 92, 15, 79], ⟨areaIndex (4, 7, 9), true, ((mkRat (167513) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [0, 84, 87, 5, 1, 93, 22], ⟨areaIndex (1, 6, 8), true, ((mkRat (1723) 10000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 20, 3, 11, 1, 94, 27], ⟨areaIndex (0, 8, 9), true, ((mkRat (209283) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [82, 3, 79], ⟨areaIndex (0, 4, 8), true, ((mkRat (59929) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [15, 3, 74], ⟨areaIndex (0, 4, 9), true, ((mkRat (58459) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [23, 86, 95], ⟨areaIndex (3, 6, 7), false, ((mkRat (63073) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [93, 86, 5], ⟨areaIndex (0, 3, 8), true, ((mkRat (113483) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [17, 23, 92], ⟨areaIndex (0, 3, 8), false, ((mkRat (652383) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [93, 8, 97], ⟨areaIndex (1, 3, 8), true, ((mkRat (202853) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [20, 89, 11], ⟨areaIndex (1, 4, 8), true, ((mkRat (31211) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [15, 94, 20], ⟨areaIndex (3, 4, 8), true, ((mkRat (31501) 100000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [17, 93, 21], ⟨areaIndex (3, 6, 7), true, ((mkRat (163203) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 3, true⟩, [23, 17, 92, 102, 0, 28], ⟨areaIndex (1, 3, 8), false, ((mkRat (301153) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 3, 4, false⟩, [23, 17, 92, 102, 3, 31], ⟨areaIndex (3, 4, 8), false, ((mkRat (118487) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [23, 17, 92, 102, 52, 13], ⟨areaIndex (4, 7, 8), true, ((mkRat (200571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 7, true⟩, [103, 93, 5, 86, 85, 9, 91], ⟨areaIndex (1, 6, 7), true, ((mkRat (144053) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 6, 8, false⟩, [25, 96, 7, 100, 5, 84, 21], ⟨areaIndex (6, 8, 9), true, ((mkRat (11421) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 3, false⟩, [28, 107, 111, 8, 0, 53], ⟨areaIndex (0, 3, 6), true, ((mkRat (225539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 8, false⟩, [108, 93, 97, 8, 30, 109], ⟨areaIndex (4, 6, 8), false, ((mkRat (16943) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 3, 8, false⟩, [30, 20, 11, 89, 104, 106], ⟨areaIndex (3, 8, 9), true, ((mkRat (65111) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 4, 7, false⟩, [31, 110, 17, 106, 31], ⟨areaIndex (4, 7, 8), false, ((mkRat (38853) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [109, 20, 115, 15, 3, 99], ⟨areaIndex (0, 4, 9), true, ((mkRat (304119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [109, 20, 115, 15, 87, 105], ⟨areaIndex (1, 4, 9), true, ((mkRat (17) 125))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 0, 7, true⟩, [101, 21, 17, 93, 53, 95], ⟨areaIndex (0, 7, 8), true, ((mkRat (171323) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [23, 113, 95], ⟨areaIndex (3, 6, 7), false, ((mkRat (499571) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 8), [23, 17, 119], ⟨areaIndex (0, 3, 8), false, ((mkRat (32279) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [20, 117, 98], ⟨areaIndex (0, 4, 8), true, ((mkRat (303201) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [107, 8, 111], ⟨areaIndex (1, 3, 7), true, ((mkRat (88439) 125000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [20, 118, 11], ⟨areaIndex (1, 4, 8), true, ((mkRat (161) 500))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [15, 115, 20], ⟨areaIndex (3, 4, 8), true, ((mkRat (158111) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [20, 19, 112], ⟨areaIndex (4, 6, 8), true, ((mkRat (30021) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [125, 1, 124, 3, 26], ⟨areaIndex (1, 3, 4), true, ((mkRat (80391) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [13, 119, 17, 52, 23], ⟨areaIndex (4, 7, 8), true, ((mkRat (643) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 8⟩), [17, 111, 123, 21, 120], ⟨areaIndex (1, 7, 8), true, ((mkRat (185343) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 6, 7⟩), [128, 5, 122, 21, 114], ⟨areaIndex (0, 7, 8), true, ((mkRat (89159) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 6, 7⟩), [125, 21, 17, 126, 116], ⟨areaIndex (3, 6, 8), true, ((mkRat (147551) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [21, 0, 130, 8, 5, 123, 108], ⟨areaIndex (0, 6, 7), true, ((mkRat (99927) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [0, 126, 127, 5, 1, 131, 22], ⟨areaIndex (1, 6, 8), true, ((mkRat (87883) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [125, 3, 121], ⟨areaIndex (0, 4, 8), true, ((mkRat (155303) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [107, 113, 132], ⟨areaIndex (0, 3, 7), true, ((mkRat (751799) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [131, 113, 5], ⟨areaIndex (0, 3, 8), true, ((mkRat (46609) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [17, 23, 130], ⟨areaIndex (0, 3, 8), false, ((mkRat (127717) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [17, 131, 21], ⟨areaIndex (3, 6, 7), true, ((mkRat (333551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 7, true⟩, [23, 138, 132, 113, 52, 13], ⟨areaIndex (4, 6, 7), true, ((mkRat (84349) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 3, true⟩, [23, 17, 130, 136, 0, 28], ⟨areaIndex (1, 3, 8), false, ((mkRat (147171) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 3, 4, false⟩, [23, 17, 130, 136, 3, 31], ⟨areaIndex (3, 4, 8), false, ((mkRat (461869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 7, true⟩, [137, 131, 5, 113, 85, 123, 129], ⟨areaIndex (1, 6, 7), true, ((mkRat (152453) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 3, false⟩, [28, 138, 142, 8, 0, 135], ⟨areaIndex (0, 3, 6), true, ((mkRat (114759) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 7, false⟩, [28, 138, 142, 8, 85, 23], ⟨areaIndex (0, 6, 7), false, ((mkRat (67817) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 8, false⟩, [140, 131, 133, 8, 30, 141], ⟨areaIndex (4, 6, 8), false, ((mkRat (417619) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [138, 143, 132], ⟨areaIndex (0, 3, 7), true, ((mkRat (762923) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [23, 143, 132], ⟨areaIndex (3, 6, 7), false, ((mkRat (480531) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [138, 8, 142], ⟨areaIndex (1, 3, 7), true, ((mkRat (731457) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [146, 1, 52, 0, 22], ⟨areaIndex (0, 1, 7), true, ((mkRat (375393) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 7⟩), [138, 0, 8, 146, 28], ⟨areaIndex (0, 3, 6), true, ((mkRat (23067) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 7, 8⟩), [138, 5, 150, 21, 144], ⟨areaIndex (3, 6, 8), true, ((mkRat (154747) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 8⟩), [17, 142, 148, 21, 147], ⟨areaIndex (1, 7, 8), true, ((mkRat (200573) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 3, 4, 6, 8⟩), [13, 21, 17, 139, 147], ⟨areaIndex (4, 7, 8), true, ((mkRat (3374) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 6, 7⟩), [153, 5, 134, 21, 145], ⟨areaIndex (0, 7, 8), true, ((mkRat (7457) 40000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [21, 0, 154, 8, 5, 148, 140], ⟨areaIndex (0, 6, 7), true, ((mkRat (104771) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [138, 150, 155], ⟨areaIndex (0, 3, 7), true, ((mkRat (773763) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [151, 150, 5], ⟨areaIndex (0, 3, 8), true, ((mkRat (478417) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [17, 23, 154], ⟨areaIndex (0, 3, 8), false, ((mkRat (315239) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [17, 151, 21], ⟨areaIndex (3, 6, 7), true, ((mkRat (340747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 3, true⟩, [23, 17, 154, 157, 0, 28], ⟨areaIndex (1, 3, 8), false, ((mkRat (580681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 7, true⟩, [158, 151, 5, 150, 149, 148, 152], ⟨areaIndex (1, 6, 7), true, ((mkRat (32179) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 3, false⟩, [28, 159, 161, 8, 0, 156], ⟨areaIndex (0, 3, 6), true, ((mkRat (47013) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 7, false⟩, [28, 159, 161, 8, 149, 23], ⟨areaIndex (0, 6, 7), false, ((mkRat (164077) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [159, 162, 155], ⟨areaIndex (0, 3, 7), true, ((mkRat (392677) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [23, 162, 155], ⟨areaIndex (3, 6, 7), false, ((mkRat (29081) 62500))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [159, 8, 161], ⟨areaIndex (1, 3, 7), true, ((mkRat (755537) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [164, 1, 52, 0, 22], ⟨areaIndex (0, 1, 7), true, ((mkRat (377503) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 7⟩), [159, 0, 8, 164, 28], ⟨areaIndex (0, 3, 6), true, ((mkRat (47253) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 7, 8⟩), [159, 5, 168, 21, 163], ⟨areaIndex (3, 6, 8), true, ((mkRat (163527) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [17, 155, 164, 21, 165], ⟨areaIndex (0, 7, 8), true, ((mkRat (49713) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 8⟩), [17, 161, 166, 21, 165], ⟨areaIndex (1, 7, 8), true, ((mkRat (6729) 31250))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [21, 0, 170, 8, 5, 166, 160], ⟨areaIndex (0, 6, 7), true, ((mkRat (218277) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [159, 168, 172], ⟨areaIndex (0, 3, 7), true, ((mkRat (795289) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [23, 168, 172], ⟨areaIndex (3, 6, 7), false, ((mkRat (455361) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [17, 23, 170], ⟨areaIndex (0, 3, 8), false, ((mkRat (618051) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [17, 169, 21], ⟨areaIndex (3, 6, 7), true, ((mkRat (349527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 3, true⟩, [23, 176, 172, 168, 0, 28], ⟨areaIndex (1, 3, 6), false, ((mkRat (45203) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 7, true⟩, [175, 169, 5, 168, 167, 166, 171], ⟨areaIndex (1, 6, 7), true, ((mkRat (339523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 3, false⟩, [28, 176, 178, 8, 0, 173], ⟨areaIndex (0, 3, 6), true, ((mkRat (120643) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 7, false⟩, [28, 176, 178, 8, 167, 23], ⟨areaIndex (0, 6, 7), false, ((mkRat (31477) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 3, true⟩, [174, 21, 17, 169, 177, 28], ⟨areaIndex (1, 3, 8), false, ((mkRat (284149) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [176, 179, 172], ⟨areaIndex (0, 3, 7), true, ((mkRat (80909) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [23, 179, 172], ⟨areaIndex (3, 6, 7), false, ((mkRat (22517) 50000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [176, 8, 178], ⟨areaIndex (1, 3, 7), true, ((mkRat (15641) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [182, 1, 52, 0, 22], ⟨areaIndex (0, 1, 7), true, ((mkRat (47467) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 7⟩), [176, 0, 8, 182, 28], ⟨areaIndex (0, 3, 6), true, ((mkRat (48543) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 7, 8⟩), [176, 5, 186, 21, 180], ⟨areaIndex (3, 6, 8), true, ((mkRat (8749) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [17, 172, 182, 21, 183], ⟨areaIndex (0, 7, 8), true, ((mkRat (106081) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 8⟩), [17, 178, 184, 21, 183], ⟨areaIndex (1, 7, 8), true, ((mkRat (3619) 15625))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [21, 0, 188, 8, 5, 184, 181], ⟨areaIndex (0, 6, 7), true, ((mkRat (4591) 20000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 7), [0, 21, 184, 5, 185, 187, 23], ⟨areaIndex (1, 6, 8), true, ((mkRat (19471) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [176, 186, 190], ⟨areaIndex (0, 3, 7), true, ((mkRat (25681) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [23, 186, 190], ⟨areaIndex (3, 6, 7), false, ((mkRat (218819) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [17, 23, 188], ⟨areaIndex (0, 3, 8), false, ((mkRat (604741) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [187, 8, 191], ⟨areaIndex (1, 3, 8), true, ((mkRat (46269) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 8)), [17, 195, 189], ⟨areaIndex (1, 3, 7), true, ((mkRat (393653) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [17, 187, 21], ⟨areaIndex (3, 6, 7), true, ((mkRat (18049) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 3, true⟩, [23, 197, 190, 186, 0, 28], ⟨areaIndex (1, 3, 6), false, ((mkRat (76617) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 7, true⟩, [194, 187, 5, 186, 185, 196, 189], ⟨areaIndex (1, 6, 7), true, ((mkRat (35993) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 3, false⟩, [28, 197, 199, 8, 0, 192], ⟨areaIndex (0, 3, 6), true, ((mkRat (124619) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 7, false⟩, [28, 197, 199, 8, 185, 23], ⟨areaIndex (0, 6, 7), false, ((mkRat (297459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 3, true⟩, [193, 21, 17, 187, 198, 28], ⟨areaIndex (1, 3, 8), false, ((mkRat (274537) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [197, 200, 190], ⟨areaIndex (0, 3, 7), true, ((mkRat (104971) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [23, 200, 190], ⟨areaIndex (3, 6, 7), false, ((mkRat (86223) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [187, 200, 5], ⟨areaIndex (0, 3, 8), true, ((mkRat (258609) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [197, 8, 199], ⟨areaIndex (1, 3, 7), true, ((mkRat (81391) 100000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [204, 17, 21], ⟨areaIndex (3, 6, 8), false, ((mkRat (49023) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [203, 1, 52, 0, 22], ⟨areaIndex (0, 1, 7), true, ((mkRat (382623) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 7⟩), [197, 0, 8, 203, 28], ⟨areaIndex (0, 3, 6), true, ((mkRat (251099) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 7, 8⟩), [197, 5, 209, 21, 201], ⟨areaIndex (3, 6, 8), true, ((mkRat (38273) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 8⟩), [17, 199, 206, 21, 204], ⟨areaIndex (1, 7, 8), true, ((mkRat (12661) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 7⟩), [17, 5, 205, 21, 207], ⟨areaIndex (0, 7, 8), true, ((mkRat (9261) 40000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [21, 0, 212, 8, 5, 206, 202], ⟨areaIndex (0, 6, 7), true, ((mkRat (123131) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 7), [0, 21, 206, 5, 208, 210, 23], ⟨areaIndex (1, 6, 8), true, ((mkRat (51353) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [23, 209, 213], ⟨areaIndex (3, 6, 7), false, ((mkRat (206271) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [210, 209, 5], ⟨areaIndex (0, 3, 8), true, ((mkRat (66933) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [17, 216, 212], ⟨areaIndex (0, 3, 7), true, ((mkRat (859989) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [17, 23, 212], ⟨areaIndex (0, 3, 8), false, ((mkRat (292689) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [210, 8, 214], ⟨areaIndex (1, 3, 8), true, ((mkRat (489777) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 8)), [17, 219, 211], ⟨areaIndex (1, 3, 7), true, ((mkRat (835997) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [17, 210, 21], ⟨areaIndex (3, 6, 7), true, ((mkRat (75473) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 7, true⟩, [218, 210, 5, 209, 208, 220, 211], ⟨areaIndex (1, 6, 7), true, ((mkRat (388109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 3, false⟩, [28, 221, 222, 8, 0, 217], ⟨areaIndex (0, 3, 6), true, ((mkRat (65161) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 7, false⟩, [28, 221, 222, 8, 208, 23], ⟨areaIndex (0, 6, 7), false, ((mkRat (272723) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 0, 6, true⟩, [215, 21, 17, 210, 223, 224], ⟨areaIndex (0, 6, 8), false, ((mkRat (18201) 200000))⟩⟩]⟩, .interval 5 225⟩

def mmmm_node_rpppmpStage0Input : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103489) 1000000), (mkRat (851017) 1000000)), ((mkRat (20699) 200000), (mkRat (851027) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (9028) 15625), (mkRat (112063) 125000)), ((mkRat (20617) 40000), (mkRat (417011) 500000)), ((mkRat (18991) 50000), (mkRat (86189) 125000)), ((mkRat (25771) 50000), (mkRat (412477) 500000))]

def mmmm_node_rpppmpStage0Facts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))

def mmmm_node_rpppmpStage0SignData1 : List SignStep := (mmmm_node_rpppmpStage0.signs.drop 0).take 8
def mmmm_node_rpppmpStage0Facts1 : List SFact := mmmm_node_rpppmpStage0SignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmpStage0Facts0
theorem mmmm_node_rpppmpStage0Signs1_checked :
    replaySigns .mmmm mmmm_node_rpppmpStage0Input mmmm_node_rpppmpStage0Facts0 mmmm_node_rpppmpStage0SignData1 = some mmmm_node_rpppmpStage0Facts1 := by
  decide +kernel

def mmmm_node_rpppmpStage0SignData2 : List SignStep := (mmmm_node_rpppmpStage0.signs.drop 8).take 8
def mmmm_node_rpppmpStage0Facts2 : List SFact := mmmm_node_rpppmpStage0SignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmpStage0Facts1
theorem mmmm_node_rpppmpStage0Signs2_checked :
    replaySigns .mmmm mmmm_node_rpppmpStage0Input mmmm_node_rpppmpStage0Facts1 mmmm_node_rpppmpStage0SignData2 = some mmmm_node_rpppmpStage0Facts2 := by
  decide +kernel

def mmmm_node_rpppmpStage0SignData3 : List SignStep := (mmmm_node_rpppmpStage0.signs.drop 16).take 8
def mmmm_node_rpppmpStage0Facts3 : List SFact := mmmm_node_rpppmpStage0SignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmpStage0Facts2
theorem mmmm_node_rpppmpStage0Signs3_checked :
    replaySigns .mmmm mmmm_node_rpppmpStage0Input mmmm_node_rpppmpStage0Facts2 mmmm_node_rpppmpStage0SignData3 = some mmmm_node_rpppmpStage0Facts3 := by
  decide +kernel

def mmmm_node_rpppmpStage0SignData4 : List SignStep := (mmmm_node_rpppmpStage0.signs.drop 24).take 2
def mmmm_node_rpppmpStage0Facts4 : List SFact := mmmm_node_rpppmpStage0SignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmpStage0Facts3
theorem mmmm_node_rpppmpStage0Signs4_checked :
    replaySigns .mmmm mmmm_node_rpppmpStage0Input mmmm_node_rpppmpStage0Facts3 mmmm_node_rpppmpStage0SignData4 = some mmmm_node_rpppmpStage0Facts4 := by
  decide +kernel

theorem mmmm_node_rpppmpStage0Signs_checked :
    replaySigns .mmmm mmmm_node_rpppmpStage0Input mmmm_node_rpppmpStage0Facts0 mmmm_node_rpppmpStage0.signs = some mmmm_node_rpppmpStage0Facts4 := by
  change replaySigns .mmmm mmmm_node_rpppmpStage0Input mmmm_node_rpppmpStage0Facts0 (mmmm_node_rpppmpStage0SignData1 ++ (mmmm_node_rpppmpStage0SignData2 ++ (mmmm_node_rpppmpStage0SignData3 ++ (mmmm_node_rpppmpStage0SignData4)))) = some mmmm_node_rpppmpStage0Facts4
  simp only [replaySigns_append, mmmm_node_rpppmpStage0Signs1_checked, mmmm_node_rpppmpStage0Signs2_checked, mmmm_node_rpppmpStage0Signs3_checked, mmmm_node_rpppmpStage0Signs4_checked, Option.bind_some]

theorem mmmm_node_rpppmpStage0Seeds0_checked :
    (listSlice mmmm_node_rpppmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmpStage0Input mmmm_node_rpppmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmpStage0Seeds1_checked :
    (listSlice mmmm_node_rpppmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmpStage0Input mmmm_node_rpppmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmpStage0Seeds2_checked :
    (listSlice mmmm_node_rpppmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmpStage0Input mmmm_node_rpppmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmpStage0Seeds3_checked :
    (listSlice mmmm_node_rpppmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmpStage0Input mmmm_node_rpppmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmpStage0Seeds4_checked :
    (listSlice mmmm_node_rpppmpStage0.area.seeds (32,5)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmpStage0Input mmmm_node_rpppmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmpStage0Seeds_checked : mmmm_node_rpppmpStage0.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmpStage0Input mmmm_node_rpppmpStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmpStage0Seeds0_checked, mmmm_node_rpppmpStage0Seeds1_checked, mmmm_node_rpppmpStage0Seeds2_checked, mmmm_node_rpppmpStage0Seeds3_checked, mmmm_node_rpppmpStage0Seeds4_checked]

def mmmm_node_rpppmpStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (166876335021) 1000000000000))⟩,
    ⟨13, true, ((mkRat (408507) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (14277728157) 40000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (408503) 1000000))⟩,
    ⟨34, true, ((mkRat (23704284493) 25000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (646117) 1000000))⟩,
    ⟨48, true, ((mkRat (96980054881) 250000000000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (65224017) 312500000))⟩,
    ⟨34, false, ((mkRat (197942228729) 200000000000))⟩,
    ⟨37, false, ((mkRat (7290949063) 8000000000))⟩,
    ⟨47, false, ((mkRat (36454815217) 40000000000))⟩,
    ⟨48, false, ((mkRat (33768915839) 40000000000))⟩,
    ⟨134, false, ((mkRat (10334381209) 15625000000))⟩,
    ⟨137, false, ((mkRat (179713) 200000))⟩,
    ⟨138, false, ((mkRat (10950098067) 15625000000))⟩,
    ⟨347, false, ((mkRat (161484171271) 200000000000))⟩,
    ⟨38, false, ((mkRat (725369) 1000000))⟩,
    ⟨67, true, ((mkRat (100901) 1000000))⟩,
    ⟨36, true, ((mkRat (190763) 1000000))⟩,
    ⟨146, true, ((mkRat (26649) 200000))⟩,
    ⟨389, true, ((mkRat (108779) 1000000))⟩,
    ⟨46, true, ((mkRat (50227) 200000))⟩,
    ⟨47, true, ((mkRat (365401) 500000))⟩,
    ⟨37, true, ((mkRat (1827) 2500))⟩,
    ⟨38, true, ((mkRat (95737) 250000))⟩,
    ⟨134, true, ((mkRat (63849) 200000))⟩,
    ⟨348, true, ((mkRat (294779) 1000000))⟩,
    ⟨367, true, ((mkRat (50609) 250000))⟩,
    ⟨138, false, ((mkRat (673493) 1000000))⟩,
    ⟨348, false, ((mkRat (13647) 25000))⟩,
    ⟨67, true, ((mkRat (59077) 500000))⟩,
    ⟨26, true, ((mkRat (591) 4000))⟩,
    ⟨39, false, ((mkRat (388031) 500000))⟩,
    ⟨17, true, ((mkRat (46289) 125000))⟩,
    ⟨178, true, ((mkRat (108607) 1000000))⟩,
    ⟨146, true, ((mkRat (123) 800))⟩,
    ⟨389, true, ((mkRat (3567) 31250))⟩,
    ⟨49, true, ((mkRat (265109) 1000000))⟩,
    ⟨134, true, ((mkRat (1359) 4000))⟩,
    ⟨348, true, ((mkRat (18759) 62500))⟩,
    ⟨146, true, ((mkRat (156409) 1000000))⟩,
    ⟨389, true, ((mkRat (114691) 1000000))⟩,
    ⟨478, true, ((mkRat (156539) 1000000))⟩,
    ⟨134, true, ((mkRat (342409) 1000000))⟩,
    ⟨348, true, ((mkRat (300691) 1000000))⟩,
    ⟨479, true, ((mkRat (144903) 1000000))⟩,
    ⟨146, true, ((mkRat (156753) 1000000))⟩,
    ⟨389, true, ((mkRat (114747) 1000000))⟩,
    ⟨48, true, ((mkRat (523493) 1000000))⟩,
    ⟨134, true, ((mkRat (342753) 1000000))⟩,
    ⟨348, true, ((mkRat (300747) 1000000))⟩,
    ⟨146, true, ((mkRat (78399) 500000))⟩,
    ⟨389, true, ((mkRat (114753) 1000000))⟩,
    ⟨46, true, ((mkRat (288843) 1000000))⟩,
    ⟨48, true, ((mkRat (523549) 1000000))⟩,
    ⟨38, true, ((mkRat (80939) 200000))⟩,
    ⟨134, true, ((mkRat (171399) 500000))⟩,
    ⟨348, true, ((mkRat (300753) 1000000))⟩,
    ⟨379, true, ((mkRat (300753) 1000000))⟩,
    ⟨368, true, ((mkRat (23999) 250000))⟩,
    ⟨679, true, ((mkRat (29909) 250000))⟩,
    ⟨467, true, ((mkRat (357539) 1000000))⟩,
    ⟨146, true, ((mkRat (39201) 250000))⟩,
    ⟨389, true, ((mkRat (57377) 500000))⟩,
    ⟨46, true, ((mkRat (288857) 1000000))⟩,
    ⟨48, true, ((mkRat (104711) 200000))⟩,
    ⟨38, true, ((mkRat (404701) 1000000))⟩,
    ⟨134, true, ((mkRat (85701) 250000))⟩,
    ⟨348, true, ((mkRat (150377) 500000))⟩,
    ⟨379, true, ((mkRat (150377) 500000))⟩,
    ⟨368, true, ((mkRat (95997) 1000000))⟩,
    ⟨167, true, ((mkRat (43659) 200000))⟩,
    ⟨16, true, ((mkRat (4299) 31250))⟩,
    ⟨146, true, ((mkRat (31361) 200000))⟩,
    ⟨46, true, ((mkRat (288859) 1000000))⟩,
    ⟨134, true, ((mkRat (68561) 200000))⟩,
    ⟨13, false, ((mkRat (855623) 1000000))⟩]
theorem mmmm_node_rpppmpStage0Records_eq : mmmm_node_rpppmpStage0Records = mmmm_node_rpppmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rpppmpStage0Area0_checked :
    mmmm_node_rpppmpStage0.area.checkSlice .mmmm mmmm_node_rpppmpStage0Input mmmm_node_rpppmpStage0Facts4 mmmm_node_rpppmpStage0Records (0,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmpStage0Area1_checked :
    mmmm_node_rpppmpStage0.area.checkSlice .mmmm mmmm_node_rpppmpStage0Input mmmm_node_rpppmpStage0Facts4 mmmm_node_rpppmpStage0Records (12,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmpStage0Area2_checked :
    mmmm_node_rpppmpStage0.area.checkSlice .mmmm mmmm_node_rpppmpStage0Input mmmm_node_rpppmpStage0Facts4 mmmm_node_rpppmpStage0Records (24,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmpStage0Area3_checked :
    mmmm_node_rpppmpStage0.area.checkSlice .mmmm mmmm_node_rpppmpStage0Input mmmm_node_rpppmpStage0Facts4 mmmm_node_rpppmpStage0Records (36,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmpStage0Area4_checked :
    mmmm_node_rpppmpStage0.area.checkSlice .mmmm mmmm_node_rpppmpStage0Input mmmm_node_rpppmpStage0Facts4 mmmm_node_rpppmpStage0Records (48,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmpStage0Area5_checked :
    mmmm_node_rpppmpStage0.area.checkSlice .mmmm mmmm_node_rpppmpStage0Input mmmm_node_rpppmpStage0Facts4 mmmm_node_rpppmpStage0Records (60,1) = true := by
  decide +kernel

theorem mmmm_node_rpppmpStage0Area_checked :
    mmmm_node_rpppmpStage0.area.check .mmmm mmmm_node_rpppmpStage0Input mmmm_node_rpppmpStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rpppmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 1)] mmmm_node_rpppmpStage0Records_eq (by decide +kernel) mmmm_node_rpppmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmpStage0Area0_checked, mmmm_node_rpppmpStage0Area1_checked, mmmm_node_rpppmpStage0Area2_checked, mmmm_node_rpppmpStage0Area3_checked, mmmm_node_rpppmpStage0Area4_checked, mmmm_node_rpppmpStage0Area5_checked]

theorem mmmm_node_rpppmpStage0Factors0_checked :
    (listSlice mmmm_node_rpppmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmpStage0Input mmmm_node_rpppmpStage0Facts4 mmmm_node_rpppmpStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmpStage0Factors1_checked :
    (listSlice mmmm_node_rpppmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmpStage0Input mmmm_node_rpppmpStage0Facts4 mmmm_node_rpppmpStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmpStage0Factors2_checked :
    (listSlice mmmm_node_rpppmpStage0.coordinate.factors (16,5)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmpStage0Input mmmm_node_rpppmpStage0Facts4 mmmm_node_rpppmpStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmpStage0Factors_checked : mmmm_node_rpppmpStage0.coordinate.factors.all (CoordinateFactor.check .mmmm mmmm_node_rpppmpStage0Input mmmm_node_rpppmpStage0Facts4 mmmm_node_rpppmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmpStage0Factors0_checked, mmmm_node_rpppmpStage0Factors1_checked, mmmm_node_rpppmpStage0Factors2_checked]

def mmmm_node_rpppmpStage0CutData1 : List Cut := (mmmm_node_rpppmpStage0.coordinate.updates.drop 0).take 5
def mmmm_node_rpppmpStage0CutBox1 : Box := [((mkRat (408507) 1000000), (mkRat (855623) 1000000)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (22137) 100000)), ((mkRat (27173) 250000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103489) 1000000), (mkRat (851017) 1000000)), ((mkRat (20699) 200000), (mkRat (851027) 1000000)), ((mkRat (440517) 500000), 1), ((mkRat (176013) 200000), 1), ((mkRat (9028) 15625), (mkRat (112063) 125000)), ((mkRat (20617) 40000), (mkRat (417011) 500000)), ((mkRat (18991) 50000), (mkRat (86189) 125000)), ((mkRat (25771) 50000), (mkRat (412477) 500000))]
theorem mmmm_node_rpppmpStage0Cut1_checked : fastRefineBox (mmmm_node_rpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmpStage0Input mmmm_node_rpppmpStage0CutData1 = some mmmm_node_rpppmpStage0CutBox1 := by
  decide +kernel

def mmmm_node_rpppmpStage0CutData2 : List Cut := (mmmm_node_rpppmpStage0.coordinate.updates.drop 5).take 5
def mmmm_node_rpppmpStage0CutBox2 : Box := [((mkRat (408507) 1000000), (mkRat (821013) 1000000)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (22137) 100000)), ((mkRat (27173) 250000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (83779) 500000), (mkRat (96839) 125000)), ((mkRat (80579) 500000), (mkRat (599561) 1000000)), ((mkRat (440517) 500000), 1), ((mkRat (176013) 200000), 1), ((mkRat (9028) 15625), (mkRat (112063) 125000)), ((mkRat (20617) 40000), (mkRat (417011) 500000)), ((mkRat (18991) 50000), (mkRat (86189) 125000)), ((mkRat (25771) 50000), (mkRat (412477) 500000))]
theorem mmmm_node_rpppmpStage0Cut2_checked : fastRefineBox (mmmm_node_rpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmpStage0CutBox1 mmmm_node_rpppmpStage0CutData2 = some mmmm_node_rpppmpStage0CutBox2 := by
  decide +kernel

def mmmm_node_rpppmpStage0CutData3 : List Cut := (mmmm_node_rpppmpStage0.coordinate.updates.drop 10).take 5
def mmmm_node_rpppmpStage0CutBox3 : Box := [((mkRat (408507) 1000000), (mkRat (821013) 1000000)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (22137) 100000)), ((mkRat (27173) 250000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (83779) 500000), (mkRat (96839) 125000)), ((mkRat (80579) 500000), (mkRat (599561) 1000000)), ((mkRat (440517) 500000), 1), ((mkRat (176013) 200000), 1), ((mkRat (308803) 500000), (mkRat (112063) 125000)), ((mkRat (543203) 1000000), (mkRat (206093) 250000)), ((mkRat (192911) 500000), (mkRat (41581) 62500)), ((mkRat (25771) 50000), (mkRat (412477) 500000))]
theorem mmmm_node_rpppmpStage0Cut3_checked : fastRefineBox (mmmm_node_rpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmpStage0CutBox2 mmmm_node_rpppmpStage0CutData3 = some mmmm_node_rpppmpStage0CutBox3 := by
  decide +kernel

def mmmm_node_rpppmpStage0CutData4 : List Cut := (mmmm_node_rpppmpStage0.coordinate.updates.drop 15).take 5
def mmmm_node_rpppmpStage0CutBox4 : Box := [((mkRat (408507) 1000000), (mkRat (821013) 1000000)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (22137) 100000)), ((mkRat (27173) 250000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (317511) 1000000), (mkRat (96839) 125000)), ((mkRat (131807) 500000), (mkRat (599561) 1000000)), ((mkRat (440517) 500000), 1), ((mkRat (176013) 200000), 1), ((mkRat (308803) 500000), (mkRat (112063) 125000)), ((mkRat (543203) 1000000), (mkRat (206093) 250000)), ((mkRat (192911) 500000), (mkRat (41581) 62500)), ((mkRat (108641) 200000), (mkRat (820171) 1000000))]
theorem mmmm_node_rpppmpStage0Cut4_checked : fastRefineBox (mmmm_node_rpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmpStage0CutBox3 mmmm_node_rpppmpStage0CutData4 = some mmmm_node_rpppmpStage0CutBox4 := by
  decide +kernel

def mmmm_node_rpppmpStage0CutData5 : List Cut := (mmmm_node_rpppmpStage0.coordinate.updates.drop 20).take 5
def mmmm_node_rpppmpStage0CutBox5 : Box := [((mkRat (408507) 1000000), (mkRat (821013) 1000000)), ((mkRat (420111) 1000000), (mkRat (914383) 1000000)), ((mkRat (20287) 200000), (mkRat (108673) 500000)), ((mkRat (56637) 500000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (317511) 1000000), (mkRat (96839) 125000)), ((mkRat (131807) 500000), (mkRat (599303) 1000000)), ((mkRat (440517) 500000), 1), ((mkRat (176013) 200000), 1), ((mkRat (308803) 500000), (mkRat (112063) 125000)), ((mkRat (543203) 1000000), (mkRat (206093) 250000)), ((mkRat (192911) 500000), (mkRat (41581) 62500)), ((mkRat (108641) 200000), (mkRat (820171) 1000000))]
theorem mmmm_node_rpppmpStage0Cut5_checked : fastRefineBox (mmmm_node_rpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmpStage0CutBox4 mmmm_node_rpppmpStage0CutData5 = some mmmm_node_rpppmpStage0CutBox5 := by
  decide +kernel

def mmmm_node_rpppmpStage0CutData6 : List Cut := (mmmm_node_rpppmpStage0.coordinate.updates.drop 25).take 5
def mmmm_node_rpppmpStage0CutBox6 : Box := [((mkRat (408507) 1000000), (mkRat (821013) 1000000)), ((mkRat (420111) 1000000), (mkRat (914383) 1000000)), ((mkRat (20287) 200000), (mkRat (108673) 500000)), ((mkRat (56637) 500000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (317511) 1000000), (mkRat (96839) 125000)), ((mkRat (131807) 500000), (mkRat (149197) 250000)), ((mkRat (55351) 62500), 1), ((mkRat (884089) 1000000), 1), ((mkRat (622187) 1000000), (mkRat (112063) 125000)), ((mkRat (543203) 1000000), (mkRat (164693) 200000)), ((mkRat (192911) 500000), (mkRat (41581) 62500)), ((mkRat (108641) 200000), (mkRat (820171) 1000000))]
theorem mmmm_node_rpppmpStage0Cut6_checked : fastRefineBox (mmmm_node_rpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmpStage0CutBox5 mmmm_node_rpppmpStage0CutData6 = some mmmm_node_rpppmpStage0CutBox6 := by
  decide +kernel

def mmmm_node_rpppmpStage0CutData7 : List Cut := (mmmm_node_rpppmpStage0.coordinate.updates.drop 30).take 5
def mmmm_node_rpppmpStage0CutBox7 : Box := [((mkRat (408507) 1000000), (mkRat (821013) 1000000)), ((mkRat (420111) 1000000), (mkRat (914383) 1000000)), ((mkRat (20287) 200000), (mkRat (108673) 500000)), ((mkRat (56637) 500000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (317511) 1000000), (mkRat (96839) 125000)), ((mkRat (131807) 500000), (mkRat (149197) 250000)), ((mkRat (55351) 62500), 1), ((mkRat (884089) 1000000), 1), ((mkRat (622187) 1000000), (mkRat (112063) 125000)), ((mkRat (272743) 500000), (mkRat (82081) 100000)), ((mkRat (49279) 125000), (mkRat (41581) 62500)), ((mkRat (545487) 1000000), (mkRat (163587) 200000))]
theorem mmmm_node_rpppmpStage0Cut7_checked : fastRefineBox (mmmm_node_rpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmpStage0CutBox6 mmmm_node_rpppmpStage0CutData7 = some mmmm_node_rpppmpStage0CutBox7 := by
  decide +kernel

def mmmm_node_rpppmpStage0CutData8 : List Cut := (mmmm_node_rpppmpStage0.coordinate.updates.drop 35).take 5
def mmmm_node_rpppmpStage0CutBox8 : Box := [((mkRat (408507) 1000000), (mkRat (821013) 1000000)), ((mkRat (427889) 1000000), (mkRat (912939) 1000000)), ((mkRat (101707) 1000000), (mkRat (108673) 500000)), ((mkRat (56637) 500000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (175807) 500000), (mkRat (96839) 125000)), ((mkRat (131807) 500000), (mkRat (117851) 200000)), ((mkRat (55351) 62500), 1), ((mkRat (884089) 1000000), 1), ((mkRat (622187) 1000000), (mkRat (112063) 125000)), ((mkRat (272743) 500000), (mkRat (82081) 100000)), ((mkRat (49279) 125000), (mkRat (41581) 62500)), ((mkRat (545487) 1000000), (mkRat (163587) 200000))]
theorem mmmm_node_rpppmpStage0Cut8_checked : fastRefineBox (mmmm_node_rpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmpStage0CutBox7 mmmm_node_rpppmpStage0CutData8 = some mmmm_node_rpppmpStage0CutBox8 := by
  decide +kernel

def mmmm_node_rpppmpStage0CutData9 : List Cut := (mmmm_node_rpppmpStage0.coordinate.updates.drop 40).take 5
def mmmm_node_rpppmpStage0CutBox9 : Box := [((mkRat (408507) 1000000), (mkRat (164143) 200000)), ((mkRat (427889) 1000000), (mkRat (912939) 1000000)), ((mkRat (101707) 1000000), (mkRat (108673) 500000)), ((mkRat (56637) 500000), (mkRat (7107) 31250)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (175807) 500000), (mkRat (193661) 250000)), ((mkRat (131807) 500000), (mkRat (117851) 200000)), ((mkRat (17717) 20000), 1), ((mkRat (884361) 1000000), 1), ((mkRat (622187) 1000000), (mkRat (112063) 125000)), ((mkRat (272743) 500000), (mkRat (82081) 100000)), ((mkRat (49279) 125000), (mkRat (41581) 62500)), ((mkRat (545487) 1000000), (mkRat (163587) 200000))]
theorem mmmm_node_rpppmpStage0Cut9_checked : fastRefineBox (mmmm_node_rpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmpStage0CutBox8 mmmm_node_rpppmpStage0CutData9 = some mmmm_node_rpppmpStage0CutBox9 := by
  decide +kernel

def mmmm_node_rpppmpStage0CutData10 : List Cut := (mmmm_node_rpppmpStage0.coordinate.updates.drop 45).take 5
def mmmm_node_rpppmpStage0CutBox10 : Box := [((mkRat (408507) 1000000), (mkRat (164143) 200000)), ((mkRat (427889) 1000000), (mkRat (912939) 1000000)), ((mkRat (101707) 1000000), (mkRat (108673) 500000)), ((mkRat (56637) 500000), (mkRat (7107) 31250)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (175807) 500000), (mkRat (193661) 250000)), ((mkRat (131807) 500000), (mkRat (117851) 200000)), ((mkRat (17717) 20000), 1), ((mkRat (884361) 1000000), 1), ((mkRat (312481) 500000), (mkRat (896471) 1000000)), ((mkRat (3411) 6250), (mkRat (82081) 100000)), ((mkRat (99131) 250000), (mkRat (332597) 500000)), ((mkRat (545487) 1000000), (mkRat (163587) 200000))]
theorem mmmm_node_rpppmpStage0Cut10_checked : fastRefineBox (mmmm_node_rpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmpStage0CutBox9 mmmm_node_rpppmpStage0CutData10 = some mmmm_node_rpppmpStage0CutBox10 := by
  decide +kernel

def mmmm_node_rpppmpStage0CutData11 : List Cut := (mmmm_node_rpppmpStage0.coordinate.updates.drop 50).take 5
def mmmm_node_rpppmpStage0CutBox11 : Box := [((mkRat (408507) 1000000), (mkRat (164143) 200000)), ((mkRat (427889) 1000000), (mkRat (912939) 1000000)), ((mkRat (101707) 1000000), (mkRat (108673) 500000)), ((mkRat (56637) 500000), (mkRat (7107) 31250)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (87919) 250000), (mkRat (193661) 250000)), ((mkRat (131923) 500000), (mkRat (117851) 200000)), ((mkRat (17717) 20000), 1), ((mkRat (884361) 1000000), 1), ((mkRat (312481) 500000), (mkRat (896471) 1000000)), ((mkRat (3411) 6250), (mkRat (819803) 1000000)), ((mkRat (99131) 250000), (mkRat (332597) 500000)), ((mkRat (3411) 6250), (mkRat (816451) 1000000))]
theorem mmmm_node_rpppmpStage0Cut11_checked : fastRefineBox (mmmm_node_rpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmpStage0CutBox10 mmmm_node_rpppmpStage0CutData11 = some mmmm_node_rpppmpStage0CutBox11 := by
  decide +kernel

def mmmm_node_rpppmpStage0CutData12 : List Cut := (mmmm_node_rpppmpStage0.coordinate.updates.drop 55).take 1
def mmmm_node_rpppmpStage0CutBox12 : Box := [((mkRat (408507) 1000000), (mkRat (164143) 200000)), ((mkRat (427889) 1000000), (mkRat (912939) 1000000)), ((mkRat (101707) 1000000), (mkRat (108673) 500000)), ((mkRat (56637) 500000), (mkRat (7107) 31250)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (87919) 250000), (mkRat (193661) 250000)), ((mkRat (131923) 500000), (mkRat (588917) 1000000)), ((mkRat (17717) 20000), 1), ((mkRat (884361) 1000000), 1), ((mkRat (312481) 500000), (mkRat (896471) 1000000)), ((mkRat (3411) 6250), (mkRat (819803) 1000000)), ((mkRat (99131) 250000), (mkRat (332597) 500000)), ((mkRat (3411) 6250), (mkRat (816451) 1000000))]
theorem mmmm_node_rpppmpStage0Cut12_checked : fastRefineBox (mmmm_node_rpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmpStage0CutBox11 mmmm_node_rpppmpStage0CutData12 = some mmmm_node_rpppmpStage0CutBox12 := by
  decide +kernel

theorem mmmm_node_rpppmpStage0Cuts_checked :
    fastRefineBox (mmmm_node_rpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmpStage0Input mmmm_node_rpppmpStage0.coordinate.updates = some mmmm_node_rpppmpStage0.coordinate.final := by
  let chunks := (mmmm_node_rpppmpStage0CutData1 ++ (mmmm_node_rpppmpStage0CutData2 ++ (mmmm_node_rpppmpStage0CutData3 ++ (mmmm_node_rpppmpStage0CutData4 ++ (mmmm_node_rpppmpStage0CutData5 ++ (mmmm_node_rpppmpStage0CutData6 ++ (mmmm_node_rpppmpStage0CutData7 ++ (mmmm_node_rpppmpStage0CutData8 ++ (mmmm_node_rpppmpStage0CutData9 ++ (mmmm_node_rpppmpStage0CutData10 ++ (mmmm_node_rpppmpStage0CutData11 ++ (mmmm_node_rpppmpStage0CutData12))))))))))))
  have hUpdates : chunks = mmmm_node_rpppmpStage0.coordinate.updates := by rfl
  have hFinal : mmmm_node_rpppmpStage0CutBox12 = mmmm_node_rpppmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmmm_node_rpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmpStage0Input updates = some mmmm_node_rpppmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmmm_node_rpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmmm_node_rpppmpStage0Cut1_checked (fastRefineBox_compose mmmm_node_rpppmpStage0Cut2_checked (fastRefineBox_compose mmmm_node_rpppmpStage0Cut3_checked (fastRefineBox_compose mmmm_node_rpppmpStage0Cut4_checked (fastRefineBox_compose mmmm_node_rpppmpStage0Cut5_checked (fastRefineBox_compose mmmm_node_rpppmpStage0Cut6_checked (fastRefineBox_compose mmmm_node_rpppmpStage0Cut7_checked (fastRefineBox_compose mmmm_node_rpppmpStage0Cut8_checked (fastRefineBox_compose mmmm_node_rpppmpStage0Cut9_checked (fastRefineBox_compose mmmm_node_rpppmpStage0Cut10_checked (fastRefineBox_compose mmmm_node_rpppmpStage0Cut11_checked (mmmm_node_rpppmpStage0Cut12_checked)))))))))))))

theorem mmmm_node_rpppmpStage0Coordinate_checked :
    mmmm_node_rpppmpStage0.coordinate.check .mmmm mmmm_node_rpppmpStage0Input mmmm_node_rpppmpStage0Facts4 mmmm_node_rpppmpStage0Records = true := by
  exact CoordinateStage.check_of_parts mmmm_node_rpppmpStage0Factors_checked mmmm_node_rpppmpStage0Cuts_checked

theorem mmmm_node_rpppmpStage0_checked : mmmm_node_rpppmpStage0.check .mmmm mmmm_node_rpppmpStage0Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))))) = true := by
  exact Stage.check_of_parts mmmm_node_rpppmpStage0Signs_checked mmmm_node_rpppmpStage0Area_checked (mmmm_node_rpppmpStage0Records_eq ▸ mmmm_node_rpppmpStage0Coordinate_checked)

def mmmm_node_rpppmpEndInput : Box := [((mkRat (408507) 1000000), (mkRat (164143) 200000)), ((mkRat (427889) 1000000), (mkRat (912939) 1000000)), ((mkRat (101707) 1000000), (mkRat (108673) 500000)), ((mkRat (56637) 500000), (mkRat (7107) 31250)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (87919) 250000), (mkRat (193661) 250000)), ((mkRat (131923) 500000), (mkRat (588917) 1000000)), ((mkRat (17717) 20000), 1), ((mkRat (884361) 1000000), 1), ((mkRat (312481) 500000), (mkRat (896471) 1000000)), ((mkRat (3411) 6250), (mkRat (819803) 1000000)), ((mkRat (99131) 250000), (mkRat (332597) 500000)), ((mkRat (3411) 6250), (mkRat (816451) 1000000))]

def mmmm_node_rpppmpEndFacts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))

def mmmm_node_rpppmpEndSignData1 : List SignStep := (mmmm_node_rpppmpEnd.signs.drop 0).take 8
def mmmm_node_rpppmpEndFacts1 : List SFact := mmmm_node_rpppmpEndSignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmpEndFacts0
theorem mmmm_node_rpppmpEndSigns1_checked :
    replaySigns .mmmm mmmm_node_rpppmpEndInput mmmm_node_rpppmpEndFacts0 mmmm_node_rpppmpEndSignData1 = some mmmm_node_rpppmpEndFacts1 := by
  decide +kernel

def mmmm_node_rpppmpEndSignData2 : List SignStep := (mmmm_node_rpppmpEnd.signs.drop 8).take 8
def mmmm_node_rpppmpEndFacts2 : List SFact := mmmm_node_rpppmpEndSignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmpEndFacts1
theorem mmmm_node_rpppmpEndSigns2_checked :
    replaySigns .mmmm mmmm_node_rpppmpEndInput mmmm_node_rpppmpEndFacts1 mmmm_node_rpppmpEndSignData2 = some mmmm_node_rpppmpEndFacts2 := by
  decide +kernel

def mmmm_node_rpppmpEndSignData3 : List SignStep := (mmmm_node_rpppmpEnd.signs.drop 16).take 8
def mmmm_node_rpppmpEndFacts3 : List SFact := mmmm_node_rpppmpEndSignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmpEndFacts2
theorem mmmm_node_rpppmpEndSigns3_checked :
    replaySigns .mmmm mmmm_node_rpppmpEndInput mmmm_node_rpppmpEndFacts2 mmmm_node_rpppmpEndSignData3 = some mmmm_node_rpppmpEndFacts3 := by
  decide +kernel

def mmmm_node_rpppmpEndSignData4 : List SignStep := (mmmm_node_rpppmpEnd.signs.drop 24).take 4
def mmmm_node_rpppmpEndFacts4 : List SFact := mmmm_node_rpppmpEndSignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmpEndFacts3
theorem mmmm_node_rpppmpEndSigns4_checked :
    replaySigns .mmmm mmmm_node_rpppmpEndInput mmmm_node_rpppmpEndFacts3 mmmm_node_rpppmpEndSignData4 = some mmmm_node_rpppmpEndFacts4 := by
  decide +kernel

theorem mmmm_node_rpppmpEndSigns_checked :
    replaySigns .mmmm mmmm_node_rpppmpEndInput mmmm_node_rpppmpEndFacts0 mmmm_node_rpppmpEnd.signs = some mmmm_node_rpppmpEndFacts4 := by
  change replaySigns .mmmm mmmm_node_rpppmpEndInput mmmm_node_rpppmpEndFacts0 (mmmm_node_rpppmpEndSignData1 ++ (mmmm_node_rpppmpEndSignData2 ++ (mmmm_node_rpppmpEndSignData3 ++ (mmmm_node_rpppmpEndSignData4)))) = some mmmm_node_rpppmpEndFacts4
  simp only [replaySigns_append, mmmm_node_rpppmpEndSigns1_checked, mmmm_node_rpppmpEndSigns2_checked, mmmm_node_rpppmpEndSigns3_checked, mmmm_node_rpppmpEndSigns4_checked, Option.bind_some]

theorem mmmm_node_rpppmpEndSeeds0_checked :
    (listSlice mmmm_node_rpppmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmpEndInput mmmm_node_rpppmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmpEndSeeds1_checked :
    (listSlice mmmm_node_rpppmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmpEndInput mmmm_node_rpppmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmpEndSeeds2_checked :
    (listSlice mmmm_node_rpppmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmpEndInput mmmm_node_rpppmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmpEndSeeds3_checked :
    (listSlice mmmm_node_rpppmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmpEndInput mmmm_node_rpppmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmpEndSeeds4_checked :
    (listSlice mmmm_node_rpppmpEnd.area.seeds (32,3)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmpEndInput mmmm_node_rpppmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmpEndSeeds_checked : mmmm_node_rpppmpEnd.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmpEndInput mmmm_node_rpppmpEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmpEndSeeds0_checked, mmmm_node_rpppmpEndSeeds1_checked, mmmm_node_rpppmpEndSeeds2_checked, mmmm_node_rpppmpEndSeeds3_checked, mmmm_node_rpppmpEndSeeds4_checked]

def mmmm_node_rpppmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (408507) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (7237518519) 20000000000))⟩,
    ⟨34, true, ((mkRat (14852660989) 15625000000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨148, true, ((mkRat (279) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (494239620641) 500000000000))⟩,
    ⟨37, false, ((mkRat (18198057081) 20000000000))⟩,
    ⟨39, false, ((mkRat (194030433383) 250000000000))⟩,
    ⟨47, false, ((mkRat (449912446043) 500000000000))⟩,
    ⟨48, false, ((mkRat (652070767) 781250000))⟩,
    ⟨134, false, ((mkRat (413291677) 625000000))⟩,
    ⟨137, false, ((mkRat (898293) 1000000))⟩,
    ⟨138, false, ((mkRat (1715833257) 2500000000))⟩,
    ⟨148, false, ((mkRat (514709124881) 1000000000000))⟩,
    ⟨347, false, ((mkRat (398269879359) 500000000000))⟩,
    ⟨348, false, ((mkRat (543755017699) 1000000000000))⟩,
    ⟨367, false, ((mkRat (145596227733) 250000000000))⟩,
    ⟨478, false, ((mkRat (1258707557) 3125000000))⟩,
    ⟨38, false, ((mkRat (723903) 1000000))⟩,
    ⟨368, false, ((mkRat (79277) 200000))⟩,
    ⟨36, true, ((mkRat (198727) 1000000))⟩,
    ⟨134, true, ((mkRat (69767) 200000))⟩,
    ⟨48, true, ((mkRat (4403) 10000))⟩,
    ⟨49, true, ((mkRat (59471) 250000))⟩,
    ⟨149, true, ((mkRat (5369) 50000))⟩,
    ⟨67, true, ((mkRat (28021) 250000))⟩,
    ⟨167, true, ((mkRat (196449) 1000000))⟩,
    ⟨78, true, ((mkRat (64361) 500000))⟩,
    ⟨178, true, ((mkRat (71097) 500000))⟩,
    ⟨368, true, ((mkRat (128837) 1000000))⟩,
    ⟨389, true, ((mkRat (56933) 500000))⟩,
    ⟨67, true, ((mkRat (83417) 500000))⟩,
    ⟨479, true, ((mkRat (2129) 15625))⟩,
    ⟨168, true, ((mkRat (6557) 40000))⟩,
    ⟨89, true, ((mkRat (207153) 1000000))⟩,
    ⟨47, true, ((mkRat (734667) 1000000))⟩,
    ⟨37, true, ((mkRat (148949) 200000))⟩,
    ⟨49, true, ((mkRat (33431) 125000))⟩,
    ⟨367, false, ((mkRat (272171) 500000))⟩,
    ⟨38, true, ((mkRat (105141) 250000))⟩,
    ⟨38, false, ((mkRat (688181) 1000000))⟩,
    ⟨48, true, ((mkRat (567601) 1000000))⟩,
    ⟨138, true, ((mkRat (192881) 500000))⟩,
    ⟨148, true, ((mkRat (14669) 50000))⟩,
    ⟨348, true, ((mkRat (149933) 500000))⟩,
    ⟨367, true, ((mkRat (314837) 1000000))⟩,
    ⟨138, false, ((mkRat (39853) 62500))⟩,
    ⟨348, false, ((mkRat (252643) 500000))⟩,
    ⟨478, true, ((mkRat (43317) 250000))⟩,
    ⟨167, true, ((mkRat (257891) 1000000))⟩,
    ⟨689, true, ((mkRat (112223) 1000000))⟩,
    ⟨36, true, ((mkRat (110139) 500000))⟩,
    ⟨468, false, ((mkRat (218609) 500000))⟩,
    ⟨39, true, ((mkRat (127241) 250000))⟩,
    ⟨49, false, ((mkRat (51623) 100000))⟩,
    ⟨389, true, ((mkRat (61941) 500000))⟩,
    ⟨368, true, ((mkRat (64691) 500000))⟩,
    ⟨39, false, ((mkRat (30051) 40000))⟩,
    ⟨49, true, ((mkRat (11177) 40000))⟩,
    ⟨149, true, ((mkRat (59101) 500000))⟩,
    ⟨78, true, ((mkRat (155741) 1000000))⟩,
    ⟨367, false, ((mkRat (522791) 1000000))⟩,
    ⟨38, false, ((mkRat (330581) 500000))⟩,
    ⟨48, true, ((mkRat (289789) 500000))⟩,
    ⟨148, true, ((mkRat (152101) 500000))⟩,
    ⟨348, true, ((mkRat (154941) 500000))⟩,
    ⟨367, true, ((mkRat (157691) 500000))⟩,
    ⟨468, true, ((mkRat (298223) 1000000))⟩,
    ⟨17, true, ((mkRat (373683) 1000000))⟩,
    ⟨36, true, ((mkRat (110263) 500000))⟩,
    ⟨134, true, ((mkRat (380979) 1000000))⟩,
    ⟨49, true, ((mkRat (28163) 100000))⟩,
    ⟨149, true, ((mkRat (12611) 100000))⟩,
    ⟨478, true, ((mkRat (1551) 8000))⟩,
    ⟨178, true, ((mkRat (169333) 1000000))⟩,
    ⟨78, true, ((mkRat (4113) 25000))⟩,
    ⟨368, true, ((mkRat (70203) 500000))⟩,
    ⟨389, true, ((mkRat (12901) 100000))⟩,
    ⟨67, true, ((mkRat (184793) 1000000))⟩,
    ⟨479, true, ((mkRat (167513) 1000000))⟩,
    ⟨168, true, ((mkRat (1723) 10000))⟩,
    ⟨89, true, ((mkRat (209283) 1000000))⟩,
    ⟨48, true, ((mkRat (59929) 100000))⟩,
    ⟨49, true, ((mkRat (58459) 200000))⟩,
    ⟨367, false, ((mkRat (63073) 125000))⟩,
    ⟨38, true, ((mkRat (113483) 250000))⟩,
    ⟨38, false, ((mkRat (652383) 1000000))⟩,
    ⟨138, true, ((mkRat (202853) 500000))⟩,
    ⟨148, true, ((mkRat (31211) 100000))⟩,
    ⟨348, true, ((mkRat (31501) 100000))⟩,
    ⟨367, true, ((mkRat (163203) 500000))⟩,
    ⟨138, false, ((mkRat (301153) 500000))⟩,
    ⟨348, false, ((mkRat (118487) 250000))⟩,
    ⟨478, true, ((mkRat (200571) 1000000))⟩,
    ⟨167, true, ((mkRat (144053) 500000))⟩,
    ⟨689, true, ((mkRat (11421) 100000))⟩,
    ⟨36, true, ((mkRat (225539) 1000000))⟩,
    ⟨468, false, ((mkRat (16943) 40000))⟩,
    ⟨389, true, ((mkRat (65111) 500000))⟩,
    ⟨478, false, ((mkRat (38853) 100000))⟩,
    ⟨49, true, ((mkRat (304119) 1000000))⟩,
    ⟨149, true, ((mkRat (17) 125))⟩,
    ⟨78, true, ((mkRat (171323) 1000000))⟩,
    ⟨367, false, ((mkRat (499571) 1000000))⟩,
    ⟨38, false, ((mkRat (32279) 50000))⟩,
    ⟨48, true, ((mkRat (303201) 500000))⟩,
    ⟨137, true, ((mkRat (88439) 125000))⟩,
    ⟨148, true, ((mkRat (161) 500))⟩,
    ⟨348, true, ((mkRat (158111) 500000))⟩,
    ⟨468, true, ((mkRat (30021) 100000))⟩,
    ⟨134, true, ((mkRat (80391) 200000))⟩,
    ⟨478, true, ((mkRat (643) 3125))⟩,
    ⟨178, true, ((mkRat (185343) 1000000))⟩,
    ⟨78, true, ((mkRat (89159) 500000))⟩,
    ⟨368, true, ((mkRat (147551) 1000000))⟩,
    ⟨67, true, ((mkRat (99927) 500000))⟩,
    ⟨168, true, ((mkRat (87883) 500000))⟩,
    ⟨48, true, ((mkRat (155303) 250000))⟩,
    ⟨37, true, ((mkRat (751799) 1000000))⟩,
    ⟨38, true, ((mkRat (46609) 100000))⟩,
    ⟨38, false, ((mkRat (127717) 200000))⟩,
    ⟨367, true, ((mkRat (333551) 1000000))⟩,
    ⟨467, true, ((mkRat (84349) 200000))⟩,
    ⟨138, false, ((mkRat (147171) 250000))⟩,
    ⟨348, false, ((mkRat (461869) 1000000))⟩,
    ⟨167, true, ((mkRat (152453) 500000))⟩,
    ⟨36, true, ((mkRat (114759) 500000))⟩,
    ⟨67, false, ((mkRat (67817) 200000))⟩,
    ⟨468, false, ((mkRat (417619) 1000000))⟩,
    ⟨37, true, ((mkRat (762923) 1000000))⟩,
    ⟨367, false, ((mkRat (480531) 1000000))⟩,
    ⟨137, true, ((mkRat (731457) 1000000))⟩,
    ⟨17, true, ((mkRat (375393) 1000000))⟩,
    ⟨36, true, ((mkRat (23067) 100000))⟩,
    ⟨368, true, ((mkRat (154747) 1000000))⟩,
    ⟨178, true, ((mkRat (200573) 1000000))⟩,
    ⟨478, true, ((mkRat (3374) 15625))⟩,
    ⟨78, true, ((mkRat (7457) 40000))⟩,
    ⟨67, true, ((mkRat (104771) 500000))⟩,
    ⟨37, true, ((mkRat (773763) 1000000))⟩,
    ⟨38, true, ((mkRat (478417) 1000000))⟩,
    ⟨38, false, ((mkRat (315239) 500000))⟩,
    ⟨367, true, ((mkRat (340747) 1000000))⟩,
    ⟨138, false, ((mkRat (580681) 1000000))⟩,
    ⟨167, true, ((mkRat (32179) 100000))⟩,
    ⟨36, true, ((mkRat (47013) 200000))⟩,
    ⟨67, false, ((mkRat (164077) 500000))⟩,
    ⟨37, true, ((mkRat (392677) 500000))⟩,
    ⟨367, false, ((mkRat (29081) 62500))⟩,
    ⟨137, true, ((mkRat (755537) 1000000))⟩,
    ⟨17, true, ((mkRat (377503) 1000000))⟩,
    ⟨36, true, ((mkRat (47253) 200000))⟩,
    ⟨368, true, ((mkRat (163527) 1000000))⟩,
    ⟨78, true, ((mkRat (49713) 250000))⟩,
    ⟨178, true, ((mkRat (6729) 31250))⟩,
    ⟨67, true, ((mkRat (218277) 1000000))⟩,
    ⟨37, true, ((mkRat (795289) 1000000))⟩,
    ⟨367, false, ((mkRat (455361) 1000000))⟩,
    ⟨38, false, ((mkRat (618051) 1000000))⟩,
    ⟨367, true, ((mkRat (349527) 1000000))⟩,
    ⟨136, false, ((mkRat (45203) 250000))⟩,
    ⟨167, true, ((mkRat (339523) 1000000))⟩,
    ⟨36, true, ((mkRat (120643) 500000))⟩,
    ⟨67, false, ((mkRat (31477) 100000))⟩,
    ⟨138, false, ((mkRat (284149) 500000))⟩,
    ⟨37, true, ((mkRat (80909) 100000))⟩,
    ⟨367, false, ((mkRat (22517) 50000))⟩,
    ⟨137, true, ((mkRat (15641) 20000))⟩,
    ⟨17, true, ((mkRat (47467) 125000))⟩,
    ⟨36, true, ((mkRat (48543) 200000))⟩,
    ⟨368, true, ((mkRat (8749) 50000))⟩,
    ⟨78, true, ((mkRat (106081) 500000))⟩,
    ⟨178, true, ((mkRat (3619) 15625))⟩,
    ⟨67, true, ((mkRat (4591) 20000))⟩,
    ⟨168, true, ((mkRat (19471) 100000))⟩,
    ⟨37, true, ((mkRat (25681) 31250))⟩,
    ⟨367, false, ((mkRat (218819) 500000))⟩,
    ⟨38, false, ((mkRat (604741) 1000000))⟩,
    ⟨138, true, ((mkRat (46269) 100000))⟩,
    ⟨137, true, ((mkRat (393653) 500000))⟩,
    ⟨367, true, ((mkRat (18049) 50000))⟩,
    ⟨136, false, ((mkRat (76617) 500000))⟩,
    ⟨167, true, ((mkRat (35993) 100000))⟩,
    ⟨36, true, ((mkRat (124619) 500000))⟩,
    ⟨67, false, ((mkRat (297459) 1000000))⟩,
    ⟨138, false, ((mkRat (274537) 500000))⟩,
    ⟨37, true, ((mkRat (104971) 125000))⟩,
    ⟨367, false, ((mkRat (86223) 200000))⟩,
    ⟨38, true, ((mkRat (258609) 500000))⟩,
    ⟨137, true, ((mkRat (81391) 100000))⟩,
    ⟨368, false, ((mkRat (49023) 200000))⟩,
    ⟨17, true, ((mkRat (382623) 1000000))⟩,
    ⟨36, true, ((mkRat (251099) 1000000))⟩,
    ⟨368, true, ((mkRat (38273) 200000))⟩,
    ⟨178, true, ((mkRat (12661) 50000))⟩,
    ⟨78, true, ((mkRat (9261) 40000))⟩,
    ⟨67, true, ((mkRat (123131) 500000))⟩,
    ⟨168, true, ((mkRat (51353) 250000))⟩,
    ⟨367, false, ((mkRat (206271) 500000))⟩,
    ⟨38, true, ((mkRat (66933) 125000))⟩,
    ⟨37, true, ((mkRat (859989) 1000000))⟩,
    ⟨38, false, ((mkRat (292689) 500000))⟩,
    ⟨138, true, ((mkRat (489777) 1000000))⟩,
    ⟨137, true, ((mkRat (835997) 1000000))⟩,
    ⟨367, true, ((mkRat (75473) 200000))⟩,
    ⟨167, true, ((mkRat (388109) 1000000))⟩,
    ⟨36, true, ((mkRat (65161) 250000))⟩,
    ⟨67, false, ((mkRat (272723) 1000000))⟩,
    ⟨68, false, ((mkRat (18201) 200000))⟩]
theorem mmmm_node_rpppmpEndRecords_eq : mmmm_node_rpppmpEndRecords = mmmm_node_rpppmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rpppmpEndArea0_checked :
    mmmm_node_rpppmpEnd.area.checkSlice .mmmm mmmm_node_rpppmpEndInput mmmm_node_rpppmpEndFacts4 mmmm_node_rpppmpEndRecords (0,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmpEndArea1_checked :
    mmmm_node_rpppmpEnd.area.checkSlice .mmmm mmmm_node_rpppmpEndInput mmmm_node_rpppmpEndFacts4 mmmm_node_rpppmpEndRecords (12,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmpEndArea2_checked :
    mmmm_node_rpppmpEnd.area.checkSlice .mmmm mmmm_node_rpppmpEndInput mmmm_node_rpppmpEndFacts4 mmmm_node_rpppmpEndRecords (24,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmpEndArea3_checked :
    mmmm_node_rpppmpEnd.area.checkSlice .mmmm mmmm_node_rpppmpEndInput mmmm_node_rpppmpEndFacts4 mmmm_node_rpppmpEndRecords (36,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmpEndArea4_checked :
    mmmm_node_rpppmpEnd.area.checkSlice .mmmm mmmm_node_rpppmpEndInput mmmm_node_rpppmpEndFacts4 mmmm_node_rpppmpEndRecords (48,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmpEndArea5_checked :
    mmmm_node_rpppmpEnd.area.checkSlice .mmmm mmmm_node_rpppmpEndInput mmmm_node_rpppmpEndFacts4 mmmm_node_rpppmpEndRecords (60,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmpEndArea6_checked :
    mmmm_node_rpppmpEnd.area.checkSlice .mmmm mmmm_node_rpppmpEndInput mmmm_node_rpppmpEndFacts4 mmmm_node_rpppmpEndRecords (72,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmpEndArea7_checked :
    mmmm_node_rpppmpEnd.area.checkSlice .mmmm mmmm_node_rpppmpEndInput mmmm_node_rpppmpEndFacts4 mmmm_node_rpppmpEndRecords (84,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmpEndArea8_checked :
    mmmm_node_rpppmpEnd.area.checkSlice .mmmm mmmm_node_rpppmpEndInput mmmm_node_rpppmpEndFacts4 mmmm_node_rpppmpEndRecords (96,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmpEndArea9_checked :
    mmmm_node_rpppmpEnd.area.checkSlice .mmmm mmmm_node_rpppmpEndInput mmmm_node_rpppmpEndFacts4 mmmm_node_rpppmpEndRecords (108,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmpEndArea10_checked :
    mmmm_node_rpppmpEnd.area.checkSlice .mmmm mmmm_node_rpppmpEndInput mmmm_node_rpppmpEndFacts4 mmmm_node_rpppmpEndRecords (120,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmpEndArea11_checked :
    mmmm_node_rpppmpEnd.area.checkSlice .mmmm mmmm_node_rpppmpEndInput mmmm_node_rpppmpEndFacts4 mmmm_node_rpppmpEndRecords (132,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmpEndArea12_checked :
    mmmm_node_rpppmpEnd.area.checkSlice .mmmm mmmm_node_rpppmpEndInput mmmm_node_rpppmpEndFacts4 mmmm_node_rpppmpEndRecords (144,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmpEndArea13_checked :
    mmmm_node_rpppmpEnd.area.checkSlice .mmmm mmmm_node_rpppmpEndInput mmmm_node_rpppmpEndFacts4 mmmm_node_rpppmpEndRecords (156,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmpEndArea14_checked :
    mmmm_node_rpppmpEnd.area.checkSlice .mmmm mmmm_node_rpppmpEndInput mmmm_node_rpppmpEndFacts4 mmmm_node_rpppmpEndRecords (168,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmpEndArea15_checked :
    mmmm_node_rpppmpEnd.area.checkSlice .mmmm mmmm_node_rpppmpEndInput mmmm_node_rpppmpEndFacts4 mmmm_node_rpppmpEndRecords (180,11) = true := by
  decide +kernel

theorem mmmm_node_rpppmpEndArea_checked :
    mmmm_node_rpppmpEnd.area.check .mmmm mmmm_node_rpppmpEndInput mmmm_node_rpppmpEndFacts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rpppmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 11)] mmmm_node_rpppmpEndRecords_eq (by decide +kernel) mmmm_node_rpppmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmpEndArea0_checked, mmmm_node_rpppmpEndArea1_checked, mmmm_node_rpppmpEndArea2_checked, mmmm_node_rpppmpEndArea3_checked, mmmm_node_rpppmpEndArea4_checked, mmmm_node_rpppmpEndArea5_checked, mmmm_node_rpppmpEndArea6_checked, mmmm_node_rpppmpEndArea7_checked, mmmm_node_rpppmpEndArea8_checked, mmmm_node_rpppmpEndArea9_checked, mmmm_node_rpppmpEndArea10_checked, mmmm_node_rpppmpEndArea11_checked, mmmm_node_rpppmpEndArea12_checked, mmmm_node_rpppmpEndArea13_checked, mmmm_node_rpppmpEndArea14_checked, mmmm_node_rpppmpEndArea15_checked]

theorem mmmm_node_rpppmpEnd_checked : mmmm_node_rpppmpEnd.check .mmmm mmmm_node_rpppmpEndInput (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))))) = true := by
  apply AreaLeaf.check_of_parts mmmm_node_rpppmpEndSigns_checked mmmm_node_rpppmpEndArea_checked
  rw [← mmmm_node_rpppmpEndRecords_eq]
  decide +kernel

def mmmm_node_rpppmp : Branch :=
  .refine mmmm_node_rpppmpStage0 (.area mmmm_node_rpppmpEnd)

theorem mmmm_node_rpppmp_checked : mmmm_node_rpppmp.check .mmmm [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103489) 1000000), (mkRat (851017) 1000000)), ((mkRat (20699) 200000), (mkRat (851027) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (9028) 15625), (mkRat (112063) 125000)), ((mkRat (20617) 40000), (mkRat (417011) 500000)), ((mkRat (18991) 50000), (mkRat (86189) 125000)), ((mkRat (25771) 50000), (mkRat (412477) 500000))] (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))))) = true := by
  change mmmm_node_rpppmpStage0.check .mmmm mmmm_node_rpppmpStage0Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))))) && (mmmm_node_rpppmpEnd.check .mmmm mmmm_node_rpppmpEndInput (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))) = true
  rw [mmmm_node_rpppmpStage0_checked, mmmm_node_rpppmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
