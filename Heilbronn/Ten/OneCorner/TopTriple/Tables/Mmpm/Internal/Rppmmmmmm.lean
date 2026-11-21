module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rppmmmmmm in the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rppmmmmmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (14444840427) 200000000000)),
    .box (0, 3, 8) true ((mkRat (-17946692657) 100000000000)),
    .box (0, 3, 9) true ((mkRat (-2919381043) 6250000000)),
    .box (0, 4, 6) false ((mkRat (-12153139017) 100000000000)),
    .box (0, 4, 8) false ((mkRat (-93104330639) 200000000000)),
    .box (0, 4, 9) false ((mkRat (-9659480479) 50000000000)),
    .box (0, 8, 9) true ((mkRat (41122437247) 500000000000)),
    .box (1, 2, 8) true ((mkRat (-80044105419) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-9266006637) 100000000000)),
    .box (1, 3, 9) true ((mkRat (1334090339) 62500000000)),
    .box (1, 6, 7) true ((mkRat (1540836123) 100000000000)),
    .box (1, 7, 8) false ((mkRat (-16299801069) 1000000000000)),
    .box (2, 4, 8) false ((mkRat (1995394169) 62500000000)),
    .box (2, 4, 9) false ((mkRat (580818103) 6250000000)),
    .box (2, 7, 9) true ((mkRat (-936967297) 100000000000)),
    .support ⟨(1, 4, 8), [], 3, ((1, 3, 8), true)⟩ 2 3 true,
    .line ⟨1, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨1, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .quadrilateral ⟨(0, 2, 3, 7), [6, 8], 9, ((0, 7, 9), true), ((mkRat (98612401) 97656250))⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 1, 4, 9⟩ ((1, 8, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 0, 2, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (6383) 15625))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (6383) 15625))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 8) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (37926928039) 40000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (63494660233) 500000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (916791) 1000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (41742411021) 200000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (624271412421) 1000000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247427583039) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (420609314271) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (428799169641) 500000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (449281) 500000))),
    (.cap (1, 7, 8) false .box, ((mkRat (303913683877) 500000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (66139493147) 100000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (449281) 500000))),
    (.cap (3, 4, 7) false .box, ((mkRat (201853416961) 250000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (272358185729) 500000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (276954330359) 500000000000)))], #[⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [20, 8, 24, 6, 32], ⟨areaIndex (3, 4, 8), true, ((mkRat (33917) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [19, 1, 13, 6, 33], ⟨areaIndex (1, 3, 4), true, ((mkRat (6703) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [19, 15, 23, 13, 35], ⟨areaIndex (4, 7, 9), true, ((mkRat (3147) 31250))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [42, 15, 25, 12, 24, 13, 36], ⟨areaIndex (3, 4, 9), true, ((mkRat (141171) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [0, 17, 11, 3, 7, 10, 37], ⟨areaIndex (0, 1, 6), true, ((mkRat (132739) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 1 3 7 9), [12, 25, 23, 14, 15, 42, 41], ⟨areaIndex (1, 3, 9), true, ((mkRat (93071) 500000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [43, 26, 13, 24, 12, 25, 39], ⟨areaIndex (1, 8, 9), true, ((mkRat (2199) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [19, 6, 31], ⟨areaIndex (0, 4, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [19, 6, 33], ⟨areaIndex (0, 3, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [45, 6, 32], ⟨areaIndex (0, 4, 9), true, ((mkRat (397) 1600))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [15, 48, 26], ⟨areaIndex (1, 7, 8), true, ((mkRat (5919) 20000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [44, 25, 26], ⟨areaIndex (4, 7, 8), true, ((mkRat (17919) 62500))⟩⟩,
    ⟨.relation (.quad (2, 3, 7, 4) [6, 8, 9] false), [38], ⟨areaIndex (2, 3, 7), true, ((mkRat (15427) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [27, 11, 7, 46, 6, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (56591) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [29, 18, 9, 4, 50, 54, 22], ⟨areaIndex (3, 6, 7), true, ((mkRat (192547) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [35, 23, 15, 47, 27, 31], ⟨areaIndex (0, 3, 9), false, ((mkRat (820781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [35, 23, 15, 47, 43, 39], ⟨areaIndex (3, 4, 9), false, ((mkRat (210559) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 3, 4, false⟩, [39, 53, 22, 42, 39], ⟨areaIndex (3, 4, 8), false, ((mkRat (42771) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [40, 26, 24, 22, 12, 47], ⟨areaIndex (1, 3, 8), true, ((mkRat (150267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [40, 26, 24, 22, 19, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (142589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [41, 26, 25, 44, 43, 12, 60], ⟨areaIndex (1, 3, 9), true, ((mkRat (15279) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [41, 26, 25, 44, 19, 61], ⟨areaIndex (3, 4, 9), true, ((mkRat (35611) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [16, 17, 55], ⟨areaIndex (2, 3, 4), true, ((mkRat (149591) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [63, 8, 24, 6, 57], ⟨areaIndex (3, 4, 8), true, ((mkRat (155853) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [22, 62, 24, 12, 40], ⟨areaIndex (1, 3, 8), true, ((mkRat (5007) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [65, 51, 25, 6, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (73957) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [64, 28, 30], ⟨areaIndex (0, 2, 4), false, ((mkRat (899241) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [67, 6, 57], ⟨areaIndex (0, 4, 9), true, ((mkRat (137653) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [35, 23, 15, 62, 27, 31], ⟨areaIndex (0, 3, 9), false, ((mkRat (820429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [41, 26, 25, 44, 43, 12, 66], ⟨areaIndex (1, 3, 9), true, ((mkRat (251077) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [67, 8, 24, 6, 70], ⟨areaIndex (3, 4, 8), true, ((mkRat (157781) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [22, 71, 24, 12, 40], ⟨areaIndex (1, 3, 8), true, ((mkRat (161353) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [72, 69, 25, 6, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (2398) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [74, 6, 70], ⟨areaIndex (0, 4, 9), true, ((mkRat (4394) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, true⟩, [35, 22, 52, 73, 27, 31], ⟨areaIndex (0, 3, 8), false, ((mkRat (613863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [35, 23, 15, 71, 27, 31], ⟨areaIndex (0, 3, 9), false, ((mkRat (820389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [41, 26, 25, 44, 43, 12, 73], ⟨areaIndex (1, 3, 9), true, ((mkRat (251827) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [74, 8, 24, 6, 77], ⟨areaIndex (3, 4, 8), true, ((mkRat (79839) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [79, 75, 25, 6, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (77591) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [80, 6, 77], ⟨areaIndex (0, 4, 9), true, ((mkRat (141483) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 4, 7, true⟩, [76, 21, 9, 7, 49, 19, 53], ⟨areaIndex (4, 6, 7), true, ((mkRat (41569) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [35, 23, 15, 78, 27, 31], ⟨areaIndex (0, 3, 9), false, ((mkRat (25637) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [80, 8, 24, 6, 83], ⟨areaIndex (3, 4, 8), true, ((mkRat (160261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [84, 81, 25, 6, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (1557) 10000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [85, 6, 83], ⟨areaIndex (0, 4, 9), true, ((mkRat (283489) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [85, 8, 24, 6, 83], ⟨areaIndex (3, 4, 8), true, ((mkRat (160437) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [87, 86, 25, 6, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (9741) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [88, 6, 83], ⟨areaIndex (0, 4, 9), true, ((mkRat (56729) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [88, 8, 24, 6, 83], ⟨areaIndex (3, 4, 8), true, ((mkRat (16049) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [90, 89, 25, 6, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (155903) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [91, 6, 83], ⟨areaIndex (0, 4, 9), true, ((mkRat (70923) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [91, 8, 24, 6, 83], ⟨areaIndex (3, 4, 8), true, ((mkRat (80253) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [93, 92, 25, 6, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (155917) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [94, 6, 83], ⟨areaIndex (0, 4, 9), true, ((mkRat (141853) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [94, 8, 24, 6, 83], ⟨areaIndex (3, 4, 8), true, ((mkRat (160511) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [96, 95, 25, 6, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (155921) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [97, 6, 83], ⟨areaIndex (0, 4, 9), true, ((mkRat (28371) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [97, 8, 24, 6, 83], ⟨areaIndex (3, 4, 8), true, ((mkRat (2508) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [99, 98, 25, 6, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (77961) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [100, 6, 83], ⟨areaIndex (0, 4, 9), true, ((mkRat (283711) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 68 (0, 2, 4) true, [((mkRat (899241) 1000000), []), (-1, [1])]⟩,
    ⟨.endpoint 54 (2, 3, 7) true, [((mkRat (-15427) 125000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 56 (3, 6, 7) false, [((mkRat (-192547) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 5 (0, 2, 8) true, [((mkRat (-279) 1000), []), (1, [1, 11])]⟩,
    ⟨.endpoint 17 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 7 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (0, 2, 3, 8) [6] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.relation (.quad (2, 3, 7, 4) [6, 8, 9] false), [((mkRat (-93) 91), []), (-1, [1]), (1, [1, 2]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 19 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 13 (1, 4, 7) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 22 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 23 (3, 7, 9) true, [((mkRat (-279) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 100 (3, 4, 9) false, [((mkRat (-577961) 500000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 15 (1, 7, 9) false, [((mkRat (-93) 1000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.pentagon ⟨⟨(0, 3, 8, 9, 4), true, ((mkRat (2641) 5000), (mkRat (3049) 10000), (mkRat (3049) 10000)), ⟨.record 8, (mkRat (279) 1000)⟩, ⟨.record 24, (mkRat (93) 1000)⟩, ⟨.record 25, (mkRat (93) 1000)⟩, ⟨.record 6, (mkRat (37926928039) 40000000000)⟩, ⟨.record 83, (mkRat (25637) 31250)⟩, ⟨.record 101, (mkRat (283711) 1000000)⟩, ⟨.record 58, (mkRat (210559) 500000)⟩⟩, true, ⟨.record 30, (mkRat (247427583039) 250000000000)⟩⟩, [((mkRat (-56913328039) 40000000000), []), ((mkRat (56913328039) 40000000000), [2, 3]), ((mkRat (-56913328039) 40000000000), [2, 12]), ((mkRat (-247427583039) 250000000000), [3, 13]), ((mkRat (247427583039) 250000000000), [12]), ((mkRat (56913328039) 40000000000), [13])]⟩,
    ⟨.pentagon ⟨⟨(3, 8, 9, 4, 0), true, ((mkRat (3049) 10000), (mkRat (3049) 10000), (mkRat (2663) 5000)), ⟨.record 24, (mkRat (93) 1000)⟩, ⟨.record 25, (mkRat (93) 1000)⟩, ⟨.record 101, (mkRat (283711) 1000000)⟩, ⟨.record 8, (mkRat (279) 1000)⟩, ⟨.record 59, (mkRat (42771) 100000)⟩, ⟨.record 6, (mkRat (37926928039) 40000000000)⟩, ⟨.record 34, (mkRat (428799169641) 500000000000)⟩⟩, false, ⟨.record 30, (mkRat (247427583039) 250000000000)⟩⟩, [((mkRat (-1395652621693) 1000000000000), []), ((mkRat (1395652621693) 1000000000000), [2, 3]), ((mkRat (-247427583039) 250000000000), [2, 10]), ((mkRat (-1395652621693) 1000000000000), [3, 11]), ((mkRat (1395652621693) 1000000000000), [10]), ((mkRat (247427583039) 250000000000), [11])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 82 (4, 6, 7) true, [((mkRat (-41569) 100000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 53 (4, 7, 8) false, [((mkRat (-17919) 62500), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩],
    [⟨0, 1, false, ((mkRat (899241) 1000000))⟩,
    ⟨1, 1, false, ((mkRat (87741) 100000))⟩,
    ⟨2, 6, false, ((mkRat (785717) 1000000))⟩,
    ⟨3, 1, true, ((mkRat (409733) 1000000))⟩,
    ⟨4, 6, true, ((mkRat (337059) 1000000))⟩,
    ⟨5, 7, true, ((mkRat (12719) 100000))⟩,
    ⟨6, 0, true, ((mkRat (409733) 1000000))⟩,
    ⟨7, 11, true, ((mkRat (195261) 500000))⟩,
    ⟨8, 1, false, ((mkRat (215663) 250000))⟩,
    ⟨9, 2, true, ((mkRat (107807) 1000000))⟩,
    ⟨10, 3, false, ((mkRat (111071) 500000))⟩,
    ⟨10, 8, true, ((mkRat (13739) 15625))⟩,
    ⟨10, 9, true, ((mkRat (110019) 125000))⟩,
    ⟨11, 0, false, ((mkRat (228667) 250000))⟩,
    ⟨2, 6, false, ((mkRat (784187) 1000000))⟩,
    ⟨12, 10, false, ((mkRat (895763) 1000000))⟩,
    ⟨13, 12, false, ((mkRat (85911) 125000))⟩,
    ⟨14, 12, true, ((mkRat (98971) 250000))⟩,
    ⟨15, 13, false, ((mkRat (220079) 250000))⟩,
    ⟨5, 7, true, ((mkRat (129337) 1000000))⟩,
    ⟨7, 11, true, ((mkRat (393881) 1000000))⟩,
    ⟨8, 1, false, ((mkRat (107709) 125000))⟩,
    ⟨16, 13, true, ((mkRat (9836) 15625))⟩,
    ⟨17, 10, true, ((mkRat (622881) 1000000))⟩,
    ⟨9, 2, true, ((mkRat (107929) 1000000))⟩,
    ⟨18, 0, true, ((mkRat (418651) 1000000))⟩,
    ⟨18, 3, true, ((mkRat (25419) 250000))⟩,
    ⟨10, 2, false, ((mkRat (227451) 1000000))⟩,
    ⟨10, 3, false, ((mkRat (55509) 250000))⟩,
    ⟨10, 8, true, ((mkRat (21991) 25000))⟩,
    ⟨10, 9, true, ((mkRat (440239) 500000))⟩,
    ⟨11, 0, false, ((mkRat (91457) 100000))⟩,
    ⟨2, 6, false, ((mkRat (392079) 500000))⟩,
    ⟨19, 7, false, ((mkRat (537261) 1000000))⟩,
    ⟨12, 10, false, ((mkRat (895749) 1000000))⟩,
    ⟨20, 11, false, ((mkRat (340423) 500000))⟩,
    ⟨3, 1, true, ((mkRat (51223) 125000))⟩,
    ⟨13, 12, false, ((mkRat (137449) 200000))⟩,
    ⟨14, 12, true, ((mkRat (79397) 200000))⟩,
    ⟨15, 13, false, ((mkRat (440141) 500000))⟩,
    ⟨4, 6, true, ((mkRat (337249) 1000000))⟩,
    ⟨5, 7, true, ((mkRat (64699) 500000))⟩,
    ⟨7, 11, true, ((mkRat (197343) 500000))⟩,
    ⟨8, 1, false, ((mkRat (430693) 500000))⟩,
    ⟨16, 13, true, ((mkRat (629693) 1000000))⟩,
    ⟨17, 10, true, ((mkRat (62313) 100000))⟩],
    [((mkRat (418651) 1000000), (mkRat (91457) 100000)), ((mkRat (51223) 125000), (mkRat (430693) 500000)), ((mkRat (107929) 1000000), (mkRat (227451) 1000000)), ((mkRat (25419) 250000), (mkRat (55509) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (337249) 1000000), (mkRat (392079) 500000)), ((mkRat (64699) 500000), (mkRat (537261) 1000000)), ((mkRat (21991) 25000), 1), ((mkRat (440239) 500000), 1), ((mkRat (62313) 100000), (mkRat (895749) 1000000)), ((mkRat (197343) 500000), (mkRat (340423) 500000)), ((mkRat (79397) 200000), (mkRat (137449) 200000)), ((mkRat (629693) 1000000), (mkRat (440141) 500000))]⟩⟩

def mmpm_node_rppmmmmmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (24479760629) 500000000000)),
    .box (0, 3, 8) true ((mkRat (-190946994201) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-94675687501) 200000000000)),
    .box (0, 4, 6) false ((mkRat (-54489429151) 250000000000)),
    .box (0, 4, 8) false ((mkRat (-58994709693) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-25191338231) 125000000000)),
    .box (0, 8, 9) true ((mkRat (3776370509) 50000000000)),
    .box (1, 2, 8) true ((mkRat (-30518801219) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-14710188991) 125000000000)),
    .box (1, 3, 8) true ((mkRat (9171953753) 100000000000)),
    .box (1, 3, 9) true ((mkRat (2420212757) 200000000000)),
    .box (1, 6, 7) true ((mkRat (-37140693923) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (73602565201) 1000000000000)),
    .box (1, 7, 8) false ((mkRat (-2558325851) 100000000000)),
    .box (2, 4, 8) false ((mkRat (-140864941) 10000000000)),
    .box (2, 4, 9) false ((mkRat (1236135609) 20000000000)),
    .box (2, 7, 9) true ((mkRat (-575126069) 31250000000)),
    .support ⟨(1, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .support ⟨(3, 6, 9), [], 4, ((4, 6, 9), true)⟩ 7 4 true,
    .line ⟨1, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .quadrilateral ⟨(0, 2, 3, 7), [6, 8], 9, ((0, 7, 9), true), ((mkRat (499014932017) 500000000000))⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 1, 4, 9⟩ ((1, 8, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 0, 2, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 8) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (237374422441) 250000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (91457) 100000))),
    (.cap (0, 2, 8) true .box, ((mkRat (146617803139) 250000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247256552749) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (22626533361) 25000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (167487161187) 200000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (113809564859) 125000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (106952363283) 125000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (892071) 1000000))),
    (.cap (1, 7, 8) false .box, ((mkRat (59640783707) 100000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (224581) 250000))),
    (.cap (3, 4, 7) false .box, ((mkRat (200342197251) 250000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (107586438813) 200000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (67971011717) 125000000000)))], #[⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [16, 6, 19, 4, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (34107) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [15, 0, 9, 4, 27], ⟨areaIndex (1, 3, 4), true, ((mkRat (167873) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [15, 11, 18, 9, 29], ⟨areaIndex (4, 7, 9), true, ((mkRat (25359) 250000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [35, 11, 20, 8, 19, 9, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (143993) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 1 3 7 9), [8, 20, 18, 10, 11, 35, 34], ⟨areaIndex (1, 3, 9), true, ((mkRat (11859) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [15, 4, 25], ⟨areaIndex (0, 4, 7), true, ((mkRat (184609) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [15, 4, 27], ⟨areaIndex (0, 3, 7), true, ((mkRat (733021) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [38, 4, 26], ⟨areaIndex (0, 4, 9), true, ((mkRat (128027) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [37, 20, 21], ⟨areaIndex (4, 7, 8), true, ((mkRat (71859) 250000))⟩⟩,
    ⟨.relation (.quad (2, 3, 7, 4) [6, 8, 9] false), [31], ⟨areaIndex (2, 3, 7), true, ((mkRat (61827) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [23, 14, 7, 2, 41, 44, 17], ⟨areaIndex (3, 6, 7), true, ((mkRat (24919) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 4, 7, true⟩, [23, 14, 7, 2, 40, 13, 43], ⟨areaIndex (4, 6, 7), true, ((mkRat (6616) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [29, 18, 11, 39, 22, 25], ⟨areaIndex (0, 3, 9), false, ((mkRat (408601) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [29, 18, 11, 39, 36, 32], ⟨areaIndex (3, 4, 9), false, ((mkRat (41469) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 3, 4, false⟩, [32, 43, 17, 35, 32], ⟨areaIndex (3, 4, 8), false, ((mkRat (420933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [33, 21, 19, 17, 8, 39], ⟨areaIndex (1, 3, 8), true, ((mkRat (30557) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [33, 21, 19, 17, 15, 38], ⟨areaIndex (3, 4, 8), true, ((mkRat (1159) 8000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [34, 21, 20, 37, 36, 8, 50], ⟨areaIndex (1, 3, 9), true, ((mkRat (30991) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [34, 21, 20, 37, 15, 51], ⟨areaIndex (3, 4, 9), true, ((mkRat (145719) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [53, 6, 19, 4, 47], ⟨areaIndex (3, 4, 8), true, ((mkRat (31561) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [17, 52, 19, 8, 33], ⟨areaIndex (1, 3, 8), true, ((mkRat (40711) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [54, 42, 20, 4, 28], ⟨areaIndex (3, 4, 9), true, ((mkRat (37607) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [56, 4, 47], ⟨areaIndex (0, 4, 9), true, ((mkRat (282723) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [29, 18, 11, 52, 22, 25], ⟨areaIndex (0, 3, 9), false, ((mkRat (408291) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [34, 21, 20, 37, 36, 8, 55], ⟨areaIndex (1, 3, 9), true, ((mkRat (254547) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [56, 6, 19, 4, 58], ⟨areaIndex (3, 4, 8), true, ((mkRat (79767) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [17, 59, 19, 8, 33], ⟨areaIndex (1, 3, 8), true, ((mkRat (40997) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [60, 57, 20, 4, 28], ⟨areaIndex (3, 4, 9), true, ((mkRat (77959) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [62, 4, 58], ⟨areaIndex (0, 4, 9), true, ((mkRat (288833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [29, 18, 11, 59, 22, 25], ⟨areaIndex (0, 3, 9), false, ((mkRat (12758) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [34, 21, 20, 37, 36, 8, 61], ⟨areaIndex (1, 3, 9), true, ((mkRat (255299) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [62, 6, 19, 4, 64], ⟨areaIndex (3, 4, 8), true, ((mkRat (161423) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [17, 65, 19, 8, 33], ⟨areaIndex (1, 3, 8), true, ((mkRat (82059) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [66, 63, 20, 4, 28], ⟨areaIndex (3, 4, 9), true, ((mkRat (31539) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [68, 4, 64], ⟨areaIndex (0, 4, 9), true, ((mkRat (7267) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [29, 18, 11, 65, 22, 25], ⟨areaIndex (0, 3, 9), false, ((mkRat (102063) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [34, 21, 20, 37, 36, 8, 67], ⟨areaIndex (1, 3, 9), true, ((mkRat (51077) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [68, 6, 19, 4, 70], ⟨areaIndex (3, 4, 8), true, ((mkRat (10127) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [72, 69, 20, 4, 28], ⟨areaIndex (3, 4, 9), true, ((mkRat (158251) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [73, 4, 70], ⟨areaIndex (0, 4, 9), true, ((mkRat (72811) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [29, 18, 11, 71, 22, 25], ⟨areaIndex (0, 3, 9), false, ((mkRat (816503) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [73, 6, 19, 4, 75], ⟨areaIndex (3, 4, 8), true, ((mkRat (81111) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [76, 74, 20, 4, 28], ⟨areaIndex (3, 4, 9), true, ((mkRat (79211) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [77, 4, 75], ⟨areaIndex (0, 4, 9), true, ((mkRat (36427) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [77, 6, 19, 4, 75], ⟨areaIndex (3, 4, 8), true, ((mkRat (162281) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [79, 78, 20, 4, 28], ⟨areaIndex (3, 4, 9), true, ((mkRat (6339) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [80, 4, 75], ⟨areaIndex (0, 4, 9), true, ((mkRat (291469) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [80, 6, 19, 4, 75], ⟨areaIndex (3, 4, 8), true, ((mkRat (162299) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [82, 81, 20, 4, 28], ⟨areaIndex (3, 4, 9), true, ((mkRat (158491) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [83, 4, 75], ⟨areaIndex (0, 4, 9), true, ((mkRat (58297) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [83, 6, 19, 4, 75], ⟨areaIndex (3, 4, 8), true, ((mkRat (2536) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [85, 84, 20, 4, 28], ⟨areaIndex (3, 4, 9), true, ((mkRat (4953) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [86, 4, 75], ⟨areaIndex (0, 4, 9), true, ((mkRat (29149) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [86, 6, 19, 4, 75], ⟨areaIndex (3, 4, 8), true, ((mkRat (81153) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [88, 87, 20, 4, 28], ⟨areaIndex (3, 4, 9), true, ((mkRat (158497) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [89, 4, 75], ⟨areaIndex (0, 4, 9), true, ((mkRat (291491) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 1 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 15 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 9 (1, 4, 7) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 45 (3, 6, 7) false, [((mkRat (-24919) 125000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 46 (4, 6, 7) true, [((mkRat (-6616) 15625), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 43 (4, 7, 8) false, [((mkRat (-71859) 250000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 3 (0, 2, 8) true, [((mkRat (-279) 1000), []), (1, [1, 11])]⟩,
    ⟨.endpoint 18 (3, 7, 9) true, [((mkRat (-279) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 89 (3, 4, 9) false, [((mkRat (-1158497) 1000000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 12 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 5 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.relation (.quad (0, 2, 3, 8) [6] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.relation (.quad (2, 3, 7, 4) [6, 8, 9] false), [((mkRat (-93) 91), []), (-1, [1]), (1, [1, 2]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.pentagon ⟨⟨(0, 3, 8, 9, 4), true, ((mkRat (2641) 5000), (mkRat (3049) 10000), (mkRat (3049) 10000)), ⟨.record 6, (mkRat (279) 1000)⟩, ⟨.record 19, (mkRat (93) 1000)⟩, ⟨.record 20, (mkRat (93) 1000)⟩, ⟨.record 4, (mkRat (237374422441) 250000000000)⟩, ⟨.record 75, (mkRat (816503) 1000000)⟩, ⟨.record 90, (mkRat (291491) 1000000)⟩, ⟨.record 48, (mkRat (41469) 100000)⟩⟩, true, ⟨.record 24, (mkRat (247256552749) 250000000000)⟩⟩, [((mkRat (-357009672441) 250000000000), []), ((mkRat (357009672441) 250000000000), [2, 3]), ((mkRat (-357009672441) 250000000000), [2, 12]), ((mkRat (-247256552749) 250000000000), [3, 13]), ((mkRat (247256552749) 250000000000), [12]), ((mkRat (357009672441) 250000000000), [13])]⟩,
    ⟨.pentagon ⟨⟨(3, 8, 9, 4, 0), true, ((mkRat (3049) 10000), (mkRat (3049) 10000), (mkRat (2699) 5000)), ⟨.record 19, (mkRat (93) 1000)⟩, ⟨.record 20, (mkRat (93) 1000)⟩, ⟨.record 90, (mkRat (291491) 1000000)⟩, ⟨.record 6, (mkRat (279) 1000)⟩, ⟨.record 49, (mkRat (420933) 1000000)⟩, ⟨.record 4, (mkRat (237374422441) 250000000000)⟩, ⟨.record 28, (mkRat (106952363283) 125000000000)⟩⟩, false, ⟨.record 24, (mkRat (247256552749) 250000000000)⟩⟩, [((mkRat (-2830917887) 2000000000), []), ((mkRat (2830917887) 2000000000), [2, 3]), ((mkRat (-247256552749) 250000000000), [2, 10]), ((mkRat (-2830917887) 2000000000), [3, 11]), ((mkRat (2830917887) 2000000000), [10]), ((mkRat (247256552749) 250000000000), [11])]⟩],
    [⟨0, 2, true, ((mkRat (21593) 200000))⟩,
    ⟨1, 0, true, ((mkRat (8377) 20000))⟩,
    ⟨1, 3, true, ((mkRat (101687) 1000000))⟩,
    ⟨2, 2, false, ((mkRat (227441) 1000000))⟩,
    ⟨2, 3, false, ((mkRat (55501) 250000))⟩,
    ⟨2, 8, true, ((mkRat (879683) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (220131) 250000))⟩,
    ⟨3, 0, false, ((mkRat (228639) 250000))⟩,
    ⟨4, 6, false, ((mkRat (19413) 25000))⟩,
    ⟨5, 7, false, ((mkRat (264323) 500000))⟩,
    ⟨6, 11, false, ((mkRat (680027) 1000000))⟩,
    ⟨7, 1, true, ((mkRat (410277) 1000000))⟩,
    ⟨8, 12, false, ((mkRat (687233) 1000000))⟩,
    ⟨9, 12, true, ((mkRat (399927) 1000000))⟩,
    ⟨10, 6, true, ((mkRat (170071) 500000))⟩,
    ⟨11, 7, true, ((mkRat (129723) 1000000))⟩,
    ⟨12, 11, true, ((mkRat (39481) 100000))⟩,
    ⟨13, 1, false, ((mkRat (107671) 125000))⟩,
    ⟨14, 13, true, ((mkRat (157937) 250000))⟩,
    ⟨15, 10, true, ((mkRat (126117) 200000))⟩,
    ⟨1, 0, true, ((mkRat (418911) 1000000))⟩,
    ⟨12, 11, true, ((mkRat (39651) 100000))⟩],
    [((mkRat (418911) 1000000), (mkRat (228639) 250000)), ((mkRat (410277) 1000000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (170071) 500000), (mkRat (19413) 25000)), ((mkRat (129723) 1000000), (mkRat (264323) 500000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (126117) 200000), (mkRat (895749) 1000000)), ((mkRat (39651) 100000), (mkRat (680027) 1000000)), ((mkRat (399927) 1000000), (mkRat (687233) 1000000)), ((mkRat (157937) 250000), (mkRat (440141) 500000))]⟩⟩

def mmpm_node_rppmmmmmmStage0Input : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (24387) 100000), (mkRat (834417) 1000000)), ((mkRat (23547) 200000), (mkRat (268693) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (620539) 1000000), (mkRat (448253) 500000)), ((mkRat (383561) 1000000), (mkRat (680931) 1000000)), ((mkRat (393791) 1000000), (mkRat (21547) 31250)), ((mkRat (62407) 100000), (mkRat (220291) 250000))]

def mmpm_node_rppmmmmmmStage0Facts0 : List SFact := (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))))))

def mmpm_node_rppmmmmmmStage0SignData1 : List SignStep := (mmpm_node_rppmmmmmmStage0.signs.drop 0).take 8
def mmpm_node_rppmmmmmmStage0Facts1 : List SFact := mmpm_node_rppmmmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmmmStage0Facts0
theorem mmpm_node_rppmmmmmmStage0Signs1_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmStage0Input mmpm_node_rppmmmmmmStage0Facts0 mmpm_node_rppmmmmmmStage0SignData1 = some mmpm_node_rppmmmmmmStage0Facts1 := by
  decide +kernel

def mmpm_node_rppmmmmmmStage0SignData2 : List SignStep := (mmpm_node_rppmmmmmmStage0.signs.drop 8).take 8
def mmpm_node_rppmmmmmmStage0Facts2 : List SFact := mmpm_node_rppmmmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmmmStage0Facts1
theorem mmpm_node_rppmmmmmmStage0Signs2_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmStage0Input mmpm_node_rppmmmmmmStage0Facts1 mmpm_node_rppmmmmmmStage0SignData2 = some mmpm_node_rppmmmmmmStage0Facts2 := by
  decide +kernel

def mmpm_node_rppmmmmmmStage0SignData3 : List SignStep := (mmpm_node_rppmmmmmmStage0.signs.drop 16).take 8
def mmpm_node_rppmmmmmmStage0Facts3 : List SFact := mmpm_node_rppmmmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmmmStage0Facts2
theorem mmpm_node_rppmmmmmmStage0Signs3_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmStage0Input mmpm_node_rppmmmmmmStage0Facts2 mmpm_node_rppmmmmmmStage0SignData3 = some mmpm_node_rppmmmmmmStage0Facts3 := by
  decide +kernel

def mmpm_node_rppmmmmmmStage0SignData4 : List SignStep := (mmpm_node_rppmmmmmmStage0.signs.drop 24).take 4
def mmpm_node_rppmmmmmmStage0Facts4 : List SFact := mmpm_node_rppmmmmmmStage0SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmmmStage0Facts3
theorem mmpm_node_rppmmmmmmStage0Signs4_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmStage0Input mmpm_node_rppmmmmmmStage0Facts3 mmpm_node_rppmmmmmmStage0SignData4 = some mmpm_node_rppmmmmmmStage0Facts4 := by
  decide +kernel

theorem mmpm_node_rppmmmmmmStage0Signs_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmStage0Input mmpm_node_rppmmmmmmStage0Facts0 mmpm_node_rppmmmmmmStage0.signs = some mmpm_node_rppmmmmmmStage0Facts4 := by
  let chunks := mmpm_node_rppmmmmmmStage0SignData1 ++ (mmpm_node_rppmmmmmmStage0SignData2 ++ (mmpm_node_rppmmmmmmStage0SignData3 ++ (mmpm_node_rppmmmmmmStage0SignData4)))
  have hSteps : chunks = mmpm_node_rppmmmmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rppmmmmmmStage0Input mmpm_node_rppmmmmmmStage0Facts0 steps = some mmpm_node_rppmmmmmmStage0Facts4)
    hSteps (replaySigns_compose mmpm_node_rppmmmmmmStage0Signs1_checked (replaySigns_compose mmpm_node_rppmmmmmmStage0Signs2_checked (replaySigns_compose mmpm_node_rppmmmmmmStage0Signs3_checked (mmpm_node_rppmmmmmmStage0Signs4_checked))))

theorem mmpm_node_rppmmmmmmStage0Seeds0_checked :
    (listSlice mmpm_node_rppmmmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmStage0Input mmpm_node_rppmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmStage0Seeds1_checked :
    (listSlice mmpm_node_rppmmmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmStage0Input mmpm_node_rppmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmStage0Seeds2_checked :
    (listSlice mmpm_node_rppmmmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmStage0Input mmpm_node_rppmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmStage0Seeds3_checked :
    (listSlice mmpm_node_rppmmmmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmStage0Input mmpm_node_rppmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmStage0Seeds4_checked :
    (listSlice mmpm_node_rppmmmmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmStage0Input mmpm_node_rppmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmStage0Seeds5_checked :
    (listSlice mmpm_node_rppmmmmmmStage0.area.seeds (40,2)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmStage0Input mmpm_node_rppmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmStage0Seeds_checked : mmpm_node_rppmmmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmStage0Input mmpm_node_rppmmmmmmStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmmmmmStage0Seeds0_checked, mmpm_node_rppmmmmmmStage0Seeds1_checked, mmpm_node_rppmmmmmmStage0Seeds2_checked, mmpm_node_rppmmmmmmStage0Seeds3_checked, mmpm_node_rppmmmmmmStage0Seeds4_checked, mmpm_node_rppmmmmmmStage0Seeds5_checked]

def mmpm_node_rppmmmmmmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (6383) 15625))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (6383) 15625))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨28, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (37926928039) 40000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (279) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (63494660233) 500000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (916791) 1000000))⟩,
    ⟨23, false, ((mkRat (41742411021) 200000000000))⟩,
    ⟨28, false, ((mkRat (624271412421) 1000000000000))⟩,
    ⟨34, false, ((mkRat (247427583039) 250000000000))⟩,
    ⟨37, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨39, false, ((mkRat (420609314271) 500000000000))⟩,
    ⟨47, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨48, false, ((mkRat (428799169641) 500000000000))⟩,
    ⟨137, false, ((mkRat (449281) 500000))⟩,
    ⟨178, false, ((mkRat (303913683877) 500000000000))⟩,
    ⟨234, false, ((mkRat (66139493147) 100000000000))⟩,
    ⟨247, false, ((mkRat (449281) 500000))⟩,
    ⟨347, false, ((mkRat (201853416961) 250000000000))⟩,
    ⟨379, false, ((mkRat (272358185729) 500000000000))⟩,
    ⟨478, false, ((mkRat (276954330359) 500000000000))⟩,
    ⟨348, true, ((mkRat (33917) 250000))⟩,
    ⟨134, true, ((mkRat (6703) 40000))⟩,
    ⟨479, true, ((mkRat (3147) 31250))⟩,
    ⟨349, true, ((mkRat (141171) 1000000))⟩,
    ⟨16, true, ((mkRat (132739) 1000000))⟩,
    ⟨139, true, ((mkRat (93071) 500000))⟩,
    ⟨189, true, ((mkRat (2199) 20000))⟩,
    ⟨47, true, ((mkRat (91351) 125000))⟩,
    ⟨37, true, ((mkRat (91351) 125000))⟩,
    ⟨49, true, ((mkRat (397) 1600))⟩,
    ⟨178, true, ((mkRat (5919) 20000))⟩,
    ⟨478, true, ((mkRat (17919) 62500))⟩,
    ⟨237, true, ((mkRat (15427) 125000))⟩,
    ⟨346, true, ((mkRat (56591) 500000))⟩,
    ⟨367, true, ((mkRat (192547) 1000000))⟩,
    ⟨39, false, ((mkRat (820781) 1000000))⟩,
    ⟨349, false, ((mkRat (210559) 500000))⟩,
    ⟨348, false, ((mkRat (42771) 100000))⟩,
    ⟨138, true, ((mkRat (150267) 1000000))⟩,
    ⟨348, true, ((mkRat (142589) 1000000))⟩,
    ⟨139, true, ((mkRat (15279) 62500))⟩,
    ⟨349, true, ((mkRat (35611) 250000))⟩,
    ⟨234, true, ((mkRat (149591) 500000))⟩,
    ⟨348, true, ((mkRat (155853) 1000000))⟩,
    ⟨138, true, ((mkRat (5007) 31250))⟩,
    ⟨349, true, ((mkRat (73957) 500000))⟩,
    ⟨24, false, ((mkRat (899241) 1000000))⟩,
    ⟨49, true, ((mkRat (137653) 500000))⟩,
    ⟨39, false, ((mkRat (820429) 1000000))⟩,
    ⟨139, true, ((mkRat (251077) 1000000))⟩,
    ⟨348, true, ((mkRat (157781) 1000000))⟩,
    ⟨138, true, ((mkRat (161353) 1000000))⟩,
    ⟨349, true, ((mkRat (2398) 15625))⟩,
    ⟨49, true, ((mkRat (4394) 15625))⟩,
    ⟨38, false, ((mkRat (613863) 1000000))⟩,
    ⟨39, false, ((mkRat (820389) 1000000))⟩,
    ⟨139, true, ((mkRat (251827) 1000000))⟩,
    ⟨348, true, ((mkRat (79839) 500000))⟩,
    ⟨349, true, ((mkRat (77591) 500000))⟩,
    ⟨49, true, ((mkRat (141483) 500000))⟩,
    ⟨467, true, ((mkRat (41569) 100000))⟩,
    ⟨39, false, ((mkRat (25637) 31250))⟩,
    ⟨348, true, ((mkRat (160261) 1000000))⟩,
    ⟨349, true, ((mkRat (1557) 10000))⟩,
    ⟨49, true, ((mkRat (283489) 1000000))⟩,
    ⟨348, true, ((mkRat (160437) 1000000))⟩,
    ⟨349, true, ((mkRat (9741) 62500))⟩,
    ⟨49, true, ((mkRat (56729) 200000))⟩,
    ⟨348, true, ((mkRat (16049) 100000))⟩,
    ⟨349, true, ((mkRat (155903) 1000000))⟩,
    ⟨49, true, ((mkRat (70923) 250000))⟩,
    ⟨348, true, ((mkRat (80253) 500000))⟩,
    ⟨349, true, ((mkRat (155917) 1000000))⟩,
    ⟨49, true, ((mkRat (141853) 500000))⟩,
    ⟨348, true, ((mkRat (160511) 1000000))⟩,
    ⟨349, true, ((mkRat (155921) 1000000))⟩,
    ⟨49, true, ((mkRat (28371) 100000))⟩,
    ⟨348, true, ((mkRat (2508) 15625))⟩,
    ⟨349, true, ((mkRat (77961) 500000))⟩,
    ⟨49, true, ((mkRat (283711) 1000000))⟩]
theorem mmpm_node_rppmmmmmmStage0Records_eq : mmpm_node_rppmmmmmmStage0Records = mmpm_node_rppmmmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rppmmmmmmStage0Area0_checked :
    mmpm_node_rppmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmmmmStage0Input mmpm_node_rppmmmmmmStage0Facts4 mmpm_node_rppmmmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmStage0Area1_checked :
    mmpm_node_rppmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmmmmStage0Input mmpm_node_rppmmmmmmStage0Facts4 mmpm_node_rppmmmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmStage0Area2_checked :
    mmpm_node_rppmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmmmmStage0Input mmpm_node_rppmmmmmmStage0Facts4 mmpm_node_rppmmmmmmStage0Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmStage0Area3_checked :
    mmpm_node_rppmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmmmmStage0Input mmpm_node_rppmmmmmmStage0Facts4 mmpm_node_rppmmmmmmStage0Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmStage0Area4_checked :
    mmpm_node_rppmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmmmmStage0Input mmpm_node_rppmmmmmmStage0Facts4 mmpm_node_rppmmmmmmStage0Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmStage0Area_checked :
    mmpm_node_rppmmmmmmStage0.area.check .mmpm mmpm_node_rppmmmmmmStage0Input mmpm_node_rppmmmmmmStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rppmmmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12)] mmpm_node_rppmmmmmmStage0Records_eq (by decide +kernel) mmpm_node_rppmmmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmmmmmStage0Area0_checked, mmpm_node_rppmmmmmmStage0Area1_checked, mmpm_node_rppmmmmmmStage0Area2_checked, mmpm_node_rppmmmmmmStage0Area3_checked, mmpm_node_rppmmmmmmStage0Area4_checked]

theorem mmpm_node_rppmmmmmmStage0Factors0_checked :
    (listSlice mmpm_node_rppmmmmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rppmmmmmmStage0Input mmpm_node_rppmmmmmmStage0Facts4 mmpm_node_rppmmmmmmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmStage0Factors1_checked :
    (listSlice mmpm_node_rppmmmmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rppmmmmmmStage0Input mmpm_node_rppmmmmmmStage0Facts4 mmpm_node_rppmmmmmmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmStage0Factors2_checked :
    (listSlice mmpm_node_rppmmmmmmStage0.coordinate.factors (16,5)).all (CoordinateFactor.check .mmpm mmpm_node_rppmmmmmmStage0Input mmpm_node_rppmmmmmmStage0Facts4 mmpm_node_rppmmmmmmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmStage0Factors_checked : mmpm_node_rppmmmmmmStage0.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rppmmmmmmStage0Input mmpm_node_rppmmmmmmStage0Facts4 mmpm_node_rppmmmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmmmmmStage0Factors0_checked, mmpm_node_rppmmmmmmStage0Factors1_checked, mmpm_node_rppmmmmmmStage0Factors2_checked]

def mmpm_node_rppmmmmmmStage0CutData1 : List Cut := (mmpm_node_rppmmmmmmStage0.coordinate.updates.drop 0).take 5
def mmpm_node_rppmmmmmmStage0CutBox1 : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (409733) 1000000), (mkRat (87741) 100000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (337059) 1000000), (mkRat (785717) 1000000)), ((mkRat (23547) 200000), (mkRat (268693) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (620539) 1000000), (mkRat (448253) 500000)), ((mkRat (383561) 1000000), (mkRat (680931) 1000000)), ((mkRat (393791) 1000000), (mkRat (21547) 31250)), ((mkRat (62407) 100000), (mkRat (220291) 250000))]
theorem mmpm_node_rppmmmmmmStage0Cut1_checked : fastRefineBox (mmpm_node_rppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmmmmStage0Input mmpm_node_rppmmmmmmStage0CutData1 = some mmpm_node_rppmmmmmmStage0CutBox1 := by
  decide +kernel

def mmpm_node_rppmmmmmmStage0CutData2 : List Cut := (mmpm_node_rppmmmmmmStage0.coordinate.updates.drop 5).take 5
def mmpm_node_rppmmmmmmStage0CutBox2 : Box := [((mkRat (409733) 1000000), (mkRat (916791) 1000000)), ((mkRat (409733) 1000000), (mkRat (215663) 250000)), ((mkRat (107807) 1000000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (337059) 1000000), (mkRat (785717) 1000000)), ((mkRat (12719) 100000), (mkRat (268693) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (620539) 1000000), (mkRat (448253) 500000)), ((mkRat (195261) 500000), (mkRat (680931) 1000000)), ((mkRat (393791) 1000000), (mkRat (21547) 31250)), ((mkRat (62407) 100000), (mkRat (220291) 250000))]
theorem mmpm_node_rppmmmmmmStage0Cut2_checked : fastRefineBox (mmpm_node_rppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmmmmStage0CutBox1 mmpm_node_rppmmmmmmStage0CutData2 = some mmpm_node_rppmmmmmmStage0CutBox2 := by
  decide +kernel

def mmpm_node_rppmmmmmmStage0CutData3 : List Cut := (mmpm_node_rppmmmmmmStage0.coordinate.updates.drop 10).take 5
def mmpm_node_rppmmmmmmStage0CutBox3 : Box := [((mkRat (409733) 1000000), (mkRat (228667) 250000)), ((mkRat (409733) 1000000), (mkRat (215663) 250000)), ((mkRat (107807) 1000000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (111071) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (337059) 1000000), (mkRat (784187) 1000000)), ((mkRat (12719) 100000), (mkRat (268693) 500000)), ((mkRat (13739) 15625), 1), ((mkRat (110019) 125000), 1), ((mkRat (620539) 1000000), (mkRat (448253) 500000)), ((mkRat (195261) 500000), (mkRat (680931) 1000000)), ((mkRat (393791) 1000000), (mkRat (21547) 31250)), ((mkRat (62407) 100000), (mkRat (220291) 250000))]
theorem mmpm_node_rppmmmmmmStage0Cut3_checked : fastRefineBox (mmpm_node_rppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmmmmStage0CutBox2 mmpm_node_rppmmmmmmStage0CutData3 = some mmpm_node_rppmmmmmmStage0CutBox3 := by
  decide +kernel

def mmpm_node_rppmmmmmmStage0CutData4 : List Cut := (mmpm_node_rppmmmmmmStage0.coordinate.updates.drop 15).take 5
def mmpm_node_rppmmmmmmStage0CutBox4 : Box := [((mkRat (409733) 1000000), (mkRat (228667) 250000)), ((mkRat (409733) 1000000), (mkRat (215663) 250000)), ((mkRat (107807) 1000000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (111071) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (337059) 1000000), (mkRat (784187) 1000000)), ((mkRat (129337) 1000000), (mkRat (268693) 500000)), ((mkRat (13739) 15625), 1), ((mkRat (110019) 125000), 1), ((mkRat (620539) 1000000), (mkRat (895763) 1000000)), ((mkRat (195261) 500000), (mkRat (680931) 1000000)), ((mkRat (98971) 250000), (mkRat (85911) 125000)), ((mkRat (62407) 100000), (mkRat (220079) 250000))]
theorem mmpm_node_rppmmmmmmStage0Cut4_checked : fastRefineBox (mmpm_node_rppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmmmmStage0CutBox3 mmpm_node_rppmmmmmmStage0CutData4 = some mmpm_node_rppmmmmmmStage0CutBox4 := by
  decide +kernel

def mmpm_node_rppmmmmmmStage0CutData5 : List Cut := (mmpm_node_rppmmmmmmStage0.coordinate.updates.drop 20).take 5
def mmpm_node_rppmmmmmmStage0CutBox5 : Box := [((mkRat (409733) 1000000), (mkRat (228667) 250000)), ((mkRat (409733) 1000000), (mkRat (107709) 125000)), ((mkRat (107929) 1000000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (111071) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (337059) 1000000), (mkRat (784187) 1000000)), ((mkRat (129337) 1000000), (mkRat (268693) 500000)), ((mkRat (13739) 15625), 1), ((mkRat (110019) 125000), 1), ((mkRat (622881) 1000000), (mkRat (895763) 1000000)), ((mkRat (393881) 1000000), (mkRat (680931) 1000000)), ((mkRat (98971) 250000), (mkRat (85911) 125000)), ((mkRat (9836) 15625), (mkRat (220079) 250000))]
theorem mmpm_node_rppmmmmmmStage0Cut5_checked : fastRefineBox (mmpm_node_rppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmmmmStage0CutBox4 mmpm_node_rppmmmmmmStage0CutData5 = some mmpm_node_rppmmmmmmStage0CutBox5 := by
  decide +kernel

def mmpm_node_rppmmmmmmStage0CutData6 : List Cut := (mmpm_node_rppmmmmmmStage0.coordinate.updates.drop 25).take 5
def mmpm_node_rppmmmmmmStage0CutBox6 : Box := [((mkRat (418651) 1000000), (mkRat (228667) 250000)), ((mkRat (409733) 1000000), (mkRat (107709) 125000)), ((mkRat (107929) 1000000), (mkRat (227451) 1000000)), ((mkRat (25419) 250000), (mkRat (55509) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (337059) 1000000), (mkRat (784187) 1000000)), ((mkRat (129337) 1000000), (mkRat (268693) 500000)), ((mkRat (21991) 25000), 1), ((mkRat (110019) 125000), 1), ((mkRat (622881) 1000000), (mkRat (895763) 1000000)), ((mkRat (393881) 1000000), (mkRat (680931) 1000000)), ((mkRat (98971) 250000), (mkRat (85911) 125000)), ((mkRat (9836) 15625), (mkRat (220079) 250000))]
theorem mmpm_node_rppmmmmmmStage0Cut6_checked : fastRefineBox (mmpm_node_rppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmmmmStage0CutBox5 mmpm_node_rppmmmmmmStage0CutData6 = some mmpm_node_rppmmmmmmStage0CutBox6 := by
  decide +kernel

def mmpm_node_rppmmmmmmStage0CutData7 : List Cut := (mmpm_node_rppmmmmmmStage0.coordinate.updates.drop 30).take 5
def mmpm_node_rppmmmmmmStage0CutBox7 : Box := [((mkRat (418651) 1000000), (mkRat (91457) 100000)), ((mkRat (409733) 1000000), (mkRat (107709) 125000)), ((mkRat (107929) 1000000), (mkRat (227451) 1000000)), ((mkRat (25419) 250000), (mkRat (55509) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (337059) 1000000), (mkRat (392079) 500000)), ((mkRat (129337) 1000000), (mkRat (537261) 1000000)), ((mkRat (21991) 25000), 1), ((mkRat (440239) 500000), 1), ((mkRat (622881) 1000000), (mkRat (895749) 1000000)), ((mkRat (393881) 1000000), (mkRat (680931) 1000000)), ((mkRat (98971) 250000), (mkRat (85911) 125000)), ((mkRat (9836) 15625), (mkRat (220079) 250000))]
theorem mmpm_node_rppmmmmmmStage0Cut7_checked : fastRefineBox (mmpm_node_rppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmmmmStage0CutBox6 mmpm_node_rppmmmmmmStage0CutData7 = some mmpm_node_rppmmmmmmStage0CutBox7 := by
  decide +kernel

def mmpm_node_rppmmmmmmStage0CutData8 : List Cut := (mmpm_node_rppmmmmmmStage0.coordinate.updates.drop 35).take 5
def mmpm_node_rppmmmmmmStage0CutBox8 : Box := [((mkRat (418651) 1000000), (mkRat (91457) 100000)), ((mkRat (51223) 125000), (mkRat (107709) 125000)), ((mkRat (107929) 1000000), (mkRat (227451) 1000000)), ((mkRat (25419) 250000), (mkRat (55509) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (337059) 1000000), (mkRat (392079) 500000)), ((mkRat (129337) 1000000), (mkRat (537261) 1000000)), ((mkRat (21991) 25000), 1), ((mkRat (440239) 500000), 1), ((mkRat (622881) 1000000), (mkRat (895749) 1000000)), ((mkRat (393881) 1000000), (mkRat (340423) 500000)), ((mkRat (79397) 200000), (mkRat (137449) 200000)), ((mkRat (9836) 15625), (mkRat (440141) 500000))]
theorem mmpm_node_rppmmmmmmStage0Cut8_checked : fastRefineBox (mmpm_node_rppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmmmmStage0CutBox7 mmpm_node_rppmmmmmmStage0CutData8 = some mmpm_node_rppmmmmmmStage0CutBox8 := by
  decide +kernel

def mmpm_node_rppmmmmmmStage0CutData9 : List Cut := (mmpm_node_rppmmmmmmStage0.coordinate.updates.drop 40).take 5
def mmpm_node_rppmmmmmmStage0CutBox9 : Box := [((mkRat (418651) 1000000), (mkRat (91457) 100000)), ((mkRat (51223) 125000), (mkRat (430693) 500000)), ((mkRat (107929) 1000000), (mkRat (227451) 1000000)), ((mkRat (25419) 250000), (mkRat (55509) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (337249) 1000000), (mkRat (392079) 500000)), ((mkRat (64699) 500000), (mkRat (537261) 1000000)), ((mkRat (21991) 25000), 1), ((mkRat (440239) 500000), 1), ((mkRat (622881) 1000000), (mkRat (895749) 1000000)), ((mkRat (197343) 500000), (mkRat (340423) 500000)), ((mkRat (79397) 200000), (mkRat (137449) 200000)), ((mkRat (629693) 1000000), (mkRat (440141) 500000))]
theorem mmpm_node_rppmmmmmmStage0Cut9_checked : fastRefineBox (mmpm_node_rppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmmmmStage0CutBox8 mmpm_node_rppmmmmmmStage0CutData9 = some mmpm_node_rppmmmmmmStage0CutBox9 := by
  decide +kernel

def mmpm_node_rppmmmmmmStage0CutData10 : List Cut := (mmpm_node_rppmmmmmmStage0.coordinate.updates.drop 45).take 1
def mmpm_node_rppmmmmmmStage0CutBox10 : Box := [((mkRat (418651) 1000000), (mkRat (91457) 100000)), ((mkRat (51223) 125000), (mkRat (430693) 500000)), ((mkRat (107929) 1000000), (mkRat (227451) 1000000)), ((mkRat (25419) 250000), (mkRat (55509) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (337249) 1000000), (mkRat (392079) 500000)), ((mkRat (64699) 500000), (mkRat (537261) 1000000)), ((mkRat (21991) 25000), 1), ((mkRat (440239) 500000), 1), ((mkRat (62313) 100000), (mkRat (895749) 1000000)), ((mkRat (197343) 500000), (mkRat (340423) 500000)), ((mkRat (79397) 200000), (mkRat (137449) 200000)), ((mkRat (629693) 1000000), (mkRat (440141) 500000))]
theorem mmpm_node_rppmmmmmmStage0Cut10_checked : fastRefineBox (mmpm_node_rppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmmmmStage0CutBox9 mmpm_node_rppmmmmmmStage0CutData10 = some mmpm_node_rppmmmmmmStage0CutBox10 := by
  decide +kernel

theorem mmpm_node_rppmmmmmmStage0Cuts_checked :
    fastRefineBox (mmpm_node_rppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmmmmStage0Input mmpm_node_rppmmmmmmStage0.coordinate.updates = some mmpm_node_rppmmmmmmStage0.coordinate.final := by
  let chunks := mmpm_node_rppmmmmmmStage0CutData1 ++ (mmpm_node_rppmmmmmmStage0CutData2 ++ (mmpm_node_rppmmmmmmStage0CutData3 ++ (mmpm_node_rppmmmmmmStage0CutData4 ++ (mmpm_node_rppmmmmmmStage0CutData5 ++ (mmpm_node_rppmmmmmmStage0CutData6 ++ (mmpm_node_rppmmmmmmStage0CutData7 ++ (mmpm_node_rppmmmmmmStage0CutData8 ++ (mmpm_node_rppmmmmmmStage0CutData9 ++ (mmpm_node_rppmmmmmmStage0CutData10)))))))))
  have hUpdates : chunks = mmpm_node_rppmmmmmmStage0.coordinate.updates := by rfl
  have hFinal : mmpm_node_rppmmmmmmStage0CutBox10 = mmpm_node_rppmmmmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmmmmStage0Input updates = some mmpm_node_rppmmmmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rppmmmmmmStage0Cut1_checked (fastRefineBox_compose mmpm_node_rppmmmmmmStage0Cut2_checked (fastRefineBox_compose mmpm_node_rppmmmmmmStage0Cut3_checked (fastRefineBox_compose mmpm_node_rppmmmmmmStage0Cut4_checked (fastRefineBox_compose mmpm_node_rppmmmmmmStage0Cut5_checked (fastRefineBox_compose mmpm_node_rppmmmmmmStage0Cut6_checked (fastRefineBox_compose mmpm_node_rppmmmmmmStage0Cut7_checked (fastRefineBox_compose mmpm_node_rppmmmmmmStage0Cut8_checked (fastRefineBox_compose mmpm_node_rppmmmmmmStage0Cut9_checked (mmpm_node_rppmmmmmmStage0Cut10_checked)))))))))))

theorem mmpm_node_rppmmmmmmStage0Coordinate_checked :
    mmpm_node_rppmmmmmmStage0.coordinate.check .mmpm mmpm_node_rppmmmmmmStage0Input mmpm_node_rppmmmmmmStage0Facts4 mmpm_node_rppmmmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rppmmmmmmStage0Factors_checked mmpm_node_rppmmmmmmStage0Cuts_checked

theorem mmpm_node_rppmmmmmmStage0_checked : mmpm_node_rppmmmmmmStage0.check .mmpm mmpm_node_rppmmmmmmStage0Input (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))))) = true := by
  exact Stage.check_of_parts mmpm_node_rppmmmmmmStage0Signs_checked mmpm_node_rppmmmmmmStage0Area_checked (mmpm_node_rppmmmmmmStage0Records_eq ▸ mmpm_node_rppmmmmmmStage0Coordinate_checked)

def mmpm_node_rppmmmmmmStage1Input : Box := [((mkRat (418651) 1000000), (mkRat (91457) 100000)), ((mkRat (51223) 125000), (mkRat (430693) 500000)), ((mkRat (107929) 1000000), (mkRat (227451) 1000000)), ((mkRat (25419) 250000), (mkRat (55509) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (337249) 1000000), (mkRat (392079) 500000)), ((mkRat (64699) 500000), (mkRat (537261) 1000000)), ((mkRat (21991) 25000), 1), ((mkRat (440239) 500000), 1), ((mkRat (62313) 100000), (mkRat (895749) 1000000)), ((mkRat (197343) 500000), (mkRat (340423) 500000)), ((mkRat (79397) 200000), (mkRat (137449) 200000)), ((mkRat (629693) 1000000), (mkRat (440141) 500000))]

def mmpm_node_rppmmmmmmStage1Facts0 : List SFact := (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))))))

def mmpm_node_rppmmmmmmStage1SignData1 : List SignStep := (mmpm_node_rppmmmmmmStage1.signs.drop 0).take 8
def mmpm_node_rppmmmmmmStage1Facts1 : List SFact := mmpm_node_rppmmmmmmStage1SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmmmStage1Facts0
theorem mmpm_node_rppmmmmmmStage1Signs1_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmStage1Input mmpm_node_rppmmmmmmStage1Facts0 mmpm_node_rppmmmmmmStage1SignData1 = some mmpm_node_rppmmmmmmStage1Facts1 := by
  decide +kernel

def mmpm_node_rppmmmmmmStage1SignData2 : List SignStep := (mmpm_node_rppmmmmmmStage1.signs.drop 8).take 8
def mmpm_node_rppmmmmmmStage1Facts2 : List SFact := mmpm_node_rppmmmmmmStage1SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmmmStage1Facts1
theorem mmpm_node_rppmmmmmmStage1Signs2_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmStage1Input mmpm_node_rppmmmmmmStage1Facts1 mmpm_node_rppmmmmmmStage1SignData2 = some mmpm_node_rppmmmmmmStage1Facts2 := by
  decide +kernel

def mmpm_node_rppmmmmmmStage1SignData3 : List SignStep := (mmpm_node_rppmmmmmmStage1.signs.drop 16).take 8
def mmpm_node_rppmmmmmmStage1Facts3 : List SFact := mmpm_node_rppmmmmmmStage1SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmmmStage1Facts2
theorem mmpm_node_rppmmmmmmStage1Signs3_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmStage1Input mmpm_node_rppmmmmmmStage1Facts2 mmpm_node_rppmmmmmmStage1SignData3 = some mmpm_node_rppmmmmmmStage1Facts3 := by
  decide +kernel

def mmpm_node_rppmmmmmmStage1SignData4 : List SignStep := (mmpm_node_rppmmmmmmStage1.signs.drop 24).take 4
def mmpm_node_rppmmmmmmStage1Facts4 : List SFact := mmpm_node_rppmmmmmmStage1SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmmmStage1Facts3
theorem mmpm_node_rppmmmmmmStage1Signs4_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmStage1Input mmpm_node_rppmmmmmmStage1Facts3 mmpm_node_rppmmmmmmStage1SignData4 = some mmpm_node_rppmmmmmmStage1Facts4 := by
  decide +kernel

theorem mmpm_node_rppmmmmmmStage1Signs_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmStage1Input mmpm_node_rppmmmmmmStage1Facts0 mmpm_node_rppmmmmmmStage1.signs = some mmpm_node_rppmmmmmmStage1Facts4 := by
  let chunks := mmpm_node_rppmmmmmmStage1SignData1 ++ (mmpm_node_rppmmmmmmStage1SignData2 ++ (mmpm_node_rppmmmmmmStage1SignData3 ++ (mmpm_node_rppmmmmmmStage1SignData4)))
  have hSteps : chunks = mmpm_node_rppmmmmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rppmmmmmmStage1Input mmpm_node_rppmmmmmmStage1Facts0 steps = some mmpm_node_rppmmmmmmStage1Facts4)
    hSteps (replaySigns_compose mmpm_node_rppmmmmmmStage1Signs1_checked (replaySigns_compose mmpm_node_rppmmmmmmStage1Signs2_checked (replaySigns_compose mmpm_node_rppmmmmmmStage1Signs3_checked (mmpm_node_rppmmmmmmStage1Signs4_checked))))

theorem mmpm_node_rppmmmmmmStage1Seeds0_checked :
    (listSlice mmpm_node_rppmmmmmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmStage1Input mmpm_node_rppmmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmStage1Seeds1_checked :
    (listSlice mmpm_node_rppmmmmmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmStage1Input mmpm_node_rppmmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmStage1Seeds2_checked :
    (listSlice mmpm_node_rppmmmmmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmStage1Input mmpm_node_rppmmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmStage1Seeds3_checked :
    (listSlice mmpm_node_rppmmmmmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmStage1Input mmpm_node_rppmmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmStage1Seeds4_checked :
    (listSlice mmpm_node_rppmmmmmmStage1.area.seeds (32,3)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmStage1Input mmpm_node_rppmmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmStage1Seeds_checked : mmpm_node_rppmmmmmmStage1.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmStage1Input mmpm_node_rppmmmmmmStage1Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmmmmmStage1Seeds0_checked, mmpm_node_rppmmmmmmStage1Seeds1_checked, mmpm_node_rppmmmmmmStage1Seeds2_checked, mmpm_node_rppmmmmmmStage1Seeds3_checked, mmpm_node_rppmmmmmmStage1Seeds4_checked]

def mmpm_node_rppmmmmmmStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨28, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (237374422441) 250000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (279) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (91457) 100000))⟩,
    ⟨28, false, ((mkRat (146617803139) 250000000000))⟩,
    ⟨34, false, ((mkRat (247256552749) 250000000000))⟩,
    ⟨37, false, ((mkRat (22626533361) 25000000000))⟩,
    ⟨39, false, ((mkRat (167487161187) 200000000000))⟩,
    ⟨47, false, ((mkRat (113809564859) 125000000000))⟩,
    ⟨48, false, ((mkRat (106952363283) 125000000000))⟩,
    ⟨137, false, ((mkRat (892071) 1000000))⟩,
    ⟨178, false, ((mkRat (59640783707) 100000000000))⟩,
    ⟨247, false, ((mkRat (224581) 250000))⟩,
    ⟨347, false, ((mkRat (200342197251) 250000000000))⟩,
    ⟨379, false, ((mkRat (107586438813) 200000000000))⟩,
    ⟨478, false, ((mkRat (67971011717) 125000000000))⟩,
    ⟨348, true, ((mkRat (34107) 250000))⟩,
    ⟨134, true, ((mkRat (167873) 1000000))⟩,
    ⟨479, true, ((mkRat (25359) 250000))⟩,
    ⟨349, true, ((mkRat (143993) 1000000))⟩,
    ⟨139, true, ((mkRat (11859) 62500))⟩,
    ⟨47, true, ((mkRat (184609) 250000))⟩,
    ⟨37, true, ((mkRat (733021) 1000000))⟩,
    ⟨49, true, ((mkRat (128027) 500000))⟩,
    ⟨478, true, ((mkRat (71859) 250000))⟩,
    ⟨237, true, ((mkRat (61827) 500000))⟩,
    ⟨367, true, ((mkRat (24919) 125000))⟩,
    ⟨467, true, ((mkRat (6616) 15625))⟩,
    ⟨39, false, ((mkRat (408601) 500000))⟩,
    ⟨349, false, ((mkRat (41469) 100000))⟩,
    ⟨348, false, ((mkRat (420933) 1000000))⟩,
    ⟨138, true, ((mkRat (30557) 200000))⟩,
    ⟨348, true, ((mkRat (1159) 8000))⟩,
    ⟨139, true, ((mkRat (30991) 125000))⟩,
    ⟨349, true, ((mkRat (145719) 1000000))⟩,
    ⟨348, true, ((mkRat (31561) 200000))⟩,
    ⟨138, true, ((mkRat (40711) 250000))⟩,
    ⟨349, true, ((mkRat (37607) 250000))⟩,
    ⟨49, true, ((mkRat (282723) 1000000))⟩,
    ⟨39, false, ((mkRat (408291) 500000))⟩,
    ⟨139, true, ((mkRat (254547) 1000000))⟩,
    ⟨348, true, ((mkRat (79767) 500000))⟩,
    ⟨138, true, ((mkRat (40997) 250000))⟩,
    ⟨349, true, ((mkRat (77959) 500000))⟩,
    ⟨49, true, ((mkRat (288833) 1000000))⟩,
    ⟨39, false, ((mkRat (12758) 15625))⟩,
    ⟨139, true, ((mkRat (255299) 1000000))⟩,
    ⟨348, true, ((mkRat (161423) 1000000))⟩,
    ⟨138, true, ((mkRat (82059) 500000))⟩,
    ⟨349, true, ((mkRat (31539) 200000))⟩,
    ⟨49, true, ((mkRat (7267) 25000))⟩,
    ⟨39, false, ((mkRat (102063) 125000))⟩,
    ⟨139, true, ((mkRat (51077) 200000))⟩,
    ⟨348, true, ((mkRat (10127) 62500))⟩,
    ⟨349, true, ((mkRat (158251) 1000000))⟩,
    ⟨49, true, ((mkRat (72811) 250000))⟩,
    ⟨39, false, ((mkRat (816503) 1000000))⟩,
    ⟨348, true, ((mkRat (81111) 500000))⟩,
    ⟨349, true, ((mkRat (79211) 500000))⟩,
    ⟨49, true, ((mkRat (36427) 125000))⟩,
    ⟨348, true, ((mkRat (162281) 1000000))⟩,
    ⟨349, true, ((mkRat (6339) 40000))⟩,
    ⟨49, true, ((mkRat (291469) 1000000))⟩,
    ⟨348, true, ((mkRat (162299) 1000000))⟩,
    ⟨349, true, ((mkRat (158491) 1000000))⟩,
    ⟨49, true, ((mkRat (58297) 200000))⟩,
    ⟨348, true, ((mkRat (2536) 15625))⟩,
    ⟨349, true, ((mkRat (4953) 31250))⟩,
    ⟨49, true, ((mkRat (29149) 100000))⟩,
    ⟨348, true, ((mkRat (81153) 500000))⟩,
    ⟨349, true, ((mkRat (158497) 1000000))⟩,
    ⟨49, true, ((mkRat (291491) 1000000))⟩]
theorem mmpm_node_rppmmmmmmStage1Records_eq : mmpm_node_rppmmmmmmStage1Records = mmpm_node_rppmmmmmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rppmmmmmmStage1Area0_checked :
    mmpm_node_rppmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rppmmmmmmStage1Input mmpm_node_rppmmmmmmStage1Facts4 mmpm_node_rppmmmmmmStage1Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmStage1Area1_checked :
    mmpm_node_rppmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rppmmmmmmStage1Input mmpm_node_rppmmmmmmStage1Facts4 mmpm_node_rppmmmmmmStage1Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmStage1Area2_checked :
    mmpm_node_rppmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rppmmmmmmStage1Input mmpm_node_rppmmmmmmStage1Facts4 mmpm_node_rppmmmmmmStage1Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmStage1Area3_checked :
    mmpm_node_rppmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rppmmmmmmStage1Input mmpm_node_rppmmmmmmStage1Facts4 mmpm_node_rppmmmmmmStage1Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmStage1Area4_checked :
    mmpm_node_rppmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rppmmmmmmStage1Input mmpm_node_rppmmmmmmStage1Facts4 mmpm_node_rppmmmmmmStage1Records (48,8) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmStage1Area_checked :
    mmpm_node_rppmmmmmmStage1.area.check .mmpm mmpm_node_rppmmmmmmStage1Input mmpm_node_rppmmmmmmStage1Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rppmmmmmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 8)] mmpm_node_rppmmmmmmStage1Records_eq (by decide +kernel) mmpm_node_rppmmmmmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmmmmmStage1Area0_checked, mmpm_node_rppmmmmmmStage1Area1_checked, mmpm_node_rppmmmmmmStage1Area2_checked, mmpm_node_rppmmmmmmStage1Area3_checked, mmpm_node_rppmmmmmmStage1Area4_checked]

theorem mmpm_node_rppmmmmmmStage1Factors0_checked :
    (listSlice mmpm_node_rppmmmmmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rppmmmmmmStage1Input mmpm_node_rppmmmmmmStage1Facts4 mmpm_node_rppmmmmmmStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmStage1Factors1_checked :
    (listSlice mmpm_node_rppmmmmmmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rppmmmmmmStage1Input mmpm_node_rppmmmmmmStage1Facts4 mmpm_node_rppmmmmmmStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmStage1Factors_checked : mmpm_node_rppmmmmmmStage1.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rppmmmmmmStage1Input mmpm_node_rppmmmmmmStage1Facts4 mmpm_node_rppmmmmmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmmmmmStage1Factors0_checked, mmpm_node_rppmmmmmmStage1Factors1_checked]

def mmpm_node_rppmmmmmmStage1CutData1 : List Cut := (mmpm_node_rppmmmmmmStage1.coordinate.updates.drop 0).take 5
def mmpm_node_rppmmmmmmStage1CutBox1 : Box := [((mkRat (8377) 20000), (mkRat (91457) 100000)), ((mkRat (51223) 125000), (mkRat (430693) 500000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (337249) 1000000), (mkRat (392079) 500000)), ((mkRat (64699) 500000), (mkRat (537261) 1000000)), ((mkRat (21991) 25000), 1), ((mkRat (440239) 500000), 1), ((mkRat (62313) 100000), (mkRat (895749) 1000000)), ((mkRat (197343) 500000), (mkRat (340423) 500000)), ((mkRat (79397) 200000), (mkRat (137449) 200000)), ((mkRat (629693) 1000000), (mkRat (440141) 500000))]
theorem mmpm_node_rppmmmmmmStage1Cut1_checked : fastRefineBox (mmpm_node_rppmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmmmmStage1Input mmpm_node_rppmmmmmmStage1CutData1 = some mmpm_node_rppmmmmmmStage1CutBox1 := by
  decide +kernel

def mmpm_node_rppmmmmmmStage1CutData2 : List Cut := (mmpm_node_rppmmmmmmStage1.coordinate.updates.drop 5).take 5
def mmpm_node_rppmmmmmmStage1CutBox2 : Box := [((mkRat (8377) 20000), (mkRat (228639) 250000)), ((mkRat (51223) 125000), (mkRat (430693) 500000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (337249) 1000000), (mkRat (19413) 25000)), ((mkRat (64699) 500000), (mkRat (264323) 500000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (62313) 100000), (mkRat (895749) 1000000)), ((mkRat (197343) 500000), (mkRat (340423) 500000)), ((mkRat (79397) 200000), (mkRat (137449) 200000)), ((mkRat (629693) 1000000), (mkRat (440141) 500000))]
theorem mmpm_node_rppmmmmmmStage1Cut2_checked : fastRefineBox (mmpm_node_rppmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmmmmStage1CutBox1 mmpm_node_rppmmmmmmStage1CutData2 = some mmpm_node_rppmmmmmmStage1CutBox2 := by
  decide +kernel

def mmpm_node_rppmmmmmmStage1CutData3 : List Cut := (mmpm_node_rppmmmmmmStage1.coordinate.updates.drop 10).take 5
def mmpm_node_rppmmmmmmStage1CutBox3 : Box := [((mkRat (8377) 20000), (mkRat (228639) 250000)), ((mkRat (410277) 1000000), (mkRat (430693) 500000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (170071) 500000), (mkRat (19413) 25000)), ((mkRat (64699) 500000), (mkRat (264323) 500000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (62313) 100000), (mkRat (895749) 1000000)), ((mkRat (197343) 500000), (mkRat (680027) 1000000)), ((mkRat (399927) 1000000), (mkRat (687233) 1000000)), ((mkRat (629693) 1000000), (mkRat (440141) 500000))]
theorem mmpm_node_rppmmmmmmStage1Cut3_checked : fastRefineBox (mmpm_node_rppmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmmmmStage1CutBox2 mmpm_node_rppmmmmmmStage1CutData3 = some mmpm_node_rppmmmmmmStage1CutBox3 := by
  decide +kernel

def mmpm_node_rppmmmmmmStage1CutData4 : List Cut := (mmpm_node_rppmmmmmmStage1.coordinate.updates.drop 15).take 5
def mmpm_node_rppmmmmmmStage1CutBox4 : Box := [((mkRat (8377) 20000), (mkRat (228639) 250000)), ((mkRat (410277) 1000000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (170071) 500000), (mkRat (19413) 25000)), ((mkRat (129723) 1000000), (mkRat (264323) 500000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (126117) 200000), (mkRat (895749) 1000000)), ((mkRat (39481) 100000), (mkRat (680027) 1000000)), ((mkRat (399927) 1000000), (mkRat (687233) 1000000)), ((mkRat (157937) 250000), (mkRat (440141) 500000))]
theorem mmpm_node_rppmmmmmmStage1Cut4_checked : fastRefineBox (mmpm_node_rppmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmmmmStage1CutBox3 mmpm_node_rppmmmmmmStage1CutData4 = some mmpm_node_rppmmmmmmStage1CutBox4 := by
  decide +kernel

def mmpm_node_rppmmmmmmStage1CutData5 : List Cut := (mmpm_node_rppmmmmmmStage1.coordinate.updates.drop 20).take 2
def mmpm_node_rppmmmmmmStage1CutBox5 : Box := [((mkRat (418911) 1000000), (mkRat (228639) 250000)), ((mkRat (410277) 1000000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (170071) 500000), (mkRat (19413) 25000)), ((mkRat (129723) 1000000), (mkRat (264323) 500000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (126117) 200000), (mkRat (895749) 1000000)), ((mkRat (39651) 100000), (mkRat (680027) 1000000)), ((mkRat (399927) 1000000), (mkRat (687233) 1000000)), ((mkRat (157937) 250000), (mkRat (440141) 500000))]
theorem mmpm_node_rppmmmmmmStage1Cut5_checked : fastRefineBox (mmpm_node_rppmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmmmmStage1CutBox4 mmpm_node_rppmmmmmmStage1CutData5 = some mmpm_node_rppmmmmmmStage1CutBox5 := by
  decide +kernel

theorem mmpm_node_rppmmmmmmStage1Cuts_checked :
    fastRefineBox (mmpm_node_rppmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmmmmStage1Input mmpm_node_rppmmmmmmStage1.coordinate.updates = some mmpm_node_rppmmmmmmStage1.coordinate.final := by
  let chunks := mmpm_node_rppmmmmmmStage1CutData1 ++ (mmpm_node_rppmmmmmmStage1CutData2 ++ (mmpm_node_rppmmmmmmStage1CutData3 ++ (mmpm_node_rppmmmmmmStage1CutData4 ++ (mmpm_node_rppmmmmmmStage1CutData5))))
  have hUpdates : chunks = mmpm_node_rppmmmmmmStage1.coordinate.updates := by rfl
  have hFinal : mmpm_node_rppmmmmmmStage1CutBox5 = mmpm_node_rppmmmmmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rppmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmmmmStage1Input updates = some mmpm_node_rppmmmmmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rppmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmmmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rppmmmmmmStage1Cut1_checked (fastRefineBox_compose mmpm_node_rppmmmmmmStage1Cut2_checked (fastRefineBox_compose mmpm_node_rppmmmmmmStage1Cut3_checked (fastRefineBox_compose mmpm_node_rppmmmmmmStage1Cut4_checked (mmpm_node_rppmmmmmmStage1Cut5_checked))))))

theorem mmpm_node_rppmmmmmmStage1Coordinate_checked :
    mmpm_node_rppmmmmmmStage1.coordinate.check .mmpm mmpm_node_rppmmmmmmStage1Input mmpm_node_rppmmmmmmStage1Facts4 mmpm_node_rppmmmmmmStage1Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rppmmmmmmStage1Factors_checked mmpm_node_rppmmmmmmStage1Cuts_checked

theorem mmpm_node_rppmmmmmmStage1_checked : mmpm_node_rppmmmmmmStage1.check .mmpm mmpm_node_rppmmmmmmStage1Input (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))))) = true := by
  exact Stage.check_of_parts mmpm_node_rppmmmmmmStage1Signs_checked mmpm_node_rppmmmmmmStage1Area_checked (mmpm_node_rppmmmmmmStage1Records_eq ▸ mmpm_node_rppmmmmmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
