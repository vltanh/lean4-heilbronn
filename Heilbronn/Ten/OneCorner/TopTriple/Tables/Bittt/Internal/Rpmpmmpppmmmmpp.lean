module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmpmmpppmmmmpp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpppmmmmppStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-11591084893) 62500000000)),
    .box (0, 3, 9) true ((mkRat (-8390999119) 62500000000)),
    .box (0, 4, 5) false ((mkRat (-2405455437) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-8614946619) 50000000000)),
    .box (1, 2, 9) true ((mkRat (3422361199) 62500000000)),
    .box (1, 5, 7) true ((mkRat (61076172703) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (851278407) 50000000000)),
    .box (1, 8, 9) false ((mkRat (85958759547) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (4595502741) 62500000000)),
    .box (3, 5, 8) false ((mkRat (-6080423427) 200000000000)),
    .box (3, 6, 8) false ((mkRat (91524748047) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-73234819049) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (6054990063) 125000000000)),
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 4, ((0, 4, 6), false)⟩ 8 4 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (686359179337) 1000000000000)),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 0, 7, 8, 9⟩ ((6, 8, 9), false)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (428911) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (98366877651) 1000000000000))),
    (.floor (0, 1, 6) false, ((mkRat (48392741397) 500000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (28010149439) 31250000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (45333430301) 125000000000))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (450133) 500000))),
    (.cap (0, 1, 7) false .box, ((mkRat (450133) 500000))),
    (.cap (0, 1, 8) false .box, ((mkRat (396259732161) 500000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (450133) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247332587391) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (403442819111) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (47401277901) 50000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (78868334319) 100000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (412398128599) 500000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (388511) 500000))),
    (.cap (1, 3, 8) true .box, ((mkRat (857735180589) 1000000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (349533430863) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (174190072383) 250000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (689452352933) 1000000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (686359179337) 1000000000000)))], #[⟨.relation (.fan (0, 1, 8) 6), [28, 3, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (56557) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [55, 39, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (310443) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [6, 15, 7, 13, 66], ⟨areaIndex (0, 4, 5), true, ((mkRat (176047) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [8, 15, 7, 18, 66], ⟨areaIndex (0, 5, 7), true, ((mkRat (117881) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [20, 29, 22, 25, 60], ⟨areaIndex (1, 4, 7), true, ((mkRat (105497) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [23, 27, 21, 29, 59], ⟨areaIndex (1, 6, 8), true, ((mkRat (47097) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [38, 10, 40, 8, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (95449) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [33, 67, 41, 6, 61], ⟨areaIndex (0, 4, 6), true, ((mkRat (71331) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [38, 11, 45, 8, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (70519) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [38, 69, 45, 22, 62], ⟨areaIndex (1, 7, 8), true, ((mkRat (13339) 125000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 7 8), [38, 2, 74, 7, 23, 68, 59], ⟨areaIndex (0, 5, 8), true, ((mkRat (129831) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [32, 16, 41, 9, 33, 75, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (130043) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [47, 0, 73, 21, 16, 22, 60], ⟨areaIndex (0, 6, 7), true, ((mkRat (137043) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [20, 5, 6, 19, 1, 30, 50], ⟨areaIndex (2, 4, 5), true, ((mkRat (131021) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 3 7 9), [71, 12, 18, 34, 10, 45, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (97317) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 49, 23, 18, 65, 71, 56], ⟨areaIndex (1, 7, 9), true, ((mkRat (138627) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 49, 34, 18, 12, 71, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (143387) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [27, 3, 77], ⟨areaIndex (0, 1, 7), true, ((mkRat (81707) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [35, 6, 66], ⟨areaIndex (0, 4, 9), true, ((mkRat (184219) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [76, 7, 14], ⟨areaIndex (0, 3, 6), true, ((mkRat (316043) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [71, 55, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (618437) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [43, 72, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (164331) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [33, 76, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (316043) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 71, 81], ⟨areaIndex (3, 4, 7), true, ((mkRat (82959) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 40, 79], ⟨areaIndex (3, 4, 8), true, ((mkRat (283317) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [71, 37, 48], ⟨areaIndex (3, 6, 7), true, ((mkRat (281449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [51, 27, 77, 3, 86, 25, 45], ⟨areaIndex (4, 6, 8), true, ((mkRat (3667) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 7, 9, true⟩, [52, 70, 16, 3, 18, 80, 49], ⟨areaIndex (6, 7, 9), true, ((mkRat (49177) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [53, 78, 67, 5, 10, 31, 35], ⟨areaIndex (3, 5, 9), true, ((mkRat (120069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [54, 87, 67, 7, 8, 88], ⟨areaIndex (3, 5, 7), true, ((mkRat (63223) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [54, 33, 72, 84, 73, 38, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (19503) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 1, true⟩, [55, 94, 68, 7, 0, 82], ⟨areaIndex (0, 1, 5), true, ((mkRat (10033) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [55, 71, 18, 10, 86, 89, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (35703) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [55, 71, 18, 10, 16, 36, 95], ⟨areaIndex (6, 8, 9), true, ((mkRat (115999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [85, 93, 15, 7, 6, 83], ⟨areaIndex (0, 4, 5), true, ((mkRat (190193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [85, 93, 15, 7, 8, 18], ⟨areaIndex (0, 5, 7), true, ((mkRat (29587) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [85, 93, 15, 7, 54, 35], ⟨areaIndex (3, 4, 5), false, ((mkRat (169449) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 7, true⟩, [85, 93, 15, 7, 77, 90, 92], ⟨areaIndex (5, 6, 7), true, ((mkRat (133399) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [85, 93, 15, 7, 16, 36, 98], ⟨areaIndex (5, 6, 8), true, ((mkRat (124429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [57, 91, 16, 72, 15, 42, 46], ⟨areaIndex (5, 6, 9), true, ((mkRat (28733) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [58, 44, 17, 72, 73, 45, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (6151) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [101, 41, 76, 33, 0, 1, 96], ⟨areaIndex (0, 1, 6), true, ((mkRat (28019) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [101, 41, 76, 33, 6, 99], ⟨areaIndex (0, 4, 6), true, ((mkRat (3727) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [63, 46, 40, 93, 84, 14, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (61543) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [27, 106, 77], ⟨areaIndex (0, 1, 7), true, ((mkRat (185069) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [93, 7, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (306069) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [91, 107, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (5616) 15625))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [35, 40, 97], ⟨areaIndex (3, 4, 8), true, ((mkRat (82203) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [40, 37, 98], ⟨areaIndex (3, 6, 8), true, ((mkRat (301999) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [41, 91, 103], ⟨areaIndex (4, 5, 8), true, ((mkRat (334773) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [41, 44, 104], ⟨areaIndex (4, 5, 9), true, ((mkRat (75233) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [7, 109, 0, 100, 55], ⟨areaIndex (0, 1, 5), true, ((mkRat (10557) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [6, 73, 8, 111, 56], ⟨areaIndex (0, 4, 7), true, ((mkRat (198231) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [20, 74, 22, 25, 60], ⟨areaIndex (1, 4, 7), true, ((mkRat (109957) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [38, 110, 40, 8, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (19621) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [38, 117, 45, 8, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (145549) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [38, 118, 45, 22, 62], ⟨areaIndex (1, 7, 8), true, ((mkRat (26827) 250000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 7 8), [38, 116, 121, 7, 23, 100, 59], ⟨areaIndex (0, 5, 8), true, ((mkRat (131181) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [87, 16, 41, 9, 33, 122, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (13457) 100000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [105, 0, 120, 21, 16, 22, 60], ⟨areaIndex (0, 6, 7), true, ((mkRat (140241) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [120, 35, 49, 6, 18, 112, 62], ⟨areaIndex (0, 8, 9), true, ((mkRat (22869) 125000))⟩⟩,
    ⟨.relation (.six 4 6 1 3 7 8), [22, 91, 38, 24, 121, 33, 60], ⟨areaIndex (4, 6, 7), true, ((mkRat (58331) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 49, 112, 18, 111, 119, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (78689) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [27, 106, 124], ⟨areaIndex (0, 1, 7), true, ((mkRat (46667) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [88, 6, 55], ⟨areaIndex (0, 4, 7), true, ((mkRat (16851) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [35, 6, 85], ⟨areaIndex (0, 4, 9), true, ((mkRat (370887) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [123, 7, 14], ⟨areaIndex (0, 3, 6), true, ((mkRat (32057) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [119, 55, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (615781) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [33, 123, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (32057) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 119, 127], ⟨areaIndex (3, 4, 7), true, ((mkRat (348483) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [41, 126, 102], ⟨areaIndex (4, 5, 7), true, ((mkRat (343061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [51, 27, 124, 106, 111, 25, 45], ⟨areaIndex (4, 6, 8), true, ((mkRat (60261) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [53, 78, 99, 5, 110, 31, 35], ⟨areaIndex (3, 5, 9), true, ((mkRat (124009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [54, 133, 99, 7, 8, 134], ⟨areaIndex (3, 5, 7), true, ((mkRat (257633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [54, 133, 99, 7, 120, 38, 45], ⟨areaIndex (5, 7, 8), true, ((mkRat (110027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 1, true⟩, [55, 138, 100, 7, 0, 128], ⟨areaIndex (0, 1, 5), true, ((mkRat (105939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [55, 138, 100, 7, 51, 59], ⟨areaIndex (1, 5, 7), false, ((mkRat (778427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [55, 138, 100, 7, 56, 38], ⟨areaIndex (3, 5, 8), false, ((mkRat (68899) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [55, 119, 18, 110, 111, 112, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (38143) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [55, 119, 18, 110, 16, 113, 105], ⟨areaIndex (6, 8, 9), true, ((mkRat (119143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [132, 137, 15, 7, 6, 130], ⟨areaIndex (0, 4, 5), true, ((mkRat (23923) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [132, 137, 15, 7, 8, 18], ⟨areaIndex (0, 5, 7), true, ((mkRat (59429) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [132, 137, 15, 7, 9, 125], ⟨areaIndex (0, 5, 8), true, ((mkRat (33111) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [132, 137, 15, 7, 54, 35], ⟨areaIndex (3, 4, 5), false, ((mkRat (676453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [132, 137, 15, 7, 16, 113, 144], ⟨areaIndex (5, 6, 8), true, ((mkRat (2008) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [57, 136, 16, 107, 146, 135, 139], ⟨areaIndex (5, 6, 7), true, ((mkRat (27771) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [57, 136, 16, 107, 15, 115, 46], ⟨areaIndex (5, 6, 9), true, ((mkRat (58759) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [57, 136, 16, 107, 18, 127, 49], ⟨areaIndex (6, 7, 9), true, ((mkRat (100591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [58, 44, 108, 107, 120, 45, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (3957) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [141, 150, 27, 26, 25, 114, 45], ⟨areaIndex (4, 6, 8), true, ((mkRat (24377) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [148, 41, 123, 33, 0, 1, 140], ⟨areaIndex (0, 1, 6), true, ((mkRat (881) 6250))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [148, 41, 123, 33, 6, 145], ⟨areaIndex (0, 4, 6), true, ((mkRat (7477) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [142, 46, 40, 137, 131, 14, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (123717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [64, 149, 154, 41, 6, 7, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (162423) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [137, 7, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (310009) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [154, 156, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (14577) 40000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [35, 40, 143], ⟨areaIndex (3, 4, 8), true, ((mkRat (84643) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [40, 37, 144], ⟨areaIndex (3, 6, 8), true, ((mkRat (305143) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [41, 154, 149], ⟨areaIndex (4, 5, 8), true, ((mkRat (343397) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [41, 44, 151], ⟨areaIndex (4, 5, 9), true, ((mkRat (151759) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [20, 121, 22, 25, 60], ⟨areaIndex (1, 4, 7), true, ((mkRat (110151) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [38, 159, 40, 8, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (98491) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [38, 129, 45, 8, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (148861) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [38, 165, 45, 22, 62], ⟨areaIndex (1, 7, 8), true, ((mkRat (107333) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [133, 16, 41, 9, 33, 147, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (135253) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [153, 0, 167, 21, 16, 22, 60], ⟨areaIndex (0, 6, 7), true, ((mkRat (70427) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [167, 35, 49, 6, 18, 161, 62], ⟨areaIndex (0, 8, 9), true, ((mkRat (23087) 125000))⟩⟩,
    ⟨.relation (.six 4 6 1 3 7 8), [22, 154, 38, 24, 168, 33, 60], ⟨areaIndex (4, 6, 7), true, ((mkRat (120339) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 49, 161, 18, 160, 166, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (79501) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [27, 155, 170], ⟨areaIndex (0, 1, 7), true, ((mkRat (187407) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [134, 6, 55], ⟨areaIndex (0, 4, 7), true, ((mkRat (218961) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [35, 6, 132], ⟨areaIndex (0, 4, 9), true, ((mkRat (373543) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [166, 55, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (123079) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [33, 169, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (321253) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 166, 173], ⟨areaIndex (3, 4, 7), true, ((mkRat (350493) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [166, 37, 152], ⟨areaIndex (3, 6, 7), true, ((mkRat (146041) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [41, 172, 150], ⟨areaIndex (4, 5, 7), true, ((mkRat (176097) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [53, 78, 145, 5, 159, 31, 35], ⟨areaIndex (3, 5, 9), true, ((mkRat (62291) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [54, 178, 145, 7, 8, 179], ⟨areaIndex (3, 5, 7), true, ((mkRat (258301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [54, 178, 145, 7, 167, 38, 45], ⟨areaIndex (5, 7, 8), true, ((mkRat (111139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 1, true⟩, [55, 183, 146, 7, 0, 174], ⟨areaIndex (0, 1, 5), true, ((mkRat (5319) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [55, 183, 146, 7, 51, 59], ⟨areaIndex (1, 5, 7), false, ((mkRat (778349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [55, 183, 146, 7, 56, 38], ⟨areaIndex (3, 5, 8), false, ((mkRat (688391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [55, 166, 18, 159, 160, 161, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (30887) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [55, 166, 18, 159, 16, 162, 153], ⟨areaIndex (6, 8, 9), true, ((mkRat (119727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [177, 182, 15, 7, 6, 176], ⟨areaIndex (0, 4, 5), true, ((mkRat (38381) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [177, 182, 15, 7, 8, 18], ⟨areaIndex (0, 5, 7), true, ((mkRat (118933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [177, 182, 15, 7, 9, 171], ⟨areaIndex (0, 5, 8), true, ((mkRat (13279) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [177, 182, 15, 7, 54, 35], ⟨areaIndex (3, 4, 5), false, ((mkRat (21133) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [177, 182, 15, 7, 16, 162, 189], ⟨areaIndex (5, 6, 8), true, ((mkRat (64549) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [57, 154, 16, 156, 191, 181, 184], ⟨areaIndex (5, 6, 7), true, ((mkRat (4399) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [57, 154, 16, 156, 15, 164, 46], ⟨areaIndex (5, 6, 9), true, ((mkRat (117823) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [58, 44, 157, 156, 167, 45, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (49649) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 1, 8, true⟩, [59, 180, 27, 21, 23, 168], ⟨areaIndex (1, 6, 8), true, ((mkRat (95909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [186, 195, 27, 26, 25, 163, 45], ⟨areaIndex (4, 6, 8), true, ((mkRat (61459) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [193, 41, 169, 33, 0, 1, 185], ⟨areaIndex (0, 1, 6), true, ((mkRat (28207) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [193, 41, 169, 33, 6, 190], ⟨areaIndex (0, 4, 6), true, ((mkRat (29931) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [187, 46, 40, 182, 158, 14, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (124321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [64, 194, 199, 41, 6, 7, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (81383) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [182, 7, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (155291) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [199, 201, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (365573) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [35, 40, 188], ⟨areaIndex (3, 4, 8), true, ((mkRat (68087) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [40, 37, 189], ⟨areaIndex (3, 6, 8), true, ((mkRat (305727) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [41, 199, 194], ⟨areaIndex (4, 5, 8), true, ((mkRat (43127) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [41, 44, 196], ⟨areaIndex (4, 5, 9), true, ((mkRat (303823) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [20, 168, 22, 25, 60], ⟨areaIndex (1, 4, 7), true, ((mkRat (110159) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [38, 204, 40, 8, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (24637) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [38, 175, 45, 8, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (151083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [38, 210, 45, 22, 62], ⟨areaIndex (1, 7, 8), true, ((mkRat (21467) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [178, 16, 41, 9, 33, 192, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (67687) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [197, 0, 212, 21, 16, 22, 60], ⟨areaIndex (0, 6, 7), true, ((mkRat (70641) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [212, 35, 49, 6, 18, 206, 62], ⟨areaIndex (0, 8, 9), true, ((mkRat (92621) 500000))⟩⟩,
    ⟨.relation (.six 4 6 1 3 7 8), [22, 199, 38, 24, 213, 33, 60], ⟨areaIndex (4, 6, 7), true, ((mkRat (4847) 40000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 49, 206, 18, 205, 211, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (79663) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [27, 200, 215], ⟨areaIndex (0, 1, 7), true, ((mkRat (375317) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [179, 6, 55], ⟨areaIndex (0, 4, 7), true, ((mkRat (109983) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [35, 6, 177], ⟨areaIndex (0, 4, 9), true, ((mkRat (373929) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [211, 55, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (307669) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [33, 214, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (160687) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 211, 218], ⟨areaIndex (3, 4, 7), true, ((mkRat (175437) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [41, 217, 195], ⟨areaIndex (4, 5, 7), true, ((mkRat (354943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [53, 78, 190, 5, 204, 31, 35], ⟨areaIndex (3, 5, 9), true, ((mkRat (24933) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [54, 223, 190, 7, 8, 224], ⟨areaIndex (3, 5, 7), true, ((mkRat (129211) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [54, 223, 190, 7, 212, 38, 45], ⟨areaIndex (5, 7, 8), true, ((mkRat (111867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 1, true⟩, [55, 227, 191, 7, 0, 219], ⟨areaIndex (0, 1, 5), true, ((mkRat (53239) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [55, 227, 191, 7, 51, 59], ⟨areaIndex (1, 5, 7), false, ((mkRat (389169) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [55, 227, 191, 7, 56, 38], ⟨areaIndex (3, 5, 8), false, ((mkRat (688303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [55, 211, 18, 204, 205, 206, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (154809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [55, 211, 18, 204, 16, 207, 197], ⟨areaIndex (6, 8, 9), true, ((mkRat (59971) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [222, 226, 15, 7, 6, 221], ⟨areaIndex (0, 4, 5), true, ((mkRat (191981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [222, 226, 15, 7, 8, 18], ⟨areaIndex (0, 5, 7), true, ((mkRat (3717) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [222, 226, 15, 7, 9, 216], ⟨areaIndex (0, 5, 8), true, ((mkRat (26577) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [222, 226, 15, 7, 54, 35], ⟨areaIndex (3, 4, 5), false, ((mkRat (676227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [222, 226, 15, 7, 16, 207, 233], ⟨areaIndex (5, 6, 8), true, ((mkRat (64611) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [57, 199, 16, 201, 235, 225, 228], ⟨areaIndex (5, 6, 7), true, ((mkRat (141633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [57, 199, 16, 201, 15, 209, 46], ⟨areaIndex (5, 6, 9), true, ((mkRat (117859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [58, 44, 202, 201, 212, 45, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (99549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [230, 239, 27, 26, 25, 208, 45], ⟨areaIndex (4, 6, 8), true, ((mkRat (15389) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [237, 41, 214, 33, 0, 1, 229], ⟨areaIndex (0, 1, 6), true, ((mkRat (2821) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [237, 41, 214, 33, 6, 234], ⟨areaIndex (0, 4, 6), true, ((mkRat (18709) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [231, 46, 40, 226, 203, 14, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (62209) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [64, 238, 242, 41, 6, 7, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (325677) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [226, 7, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (62133) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [242, 244, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (45723) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [35, 40, 232], ⟨areaIndex (3, 4, 8), true, ((mkRat (340809) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [40, 37, 233], ⟨areaIndex (3, 6, 8), true, ((mkRat (152971) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [41, 242, 238], ⟨areaIndex (4, 5, 8), true, ((mkRat (172667) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [41, 44, 240], ⟨areaIndex (4, 5, 9), true, ((mkRat (303859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [38, 247, 40, 8, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (24639) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [38, 220, 45, 8, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (151351) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [223, 16, 41, 9, 33, 236, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (677) 5000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [241, 0, 254, 21, 16, 22, 60], ⟨areaIndex (0, 6, 7), true, ((mkRat (35359) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [254, 35, 49, 6, 18, 249, 62], ⟨areaIndex (0, 8, 9), true, ((mkRat (185327) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 1 3 7 8), [22, 242, 38, 24, 213, 33, 60], ⟨areaIndex (4, 6, 7), true, ((mkRat (30333) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 49, 249, 18, 248, 253, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (159387) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [27, 243, 256], ⟨areaIndex (0, 1, 7), true, ((mkRat (187743) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [224, 6, 55], ⟨areaIndex (0, 4, 7), true, ((mkRat (440313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [35, 6, 222], ⟨areaIndex (0, 4, 9), true, ((mkRat (186993) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [253, 55, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (61533) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [33, 255, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (1607) 5000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 253, 259], ⟨areaIndex (3, 4, 7), true, ((mkRat (350943) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [41, 258, 239], ⟨areaIndex (4, 5, 7), true, ((mkRat (71193) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [53, 78, 234, 5, 247, 31, 35], ⟨areaIndex (3, 5, 9), true, ((mkRat (62339) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [54, 264, 234, 7, 8, 265], ⟨areaIndex (3, 5, 7), true, ((mkRat (129223) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [54, 264, 234, 7, 254, 38, 45], ⟨areaIndex (5, 7, 8), true, ((mkRat (27989) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 1, true⟩, [55, 268, 235, 7, 0, 260], ⟨areaIndex (0, 1, 5), true, ((mkRat (13313) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [55, 268, 235, 7, 51, 59], ⟨areaIndex (1, 5, 7), false, ((mkRat (24323) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [55, 268, 235, 7, 56, 38], ⟨areaIndex (3, 5, 8), false, ((mkRat (68829) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [55, 253, 18, 247, 248, 249, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (484) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [55, 253, 18, 247, 16, 250, 241], ⟨areaIndex (6, 8, 9), true, ((mkRat (1876) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [263, 267, 15, 7, 6, 262], ⟨areaIndex (0, 4, 5), true, ((mkRat (23999) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [263, 267, 15, 7, 8, 18], ⟨areaIndex (0, 5, 7), true, ((mkRat (23789) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [263, 267, 15, 7, 9, 257], ⟨areaIndex (0, 5, 8), true, ((mkRat (1329) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [263, 267, 15, 7, 54, 35], ⟨areaIndex (3, 4, 5), false, ((mkRat (676223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [263, 267, 15, 7, 16, 250, 274], ⟨areaIndex (5, 6, 8), true, ((mkRat (64637) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [57, 242, 16, 244, 276, 266, 269], ⟨areaIndex (5, 6, 7), true, ((mkRat (7091) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [57, 242, 16, 244, 15, 252, 46], ⟨areaIndex (5, 6, 9), true, ((mkRat (14733) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [58, 44, 245, 244, 254, 45, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (99579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [271, 280, 27, 26, 25, 251, 45], ⟨areaIndex (4, 6, 8), true, ((mkRat (2463) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [278, 41, 255, 33, 0, 1, 270], ⟨areaIndex (0, 1, 6), true, ((mkRat (70527) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [278, 41, 255, 33, 6, 275], ⟨areaIndex (0, 4, 6), true, ((mkRat (74837) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [272, 46, 40, 267, 246, 14, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (62219) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [64, 279, 283, 41, 6, 7, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (162869) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [198, 284, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (329963) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [267, 7, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (155339) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [283, 285, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (5716) 15625))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [35, 40, 273], ⟨areaIndex (3, 4, 8), true, ((mkRat (4261) 12500))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [40, 37, 274], ⟨areaIndex (3, 6, 8), true, ((mkRat (19129) 62500))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [41, 283, 279], ⟨areaIndex (4, 5, 8), true, ((mkRat (21589) 62500))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [41, 44, 281], ⟨areaIndex (4, 5, 9), true, ((mkRat (37983) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [38, 289, 40, 8, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (98557) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [38, 261, 45, 8, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (75701) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [264, 16, 41, 9, 33, 277, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (27081) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [296, 35, 49, 6, 18, 291, 62], ⟨areaIndex (0, 8, 9), true, ((mkRat (2896) 15625))⟩⟩,
    ⟨.relation (.six 4 6 1 3 7 8), [22, 283, 38, 24, 213, 33, 60], ⟨areaIndex (4, 6, 7), true, ((mkRat (60681) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 49, 23, 18, 288, 295, 56], ⟨areaIndex (1, 7, 9), true, ((mkRat (144459) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 49, 291, 18, 290, 295, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (159399) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [265, 6, 55], ⟨areaIndex (0, 4, 7), true, ((mkRat (220191) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [35, 6, 263], ⟨areaIndex (0, 4, 9), true, ((mkRat (186997) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [295, 55, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (615329) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [33, 297, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (64281) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 295, 301], ⟨areaIndex (3, 4, 7), true, ((mkRat (87739) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [41, 299, 280], ⟨areaIndex (4, 5, 7), true, ((mkRat (178091) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [53, 78, 275, 5, 289, 31, 35], ⟨areaIndex (3, 5, 9), true, ((mkRat (124679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [54, 305, 275, 7, 8, 306], ⟨areaIndex (3, 5, 7), true, ((mkRat (258451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [54, 305, 275, 7, 296, 38, 45], ⟨areaIndex (5, 7, 8), true, ((mkRat (111973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [55, 309, 276, 7, 56, 38], ⟨areaIndex (3, 5, 8), false, ((mkRat (688289) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [55, 295, 18, 289, 290, 291, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (77447) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [55, 295, 18, 289, 16, 292, 282], ⟨areaIndex (6, 8, 9), true, ((mkRat (12009) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [304, 308, 15, 7, 6, 303], ⟨areaIndex (0, 4, 5), true, ((mkRat (95997) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [304, 308, 15, 7, 8, 18], ⟨areaIndex (0, 5, 7), true, ((mkRat (59473) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [304, 308, 15, 7, 9, 298], ⟨areaIndex (0, 5, 8), true, ((mkRat (66451) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [304, 308, 15, 7, 16, 292, 313], ⟨areaIndex (5, 6, 8), true, ((mkRat (8081) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [57, 283, 16, 285, 315, 307, 310], ⟨areaIndex (5, 6, 7), true, ((mkRat (70929) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [57, 283, 16, 285, 18, 301, 49], ⟨areaIndex (6, 7, 9), true, ((mkRat (100829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [58, 44, 286, 285, 296, 45, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (19917) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [271, 318, 27, 26, 25, 293, 45], ⟨areaIndex (4, 6, 8), true, ((mkRat (123161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [311, 46, 40, 308, 287, 14, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (124447) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [308, 7, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (310679) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [321, 285, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (73167) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [35, 40, 312], ⟨areaIndex (3, 4, 8), true, ((mkRat (170447) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [295, 37, 319], ⟨areaIndex (3, 6, 7), true, ((mkRat (146193) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [40, 37, 313], ⟨areaIndex (3, 6, 8), true, ((mkRat (30609) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [41, 321, 317], ⟨areaIndex (4, 5, 8), true, ((mkRat (345457) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [38, 302, 45, 8, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (151411) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [305, 16, 41, 9, 33, 316, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (67703) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [320, 0, 329, 21, 16, 22, 60], ⟨areaIndex (0, 6, 7), true, ((mkRat (141461) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 1 3 7 8), [22, 321, 38, 24, 213, 33, 60], ⟨areaIndex (4, 6, 7), true, ((mkRat (121371) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 49, 325, 18, 324, 295, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (159401) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [27, 284, 331], ⟨areaIndex (0, 1, 7), true, ((mkRat (75103) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [33, 330, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (160703) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 295, 333], ⟨areaIndex (3, 4, 7), true, ((mkRat (175479) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [41, 332, 318], ⟨areaIndex (4, 5, 7), true, ((mkRat (356229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [53, 78, 314, 5, 323, 31, 35], ⟨areaIndex (3, 5, 9), true, ((mkRat (3117) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [54, 335, 314, 7, 8, 336], ⟨areaIndex (3, 5, 7), true, ((mkRat (64613) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [54, 335, 314, 7, 329, 38, 45], ⟨areaIndex (5, 7, 8), true, ((mkRat (13997) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 1, true⟩, [55, 339, 315, 7, 0, 334], ⟨areaIndex (0, 1, 5), true, ((mkRat (26627) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [55, 295, 18, 323, 324, 325, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (154897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [55, 295, 18, 323, 16, 327, 320], ⟨areaIndex (6, 8, 9), true, ((mkRat (24019) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [304, 338, 15, 7, 304], ⟨areaIndex (0, 3, 5), false, ((mkRat (397649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [304, 338, 15, 7, 16, 327, 343], ⟨areaIndex (5, 6, 8), true, ((mkRat (129301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [57, 321, 16, 285, 315, 337, 340], ⟨areaIndex (5, 6, 7), true, ((mkRat (70933) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [58, 44, 322, 285, 329, 45, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (49793) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [271, 346, 27, 26, 25, 328, 45], ⟨areaIndex (4, 6, 8), true, ((mkRat (30791) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [278, 41, 330, 33, 0, 1, 341], ⟨areaIndex (0, 1, 6), true, ((mkRat (28211) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [27, 349, 331], ⟨areaIndex (0, 1, 7), true, ((mkRat (93879) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [338, 7, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (7767) 25000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [348, 285, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (182919) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [35, 40, 342], ⟨areaIndex (3, 4, 8), true, ((mkRat (340897) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [40, 338, 46], ⟨areaIndex (3, 5, 8), true, ((mkRat (7767) 25000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [40, 37, 343], ⟨areaIndex (3, 6, 8), true, ((mkRat (61219) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [41, 348, 345], ⟨areaIndex (4, 5, 8), true, ((mkRat (69093) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [22, 5, 8, 19, 350, 30, 50], ⟨areaIndex (2, 5, 7), true, ((mkRat (5693) 31250))⟩⟩,
    ⟨.relation (.six 4 6 1 3 7 8), [22, 348, 38, 24, 213, 33, 60], ⟨areaIndex (4, 6, 7), true, ((mkRat (60687) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 49, 353, 18, 352, 295, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (79701) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [357, 5, 315], ⟨areaIndex (0, 2, 7), true, ((mkRat (197061) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [41, 358, 346], ⟨areaIndex (4, 5, 7), true, ((mkRat (4453) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [55, 295, 18, 351, 16, 355, 347], ⟨areaIndex (6, 8, 9), true, ((mkRat (3753) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [304, 338, 15, 7, 16, 355, 362], ⟨areaIndex (5, 6, 8), true, ((mkRat (64651) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [57, 348, 16, 285, 315, 361, 340], ⟨areaIndex (5, 6, 7), true, ((mkRat (141867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [271, 364, 27, 26, 25, 356, 45], ⟨areaIndex (4, 6, 8), true, ((mkRat (24633) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [64, 363, 365, 41, 6, 7, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (32577) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [41, 365, 363], ⟨areaIndex (4, 5, 8), true, ((mkRat (345467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [271, 364, 27, 26, 25, 367, 45], ⟨areaIndex (4, 6, 8), true, ((mkRat (61583) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [41, 368, 363], ⟨areaIndex (4, 5, 8), true, ((mkRat (86367) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 360 (0, 2, 7) true, [((mkRat (-197061) 500000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 22 (1, 3, 7) true, [((mkRat (-347) 500), []), (-1, [0]), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 45 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 25 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 19 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 369 (4, 5, 8) true, [((mkRat (-86367) 250000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 326 (3, 6, 7) false, [((mkRat (-146193) 500000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 368 (4, 6, 8) true, [((mkRat (-61583) 500000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 359 (4, 7, 9) false, [((mkRat (-79701) 500000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 41 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 344 (0, 3, 5) true, [((mkRat (397649) 1000000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 315 (0, 5, 7) true, [((mkRat (-59473) 500000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 27 (1, 6, 7) true, [((mkRat (-93) 1000), []), (-1, [0, 6]), (1, [0, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 366 (0, 3, 6) true, [((mkRat (-32577) 100000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 354 (3, 5, 8) false, [((mkRat (-7767) 25000), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 300 (1, 7, 9) false, [((mkRat (-144459) 1000000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 294 (4, 5, 9) true, [((mkRat (-37983) 125000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (0, 2, 3, 9) [5] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.relation (.quad (2, 3, 4, 5) [6] false), [((mkRat (551) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 3]), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 38 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 40 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 7 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 16 (0, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩],
    [⟨0, 1, true, ((mkRat (89541) 200000))⟩,
    ⟨1, 2, false, ((mkRat (46579) 250000))⟩,
    ⟨1, 8, true, ((mkRat (745031) 1000000))⟩,
    ⟨1, 9, true, ((mkRat (398647) 500000))⟩,
    ⟨2, 10, true, ((mkRat (281043) 500000))⟩,
    ⟨2, 11, true, ((mkRat (22487) 25000))⟩,
    ⟨3, 0, false, ((mkRat (223419) 250000))⟩,
    ⟨4, 5, false, ((mkRat (562711) 1000000))⟩,
    ⟨5, 5, false, ((mkRat (138849) 250000))⟩,
    ⟨6, 6, false, ((mkRat (62371) 100000))⟩,
    ⟨7, 7, false, ((mkRat (84149) 100000))⟩,
    ⟨8, 13, false, ((mkRat (96507) 125000))⟩,
    ⟨9, 6, true, ((mkRat (231197) 1000000))⟩,
    ⟨10, 5, false, ((mkRat (521903) 1000000))⟩,
    ⟨11, 4, true, ((mkRat (233867) 1000000))⟩,
    ⟨12, 7, false, ((mkRat (199397) 250000))⟩,
    ⟨13, 7, true, ((mkRat (349651) 1000000))⟩,
    ⟨14, 4, false, ((mkRat (327829) 500000))⟩,
    ⟨15, 13, false, ((mkRat (757291) 1000000))⟩,
    ⟨16, 12, true, ((mkRat (241587) 500000))⟩,
    ⟨17, 0, true, ((mkRat (89541) 200000))⟩,
    ⟨17, 1, false, ((mkRat (223419) 250000))⟩,
    ⟨18, 13, true, ((mkRat (93129) 250000))⟩,
    ⟨19, 4, false, ((mkRat (606039) 1000000))⟩,
    ⟨20, 11, true, ((mkRat (916981) 1000000))⟩,
    ⟨21, 1, true, ((mkRat (499151) 1000000))⟩,
    ⟨21, 2, true, ((mkRat (1626) 15625))⟩,
    ⟨22, 3, true, ((mkRat (1626) 15625))⟩,
    ⟨23, 10, false, ((mkRat (440097) 500000))⟩,
    ⟨1, 8, true, ((mkRat (152129) 200000))⟩,
    ⟨1, 9, true, ((mkRat (49879) 62500))⟩,
    ⟨2, 9, false, ((mkRat (35207) 40000))⟩,
    ⟨2, 10, true, ((mkRat (112921) 200000))⟩,
    ⟨3, 0, false, ((mkRat (445653) 500000))⟩,
    ⟨6, 6, false, ((mkRat (155817) 250000))⟩,
    ⟨24, 12, false, ((mkRat (860301) 1000000))⟩,
    ⟨9, 6, true, ((mkRat (239093) 1000000))⟩,
    ⟨25, 5, true, ((mkRat (117337) 1000000))⟩,
    ⟨10, 5, false, ((mkRat (127641) 250000))⟩,
    ⟨11, 4, true, ((mkRat (236541) 1000000))⟩,
    ⟨26, 7, true, ((mkRat (44343) 125000))⟩,
    ⟨12, 7, false, ((mkRat (159129) 200000))⟩,
    ⟨15, 13, false, ((mkRat (746919) 1000000))⟩,
    ⟨16, 12, true, ((mkRat (243153) 500000))⟩,
    ⟨17, 0, true, ((mkRat (499151) 1000000))⟩,
    ⟨17, 1, false, ((mkRat (445653) 500000))⟩,
    ⟨27, 3, false, ((mkRat (197521) 500000))⟩,
    ⟨18, 13, true, ((mkRat (186771) 500000))⟩,
    ⟨19, 4, false, ((mkRat (75663) 125000))⟩,
    ⟨28, 10, false, ((mkRat (220043) 250000))⟩,
    ⟨20, 11, true, ((mkRat (229473) 250000))⟩,
    ⟨21, 2, true, ((mkRat (104341) 1000000))⟩,
    ⟨22, 3, true, ((mkRat (104341) 1000000))⟩,
    ⟨23, 10, false, ((mkRat (880129) 1000000))⟩,
    ⟨1, 2, false, ((mkRat (7447) 40000))⟩,
    ⟨1, 8, true, ((mkRat (31709) 40000))⟩,
    ⟨1, 9, true, ((mkRat (798341) 1000000))⟩,
    ⟨2, 9, false, ((mkRat (440061) 500000))⟩,
    ⟨2, 10, true, ((mkRat (113103) 200000))⟩,
    ⟨3, 0, false, ((mkRat (445583) 500000))⟩,
    ⟨6, 6, false, ((mkRat (155777) 250000))⟩,
    ⟨24, 12, false, ((mkRat (430069) 500000))⟩,
    ⟨9, 6, true, ((mkRat (240311) 1000000))⟩,
    ⟨25, 5, true, ((mkRat (1471) 12500))⟩,
    ⟨10, 5, false, ((mkRat (255171) 500000))⟩,
    ⟨11, 4, true, ((mkRat (241141) 1000000))⟩,
    ⟨26, 7, true, ((mkRat (5567) 15625))⟩,
    ⟨12, 7, false, ((mkRat (795513) 1000000))⟩,
    ⟨15, 13, false, ((mkRat (741337) 1000000))⟩,
    ⟨16, 12, true, ((mkRat (488837) 1000000))⟩,
    ⟨17, 1, false, ((mkRat (445583) 500000))⟩,
    ⟨27, 3, false, ((mkRat (78971) 200000))⟩,
    ⟨18, 13, true, ((mkRat (23381) 62500))⟩,
    ⟨19, 4, false, ((mkRat (302447) 500000))⟩,
    ⟨20, 11, true, ((mkRat (918219) 1000000))⟩],
    [((mkRat (499151) 1000000), (mkRat (445583) 500000)), ((mkRat (499151) 1000000), (mkRat (445583) 500000)), ((mkRat (104341) 1000000), (mkRat (7447) 40000)), ((mkRat (104341) 1000000), (mkRat (78971) 200000)), ((mkRat (241141) 1000000), (mkRat (302447) 500000)), ((mkRat (1471) 12500), (mkRat (255171) 500000)), ((mkRat (240311) 1000000), (mkRat (155777) 250000)), ((mkRat (5567) 15625), (mkRat (795513) 1000000)), ((mkRat (31709) 40000), 1), ((mkRat (798341) 1000000), (mkRat (440061) 500000)), ((mkRat (113103) 200000), (mkRat (880129) 1000000)), ((mkRat (918219) 1000000), 1), ((mkRat (488837) 1000000), (mkRat (430069) 500000)), ((mkRat (23381) 62500), (mkRat (741337) 1000000))]⟩⟩

def bittt_node_rpmpmmpppmmmmppStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-2402808681) 10000000000)),
    .box (0, 3, 9) true ((mkRat (-4279196157) 20000000000)),
    .box (0, 4, 5) false ((mkRat (-3962990959) 100000000000)),
    .box (0, 4, 6) false ((mkRat (14760257123) 200000000000)),
    .box (0, 4, 9) false ((mkRat (-39223275773) 200000000000)),
    .box (1, 2, 9) true ((mkRat (12580144839) 500000000000)),
    .box (1, 5, 7) true ((mkRat (-6095597579) 100000000000)),
    .box (1, 5, 8) true ((mkRat (-91204952949) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (4149489039) 500000000000)),
    .box (2, 5, 7) false ((mkRat (29259476163) 500000000000)),
    .box (2, 6, 7) false ((mkRat (2250194721) 500000000000)),
    .box (3, 4, 5) true ((mkRat (1951640961) 200000000000)),
    .box (3, 5, 8) false ((mkRat (-145166736583) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-1610060189) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-152463973759) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-35329970963) 1000000000000)),
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (2139041463) 3125000000)),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 0, 7, 8, 9⟩ ((6, 8, 9), false)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (499151) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (120365771291) 1000000000000))),
    (.floor (0, 1, 6) false, ((mkRat (119951475961) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (7411902963) 8000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 8) true, ((mkRat (30174439337) 40000000000))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (44520442769) 100000000000))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (445583) 500000))),
    (.cap (0, 1, 7) false .box, ((mkRat (445583) 500000))),
    (.cap (0, 1, 8) false .box, ((mkRat (392170520207) 500000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (3318256601) 20000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (445583) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989112955719) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (31896331231) 40000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (188198719877) 200000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (784321111321) 1000000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (51319028079) 62500000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (775781) 1000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (84833273049) 100000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (8486582361) 12500000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (694835234679) 1000000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (169519983453) 250000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (2139041463) 3125000000)))], #[⟨.relation (.fan (0, 1, 8) 6), [27, 3, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (305951) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [55, 38, 17], ⟨areaIndex (0, 3, 9), false, ((mkRat (611409) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [6, 15, 7, 13, 66], ⟨areaIndex (0, 4, 5), true, ((mkRat (183363) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [8, 15, 7, 17, 66], ⟨areaIndex (0, 5, 7), true, ((mkRat (29927) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [19, 28, 21, 24, 60], ⟨areaIndex (1, 4, 7), true, ((mkRat (53333) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [22, 26, 20, 28, 59], ⟨areaIndex (1, 6, 8), true, ((mkRat (11793) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [37, 10, 39, 8, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (96163) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 9⟩), [34, 21, 71, 19, 62], ⟨areaIndex (1, 3, 9), true, ((mkRat (263) 2000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [32, 67, 40, 6, 61], ⟨areaIndex (0, 4, 6), true, ((mkRat (38007) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [37, 11, 44, 8, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (38119) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [37, 69, 44, 21, 62], ⟨areaIndex (1, 7, 8), true, ((mkRat (26791) 250000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 7 8), [37, 2, 75, 7, 22, 68, 59], ⟨areaIndex (0, 5, 8), true, ((mkRat (33591) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [33, 17, 39, 11, 34, 74, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (20449) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [31, 16, 40, 9, 32, 76, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (138461) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [46, 0, 74, 20, 16, 21, 60], ⟨areaIndex (0, 6, 7), true, ((mkRat (36879) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [79, 72, 47, 0, 17, 20, 59], ⟨areaIndex (0, 6, 9), true, ((mkRat (95991) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [19, 5, 6, 18, 1, 29, 49], ⟨areaIndex (2, 4, 5), true, ((mkRat (135507) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [74, 34, 48, 6, 17, 33, 62], ⟨areaIndex (0, 8, 9), true, ((mkRat (45439) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 48, 22, 17, 65, 71, 56], ⟨areaIndex (1, 7, 9), true, ((mkRat (149187) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 48, 33, 17, 12, 71, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (36913) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 7)), [21, 55, 0], ⟨areaIndex (0, 1, 7), true, ((mkRat (197871) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [34, 6, 66], ⟨areaIndex (0, 4, 9), true, ((mkRat (204039) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [78, 7, 14], ⟨areaIndex (0, 3, 6), true, ((mkRat (324461) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [71, 55, 17], ⟨areaIndex (0, 3, 9), false, ((mkRat (304123) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [42, 73, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (84507) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 78, 40], ⟨areaIndex (3, 4, 5), true, ((mkRat (324461) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 71, 84], ⟨areaIndex (3, 4, 7), true, ((mkRat (67363) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 39, 77], ⟨areaIndex (3, 4, 8), true, ((mkRat (57649) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [71, 36, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (282163) 1000000))⟩⟩,
    ⟨.relation (.quad (0, 2, 3, 9) [5] false), [52], ⟨areaIndex (0, 3, 9), true, ((mkRat (283087) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [50, 26, 79, 3, 89, 24, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (11857) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 7, 9, true⟩, [51, 70, 16, 3, 17, 83, 48], ⟨areaIndex (6, 7, 9), true, ((mkRat (49831) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [53, 81, 67, 5, 94, 30, 34], ⟨areaIndex (3, 5, 9), true, ((mkRat (121903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [54, 90, 67, 7, 8, 91], ⟨areaIndex (3, 5, 7), true, ((mkRat (129661) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [54, 32, 73, 87, 74, 37, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (3081) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 1, true⟩, [55, 98, 68, 7, 0, 85], ⟨areaIndex (0, 1, 5), true, ((mkRat (121087) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [55, 71, 17, 94, 89, 92, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (3633) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [55, 71, 17, 94, 16, 35, 99], ⟨areaIndex (6, 8, 9), true, ((mkRat (116677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [56, 39, 82, 94, 8, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (96567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [88, 97, 15, 7, 6, 86], ⟨areaIndex (0, 4, 5), true, ((mkRat (204053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [88, 97, 15, 7, 54, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (336213) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 7, true⟩, [88, 97, 15, 7, 79, 93, 96], ⟨areaIndex (5, 6, 7), true, ((mkRat (34289) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [88, 97, 15, 7, 16, 35, 102], ⟨areaIndex (5, 6, 8), true, ((mkRat (125059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [57, 95, 16, 73, 15, 41, 45], ⟨areaIndex (5, 6, 9), true, ((mkRat (57527) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [58, 43, 80, 73, 74, 44, 48], ⟨areaIndex (6, 7, 8), true, ((mkRat (12467) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [105, 40, 78, 32, 0, 1, 100], ⟨areaIndex (0, 1, 6), true, ((mkRat (153057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [105, 40, 78, 32, 6, 104], ⟨areaIndex (0, 4, 6), true, ((mkRat (156359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [64, 107, 95, 40, 6, 7, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (335137) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [55, 103, 17], ⟨areaIndex (0, 3, 9), false, ((mkRat (303921) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [97, 7, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (307903) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [95, 111, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (367929) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 103, 84], ⟨areaIndex (3, 4, 7), true, ((mkRat (337219) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 39, 101], ⟨areaIndex (3, 4, 8), true, ((mkRat (8283) 25000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [39, 36, 102], ⟨areaIndex (3, 6, 8), true, ((mkRat (302677) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [40, 95, 107], ⟨areaIndex (4, 5, 8), true, ((mkRat (336629) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [40, 43, 108], ⟨areaIndex (4, 5, 9), true, ((mkRat (150527) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [6, 15, 7, 86, 113], ⟨areaIndex (0, 4, 5), true, ((mkRat (51047) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [8, 15, 7, 17, 113], ⟨areaIndex (0, 5, 7), true, ((mkRat (120411) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [9, 15, 7, 82, 113], ⟨areaIndex (0, 5, 8), true, ((mkRat (71613) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [19, 75, 21, 24, 60], ⟨areaIndex (1, 4, 7), true, ((mkRat (4453) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [37, 114, 39, 8, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (99019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [32, 121, 40, 6, 105], ⟨areaIndex (0, 4, 6), true, ((mkRat (78189) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [37, 124, 44, 21, 62], ⟨areaIndex (1, 7, 8), true, ((mkRat (26947) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [90, 16, 40, 9, 32, 123, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (72451) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [109, 0, 74, 20, 16, 21, 60], ⟨areaIndex (0, 6, 7), true, ((mkRat (3787) 25000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [74, 34, 48, 6, 17, 117, 62], ⟨areaIndex (0, 8, 9), true, ((mkRat (94379) 500000))⟩⟩,
    ⟨.relation (.six 4 6 1 3 7 8), [21, 95, 37, 23, 127, 32, 60], ⟨areaIndex (4, 6, 7), true, ((mkRat (11901) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 48, 117, 17, 115, 125, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (163027) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [26, 110, 129], ⟨areaIndex (0, 1, 7), true, ((mkRat (397537) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [116, 6, 55], ⟨areaIndex (0, 4, 7), true, ((mkRat (233149) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [34, 6, 113], ⟨areaIndex (0, 4, 9), true, ((mkRat (82329) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [125, 55, 17], ⟨areaIndex (0, 3, 9), false, ((mkRat (60539) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [95, 126, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (91987) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 128, 40], ⟨areaIndex (3, 4, 5), true, ((mkRat (165451) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 125, 132], ⟨areaIndex (3, 4, 7), true, ((mkRat (177523) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [40, 131, 106], ⟨areaIndex (4, 5, 7), true, ((mkRat (174583) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [50, 26, 129, 110, 137, 24, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (30423) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [53, 81, 121, 5, 114, 30, 34], ⟨areaIndex (3, 5, 9), true, ((mkRat (125677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [54, 138, 121, 7, 8, 139], ⟨areaIndex (3, 5, 7), true, ((mkRat (66389) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [54, 138, 121, 7, 74, 37, 44], ⟨areaIndex (5, 7, 8), true, ((mkRat (112897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 1, true⟩, [55, 143, 122, 7, 0, 133], ⟨areaIndex (0, 1, 5), true, ((mkRat (121737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [55, 143, 122, 7, 50, 59], ⟨areaIndex (1, 5, 7), false, ((mkRat (48113) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [55, 125, 17, 114, 137, 117, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (19367) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [55, 125, 17, 114, 16, 118, 109], ⟨areaIndex (6, 8, 9), true, ((mkRat (24011) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [136, 142, 15, 7, 6, 135], ⟨areaIndex (0, 4, 5), true, ((mkRat (205563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [136, 142, 15, 7, 8, 17], ⟨areaIndex (0, 5, 7), true, ((mkRat (60449) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [136, 142, 15, 7, 9, 130], ⟨areaIndex (0, 5, 8), true, ((mkRat (144881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [136, 142, 15, 7, 54, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (167733) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [136, 142, 15, 7, 16, 118, 148], ⟨areaIndex (5, 6, 8), true, ((mkRat (64683) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [57, 141, 16, 126, 150, 140, 144], ⟨areaIndex (5, 6, 7), true, ((mkRat (142153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [57, 141, 16, 126, 15, 120, 45], ⟨areaIndex (5, 6, 9), true, ((mkRat (117669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [146, 154, 26, 25, 24, 119, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (1913) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [152, 40, 128, 32, 0, 1, 145], ⟨areaIndex (0, 1, 6), true, ((mkRat (153281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [152, 40, 128, 32, 6, 149], ⟨areaIndex (0, 4, 6), true, ((mkRat (156917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [63, 45, 39, 142, 112, 14, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (126209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [64, 153, 156, 40, 6, 7, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (170191) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [142, 7, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (311677) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [156, 158, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (372349) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 39, 147], ⟨areaIndex (3, 4, 8), true, ((mkRat (42617) 125000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [39, 36, 148], ⟨areaIndex (3, 6, 8), true, ((mkRat (61211) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [40, 156, 153], ⟨areaIndex (4, 5, 8), true, ((mkRat (172399) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [40, 43, 155], ⟨areaIndex (4, 5, 9), true, ((mkRat (303669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [19, 127, 21, 24, 60], ⟨areaIndex (1, 4, 7), true, ((mkRat (11153) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [37, 161, 39, 8, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (1553) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [37, 134, 44, 8, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (155299) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [37, 167, 44, 21, 62], ⟨areaIndex (1, 7, 8), true, ((mkRat (21563) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [138, 16, 40, 9, 32, 151, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (72931) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [109, 0, 169, 20, 16, 21, 60], ⟨areaIndex (0, 6, 7), true, ((mkRat (151789) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [169, 34, 48, 6, 17, 163, 62], ⟨areaIndex (0, 8, 9), true, ((mkRat (190423) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 1 3 7 8), [21, 156, 37, 23, 170, 32, 60], ⟨areaIndex (4, 6, 7), true, ((mkRat (122173) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 48, 163, 17, 162, 168, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (16459) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [26, 157, 172], ⟨areaIndex (0, 1, 7), true, ((mkRat (39807) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [139, 6, 55], ⟨areaIndex (0, 4, 7), true, ((mkRat (3873) 8000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [34, 6, 136], ⟨areaIndex (0, 4, 9), true, ((mkRat (414097) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [168, 55, 17], ⟨areaIndex (0, 3, 9), false, ((mkRat (605017) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 171, 40], ⟨areaIndex (3, 4, 5), true, ((mkRat (165931) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 168, 175], ⟨areaIndex (3, 4, 7), true, ((mkRat (178491) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [40, 174, 154], ⟨areaIndex (4, 5, 7), true, ((mkRat (178663) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [53, 81, 149, 5, 161, 30, 34], ⟨areaIndex (3, 5, 9), true, ((mkRat (126251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [54, 180, 149, 7, 8, 181], ⟨areaIndex (3, 5, 7), true, ((mkRat (266411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [54, 180, 149, 7, 169, 37, 44], ⟨areaIndex (5, 7, 8), true, ((mkRat (56951) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 1, true⟩, [55, 184, 150, 7, 0, 176], ⟨areaIndex (0, 1, 5), true, ((mkRat (15263) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [55, 184, 150, 7, 50, 59], ⟨areaIndex (1, 5, 7), false, ((mkRat (384869) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [55, 184, 150, 7, 56, 37], ⟨areaIndex (3, 5, 8), false, ((mkRat (338867) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [55, 168, 17, 161, 162, 163, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (31347) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [55, 168, 17, 161, 16, 164, 109], ⟨areaIndex (6, 8, 9), true, ((mkRat (753) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [179, 183, 15, 7, 6, 178], ⟨areaIndex (0, 4, 5), true, ((mkRat (206067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [179, 183, 15, 7, 8, 17], ⟨areaIndex (0, 5, 7), true, ((mkRat (120973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [179, 183, 15, 7, 9, 173], ⟨areaIndex (0, 5, 8), true, ((mkRat (145227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [179, 183, 15, 7, 54, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (41921) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [179, 183, 15, 7, 16, 164, 190], ⟨areaIndex (5, 6, 8), true, ((mkRat (129973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [57, 156, 16, 158, 192, 182, 185], ⟨areaIndex (5, 6, 7), true, ((mkRat (143869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [57, 156, 16, 158, 15, 166, 45], ⟨areaIndex (5, 6, 9), true, ((mkRat (117979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [57, 156, 16, 158, 17, 175, 48], ⟨areaIndex (6, 7, 9), true, ((mkRat (6343) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [58, 43, 159, 158, 169, 44, 48], ⟨areaIndex (6, 7, 8), true, ((mkRat (12507) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [187, 196, 26, 25, 24, 165, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (61711) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [194, 40, 171, 32, 0, 1, 186], ⟨areaIndex (0, 1, 6), true, ((mkRat (153349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [194, 40, 171, 32, 6, 191], ⟨areaIndex (0, 4, 6), true, ((mkRat (19629) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [188, 45, 39, 183, 160, 14, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (63473) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [64, 195, 200, 40, 6, 7, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (341121) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [183, 7, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (312251) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [200, 202, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (186727) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 39, 189], ⟨areaIndex (3, 4, 8), true, ((mkRat (68547) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [39, 36, 190], ⟨areaIndex (3, 6, 8), true, ((mkRat (3831) 12500))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [40, 200, 195], ⟨areaIndex (4, 5, 8), true, ((mkRat (69279) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [40, 43, 197], ⟨areaIndex (4, 5, 9), true, ((mkRat (303979) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [19, 170, 21, 24, 60], ⟨areaIndex (1, 4, 7), true, ((mkRat (111539) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [37, 205, 39, 8, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (99449) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [37, 177, 44, 8, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (31537) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [37, 211, 44, 21, 62], ⟨areaIndex (1, 7, 8), true, ((mkRat (107817) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [180, 16, 40, 9, 32, 193, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (146017) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [199, 0, 213, 20, 16, 21, 60], ⟨areaIndex (0, 6, 7), true, ((mkRat (152239) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [213, 34, 48, 6, 17, 207, 62], ⟨areaIndex (0, 8, 9), true, ((mkRat (23873) 125000))⟩⟩,
    ⟨.relation (.six 4 6 1 3 7 8), [21, 200, 37, 23, 214, 32, 60], ⟨areaIndex (4, 6, 7), true, ((mkRat (122983) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 48, 207, 17, 206, 212, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (164907) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [26, 201, 216], ⟨areaIndex (0, 1, 7), true, ((mkRat (99647) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [181, 6, 55], ⟨areaIndex (0, 4, 7), true, ((mkRat (486061) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [34, 6, 179], ⟨areaIndex (0, 4, 9), true, ((mkRat (41447) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [212, 55, 17], ⟨areaIndex (0, 3, 9), false, ((mkRat (3781) 6250))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 215, 40], ⟨areaIndex (3, 4, 5), true, ((mkRat (332017) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 212, 219], ⟨areaIndex (3, 4, 7), true, ((mkRat (89339) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [212, 36, 198], ⟨areaIndex (3, 6, 7), true, ((mkRat (293937) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [40, 218, 196], ⟨areaIndex (4, 5, 7), true, ((mkRat (89963) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [53, 81, 191, 5, 205, 30, 34], ⟨areaIndex (3, 5, 9), true, ((mkRat (63169) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [54, 224, 191, 7, 8, 225], ⟨areaIndex (3, 5, 7), true, ((mkRat (53311) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [54, 224, 191, 7, 213, 37, 44], ⟨areaIndex (5, 7, 8), true, ((mkRat (14339) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 1, true⟩, [55, 229, 192, 7, 0, 220], ⟨areaIndex (0, 1, 5), true, ((mkRat (122211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [55, 229, 192, 7, 50, 59], ⟨areaIndex (1, 5, 7), false, ((mkRat (769727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [55, 229, 192, 7, 56, 37], ⟨areaIndex (3, 5, 8), false, ((mkRat (338823) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [55, 212, 17, 205, 206, 207, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (78551) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [55, 212, 17, 205, 16, 208, 199], ⟨areaIndex (6, 8, 9), true, ((mkRat (6033) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [223, 228, 15, 7, 6, 222], ⟨areaIndex (0, 4, 5), true, ((mkRat (3221) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [223, 228, 15, 7, 8, 17], ⟨areaIndex (0, 5, 7), true, ((mkRat (15123) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [223, 228, 15, 7, 9, 217], ⟨areaIndex (0, 5, 8), true, ((mkRat (145327) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [223, 228, 15, 7, 54, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (335353) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [223, 228, 15, 7, 16, 208, 235], ⟨areaIndex (5, 6, 8), true, ((mkRat (13007) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [57, 200, 16, 202, 237, 227, 230], ⟨areaIndex (5, 6, 7), true, ((mkRat (72383) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [57, 200, 16, 202, 15, 210, 45], ⟨areaIndex (5, 6, 9), true, ((mkRat (1844) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [58, 43, 203, 202, 213, 44, 48], ⟨areaIndex (6, 7, 8), true, ((mkRat (50163) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 1, 8, true⟩, [59, 226, 26, 20, 22, 214], ⟨areaIndex (1, 6, 8), true, ((mkRat (96121) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [232, 241, 26, 25, 24, 209, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (24723) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [239, 40, 215, 32, 0, 1, 231], ⟨areaIndex (0, 1, 6), true, ((mkRat (153367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [239, 40, 215, 32, 6, 236], ⟨areaIndex (0, 4, 6), true, ((mkRat (3141) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [233, 45, 39, 228, 204, 14, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (31763) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [64, 240, 245, 40, 6, 7, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (341239) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [228, 7, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (156169) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [245, 247, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (74733) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 39, 234], ⟨areaIndex (3, 4, 8), true, ((mkRat (171551) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [39, 36, 235], ⟨areaIndex (3, 6, 8), true, ((mkRat (15333) 50000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [40, 245, 240], ⟨areaIndex (4, 5, 8), true, ((mkRat (69337) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [40, 43, 242], ⟨areaIndex (4, 5, 9), true, ((mkRat (19001) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [37, 250, 39, 8, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (49729) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [37, 221, 44, 8, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (19743) 125000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [224, 16, 40, 9, 32, 238, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (2282) 15625))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [243, 0, 257, 20, 16, 21, 60], ⟨areaIndex (0, 6, 7), true, ((mkRat (76213) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [257, 34, 48, 6, 17, 252, 62], ⟨areaIndex (0, 8, 9), true, ((mkRat (191067) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 1 3 7 8), [21, 245, 37, 23, 214, 32, 60], ⟨areaIndex (4, 6, 7), true, ((mkRat (123141) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 48, 252, 17, 251, 256, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (16497) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [26, 246, 259], ⟨areaIndex (0, 1, 7), true, ((mkRat (398793) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [225, 6, 55], ⟨areaIndex (0, 4, 7), true, ((mkRat (97287) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [34, 6, 223], ⟨areaIndex (0, 4, 9), true, ((mkRat (414527) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [256, 55, 17], ⟨areaIndex (0, 3, 9), false, ((mkRat (604951) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 258, 40], ⟨areaIndex (3, 4, 5), true, ((mkRat (20753) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 256, 262], ⟨areaIndex (3, 4, 7), true, ((mkRat (89357) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [40, 261, 241], ⟨areaIndex (4, 5, 7), true, ((mkRat (360907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [53, 81, 236, 5, 250, 30, 34], ⟨areaIndex (3, 5, 9), true, ((mkRat (126351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [54, 267, 236, 7, 8, 268], ⟨areaIndex (3, 5, 7), true, ((mkRat (33323) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [54, 267, 236, 7, 257, 37, 44], ⟨areaIndex (5, 7, 8), true, ((mkRat (114801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 1, true⟩, [55, 271, 237, 7, 0, 263], ⟨areaIndex (0, 1, 5), true, ((mkRat (61121) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [55, 271, 237, 7, 50, 59], ⟨areaIndex (1, 5, 7), false, ((mkRat (30789) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [55, 271, 237, 7, 56, 37], ⟨areaIndex (3, 5, 8), false, ((mkRat (677633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [55, 256, 17, 250, 251, 252, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (6287) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [55, 256, 17, 250, 16, 253, 243], ⟨areaIndex (6, 8, 9), true, ((mkRat (30197) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [266, 270, 15, 7, 6, 265], ⟨areaIndex (0, 4, 5), true, ((mkRat (51539) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [266, 270, 15, 7, 8, 17], ⟨areaIndex (0, 5, 7), true, ((mkRat (60493) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [266, 270, 15, 7, 9, 260], ⟨areaIndex (0, 5, 8), true, ((mkRat (72671) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [266, 270, 15, 7, 54, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (670701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [266, 270, 15, 7, 16, 253, 277], ⟨areaIndex (5, 6, 8), true, ((mkRat (65059) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [57, 245, 16, 247, 279, 269, 272], ⟨areaIndex (5, 6, 7), true, ((mkRat (144957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [57, 245, 16, 247, 15, 255, 45], ⟨areaIndex (5, 6, 9), true, ((mkRat (5901) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [58, 43, 248, 247, 257, 44, 48], ⟨areaIndex (6, 7, 8), true, ((mkRat (20071) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [274, 283, 26, 25, 24, 254, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (2473) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [281, 40, 258, 32, 0, 1, 273], ⟨areaIndex (0, 1, 6), true, ((mkRat (153371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [281, 40, 258, 32, 6, 278], ⟨areaIndex (0, 4, 6), true, ((mkRat (157053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [275, 45, 39, 270, 249, 14, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (31767) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [64, 282, 286, 40, 6, 7, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (170649) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [244, 287, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (85623) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [270, 7, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (312351) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [286, 288, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (373703) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 39, 276], ⟨areaIndex (3, 4, 8), true, ((mkRat (13727) 40000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [39, 36, 277], ⟨areaIndex (3, 6, 8), true, ((mkRat (76697) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [40, 286, 282], ⟨areaIndex (4, 5, 8), true, ((mkRat (21673) 62500))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [40, 43, 284], ⟨areaIndex (4, 5, 9), true, ((mkRat (15201) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [37, 292, 39, 8, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (99459) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [37, 264, 44, 8, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (78997) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [267, 16, 40, 9, 32, 280, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (146053) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [299, 34, 48, 6, 17, 294, 62], ⟨areaIndex (0, 8, 9), true, ((mkRat (47771) 250000))⟩⟩,
    ⟨.relation (.six 4 6 1 3 7 8), [21, 286, 37, 23, 214, 32, 60], ⟨areaIndex (4, 6, 7), true, ((mkRat (123169) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 48, 22, 17, 291, 298, 56], ⟨areaIndex (1, 7, 9), true, ((mkRat (154121) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 48, 294, 17, 293, 298, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (164981) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [268, 6, 55], ⟨areaIndex (0, 4, 7), true, ((mkRat (486507) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [34, 6, 266], ⟨areaIndex (0, 4, 9), true, ((mkRat (51817) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [298, 55, 17], ⟨areaIndex (0, 3, 9), false, ((mkRat (12099) 20000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 300, 40], ⟨areaIndex (3, 4, 5), true, ((mkRat (332053) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 298, 304], ⟨areaIndex (3, 4, 7), true, ((mkRat (1117) 3125))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [40, 302, 283], ⟨areaIndex (4, 5, 7), true, ((mkRat (180563) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [53, 81, 278, 5, 292, 30, 34], ⟨areaIndex (3, 5, 9), true, ((mkRat (126353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [54, 308, 278, 7, 8, 309], ⟨areaIndex (3, 5, 7), true, ((mkRat (266589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [54, 308, 278, 7, 299, 37, 44], ⟨areaIndex (5, 7, 8), true, ((mkRat (57409) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [55, 312, 279, 7, 56, 37], ⟨areaIndex (3, 5, 8), false, ((mkRat (67763) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [55, 298, 17, 292, 16, 295, 285], ⟨areaIndex (6, 8, 9), true, ((mkRat (60407) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [307, 311, 15, 7, 307], ⟨areaIndex (0, 3, 5), false, ((mkRat (385597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [307, 311, 15, 7, 6, 306], ⟨areaIndex (0, 4, 5), true, ((mkRat (206157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [307, 311, 15, 7, 9, 301], ⟨areaIndex (0, 5, 8), true, ((mkRat (2271) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [307, 311, 15, 7, 16, 295, 315], ⟨areaIndex (5, 6, 8), true, ((mkRat (130141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [57, 286, 16, 288, 279, 310, 313], ⟨areaIndex (5, 6, 7), true, ((mkRat (36249) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [57, 286, 16, 288, 15, 297, 45], ⟨areaIndex (5, 6, 9), true, ((mkRat (118021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [57, 286, 16, 288, 17, 304, 48], ⟨areaIndex (6, 7, 9), true, ((mkRat (20307) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [58, 43, 289, 288, 299, 44, 48], ⟨areaIndex (6, 7, 8), true, ((mkRat (100361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [274, 320, 26, 25, 24, 296, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (6183) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [314, 45, 39, 311, 290, 14, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (127077) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [311, 7, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (312353) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [298, 36, 322], ⟨areaIndex (3, 6, 7), true, ((mkRat (146997) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [39, 36, 315], ⟨areaIndex (3, 6, 8), true, ((mkRat (153407) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [40, 324, 319], ⟨areaIndex (4, 5, 8), true, ((mkRat (346801) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [40, 43, 321], ⟨areaIndex (4, 5, 9), true, ((mkRat (304021) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [37, 305, 44, 8, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (39501) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [308, 16, 40, 9, 32, 318, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (73027) 500000))⟩⟩,
    ⟨.relation (.six 4 6 1 3 7 8), [21, 324, 37, 23, 214, 32, 60], ⟨areaIndex (4, 6, 7), true, ((mkRat (61589) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [309, 6, 55], ⟨areaIndex (0, 4, 7), true, ((mkRat (486519) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [34, 6, 307], ⟨areaIndex (0, 4, 9), true, ((mkRat (414537) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 332, 40], ⟨areaIndex (3, 4, 5), true, ((mkRat (166027) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [40, 333, 320], ⟨areaIndex (4, 5, 7), true, ((mkRat (180587) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [54, 336, 317, 7, 331, 37, 44], ⟨areaIndex (5, 7, 8), true, ((mkRat (57411) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [55, 298, 17, 326, 16, 328, 323], ⟨areaIndex (6, 8, 9), true, ((mkRat (6041) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [307, 311, 15, 7, 6, 335], ⟨areaIndex (0, 4, 5), true, ((mkRat (103079) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [307, 311, 15, 7, 16, 328, 339], ⟨areaIndex (5, 6, 8), true, ((mkRat (65073) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [57, 324, 16, 288, 279, 337, 338], ⟨areaIndex (5, 6, 7), true, ((mkRat (36251) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [58, 43, 325, 288, 331, 44, 48], ⟨areaIndex (6, 7, 8), true, ((mkRat (50181) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [274, 342, 26, 25, 24, 329, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (7729) 62500))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [39, 36, 339], ⟨areaIndex (3, 6, 8), true, ((mkRat (15341) 50000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [40, 344, 341], ⟨areaIndex (4, 5, 8), true, ((mkRat (34681) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [37, 334, 44, 8, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (79003) 500000))⟩⟩,
    ⟨.relation (.six 4 6 1 3 7 8), [21, 344, 37, 23, 214, 32, 60], ⟨areaIndex (4, 6, 7), true, ((mkRat (123181) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [40, 348, 342], ⟨areaIndex (4, 5, 7), true, ((mkRat (72237) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [54, 336, 340, 7, 347, 37, 44], ⟨areaIndex (5, 7, 8), true, ((mkRat (114823) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [55, 298, 17, 326, 16, 345, 343], ⟨areaIndex (6, 8, 9), true, ((mkRat (120821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [307, 311, 15, 7, 16, 345, 351], ⟨areaIndex (5, 6, 8), true, ((mkRat (130147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [57, 344, 16, 288, 279, 349, 350], ⟨areaIndex (5, 6, 7), true, ((mkRat (72503) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [274, 353, 26, 25, 24, 346, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (24733) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [39, 36, 351], ⟨areaIndex (3, 6, 8), true, ((mkRat (306821) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [40, 354, 352], ⟨areaIndex (4, 5, 8), true, ((mkRat (86703) 250000))⟩⟩,
    ⟨.relation (.six 4 6 1 3 7 8), [21, 354, 37, 23, 214, 32, 60], ⟨areaIndex (4, 6, 7), true, ((mkRat (61591) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [40, 357, 353], ⟨areaIndex (4, 5, 7), true, ((mkRat (90297) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [307, 311, 15, 7, 16, 355, 351], ⟨areaIndex (5, 6, 8), true, ((mkRat (32537) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [57, 354, 16, 288, 279, 358, 350], ⟨areaIndex (5, 6, 7), true, ((mkRat (145007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [274, 360, 26, 25, 24, 356, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (61833) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [64, 359, 361, 40, 6, 7, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (170667) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 37 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 21 (1, 3, 7) true, [((mkRat (-347) 500), []), (-1, [0]), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 44 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 24 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 327 (3, 6, 7) false, [((mkRat (-146997) 500000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 39 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 40 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 7 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 316 (0, 3, 5) true, [((mkRat (385597) 1000000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 279 (0, 5, 7) true, [((mkRat (-60493) 500000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 16 (0, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 26 (1, 6, 7) true, [((mkRat (-93) 1000), []), (-1, [0, 6]), (1, [0, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 362 (0, 3, 6) true, [((mkRat (-170667) 500000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 303 (1, 7, 9) false, [((mkRat (-154121) 1000000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 330 (4, 5, 9) true, [((mkRat (-304021) 1000000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (0, 2, 3, 9) [5] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.relation (.quad (2, 3, 4, 5) [6] false), [((mkRat (551) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 3]), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩],
    [⟨0, 1, true, ((mkRat (49953) 100000))⟩,
    ⟨0, 2, true, ((mkRat (104357) 1000000))⟩,
    ⟨1, 3, true, ((mkRat (104357) 1000000))⟩,
    ⟨2, 10, false, ((mkRat (880119) 1000000))⟩,
    ⟨3, 2, false, ((mkRat (93061) 500000))⟩,
    ⟨3, 8, true, ((mkRat (792891) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (798357) 1000000))⟩,
    ⟨4, 10, true, ((mkRat (8837) 15625))⟩,
    ⟨5, 0, false, ((mkRat (11139) 12500))⟩,
    ⟨6, 6, false, ((mkRat (621027) 1000000))⟩,
    ⟨7, 12, false, ((mkRat (43003) 50000))⟩,
    ⟨8, 6, true, ((mkRat (120731) 500000))⟩,
    ⟨9, 5, true, ((mkRat (29541) 250000))⟩,
    ⟨10, 5, false, ((mkRat (249091) 500000))⟩,
    ⟨11, 4, true, ((mkRat (243917) 1000000))⟩,
    ⟨12, 7, true, ((mkRat (178791) 500000))⟩,
    ⟨13, 7, false, ((mkRat (159093) 200000))⟩,
    ⟨14, 7, true, ((mkRat (91633) 250000))⟩,
    ⟨15, 13, false, ((mkRat (731623) 1000000))⟩,
    ⟨16, 12, true, ((mkRat (491589) 1000000))⟩,
    ⟨17, 0, true, ((mkRat (49953) 100000))⟩,
    ⟨17, 1, false, ((mkRat (11139) 12500))⟩,
    ⟨18, 3, false, ((mkRat (98711) 250000))⟩,
    ⟨19, 13, true, ((mkRat (187319) 500000))⟩,
    ⟨20, 4, false, ((mkRat (604467) 1000000))⟩,
    ⟨21, 11, true, ((mkRat (918239) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (62459) 125000))⟩,
    ⟨3, 8, true, ((mkRat (79309) 100000))⟩,
    ⟨7, 12, false, ((mkRat (214997) 250000))⟩,
    ⟨8, 6, true, ((mkRat (60547) 250000))⟩,
    ⟨9, 5, true, ((mkRat (59227) 500000))⟩,
    ⟨10, 5, false, ((mkRat (249051) 500000))⟩,
    ⟨11, 4, true, ((mkRat (48841) 200000))⟩,
    ⟨14, 7, true, ((mkRat (22913) 62500))⟩,
    ⟨15, 13, false, ((mkRat (731593) 1000000))⟩,
    ⟨16, 12, true, ((mkRat (491809) 1000000))⟩,
    ⟨17, 0, true, ((mkRat (62459) 125000))⟩,
    ⟨19, 13, true, ((mkRat (374679) 1000000))⟩,
    ⟨20, 4, false, ((mkRat (604239) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (198291) 250000))⟩,
    ⟨8, 6, true, ((mkRat (2423) 10000))⟩,
    ⟨9, 5, true, ((mkRat (29621) 250000))⟩,
    ⟨10, 5, false, ((mkRat (24903) 50000))⟩,
    ⟨11, 4, true, ((mkRat (122121) 500000))⟩,
    ⟨14, 7, true, ((mkRat (366619) 1000000))⟩,
    ⟨16, 12, true, ((mkRat (491833) 1000000))⟩,
    ⟨20, 4, false, ((mkRat (75527) 125000))⟩],
    [((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (122121) 500000), (mkRat (75527) 125000)), ((mkRat (29621) 250000), (mkRat (24903) 50000)), ((mkRat (2423) 10000), (mkRat (621027) 1000000)), ((mkRat (366619) 1000000), (mkRat (159093) 200000)), ((mkRat (198291) 250000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (491833) 1000000), (mkRat (214997) 250000)), ((mkRat (374679) 1000000), (mkRat (731593) 1000000))]⟩⟩

def bittt_node_rpmpmmpppmmmmppStage0Input : Box := [((mkRat (428911) 1000000), (mkRat (450133) 500000)), ((mkRat (428911) 1000000), (mkRat (450133) 500000)), ((mkRat (51647) 500000), (mkRat (16381) 62500)), ((mkRat (51647) 500000), (mkRat (197781) 500000)), ((mkRat (229341) 1000000), (mkRat (133379) 200000)), ((mkRat (116681) 1000000), (mkRat (567623) 1000000)), ((mkRat (112827) 500000), (mkRat (624247) 1000000)), ((mkRat (34907) 100000), (mkRat (220079) 250000)), ((mkRat (710887) 1000000), 1), ((mkRat (191857) 250000), (mkRat (220079) 250000)), ((mkRat (50317) 100000), (mkRat (880317) 1000000)), ((mkRat (177423) 200000), 1), ((mkRat (479259) 1000000), (mkRat (862001) 1000000)), ((mkRat (360183) 1000000), (mkRat (77601) 100000))]

def bittt_node_rpmpmmpppmmmmppStage0Facts0 : List SFact := (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))

def bittt_node_rpmpmmpppmmmmppStage0SignData1 : List SignStep := (bittt_node_rpmpmmpppmmmmppStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmmppStage0Facts1 : List SFact := bittt_node_rpmpmmpppmmmmppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmppStage0Facts0
theorem bittt_node_rpmpmmpppmmmmppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts0 bittt_node_rpmpmmpppmmmmppStage0SignData1 = some bittt_node_rpmpmmpppmmmmppStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppStage0SignData2 : List SignStep := (bittt_node_rpmpmmpppmmmmppStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmmppStage0Facts2 : List SFact := bittt_node_rpmpmmpppmmmmppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmppStage0Facts1
theorem bittt_node_rpmpmmpppmmmmppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts1 bittt_node_rpmpmmpppmmmmppStage0SignData2 = some bittt_node_rpmpmmpppmmmmppStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppStage0SignData3 : List SignStep := (bittt_node_rpmpmmpppmmmmppStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmmppStage0Facts3 : List SFact := bittt_node_rpmpmmpppmmmmppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmppStage0Facts2
theorem bittt_node_rpmpmmpppmmmmppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts2 bittt_node_rpmpmmpppmmmmppStage0SignData3 = some bittt_node_rpmpmmpppmmmmppStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppStage0SignData4 : List SignStep := (bittt_node_rpmpmmpppmmmmppStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmmppStage0Facts4 : List SFact := bittt_node_rpmpmmpppmmmmppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmppStage0Facts3
theorem bittt_node_rpmpmmpppmmmmppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts3 bittt_node_rpmpmmpppmmmmppStage0SignData4 = some bittt_node_rpmpmmpppmmmmppStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppStage0SignData5 : List SignStep := (bittt_node_rpmpmmpppmmmmppStage0.signs.drop 32).take 7
def bittt_node_rpmpmmpppmmmmppStage0Facts5 : List SFact := bittt_node_rpmpmmpppmmmmppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmppStage0Facts4
theorem bittt_node_rpmpmmpppmmmmppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts4 bittt_node_rpmpmmpppmmmmppStage0SignData5 = some bittt_node_rpmpmmpppmmmmppStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts0 bittt_node_rpmpmmpppmmmmppStage0.signs = some bittt_node_rpmpmmpppmmmmppStage0Facts5 := by
  let chunks := bittt_node_rpmpmmpppmmmmppStage0SignData1 ++ (bittt_node_rpmpmmpppmmmmppStage0SignData2 ++ (bittt_node_rpmpmmpppmmmmppStage0SignData3 ++ (bittt_node_rpmpmmpppmmmmppStage0SignData4 ++ (bittt_node_rpmpmmpppmmmmppStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmmppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts0 steps = some bittt_node_rpmpmmpppmmmmppStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmmppStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmppStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmppStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmppStage0Signs4_checked (bittt_node_rpmpmmpppmmmmppStage0Signs5_checked)))))

theorem bittt_node_rpmpmmpppmmmmppStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Seeds6_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Seeds7_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Seeds8_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppStage0.area.seeds (64,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Seeds_checked : bittt_node_rpmpmmpppmmmmppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmppStage0Seeds0_checked, bittt_node_rpmpmmpppmmmmppStage0Seeds1_checked, bittt_node_rpmpmmpppmmmmppStage0Seeds2_checked, bittt_node_rpmpmmpppmmmmppStage0Seeds3_checked, bittt_node_rpmpmmpppmmmmppStage0Seeds4_checked, bittt_node_rpmpmmpppmmmmppStage0Seeds5_checked, bittt_node_rpmpmmpppmmmmppStage0Seeds6_checked, bittt_node_rpmpmmpppmmmmppStage0Seeds7_checked, bittt_node_rpmpmmpppmmmmppStage0Seeds8_checked]

def bittt_node_rpmpmmpppmmmmppStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (428911) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (98366877651) 1000000000000))⟩,
    ⟨16, true, ((mkRat (48392741397) 500000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (28010149439) 31250000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (45333430301) 125000000000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (450133) 500000))⟩,
    ⟨17, false, ((mkRat (450133) 500000))⟩,
    ⟨18, false, ((mkRat (396259732161) 500000000000))⟩,
    ⟨24, false, ((mkRat (450133) 500000))⟩,
    ⟨34, false, ((mkRat (247332587391) 250000000000))⟩,
    ⟨37, false, ((mkRat (403442819111) 500000000000))⟩,
    ⟨38, false, ((mkRat (47401277901) 50000000000))⟩,
    ⟨48, false, ((mkRat (78868334319) 100000000000))⟩,
    ⟨49, false, ((mkRat (412398128599) 500000000000))⟩,
    ⟨137, false, ((mkRat (388511) 500000))⟩,
    ⟨138, false, ((mkRat (857735180589) 1000000000000))⟩,
    ⟨345, false, ((mkRat (349533430863) 500000000000))⟩,
    ⟨347, false, ((mkRat (174190072383) 250000000000))⟩,
    ⟨358, false, ((mkRat (689452352933) 1000000000000))⟩,
    ⟨458, false, ((mkRat (686359179337) 1000000000000))⟩,
    ⟨18, true, ((mkRat (56557) 200000))⟩,
    ⟨39, false, ((mkRat (310443) 500000))⟩,
    ⟨45, true, ((mkRat (176047) 1000000))⟩,
    ⟨57, true, ((mkRat (117881) 1000000))⟩,
    ⟨147, true, ((mkRat (105497) 1000000))⟩,
    ⟨168, true, ((mkRat (47097) 500000))⟩,
    ⟨379, true, ((mkRat (95449) 1000000))⟩,
    ⟨46, true, ((mkRat (71331) 500000))⟩,
    ⟨78, true, ((mkRat (70519) 500000))⟩,
    ⟨178, true, ((mkRat (13339) 125000))⟩,
    ⟨58, true, ((mkRat (129831) 1000000))⟩,
    ⟨356, true, ((mkRat (130043) 1000000))⟩,
    ⟨67, true, ((mkRat (137043) 1000000))⟩,
    ⟨245, true, ((mkRat (131021) 1000000))⟩,
    ⟨489, true, ((mkRat (97317) 1000000))⟩,
    ⟨179, true, ((mkRat (138627) 1000000))⟩,
    ⟨479, true, ((mkRat (143387) 1000000))⟩,
    ⟨17, true, ((mkRat (81707) 250000))⟩,
    ⟨49, true, ((mkRat (184219) 500000))⟩,
    ⟨36, true, ((mkRat (316043) 1000000))⟩,
    ⟨39, false, ((mkRat (618437) 1000000))⟩,
    ⟨48, true, ((mkRat (164331) 500000))⟩,
    ⟨345, true, ((mkRat (316043) 1000000))⟩,
    ⟨347, true, ((mkRat (82959) 250000))⟩,
    ⟨348, true, ((mkRat (283317) 1000000))⟩,
    ⟨367, true, ((mkRat (281449) 1000000))⟩,
    ⟨468, true, ((mkRat (3667) 31250))⟩,
    ⟨679, true, ((mkRat (49177) 500000))⟩,
    ⟨359, true, ((mkRat (120069) 1000000))⟩,
    ⟨357, true, ((mkRat (63223) 250000))⟩,
    ⟨678, true, ((mkRat (19503) 200000))⟩,
    ⟨15, true, ((mkRat (10033) 100000))⟩,
    ⟨489, true, ((mkRat (35703) 250000))⟩,
    ⟨689, true, ((mkRat (115999) 1000000))⟩,
    ⟨45, true, ((mkRat (190193) 1000000))⟩,
    ⟨57, true, ((mkRat (29587) 250000))⟩,
    ⟨345, false, ((mkRat (169449) 250000))⟩,
    ⟨567, true, ((mkRat (133399) 1000000))⟩,
    ⟨568, true, ((mkRat (124429) 1000000))⟩,
    ⟨569, true, ((mkRat (28733) 250000))⟩,
    ⟨678, true, ((mkRat (6151) 62500))⟩,
    ⟨16, true, ((mkRat (28019) 200000))⟩,
    ⟨46, true, ((mkRat (3727) 25000))⟩,
    ⟨69, true, ((mkRat (61543) 500000))⟩,
    ⟨17, true, ((mkRat (185069) 500000))⟩,
    ⟨39, true, ((mkRat (306069) 1000000))⟩,
    ⟨48, true, ((mkRat (5616) 15625))⟩,
    ⟨348, true, ((mkRat (82203) 250000))⟩,
    ⟨368, true, ((mkRat (301999) 1000000))⟩,
    ⟨458, true, ((mkRat (334773) 1000000))⟩,
    ⟨459, true, ((mkRat (75233) 250000))⟩,
    ⟨15, true, ((mkRat (10557) 100000))⟩,
    ⟨47, true, ((mkRat (198231) 500000))⟩,
    ⟨147, true, ((mkRat (109957) 1000000))⟩,
    ⟨379, true, ((mkRat (19621) 200000))⟩,
    ⟨78, true, ((mkRat (145549) 1000000))⟩,
    ⟨178, true, ((mkRat (26827) 250000))⟩,
    ⟨58, true, ((mkRat (131181) 1000000))⟩,
    ⟨356, true, ((mkRat (13457) 100000))⟩,
    ⟨67, true, ((mkRat (140241) 1000000))⟩,
    ⟨89, true, ((mkRat (22869) 125000))⟩,
    ⟨467, true, ((mkRat (58331) 500000))⟩,
    ⟨479, true, ((mkRat (78689) 500000))⟩,
    ⟨17, true, ((mkRat (46667) 125000))⟩,
    ⟨47, true, ((mkRat (16851) 40000))⟩,
    ⟨49, true, ((mkRat (370887) 1000000))⟩,
    ⟨36, true, ((mkRat (32057) 100000))⟩,
    ⟨39, false, ((mkRat (615781) 1000000))⟩,
    ⟨345, true, ((mkRat (32057) 100000))⟩,
    ⟨347, true, ((mkRat (348483) 1000000))⟩,
    ⟨457, true, ((mkRat (343061) 1000000))⟩,
    ⟨468, true, ((mkRat (60261) 500000))⟩,
    ⟨359, true, ((mkRat (124009) 1000000))⟩,
    ⟨357, true, ((mkRat (257633) 1000000))⟩,
    ⟨578, true, ((mkRat (110027) 1000000))⟩,
    ⟨15, true, ((mkRat (105939) 1000000))⟩,
    ⟨157, false, ((mkRat (778427) 1000000))⟩,
    ⟨358, false, ((mkRat (68899) 100000))⟩,
    ⟨489, true, ((mkRat (38143) 250000))⟩,
    ⟨689, true, ((mkRat (119143) 1000000))⟩,
    ⟨45, true, ((mkRat (23923) 125000))⟩,
    ⟨57, true, ((mkRat (59429) 500000))⟩,
    ⟨58, true, ((mkRat (33111) 250000))⟩,
    ⟨345, false, ((mkRat (676453) 1000000))⟩,
    ⟨568, true, ((mkRat (2008) 15625))⟩,
    ⟨567, true, ((mkRat (27771) 200000))⟩,
    ⟨569, true, ((mkRat (58759) 500000))⟩,
    ⟨679, true, ((mkRat (100591) 1000000))⟩,
    ⟨678, true, ((mkRat (3957) 40000))⟩,
    ⟨468, true, ((mkRat (24377) 200000))⟩,
    ⟨16, true, ((mkRat (881) 6250))⟩,
    ⟨46, true, ((mkRat (7477) 50000))⟩,
    ⟨69, true, ((mkRat (123717) 1000000))⟩,
    ⟨36, true, ((mkRat (162423) 500000))⟩,
    ⟨39, true, ((mkRat (310009) 1000000))⟩,
    ⟨48, true, ((mkRat (14577) 40000))⟩,
    ⟨348, true, ((mkRat (84643) 250000))⟩,
    ⟨368, true, ((mkRat (305143) 1000000))⟩,
    ⟨458, true, ((mkRat (343397) 1000000))⟩,
    ⟨459, true, ((mkRat (151759) 500000))⟩,
    ⟨147, true, ((mkRat (110151) 1000000))⟩,
    ⟨379, true, ((mkRat (98491) 1000000))⟩,
    ⟨78, true, ((mkRat (148861) 1000000))⟩,
    ⟨178, true, ((mkRat (107333) 1000000))⟩,
    ⟨356, true, ((mkRat (135253) 1000000))⟩,
    ⟨67, true, ((mkRat (70427) 500000))⟩,
    ⟨89, true, ((mkRat (23087) 125000))⟩,
    ⟨467, true, ((mkRat (120339) 1000000))⟩,
    ⟨479, true, ((mkRat (79501) 500000))⟩,
    ⟨17, true, ((mkRat (187407) 500000))⟩,
    ⟨47, true, ((mkRat (218961) 500000))⟩,
    ⟨49, true, ((mkRat (373543) 1000000))⟩,
    ⟨39, false, ((mkRat (123079) 200000))⟩,
    ⟨345, true, ((mkRat (321253) 1000000))⟩,
    ⟨347, true, ((mkRat (350493) 1000000))⟩,
    ⟨367, true, ((mkRat (146041) 500000))⟩,
    ⟨457, true, ((mkRat (176097) 500000))⟩,
    ⟨359, true, ((mkRat (62291) 500000))⟩,
    ⟨357, true, ((mkRat (258301) 1000000))⟩,
    ⟨578, true, ((mkRat (111139) 1000000))⟩,
    ⟨15, true, ((mkRat (5319) 50000))⟩,
    ⟨157, false, ((mkRat (778349) 1000000))⟩,
    ⟨358, false, ((mkRat (688391) 1000000))⟩,
    ⟨489, true, ((mkRat (30887) 200000))⟩,
    ⟨689, true, ((mkRat (119727) 1000000))⟩,
    ⟨45, true, ((mkRat (38381) 200000))⟩,
    ⟨57, true, ((mkRat (118933) 1000000))⟩,
    ⟨58, true, ((mkRat (13279) 100000))⟩,
    ⟨345, false, ((mkRat (21133) 31250))⟩,
    ⟨568, true, ((mkRat (64549) 500000))⟩,
    ⟨567, true, ((mkRat (4399) 31250))⟩,
    ⟨569, true, ((mkRat (117823) 1000000))⟩,
    ⟨678, true, ((mkRat (49649) 500000))⟩,
    ⟨168, true, ((mkRat (95909) 1000000))⟩,
    ⟨468, true, ((mkRat (61459) 500000))⟩,
    ⟨16, true, ((mkRat (28207) 200000))⟩,
    ⟨46, true, ((mkRat (29931) 200000))⟩,
    ⟨69, true, ((mkRat (124321) 1000000))⟩,
    ⟨36, true, ((mkRat (81383) 250000))⟩,
    ⟨39, true, ((mkRat (155291) 500000))⟩,
    ⟨48, true, ((mkRat (365573) 1000000))⟩,
    ⟨348, true, ((mkRat (68087) 200000))⟩,
    ⟨368, true, ((mkRat (305727) 1000000))⟩,
    ⟨458, true, ((mkRat (43127) 125000))⟩,
    ⟨459, true, ((mkRat (303823) 1000000))⟩,
    ⟨147, true, ((mkRat (110159) 1000000))⟩,
    ⟨379, true, ((mkRat (24637) 250000))⟩,
    ⟨78, true, ((mkRat (151083) 1000000))⟩,
    ⟨178, true, ((mkRat (21467) 200000))⟩,
    ⟨356, true, ((mkRat (67687) 500000))⟩,
    ⟨67, true, ((mkRat (70641) 500000))⟩,
    ⟨89, true, ((mkRat (92621) 500000))⟩,
    ⟨467, true, ((mkRat (4847) 40000))⟩,
    ⟨479, true, ((mkRat (79663) 500000))⟩,
    ⟨17, true, ((mkRat (375317) 1000000))⟩,
    ⟨47, true, ((mkRat (109983) 250000))⟩,
    ⟨49, true, ((mkRat (373929) 1000000))⟩,
    ⟨39, false, ((mkRat (307669) 500000))⟩,
    ⟨345, true, ((mkRat (160687) 500000))⟩,
    ⟨347, true, ((mkRat (175437) 500000))⟩,
    ⟨457, true, ((mkRat (354943) 1000000))⟩,
    ⟨359, true, ((mkRat (24933) 200000))⟩,
    ⟨357, true, ((mkRat (129211) 500000))⟩,
    ⟨578, true, ((mkRat (111867) 1000000))⟩,
    ⟨15, true, ((mkRat (53239) 500000))⟩,
    ⟨157, false, ((mkRat (389169) 500000))⟩,
    ⟨358, false, ((mkRat (688303) 1000000))⟩,
    ⟨489, true, ((mkRat (154809) 1000000))⟩,
    ⟨689, true, ((mkRat (59971) 500000))⟩,
    ⟨45, true, ((mkRat (191981) 1000000))⟩,
    ⟨57, true, ((mkRat (3717) 31250))⟩,
    ⟨58, true, ((mkRat (26577) 200000))⟩,
    ⟨345, false, ((mkRat (676227) 1000000))⟩,
    ⟨568, true, ((mkRat (64611) 500000))⟩,
    ⟨567, true, ((mkRat (141633) 1000000))⟩,
    ⟨569, true, ((mkRat (117859) 1000000))⟩,
    ⟨678, true, ((mkRat (99549) 1000000))⟩,
    ⟨468, true, ((mkRat (15389) 125000))⟩,
    ⟨16, true, ((mkRat (2821) 20000))⟩,
    ⟨46, true, ((mkRat (18709) 125000))⟩,
    ⟨69, true, ((mkRat (62209) 500000))⟩,
    ⟨36, true, ((mkRat (325677) 1000000))⟩,
    ⟨39, true, ((mkRat (62133) 200000))⟩,
    ⟨48, true, ((mkRat (45723) 125000))⟩,
    ⟨348, true, ((mkRat (340809) 1000000))⟩,
    ⟨368, true, ((mkRat (152971) 500000))⟩,
    ⟨458, true, ((mkRat (172667) 500000))⟩,
    ⟨459, true, ((mkRat (303859) 1000000))⟩,
    ⟨379, true, ((mkRat (24639) 250000))⟩,
    ⟨78, true, ((mkRat (151351) 1000000))⟩,
    ⟨356, true, ((mkRat (677) 5000))⟩,
    ⟨67, true, ((mkRat (35359) 250000))⟩,
    ⟨89, true, ((mkRat (185327) 1000000))⟩,
    ⟨467, true, ((mkRat (30333) 250000))⟩,
    ⟨479, true, ((mkRat (159387) 1000000))⟩,
    ⟨17, true, ((mkRat (187743) 500000))⟩,
    ⟨47, true, ((mkRat (440313) 1000000))⟩,
    ⟨49, true, ((mkRat (186993) 500000))⟩,
    ⟨39, false, ((mkRat (61533) 100000))⟩,
    ⟨345, true, ((mkRat (1607) 5000))⟩,
    ⟨347, true, ((mkRat (350943) 1000000))⟩,
    ⟨457, true, ((mkRat (71193) 200000))⟩,
    ⟨359, true, ((mkRat (62339) 500000))⟩,
    ⟨357, true, ((mkRat (129223) 500000))⟩,
    ⟨578, true, ((mkRat (27989) 250000))⟩,
    ⟨15, true, ((mkRat (13313) 125000))⟩,
    ⟨157, false, ((mkRat (24323) 31250))⟩,
    ⟨358, false, ((mkRat (68829) 100000))⟩,
    ⟨489, true, ((mkRat (484) 3125))⟩,
    ⟨689, true, ((mkRat (1876) 15625))⟩,
    ⟨45, true, ((mkRat (23999) 125000))⟩,
    ⟨57, true, ((mkRat (23789) 200000))⟩,
    ⟨58, true, ((mkRat (1329) 10000))⟩,
    ⟨345, false, ((mkRat (676223) 1000000))⟩,
    ⟨568, true, ((mkRat (64637) 500000))⟩,
    ⟨567, true, ((mkRat (7091) 50000))⟩,
    ⟨569, true, ((mkRat (14733) 125000))⟩,
    ⟨678, true, ((mkRat (99579) 1000000))⟩,
    ⟨468, true, ((mkRat (2463) 20000))⟩,
    ⟨16, true, ((mkRat (70527) 500000))⟩,
    ⟨46, true, ((mkRat (74837) 500000))⟩,
    ⟨69, true, ((mkRat (62219) 500000))⟩,
    ⟨36, true, ((mkRat (162869) 500000))⟩,
    ⟨18, true, ((mkRat (329963) 1000000))⟩,
    ⟨39, true, ((mkRat (155339) 500000))⟩,
    ⟨48, true, ((mkRat (5716) 15625))⟩,
    ⟨348, true, ((mkRat (4261) 12500))⟩,
    ⟨368, true, ((mkRat (19129) 62500))⟩,
    ⟨458, true, ((mkRat (21589) 62500))⟩,
    ⟨459, true, ((mkRat (37983) 125000))⟩,
    ⟨379, true, ((mkRat (98557) 1000000))⟩,
    ⟨78, true, ((mkRat (75701) 500000))⟩,
    ⟨356, true, ((mkRat (27081) 200000))⟩,
    ⟨89, true, ((mkRat (2896) 15625))⟩,
    ⟨467, true, ((mkRat (60681) 500000))⟩,
    ⟨179, true, ((mkRat (144459) 1000000))⟩,
    ⟨479, true, ((mkRat (159399) 1000000))⟩,
    ⟨47, true, ((mkRat (220191) 500000))⟩,
    ⟨49, true, ((mkRat (186997) 500000))⟩,
    ⟨39, false, ((mkRat (615329) 1000000))⟩,
    ⟨345, true, ((mkRat (64281) 200000))⟩,
    ⟨347, true, ((mkRat (87739) 250000))⟩,
    ⟨457, true, ((mkRat (178091) 500000))⟩,
    ⟨359, true, ((mkRat (124679) 1000000))⟩,
    ⟨357, true, ((mkRat (258451) 1000000))⟩,
    ⟨578, true, ((mkRat (111973) 1000000))⟩,
    ⟨358, false, ((mkRat (688289) 1000000))⟩,
    ⟨489, true, ((mkRat (77447) 500000))⟩,
    ⟨689, true, ((mkRat (12009) 100000))⟩,
    ⟨45, true, ((mkRat (95997) 500000))⟩,
    ⟨57, true, ((mkRat (59473) 500000))⟩,
    ⟨58, true, ((mkRat (66451) 500000))⟩,
    ⟨568, true, ((mkRat (8081) 62500))⟩,
    ⟨567, true, ((mkRat (70929) 500000))⟩,
    ⟨679, true, ((mkRat (100829) 1000000))⟩,
    ⟨678, true, ((mkRat (19917) 200000))⟩,
    ⟨468, true, ((mkRat (123161) 1000000))⟩,
    ⟨69, true, ((mkRat (124447) 1000000))⟩,
    ⟨39, true, ((mkRat (310679) 1000000))⟩,
    ⟨48, true, ((mkRat (73167) 200000))⟩,
    ⟨348, true, ((mkRat (170447) 500000))⟩,
    ⟨367, true, ((mkRat (146193) 500000))⟩,
    ⟨368, true, ((mkRat (30609) 100000))⟩,
    ⟨458, true, ((mkRat (345457) 1000000))⟩,
    ⟨78, true, ((mkRat (151411) 1000000))⟩,
    ⟨356, true, ((mkRat (67703) 500000))⟩,
    ⟨67, true, ((mkRat (141461) 1000000))⟩,
    ⟨467, true, ((mkRat (121371) 1000000))⟩,
    ⟨479, true, ((mkRat (159401) 1000000))⟩,
    ⟨17, true, ((mkRat (75103) 200000))⟩,
    ⟨345, true, ((mkRat (160703) 500000))⟩,
    ⟨347, true, ((mkRat (175479) 500000))⟩,
    ⟨457, true, ((mkRat (356229) 1000000))⟩,
    ⟨359, true, ((mkRat (3117) 25000))⟩,
    ⟨357, true, ((mkRat (64613) 250000))⟩,
    ⟨578, true, ((mkRat (13997) 125000))⟩,
    ⟨15, true, ((mkRat (26627) 250000))⟩,
    ⟨489, true, ((mkRat (154897) 1000000))⟩,
    ⟨689, true, ((mkRat (24019) 200000))⟩,
    ⟨35, false, ((mkRat (397649) 1000000))⟩,
    ⟨568, true, ((mkRat (129301) 1000000))⟩,
    ⟨567, true, ((mkRat (70933) 500000))⟩,
    ⟨678, true, ((mkRat (49793) 500000))⟩,
    ⟨468, true, ((mkRat (30791) 250000))⟩,
    ⟨16, true, ((mkRat (28211) 200000))⟩,
    ⟨17, true, ((mkRat (93879) 250000))⟩,
    ⟨39, true, ((mkRat (7767) 25000))⟩,
    ⟨48, true, ((mkRat (182919) 500000))⟩,
    ⟨348, true, ((mkRat (340897) 1000000))⟩,
    ⟨358, true, ((mkRat (7767) 25000))⟩,
    ⟨368, true, ((mkRat (61219) 200000))⟩,
    ⟨458, true, ((mkRat (69093) 200000))⟩,
    ⟨257, true, ((mkRat (5693) 31250))⟩,
    ⟨467, true, ((mkRat (60687) 500000))⟩,
    ⟨479, true, ((mkRat (79701) 500000))⟩,
    ⟨27, true, ((mkRat (197061) 500000))⟩,
    ⟨457, true, ((mkRat (4453) 12500))⟩,
    ⟨689, true, ((mkRat (3753) 31250))⟩,
    ⟨568, true, ((mkRat (64651) 500000))⟩,
    ⟨567, true, ((mkRat (141867) 1000000))⟩,
    ⟨468, true, ((mkRat (24633) 200000))⟩,
    ⟨36, true, ((mkRat (32577) 100000))⟩,
    ⟨458, true, ((mkRat (345467) 1000000))⟩,
    ⟨468, true, ((mkRat (61583) 500000))⟩,
    ⟨458, true, ((mkRat (86367) 250000))⟩]
theorem bittt_node_rpmpmmpppmmmmppStage0Records_eq : bittt_node_rpmpmmpppmmmmppStage0Records = bittt_node_rpmpmmpppmmmmppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmmppStage0Area0_checked :
    bittt_node_rpmpmmpppmmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 bittt_node_rpmpmmpppmmmmppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Area1_checked :
    bittt_node_rpmpmmpppmmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 bittt_node_rpmpmmpppmmmmppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Area2_checked :
    bittt_node_rpmpmmpppmmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 bittt_node_rpmpmmpppmmmmppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Area3_checked :
    bittt_node_rpmpmmpppmmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 bittt_node_rpmpmmpppmmmmppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Area4_checked :
    bittt_node_rpmpmmpppmmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 bittt_node_rpmpmmpppmmmmppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Area5_checked :
    bittt_node_rpmpmmpppmmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 bittt_node_rpmpmmpppmmmmppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Area6_checked :
    bittt_node_rpmpmmpppmmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 bittt_node_rpmpmmpppmmmmppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Area7_checked :
    bittt_node_rpmpmmpppmmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 bittt_node_rpmpmmpppmmmmppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Area8_checked :
    bittt_node_rpmpmmpppmmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 bittt_node_rpmpmmpppmmmmppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Area9_checked :
    bittt_node_rpmpmmpppmmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 bittt_node_rpmpmmpppmmmmppStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Area10_checked :
    bittt_node_rpmpmmpppmmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 bittt_node_rpmpmmpppmmmmppStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Area11_checked :
    bittt_node_rpmpmmpppmmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 bittt_node_rpmpmmpppmmmmppStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Area12_checked :
    bittt_node_rpmpmmpppmmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 bittt_node_rpmpmmpppmmmmppStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Area13_checked :
    bittt_node_rpmpmmpppmmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 bittt_node_rpmpmmpppmmmmppStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Area14_checked :
    bittt_node_rpmpmmpppmmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 bittt_node_rpmpmmpppmmmmppStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Area15_checked :
    bittt_node_rpmpmmpppmmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 bittt_node_rpmpmmpppmmmmppStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Area16_checked :
    bittt_node_rpmpmmpppmmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 bittt_node_rpmpmmpppmmmmppStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Area17_checked :
    bittt_node_rpmpmmpppmmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 bittt_node_rpmpmmpppmmmmppStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Area18_checked :
    bittt_node_rpmpmmpppmmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 bittt_node_rpmpmmpppmmmmppStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Area19_checked :
    bittt_node_rpmpmmpppmmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 bittt_node_rpmpmmpppmmmmppStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Area20_checked :
    bittt_node_rpmpmmpppmmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 bittt_node_rpmpmmpppmmmmppStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Area21_checked :
    bittt_node_rpmpmmpppmmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 bittt_node_rpmpmmpppmmmmppStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Area22_checked :
    bittt_node_rpmpmmpppmmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 bittt_node_rpmpmmpppmmmmppStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Area23_checked :
    bittt_node_rpmpmmpppmmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 bittt_node_rpmpmmpppmmmmppStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Area24_checked :
    bittt_node_rpmpmmpppmmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 bittt_node_rpmpmmpppmmmmppStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Area25_checked :
    bittt_node_rpmpmmpppmmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 bittt_node_rpmpmmpppmmmmppStage0Records (300,5) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Area_checked :
    bittt_node_rpmpmmpppmmmmppStage0.area.check .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmmppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 5)] bittt_node_rpmpmmpppmmmmppStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpppmmmmppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmppStage0Area0_checked, bittt_node_rpmpmmpppmmmmppStage0Area1_checked, bittt_node_rpmpmmpppmmmmppStage0Area2_checked, bittt_node_rpmpmmpppmmmmppStage0Area3_checked, bittt_node_rpmpmmpppmmmmppStage0Area4_checked, bittt_node_rpmpmmpppmmmmppStage0Area5_checked, bittt_node_rpmpmmpppmmmmppStage0Area6_checked, bittt_node_rpmpmmpppmmmmppStage0Area7_checked, bittt_node_rpmpmmpppmmmmppStage0Area8_checked, bittt_node_rpmpmmpppmmmmppStage0Area9_checked, bittt_node_rpmpmmpppmmmmppStage0Area10_checked, bittt_node_rpmpmmpppmmmmppStage0Area11_checked, bittt_node_rpmpmmpppmmmmppStage0Area12_checked, bittt_node_rpmpmmpppmmmmppStage0Area13_checked, bittt_node_rpmpmmpppmmmmppStage0Area14_checked, bittt_node_rpmpmmpppmmmmppStage0Area15_checked, bittt_node_rpmpmmpppmmmmppStage0Area16_checked, bittt_node_rpmpmmpppmmmmppStage0Area17_checked, bittt_node_rpmpmmpppmmmmppStage0Area18_checked, bittt_node_rpmpmmpppmmmmppStage0Area19_checked, bittt_node_rpmpmmpppmmmmppStage0Area20_checked, bittt_node_rpmpmmpppmmmmppStage0Area21_checked, bittt_node_rpmpmmpppmmmmppStage0Area22_checked, bittt_node_rpmpmmpppmmmmppStage0Area23_checked, bittt_node_rpmpmmpppmmmmppStage0Area24_checked, bittt_node_rpmpmmpppmmmmppStage0Area25_checked]

theorem bittt_node_rpmpmmpppmmmmppStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 bittt_node_rpmpmmpppmmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 bittt_node_rpmpmmpppmmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 bittt_node_rpmpmmpppmmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Factors3_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppStage0.coordinate.factors (24,5)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 bittt_node_rpmpmmpppmmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Factors_checked : bittt_node_rpmpmmpppmmmmppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 bittt_node_rpmpmmpppmmmmppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmppStage0Factors0_checked, bittt_node_rpmpmmpppmmmmppStage0Factors1_checked, bittt_node_rpmpmmpppmmmmppStage0Factors2_checked, bittt_node_rpmpmmpppmmmmppStage0Factors3_checked]

def bittt_node_rpmpmmpppmmmmppStage0CutData1 : List Cut := (bittt_node_rpmpmmpppmmmmppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppmmmmppStage0CutBox1 : Box := [((mkRat (428911) 1000000), (mkRat (450133) 500000)), ((mkRat (89541) 200000), (mkRat (450133) 500000)), ((mkRat (51647) 500000), (mkRat (46579) 250000)), ((mkRat (51647) 500000), (mkRat (197781) 500000)), ((mkRat (229341) 1000000), (mkRat (133379) 200000)), ((mkRat (116681) 1000000), (mkRat (567623) 1000000)), ((mkRat (112827) 500000), (mkRat (624247) 1000000)), ((mkRat (34907) 100000), (mkRat (220079) 250000)), ((mkRat (745031) 1000000), 1), ((mkRat (398647) 500000), (mkRat (220079) 250000)), ((mkRat (281043) 500000), (mkRat (880317) 1000000)), ((mkRat (177423) 200000), 1), ((mkRat (479259) 1000000), (mkRat (862001) 1000000)), ((mkRat (360183) 1000000), (mkRat (77601) 100000))]
theorem bittt_node_rpmpmmpppmmmmppStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0CutData1 = some bittt_node_rpmpmmpppmmmmppStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppStage0CutData2 : List Cut := (bittt_node_rpmpmmpppmmmmppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpppmmmmppStage0CutBox2 : Box := [((mkRat (428911) 1000000), (mkRat (223419) 250000)), ((mkRat (89541) 200000), (mkRat (450133) 500000)), ((mkRat (51647) 500000), (mkRat (46579) 250000)), ((mkRat (51647) 500000), (mkRat (197781) 500000)), ((mkRat (229341) 1000000), (mkRat (133379) 200000)), ((mkRat (116681) 1000000), (mkRat (138849) 250000)), ((mkRat (112827) 500000), (mkRat (62371) 100000)), ((mkRat (34907) 100000), (mkRat (220079) 250000)), ((mkRat (745031) 1000000), 1), ((mkRat (398647) 500000), (mkRat (220079) 250000)), ((mkRat (281043) 500000), (mkRat (880317) 1000000)), ((mkRat (22487) 25000), 1), ((mkRat (479259) 1000000), (mkRat (862001) 1000000)), ((mkRat (360183) 1000000), (mkRat (77601) 100000))]
theorem bittt_node_rpmpmmpppmmmmppStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppStage0CutBox1 bittt_node_rpmpmmpppmmmmppStage0CutData2 = some bittt_node_rpmpmmpppmmmmppStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppStage0CutData3 : List Cut := (bittt_node_rpmpmmpppmmmmppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpppmmmmppStage0CutBox3 : Box := [((mkRat (428911) 1000000), (mkRat (223419) 250000)), ((mkRat (89541) 200000), (mkRat (450133) 500000)), ((mkRat (51647) 500000), (mkRat (46579) 250000)), ((mkRat (51647) 500000), (mkRat (197781) 500000)), ((mkRat (233867) 1000000), (mkRat (133379) 200000)), ((mkRat (116681) 1000000), (mkRat (521903) 1000000)), ((mkRat (231197) 1000000), (mkRat (62371) 100000)), ((mkRat (34907) 100000), (mkRat (84149) 100000)), ((mkRat (745031) 1000000), 1), ((mkRat (398647) 500000), (mkRat (220079) 250000)), ((mkRat (281043) 500000), (mkRat (880317) 1000000)), ((mkRat (22487) 25000), 1), ((mkRat (479259) 1000000), (mkRat (862001) 1000000)), ((mkRat (360183) 1000000), (mkRat (96507) 125000))]
theorem bittt_node_rpmpmmpppmmmmppStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppStage0CutBox2 bittt_node_rpmpmmpppmmmmppStage0CutData3 = some bittt_node_rpmpmmpppmmmmppStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppStage0CutData4 : List Cut := (bittt_node_rpmpmmpppmmmmppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpppmmmmppStage0CutBox4 : Box := [((mkRat (428911) 1000000), (mkRat (223419) 250000)), ((mkRat (89541) 200000), (mkRat (450133) 500000)), ((mkRat (51647) 500000), (mkRat (46579) 250000)), ((mkRat (51647) 500000), (mkRat (197781) 500000)), ((mkRat (233867) 1000000), (mkRat (327829) 500000)), ((mkRat (116681) 1000000), (mkRat (521903) 1000000)), ((mkRat (231197) 1000000), (mkRat (62371) 100000)), ((mkRat (349651) 1000000), (mkRat (199397) 250000)), ((mkRat (745031) 1000000), 1), ((mkRat (398647) 500000), (mkRat (220079) 250000)), ((mkRat (281043) 500000), (mkRat (880317) 1000000)), ((mkRat (22487) 25000), 1), ((mkRat (241587) 500000), (mkRat (862001) 1000000)), ((mkRat (360183) 1000000), (mkRat (757291) 1000000))]
theorem bittt_node_rpmpmmpppmmmmppStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppStage0CutBox3 bittt_node_rpmpmmpppmmmmppStage0CutData4 = some bittt_node_rpmpmmpppmmmmppStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppStage0CutData5 : List Cut := (bittt_node_rpmpmmpppmmmmppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpppmmmmppStage0CutBox5 : Box := [((mkRat (89541) 200000), (mkRat (223419) 250000)), ((mkRat (89541) 200000), (mkRat (223419) 250000)), ((mkRat (51647) 500000), (mkRat (46579) 250000)), ((mkRat (51647) 500000), (mkRat (197781) 500000)), ((mkRat (233867) 1000000), (mkRat (606039) 1000000)), ((mkRat (116681) 1000000), (mkRat (521903) 1000000)), ((mkRat (231197) 1000000), (mkRat (62371) 100000)), ((mkRat (349651) 1000000), (mkRat (199397) 250000)), ((mkRat (745031) 1000000), 1), ((mkRat (398647) 500000), (mkRat (220079) 250000)), ((mkRat (281043) 500000), (mkRat (880317) 1000000)), ((mkRat (916981) 1000000), 1), ((mkRat (241587) 500000), (mkRat (862001) 1000000)), ((mkRat (93129) 250000), (mkRat (757291) 1000000))]
theorem bittt_node_rpmpmmpppmmmmppStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppStage0CutBox4 bittt_node_rpmpmmpppmmmmppStage0CutData5 = some bittt_node_rpmpmmpppmmmmppStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppStage0CutData6 : List Cut := (bittt_node_rpmpmmpppmmmmppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpppmmmmppStage0CutBox6 : Box := [((mkRat (89541) 200000), (mkRat (223419) 250000)), ((mkRat (499151) 1000000), (mkRat (223419) 250000)), ((mkRat (1626) 15625), (mkRat (46579) 250000)), ((mkRat (1626) 15625), (mkRat (197781) 500000)), ((mkRat (233867) 1000000), (mkRat (606039) 1000000)), ((mkRat (116681) 1000000), (mkRat (521903) 1000000)), ((mkRat (231197) 1000000), (mkRat (62371) 100000)), ((mkRat (349651) 1000000), (mkRat (199397) 250000)), ((mkRat (152129) 200000), 1), ((mkRat (398647) 500000), (mkRat (220079) 250000)), ((mkRat (281043) 500000), (mkRat (440097) 500000)), ((mkRat (916981) 1000000), 1), ((mkRat (241587) 500000), (mkRat (862001) 1000000)), ((mkRat (93129) 250000), (mkRat (757291) 1000000))]
theorem bittt_node_rpmpmmpppmmmmppStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppStage0CutBox5 bittt_node_rpmpmmpppmmmmppStage0CutData6 = some bittt_node_rpmpmmpppmmmmppStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppStage0CutData7 : List Cut := (bittt_node_rpmpmmpppmmmmppStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpppmmmmppStage0CutBox7 : Box := [((mkRat (89541) 200000), (mkRat (445653) 500000)), ((mkRat (499151) 1000000), (mkRat (223419) 250000)), ((mkRat (1626) 15625), (mkRat (46579) 250000)), ((mkRat (1626) 15625), (mkRat (197781) 500000)), ((mkRat (233867) 1000000), (mkRat (606039) 1000000)), ((mkRat (116681) 1000000), (mkRat (521903) 1000000)), ((mkRat (231197) 1000000), (mkRat (155817) 250000)), ((mkRat (349651) 1000000), (mkRat (199397) 250000)), ((mkRat (152129) 200000), 1), ((mkRat (49879) 62500), (mkRat (35207) 40000)), ((mkRat (112921) 200000), (mkRat (440097) 500000)), ((mkRat (916981) 1000000), 1), ((mkRat (241587) 500000), (mkRat (862001) 1000000)), ((mkRat (93129) 250000), (mkRat (757291) 1000000))]
theorem bittt_node_rpmpmmpppmmmmppStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppStage0CutBox6 bittt_node_rpmpmmpppmmmmppStage0CutData7 = some bittt_node_rpmpmmpppmmmmppStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppStage0CutData8 : List Cut := (bittt_node_rpmpmmpppmmmmppStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpppmmmmppStage0CutBox8 : Box := [((mkRat (89541) 200000), (mkRat (445653) 500000)), ((mkRat (499151) 1000000), (mkRat (223419) 250000)), ((mkRat (1626) 15625), (mkRat (46579) 250000)), ((mkRat (1626) 15625), (mkRat (197781) 500000)), ((mkRat (236541) 1000000), (mkRat (606039) 1000000)), ((mkRat (117337) 1000000), (mkRat (127641) 250000)), ((mkRat (239093) 1000000), (mkRat (155817) 250000)), ((mkRat (349651) 1000000), (mkRat (199397) 250000)), ((mkRat (152129) 200000), 1), ((mkRat (49879) 62500), (mkRat (35207) 40000)), ((mkRat (112921) 200000), (mkRat (440097) 500000)), ((mkRat (916981) 1000000), 1), ((mkRat (241587) 500000), (mkRat (860301) 1000000)), ((mkRat (93129) 250000), (mkRat (757291) 1000000))]
theorem bittt_node_rpmpmmpppmmmmppStage0Cut8_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppStage0CutBox7 bittt_node_rpmpmmpppmmmmppStage0CutData8 = some bittt_node_rpmpmmpppmmmmppStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppStage0CutData9 : List Cut := (bittt_node_rpmpmmpppmmmmppStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpppmmmmppStage0CutBox9 : Box := [((mkRat (499151) 1000000), (mkRat (445653) 500000)), ((mkRat (499151) 1000000), (mkRat (223419) 250000)), ((mkRat (1626) 15625), (mkRat (46579) 250000)), ((mkRat (1626) 15625), (mkRat (197781) 500000)), ((mkRat (236541) 1000000), (mkRat (606039) 1000000)), ((mkRat (117337) 1000000), (mkRat (127641) 250000)), ((mkRat (239093) 1000000), (mkRat (155817) 250000)), ((mkRat (44343) 125000), (mkRat (159129) 200000)), ((mkRat (152129) 200000), 1), ((mkRat (49879) 62500), (mkRat (35207) 40000)), ((mkRat (112921) 200000), (mkRat (440097) 500000)), ((mkRat (916981) 1000000), 1), ((mkRat (243153) 500000), (mkRat (860301) 1000000)), ((mkRat (93129) 250000), (mkRat (746919) 1000000))]
theorem bittt_node_rpmpmmpppmmmmppStage0Cut9_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppStage0CutBox8 bittt_node_rpmpmmpppmmmmppStage0CutData9 = some bittt_node_rpmpmmpppmmmmppStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppStage0CutData10 : List Cut := (bittt_node_rpmpmmpppmmmmppStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpppmmmmppStage0CutBox10 : Box := [((mkRat (499151) 1000000), (mkRat (445653) 500000)), ((mkRat (499151) 1000000), (mkRat (445653) 500000)), ((mkRat (1626) 15625), (mkRat (46579) 250000)), ((mkRat (1626) 15625), (mkRat (197521) 500000)), ((mkRat (236541) 1000000), (mkRat (75663) 125000)), ((mkRat (117337) 1000000), (mkRat (127641) 250000)), ((mkRat (239093) 1000000), (mkRat (155817) 250000)), ((mkRat (44343) 125000), (mkRat (159129) 200000)), ((mkRat (152129) 200000), 1), ((mkRat (49879) 62500), (mkRat (35207) 40000)), ((mkRat (112921) 200000), (mkRat (220043) 250000)), ((mkRat (916981) 1000000), 1), ((mkRat (243153) 500000), (mkRat (860301) 1000000)), ((mkRat (186771) 500000), (mkRat (746919) 1000000))]
theorem bittt_node_rpmpmmpppmmmmppStage0Cut10_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppStage0CutBox9 bittt_node_rpmpmmpppmmmmppStage0CutData10 = some bittt_node_rpmpmmpppmmmmppStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppStage0CutData11 : List Cut := (bittt_node_rpmpmmpppmmmmppStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmpppmmmmppStage0CutBox11 : Box := [((mkRat (499151) 1000000), (mkRat (445653) 500000)), ((mkRat (499151) 1000000), (mkRat (445653) 500000)), ((mkRat (104341) 1000000), (mkRat (7447) 40000)), ((mkRat (104341) 1000000), (mkRat (197521) 500000)), ((mkRat (236541) 1000000), (mkRat (75663) 125000)), ((mkRat (117337) 1000000), (mkRat (127641) 250000)), ((mkRat (239093) 1000000), (mkRat (155817) 250000)), ((mkRat (44343) 125000), (mkRat (159129) 200000)), ((mkRat (152129) 200000), 1), ((mkRat (49879) 62500), (mkRat (35207) 40000)), ((mkRat (112921) 200000), (mkRat (880129) 1000000)), ((mkRat (229473) 250000), 1), ((mkRat (243153) 500000), (mkRat (860301) 1000000)), ((mkRat (186771) 500000), (mkRat (746919) 1000000))]
theorem bittt_node_rpmpmmpppmmmmppStage0Cut11_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppStage0CutBox10 bittt_node_rpmpmmpppmmmmppStage0CutData11 = some bittt_node_rpmpmmpppmmmmppStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppStage0CutData12 : List Cut := (bittt_node_rpmpmmpppmmmmppStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmpppmmmmppStage0CutBox12 : Box := [((mkRat (499151) 1000000), (mkRat (445583) 500000)), ((mkRat (499151) 1000000), (mkRat (445653) 500000)), ((mkRat (104341) 1000000), (mkRat (7447) 40000)), ((mkRat (104341) 1000000), (mkRat (197521) 500000)), ((mkRat (236541) 1000000), (mkRat (75663) 125000)), ((mkRat (117337) 1000000), (mkRat (127641) 250000)), ((mkRat (239093) 1000000), (mkRat (155817) 250000)), ((mkRat (44343) 125000), (mkRat (159129) 200000)), ((mkRat (31709) 40000), 1), ((mkRat (798341) 1000000), (mkRat (440061) 500000)), ((mkRat (113103) 200000), (mkRat (880129) 1000000)), ((mkRat (229473) 250000), 1), ((mkRat (243153) 500000), (mkRat (860301) 1000000)), ((mkRat (186771) 500000), (mkRat (746919) 1000000))]
theorem bittt_node_rpmpmmpppmmmmppStage0Cut12_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppStage0CutBox11 bittt_node_rpmpmmpppmmmmppStage0CutData12 = some bittt_node_rpmpmmpppmmmmppStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppStage0CutData13 : List Cut := (bittt_node_rpmpmmpppmmmmppStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmpppmmmmppStage0CutBox13 : Box := [((mkRat (499151) 1000000), (mkRat (445583) 500000)), ((mkRat (499151) 1000000), (mkRat (445653) 500000)), ((mkRat (104341) 1000000), (mkRat (7447) 40000)), ((mkRat (104341) 1000000), (mkRat (197521) 500000)), ((mkRat (236541) 1000000), (mkRat (75663) 125000)), ((mkRat (1471) 12500), (mkRat (255171) 500000)), ((mkRat (240311) 1000000), (mkRat (155777) 250000)), ((mkRat (44343) 125000), (mkRat (159129) 200000)), ((mkRat (31709) 40000), 1), ((mkRat (798341) 1000000), (mkRat (440061) 500000)), ((mkRat (113103) 200000), (mkRat (880129) 1000000)), ((mkRat (229473) 250000), 1), ((mkRat (243153) 500000), (mkRat (430069) 500000)), ((mkRat (186771) 500000), (mkRat (746919) 1000000))]
theorem bittt_node_rpmpmmpppmmmmppStage0Cut13_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppStage0CutBox12 bittt_node_rpmpmmpppmmmmppStage0CutData13 = some bittt_node_rpmpmmpppmmmmppStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppStage0CutData14 : List Cut := (bittt_node_rpmpmmpppmmmmppStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmpppmmmmppStage0CutBox14 : Box := [((mkRat (499151) 1000000), (mkRat (445583) 500000)), ((mkRat (499151) 1000000), (mkRat (445653) 500000)), ((mkRat (104341) 1000000), (mkRat (7447) 40000)), ((mkRat (104341) 1000000), (mkRat (197521) 500000)), ((mkRat (241141) 1000000), (mkRat (75663) 125000)), ((mkRat (1471) 12500), (mkRat (255171) 500000)), ((mkRat (240311) 1000000), (mkRat (155777) 250000)), ((mkRat (5567) 15625), (mkRat (795513) 1000000)), ((mkRat (31709) 40000), 1), ((mkRat (798341) 1000000), (mkRat (440061) 500000)), ((mkRat (113103) 200000), (mkRat (880129) 1000000)), ((mkRat (229473) 250000), 1), ((mkRat (488837) 1000000), (mkRat (430069) 500000)), ((mkRat (186771) 500000), (mkRat (741337) 1000000))]
theorem bittt_node_rpmpmmpppmmmmppStage0Cut14_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppStage0CutBox13 bittt_node_rpmpmmpppmmmmppStage0CutData14 = some bittt_node_rpmpmmpppmmmmppStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppStage0CutData15 : List Cut := (bittt_node_rpmpmmpppmmmmppStage0.coordinate.updates.drop 70).take 5
def bittt_node_rpmpmmpppmmmmppStage0CutBox15 : Box := [((mkRat (499151) 1000000), (mkRat (445583) 500000)), ((mkRat (499151) 1000000), (mkRat (445583) 500000)), ((mkRat (104341) 1000000), (mkRat (7447) 40000)), ((mkRat (104341) 1000000), (mkRat (78971) 200000)), ((mkRat (241141) 1000000), (mkRat (302447) 500000)), ((mkRat (1471) 12500), (mkRat (255171) 500000)), ((mkRat (240311) 1000000), (mkRat (155777) 250000)), ((mkRat (5567) 15625), (mkRat (795513) 1000000)), ((mkRat (31709) 40000), 1), ((mkRat (798341) 1000000), (mkRat (440061) 500000)), ((mkRat (113103) 200000), (mkRat (880129) 1000000)), ((mkRat (918219) 1000000), 1), ((mkRat (488837) 1000000), (mkRat (430069) 500000)), ((mkRat (23381) 62500), (mkRat (741337) 1000000))]
theorem bittt_node_rpmpmmpppmmmmppStage0Cut15_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppStage0CutBox14 bittt_node_rpmpmmpppmmmmppStage0CutData15 = some bittt_node_rpmpmmpppmmmmppStage0CutBox15 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0.coordinate.updates = some bittt_node_rpmpmmpppmmmmppStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppmmmmppStage0CutData1 ++ (bittt_node_rpmpmmpppmmmmppStage0CutData2 ++ (bittt_node_rpmpmmpppmmmmppStage0CutData3 ++ (bittt_node_rpmpmmpppmmmmppStage0CutData4 ++ (bittt_node_rpmpmmpppmmmmppStage0CutData5 ++ (bittt_node_rpmpmmpppmmmmppStage0CutData6 ++ (bittt_node_rpmpmmpppmmmmppStage0CutData7 ++ (bittt_node_rpmpmmpppmmmmppStage0CutData8 ++ (bittt_node_rpmpmmpppmmmmppStage0CutData9 ++ (bittt_node_rpmpmmpppmmmmppStage0CutData10 ++ (bittt_node_rpmpmmpppmmmmppStage0CutData11 ++ (bittt_node_rpmpmmpppmmmmppStage0CutData12 ++ (bittt_node_rpmpmmpppmmmmppStage0CutData13 ++ (bittt_node_rpmpmmpppmmmmppStage0CutData14 ++ (bittt_node_rpmpmmpppmmmmppStage0CutData15))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpppmmmmppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppmmmmppStage0CutBox15 = bittt_node_rpmpmmpppmmmmppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppStage0Input updates = some bittt_node_rpmpmmpppmmmmppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppStage0Cut14_checked (bittt_node_rpmpmmpppmmmmppStage0Cut15_checked))))))))))))))))

theorem bittt_node_rpmpmmpppmmmmppStage0Coordinate_checked :
    bittt_node_rpmpmmpppmmmmppStage0.coordinate.check .bittt bittt_node_rpmpmmpppmmmmppStage0Input bittt_node_rpmpmmpppmmmmppStage0Facts5 bittt_node_rpmpmmpppmmmmppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmmmmppStage0Factors_checked bittt_node_rpmpmmpppmmmmppStage0Cuts_checked

theorem bittt_node_rpmpmmpppmmmmppStage0_checked : bittt_node_rpmpmmpppmmmmppStage0.check .bittt bittt_node_rpmpmmpppmmmmppStage0Input (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmmmmppStage0Signs_checked bittt_node_rpmpmmpppmmmmppStage0Area_checked (bittt_node_rpmpmmpppmmmmppStage0Records_eq ▸ bittt_node_rpmpmmpppmmmmppStage0Coordinate_checked)

def bittt_node_rpmpmmpppmmmmppStage1Input : Box := [((mkRat (499151) 1000000), (mkRat (445583) 500000)), ((mkRat (499151) 1000000), (mkRat (445583) 500000)), ((mkRat (104341) 1000000), (mkRat (7447) 40000)), ((mkRat (104341) 1000000), (mkRat (78971) 200000)), ((mkRat (241141) 1000000), (mkRat (302447) 500000)), ((mkRat (1471) 12500), (mkRat (255171) 500000)), ((mkRat (240311) 1000000), (mkRat (155777) 250000)), ((mkRat (5567) 15625), (mkRat (795513) 1000000)), ((mkRat (31709) 40000), 1), ((mkRat (798341) 1000000), (mkRat (440061) 500000)), ((mkRat (113103) 200000), (mkRat (880129) 1000000)), ((mkRat (918219) 1000000), 1), ((mkRat (488837) 1000000), (mkRat (430069) 500000)), ((mkRat (23381) 62500), (mkRat (741337) 1000000))]

def bittt_node_rpmpmmpppmmmmppStage1Facts0 : List SFact := (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))

def bittt_node_rpmpmmpppmmmmppStage1SignData1 : List SignStep := (bittt_node_rpmpmmpppmmmmppStage1.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmmppStage1Facts1 : List SFact := bittt_node_rpmpmmpppmmmmppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmppStage1Facts0
theorem bittt_node_rpmpmmpppmmmmppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts0 bittt_node_rpmpmmpppmmmmppStage1SignData1 = some bittt_node_rpmpmmpppmmmmppStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppStage1SignData2 : List SignStep := (bittt_node_rpmpmmpppmmmmppStage1.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmmppStage1Facts2 : List SFact := bittt_node_rpmpmmpppmmmmppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmppStage1Facts1
theorem bittt_node_rpmpmmpppmmmmppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts1 bittt_node_rpmpmmpppmmmmppStage1SignData2 = some bittt_node_rpmpmmpppmmmmppStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppStage1SignData3 : List SignStep := (bittt_node_rpmpmmpppmmmmppStage1.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmmppStage1Facts3 : List SFact := bittt_node_rpmpmmpppmmmmppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmppStage1Facts2
theorem bittt_node_rpmpmmpppmmmmppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts2 bittt_node_rpmpmmpppmmmmppStage1SignData3 = some bittt_node_rpmpmmpppmmmmppStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppStage1SignData4 : List SignStep := (bittt_node_rpmpmmpppmmmmppStage1.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmmppStage1Facts4 : List SFact := bittt_node_rpmpmmpppmmmmppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmppStage1Facts3
theorem bittt_node_rpmpmmpppmmmmppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts3 bittt_node_rpmpmmpppmmmmppStage1SignData4 = some bittt_node_rpmpmmpppmmmmppStage1Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppStage1SignData5 : List SignStep := (bittt_node_rpmpmmpppmmmmppStage1.signs.drop 32).take 7
def bittt_node_rpmpmmpppmmmmppStage1Facts5 : List SFact := bittt_node_rpmpmmpppmmmmppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmppStage1Facts4
theorem bittt_node_rpmpmmpppmmmmppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts4 bittt_node_rpmpmmpppmmmmppStage1SignData5 = some bittt_node_rpmpmmpppmmmmppStage1Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts0 bittt_node_rpmpmmpppmmmmppStage1.signs = some bittt_node_rpmpmmpppmmmmppStage1Facts5 := by
  let chunks := bittt_node_rpmpmmpppmmmmppStage1SignData1 ++ (bittt_node_rpmpmmpppmmmmppStage1SignData2 ++ (bittt_node_rpmpmmpppmmmmppStage1SignData3 ++ (bittt_node_rpmpmmpppmmmmppStage1SignData4 ++ (bittt_node_rpmpmmpppmmmmppStage1SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmmppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts0 steps = some bittt_node_rpmpmmpppmmmmppStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmmppStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmppStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmppStage1Signs3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmppStage1Signs4_checked (bittt_node_rpmpmmpppmmmmppStage1Signs5_checked)))))

theorem bittt_node_rpmpmmpppmmmmppStage1Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Seeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Seeds6_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Seeds7_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Seeds8_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppStage1.area.seeds (64,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Seeds_checked : bittt_node_rpmpmmpppmmmmppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmppStage1Seeds0_checked, bittt_node_rpmpmmpppmmmmppStage1Seeds1_checked, bittt_node_rpmpmmpppmmmmppStage1Seeds2_checked, bittt_node_rpmpmmpppmmmmppStage1Seeds3_checked, bittt_node_rpmpmmpppmmmmppStage1Seeds4_checked, bittt_node_rpmpmmpppmmmmppStage1Seeds5_checked, bittt_node_rpmpmmpppmmmmppStage1Seeds6_checked, bittt_node_rpmpmmpppmmmmppStage1Seeds7_checked, bittt_node_rpmpmmpppmmmmppStage1Seeds8_checked]

def bittt_node_rpmpmmpppmmmmppStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (499151) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (120365771291) 1000000000000))⟩,
    ⟨16, true, ((mkRat (119951475961) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (7411902963) 8000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (30174439337) 40000000000))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (44520442769) 100000000000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (445583) 500000))⟩,
    ⟨17, false, ((mkRat (445583) 500000))⟩,
    ⟨18, false, ((mkRat (392170520207) 500000000000))⟩,
    ⟨23, false, ((mkRat (3318256601) 20000000000))⟩,
    ⟨24, false, ((mkRat (445583) 500000))⟩,
    ⟨34, false, ((mkRat (989112955719) 1000000000000))⟩,
    ⟨37, false, ((mkRat (31896331231) 40000000000))⟩,
    ⟨38, false, ((mkRat (188198719877) 200000000000))⟩,
    ⟨48, false, ((mkRat (784321111321) 1000000000000))⟩,
    ⟨49, false, ((mkRat (51319028079) 62500000000))⟩,
    ⟨137, false, ((mkRat (775781) 1000000))⟩,
    ⟨138, false, ((mkRat (84833273049) 100000000000))⟩,
    ⟨345, false, ((mkRat (8486582361) 12500000000))⟩,
    ⟨347, false, ((mkRat (694835234679) 1000000000000))⟩,
    ⟨358, false, ((mkRat (169519983453) 250000000000))⟩,
    ⟨458, false, ((mkRat (2139041463) 3125000000))⟩,
    ⟨18, true, ((mkRat (305951) 1000000))⟩,
    ⟨39, false, ((mkRat (611409) 1000000))⟩,
    ⟨45, true, ((mkRat (183363) 1000000))⟩,
    ⟨57, true, ((mkRat (29927) 250000))⟩,
    ⟨147, true, ((mkRat (53333) 500000))⟩,
    ⟨168, true, ((mkRat (11793) 125000))⟩,
    ⟨379, true, ((mkRat (96163) 1000000))⟩,
    ⟨139, true, ((mkRat (263) 2000))⟩,
    ⟨46, true, ((mkRat (38007) 250000))⟩,
    ⟨78, true, ((mkRat (38119) 250000))⟩,
    ⟨178, true, ((mkRat (26791) 250000))⟩,
    ⟨58, true, ((mkRat (33591) 250000))⟩,
    ⟨489, true, ((mkRat (20449) 200000))⟩,
    ⟨356, true, ((mkRat (138461) 1000000))⟩,
    ⟨67, true, ((mkRat (36879) 250000))⟩,
    ⟨69, true, ((mkRat (95991) 1000000))⟩,
    ⟨245, true, ((mkRat (135507) 1000000))⟩,
    ⟨89, true, ((mkRat (45439) 250000))⟩,
    ⟨179, true, ((mkRat (149187) 1000000))⟩,
    ⟨479, true, ((mkRat (36913) 250000))⟩,
    ⟨17, true, ((mkRat (197871) 500000))⟩,
    ⟨49, true, ((mkRat (204039) 500000))⟩,
    ⟨36, true, ((mkRat (324461) 1000000))⟩,
    ⟨39, false, ((mkRat (304123) 500000))⟩,
    ⟨48, true, ((mkRat (84507) 250000))⟩,
    ⟨345, true, ((mkRat (324461) 1000000))⟩,
    ⟨347, true, ((mkRat (67363) 200000))⟩,
    ⟨348, true, ((mkRat (57649) 200000))⟩,
    ⟨367, true, ((mkRat (282163) 1000000))⟩,
    ⟨39, true, ((mkRat (283087) 1000000))⟩,
    ⟨468, true, ((mkRat (11857) 100000))⟩,
    ⟨679, true, ((mkRat (49831) 500000))⟩,
    ⟨359, true, ((mkRat (121903) 1000000))⟩,
    ⟨357, true, ((mkRat (129661) 500000))⟩,
    ⟨678, true, ((mkRat (3081) 31250))⟩,
    ⟨15, true, ((mkRat (121087) 1000000))⟩,
    ⟨489, true, ((mkRat (3633) 25000))⟩,
    ⟨689, true, ((mkRat (116677) 1000000))⟩,
    ⟨379, true, ((mkRat (96567) 1000000))⟩,
    ⟨45, true, ((mkRat (204053) 1000000))⟩,
    ⟨345, false, ((mkRat (336213) 500000))⟩,
    ⟨567, true, ((mkRat (34289) 250000))⟩,
    ⟨568, true, ((mkRat (125059) 1000000))⟩,
    ⟨569, true, ((mkRat (57527) 500000))⟩,
    ⟨678, true, ((mkRat (12467) 125000))⟩,
    ⟨16, true, ((mkRat (153057) 1000000))⟩,
    ⟨46, true, ((mkRat (156359) 1000000))⟩,
    ⟨36, true, ((mkRat (335137) 1000000))⟩,
    ⟨39, false, ((mkRat (303921) 500000))⟩,
    ⟨39, true, ((mkRat (307903) 1000000))⟩,
    ⟨48, true, ((mkRat (367929) 1000000))⟩,
    ⟨347, true, ((mkRat (337219) 1000000))⟩,
    ⟨348, true, ((mkRat (8283) 25000))⟩,
    ⟨368, true, ((mkRat (302677) 1000000))⟩,
    ⟨458, true, ((mkRat (336629) 1000000))⟩,
    ⟨459, true, ((mkRat (150527) 500000))⟩,
    ⟨45, true, ((mkRat (51047) 250000))⟩,
    ⟨57, true, ((mkRat (120411) 1000000))⟩,
    ⟨58, true, ((mkRat (71613) 500000))⟩,
    ⟨147, true, ((mkRat (4453) 40000))⟩,
    ⟨379, true, ((mkRat (99019) 1000000))⟩,
    ⟨46, true, ((mkRat (78189) 500000))⟩,
    ⟨178, true, ((mkRat (26947) 250000))⟩,
    ⟨356, true, ((mkRat (72451) 500000))⟩,
    ⟨67, true, ((mkRat (3787) 25000))⟩,
    ⟨89, true, ((mkRat (94379) 500000))⟩,
    ⟨467, true, ((mkRat (11901) 100000))⟩,
    ⟨479, true, ((mkRat (163027) 1000000))⟩,
    ⟨17, true, ((mkRat (397537) 1000000))⟩,
    ⟨47, true, ((mkRat (233149) 500000))⟩,
    ⟨49, true, ((mkRat (82329) 200000))⟩,
    ⟨39, false, ((mkRat (60539) 100000))⟩,
    ⟨48, true, ((mkRat (91987) 250000))⟩,
    ⟨345, true, ((mkRat (165451) 500000))⟩,
    ⟨347, true, ((mkRat (177523) 500000))⟩,
    ⟨457, true, ((mkRat (174583) 500000))⟩,
    ⟨468, true, ((mkRat (30423) 250000))⟩,
    ⟨359, true, ((mkRat (125677) 1000000))⟩,
    ⟨357, true, ((mkRat (66389) 250000))⟩,
    ⟨578, true, ((mkRat (112897) 1000000))⟩,
    ⟨15, true, ((mkRat (121737) 1000000))⟩,
    ⟨157, false, ((mkRat (48113) 62500))⟩,
    ⟨489, true, ((mkRat (19367) 125000))⟩,
    ⟨689, true, ((mkRat (24011) 200000))⟩,
    ⟨45, true, ((mkRat (205563) 1000000))⟩,
    ⟨57, true, ((mkRat (60449) 500000))⟩,
    ⟨58, true, ((mkRat (144881) 1000000))⟩,
    ⟨345, false, ((mkRat (167733) 250000))⟩,
    ⟨568, true, ((mkRat (64683) 500000))⟩,
    ⟨567, true, ((mkRat (142153) 1000000))⟩,
    ⟨569, true, ((mkRat (117669) 1000000))⟩,
    ⟨468, true, ((mkRat (1913) 15625))⟩,
    ⟨16, true, ((mkRat (153281) 1000000))⟩,
    ⟨46, true, ((mkRat (156917) 1000000))⟩,
    ⟨69, true, ((mkRat (126209) 1000000))⟩,
    ⟨36, true, ((mkRat (170191) 500000))⟩,
    ⟨39, true, ((mkRat (311677) 1000000))⟩,
    ⟨48, true, ((mkRat (372349) 1000000))⟩,
    ⟨348, true, ((mkRat (42617) 125000))⟩,
    ⟨368, true, ((mkRat (61211) 200000))⟩,
    ⟨458, true, ((mkRat (172399) 500000))⟩,
    ⟨459, true, ((mkRat (303669) 1000000))⟩,
    ⟨147, true, ((mkRat (11153) 100000))⟩,
    ⟨379, true, ((mkRat (1553) 15625))⟩,
    ⟨78, true, ((mkRat (155299) 1000000))⟩,
    ⟨178, true, ((mkRat (21563) 200000))⟩,
    ⟨356, true, ((mkRat (72931) 500000))⟩,
    ⟨67, true, ((mkRat (151789) 1000000))⟩,
    ⟨89, true, ((mkRat (190423) 1000000))⟩,
    ⟨467, true, ((mkRat (122173) 1000000))⟩,
    ⟨479, true, ((mkRat (16459) 100000))⟩,
    ⟨17, true, ((mkRat (39807) 100000))⟩,
    ⟨47, true, ((mkRat (3873) 8000))⟩,
    ⟨49, true, ((mkRat (414097) 1000000))⟩,
    ⟨39, false, ((mkRat (605017) 1000000))⟩,
    ⟨345, true, ((mkRat (165931) 500000))⟩,
    ⟨347, true, ((mkRat (178491) 500000))⟩,
    ⟨457, true, ((mkRat (178663) 500000))⟩,
    ⟨359, true, ((mkRat (126251) 1000000))⟩,
    ⟨357, true, ((mkRat (266411) 1000000))⟩,
    ⟨578, true, ((mkRat (56951) 500000))⟩,
    ⟨15, true, ((mkRat (15263) 125000))⟩,
    ⟨157, false, ((mkRat (384869) 500000))⟩,
    ⟨358, false, ((mkRat (338867) 500000))⟩,
    ⟨489, true, ((mkRat (31347) 200000))⟩,
    ⟨689, true, ((mkRat (753) 6250))⟩,
    ⟨45, true, ((mkRat (206067) 1000000))⟩,
    ⟨57, true, ((mkRat (120973) 1000000))⟩,
    ⟨58, true, ((mkRat (145227) 1000000))⟩,
    ⟨345, false, ((mkRat (41921) 62500))⟩,
    ⟨568, true, ((mkRat (129973) 1000000))⟩,
    ⟨567, true, ((mkRat (143869) 1000000))⟩,
    ⟨569, true, ((mkRat (117979) 1000000))⟩,
    ⟨679, true, ((mkRat (6343) 62500))⟩,
    ⟨678, true, ((mkRat (12507) 125000))⟩,
    ⟨468, true, ((mkRat (61711) 500000))⟩,
    ⟨16, true, ((mkRat (153349) 1000000))⟩,
    ⟨46, true, ((mkRat (19629) 125000))⟩,
    ⟨69, true, ((mkRat (63473) 500000))⟩,
    ⟨36, true, ((mkRat (341121) 1000000))⟩,
    ⟨39, true, ((mkRat (312251) 1000000))⟩,
    ⟨48, true, ((mkRat (186727) 500000))⟩,
    ⟨348, true, ((mkRat (68547) 200000))⟩,
    ⟨368, true, ((mkRat (3831) 12500))⟩,
    ⟨458, true, ((mkRat (69279) 200000))⟩,
    ⟨459, true, ((mkRat (303979) 1000000))⟩,
    ⟨147, true, ((mkRat (111539) 1000000))⟩,
    ⟨379, true, ((mkRat (99449) 1000000))⟩,
    ⟨78, true, ((mkRat (31537) 200000))⟩,
    ⟨178, true, ((mkRat (107817) 1000000))⟩,
    ⟨356, true, ((mkRat (146017) 1000000))⟩,
    ⟨67, true, ((mkRat (152239) 1000000))⟩,
    ⟨89, true, ((mkRat (23873) 125000))⟩,
    ⟨467, true, ((mkRat (122983) 1000000))⟩,
    ⟨479, true, ((mkRat (164907) 1000000))⟩,
    ⟨17, true, ((mkRat (99647) 250000))⟩,
    ⟨47, true, ((mkRat (486061) 1000000))⟩,
    ⟨49, true, ((mkRat (41447) 100000))⟩,
    ⟨39, false, ((mkRat (3781) 6250))⟩,
    ⟨345, true, ((mkRat (332017) 1000000))⟩,
    ⟨347, true, ((mkRat (89339) 250000))⟩,
    ⟨367, true, ((mkRat (293937) 1000000))⟩,
    ⟨457, true, ((mkRat (89963) 250000))⟩,
    ⟨359, true, ((mkRat (63169) 500000))⟩,
    ⟨357, true, ((mkRat (53311) 200000))⟩,
    ⟨578, true, ((mkRat (14339) 125000))⟩,
    ⟨15, true, ((mkRat (122211) 1000000))⟩,
    ⟨157, false, ((mkRat (769727) 1000000))⟩,
    ⟨358, false, ((mkRat (338823) 500000))⟩,
    ⟨489, true, ((mkRat (78551) 500000))⟩,
    ⟨689, true, ((mkRat (6033) 50000))⟩,
    ⟨45, true, ((mkRat (3221) 15625))⟩,
    ⟨57, true, ((mkRat (15123) 125000))⟩,
    ⟨58, true, ((mkRat (145327) 1000000))⟩,
    ⟨345, false, ((mkRat (335353) 500000))⟩,
    ⟨568, true, ((mkRat (13007) 100000))⟩,
    ⟨567, true, ((mkRat (72383) 500000))⟩,
    ⟨569, true, ((mkRat (1844) 15625))⟩,
    ⟨678, true, ((mkRat (50163) 500000))⟩,
    ⟨168, true, ((mkRat (96121) 1000000))⟩,
    ⟨468, true, ((mkRat (24723) 200000))⟩,
    ⟨16, true, ((mkRat (153367) 1000000))⟩,
    ⟨46, true, ((mkRat (3141) 20000))⟩,
    ⟨69, true, ((mkRat (31763) 250000))⟩,
    ⟨36, true, ((mkRat (341239) 1000000))⟩,
    ⟨39, true, ((mkRat (156169) 500000))⟩,
    ⟨48, true, ((mkRat (74733) 200000))⟩,
    ⟨348, true, ((mkRat (171551) 500000))⟩,
    ⟨368, true, ((mkRat (15333) 50000))⟩,
    ⟨458, true, ((mkRat (69337) 200000))⟩,
    ⟨459, true, ((mkRat (19001) 62500))⟩,
    ⟨379, true, ((mkRat (49729) 500000))⟩,
    ⟨78, true, ((mkRat (19743) 125000))⟩,
    ⟨356, true, ((mkRat (2282) 15625))⟩,
    ⟨67, true, ((mkRat (76213) 500000))⟩,
    ⟨89, true, ((mkRat (191067) 1000000))⟩,
    ⟨467, true, ((mkRat (123141) 1000000))⟩,
    ⟨479, true, ((mkRat (16497) 100000))⟩,
    ⟨17, true, ((mkRat (398793) 1000000))⟩,
    ⟨47, true, ((mkRat (97287) 200000))⟩,
    ⟨49, true, ((mkRat (414527) 1000000))⟩,
    ⟨39, false, ((mkRat (604951) 1000000))⟩,
    ⟨345, true, ((mkRat (20753) 62500))⟩,
    ⟨347, true, ((mkRat (89357) 250000))⟩,
    ⟨457, true, ((mkRat (360907) 1000000))⟩,
    ⟨359, true, ((mkRat (126351) 1000000))⟩,
    ⟨357, true, ((mkRat (33323) 125000))⟩,
    ⟨578, true, ((mkRat (114801) 1000000))⟩,
    ⟨15, true, ((mkRat (61121) 500000))⟩,
    ⟨157, false, ((mkRat (30789) 40000))⟩,
    ⟨358, false, ((mkRat (677633) 1000000))⟩,
    ⟨489, true, ((mkRat (6287) 40000))⟩,
    ⟨689, true, ((mkRat (30197) 250000))⟩,
    ⟨45, true, ((mkRat (51539) 250000))⟩,
    ⟨57, true, ((mkRat (60493) 500000))⟩,
    ⟨58, true, ((mkRat (72671) 500000))⟩,
    ⟨345, false, ((mkRat (670701) 1000000))⟩,
    ⟨568, true, ((mkRat (65059) 500000))⟩,
    ⟨567, true, ((mkRat (144957) 1000000))⟩,
    ⟨569, true, ((mkRat (5901) 50000))⟩,
    ⟨678, true, ((mkRat (20071) 200000))⟩,
    ⟨468, true, ((mkRat (2473) 20000))⟩,
    ⟨16, true, ((mkRat (153371) 1000000))⟩,
    ⟨46, true, ((mkRat (157053) 1000000))⟩,
    ⟨69, true, ((mkRat (31767) 250000))⟩,
    ⟨36, true, ((mkRat (170649) 500000))⟩,
    ⟨18, true, ((mkRat (85623) 250000))⟩,
    ⟨39, true, ((mkRat (312351) 1000000))⟩,
    ⟨48, true, ((mkRat (373703) 1000000))⟩,
    ⟨348, true, ((mkRat (13727) 40000))⟩,
    ⟨368, true, ((mkRat (76697) 250000))⟩,
    ⟨458, true, ((mkRat (21673) 62500))⟩,
    ⟨459, true, ((mkRat (15201) 50000))⟩,
    ⟨379, true, ((mkRat (99459) 1000000))⟩,
    ⟨78, true, ((mkRat (78997) 500000))⟩,
    ⟨356, true, ((mkRat (146053) 1000000))⟩,
    ⟨89, true, ((mkRat (47771) 250000))⟩,
    ⟨467, true, ((mkRat (123169) 1000000))⟩,
    ⟨179, true, ((mkRat (154121) 1000000))⟩,
    ⟨479, true, ((mkRat (164981) 1000000))⟩,
    ⟨47, true, ((mkRat (486507) 1000000))⟩,
    ⟨49, true, ((mkRat (51817) 125000))⟩,
    ⟨39, false, ((mkRat (12099) 20000))⟩,
    ⟨345, true, ((mkRat (332053) 1000000))⟩,
    ⟨347, true, ((mkRat (1117) 3125))⟩,
    ⟨457, true, ((mkRat (180563) 500000))⟩,
    ⟨359, true, ((mkRat (126353) 1000000))⟩,
    ⟨357, true, ((mkRat (266589) 1000000))⟩,
    ⟨578, true, ((mkRat (57409) 500000))⟩,
    ⟨358, false, ((mkRat (67763) 100000))⟩,
    ⟨689, true, ((mkRat (60407) 500000))⟩,
    ⟨35, false, ((mkRat (385597) 1000000))⟩,
    ⟨45, true, ((mkRat (206157) 1000000))⟩,
    ⟨58, true, ((mkRat (2271) 15625))⟩,
    ⟨568, true, ((mkRat (130141) 1000000))⟩,
    ⟨567, true, ((mkRat (36249) 250000))⟩,
    ⟨569, true, ((mkRat (118021) 1000000))⟩,
    ⟨679, true, ((mkRat (20307) 200000))⟩,
    ⟨678, true, ((mkRat (100361) 1000000))⟩,
    ⟨468, true, ((mkRat (6183) 50000))⟩,
    ⟨69, true, ((mkRat (127077) 1000000))⟩,
    ⟨39, true, ((mkRat (312353) 1000000))⟩,
    ⟨367, true, ((mkRat (146997) 500000))⟩,
    ⟨368, true, ((mkRat (153407) 500000))⟩,
    ⟨458, true, ((mkRat (346801) 1000000))⟩,
    ⟨459, true, ((mkRat (304021) 1000000))⟩,
    ⟨78, true, ((mkRat (39501) 250000))⟩,
    ⟨356, true, ((mkRat (73027) 500000))⟩,
    ⟨467, true, ((mkRat (61589) 500000))⟩,
    ⟨47, true, ((mkRat (486519) 1000000))⟩,
    ⟨49, true, ((mkRat (414537) 1000000))⟩,
    ⟨345, true, ((mkRat (166027) 500000))⟩,
    ⟨457, true, ((mkRat (180587) 500000))⟩,
    ⟨578, true, ((mkRat (57411) 500000))⟩,
    ⟨689, true, ((mkRat (6041) 50000))⟩,
    ⟨45, true, ((mkRat (103079) 500000))⟩,
    ⟨568, true, ((mkRat (65073) 500000))⟩,
    ⟨567, true, ((mkRat (36251) 250000))⟩,
    ⟨678, true, ((mkRat (50181) 500000))⟩,
    ⟨468, true, ((mkRat (7729) 62500))⟩,
    ⟨368, true, ((mkRat (15341) 50000))⟩,
    ⟨458, true, ((mkRat (34681) 100000))⟩,
    ⟨78, true, ((mkRat (79003) 500000))⟩,
    ⟨467, true, ((mkRat (123181) 1000000))⟩,
    ⟨457, true, ((mkRat (72237) 200000))⟩,
    ⟨578, true, ((mkRat (114823) 1000000))⟩,
    ⟨689, true, ((mkRat (120821) 1000000))⟩,
    ⟨568, true, ((mkRat (130147) 1000000))⟩,
    ⟨567, true, ((mkRat (72503) 500000))⟩,
    ⟨468, true, ((mkRat (24733) 200000))⟩,
    ⟨368, true, ((mkRat (306821) 1000000))⟩,
    ⟨458, true, ((mkRat (86703) 250000))⟩,
    ⟨467, true, ((mkRat (61591) 500000))⟩,
    ⟨457, true, ((mkRat (90297) 250000))⟩,
    ⟨568, true, ((mkRat (32537) 250000))⟩,
    ⟨567, true, ((mkRat (145007) 1000000))⟩,
    ⟨468, true, ((mkRat (61833) 500000))⟩,
    ⟨36, true, ((mkRat (170667) 500000))⟩]
theorem bittt_node_rpmpmmpppmmmmppStage1Records_eq : bittt_node_rpmpmmpppmmmmppStage1Records = bittt_node_rpmpmmpppmmmmppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmmppStage1Area0_checked :
    bittt_node_rpmpmmpppmmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 bittt_node_rpmpmmpppmmmmppStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Area1_checked :
    bittt_node_rpmpmmpppmmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 bittt_node_rpmpmmpppmmmmppStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Area2_checked :
    bittt_node_rpmpmmpppmmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 bittt_node_rpmpmmpppmmmmppStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Area3_checked :
    bittt_node_rpmpmmpppmmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 bittt_node_rpmpmmpppmmmmppStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Area4_checked :
    bittt_node_rpmpmmpppmmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 bittt_node_rpmpmmpppmmmmppStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Area5_checked :
    bittt_node_rpmpmmpppmmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 bittt_node_rpmpmmpppmmmmppStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Area6_checked :
    bittt_node_rpmpmmpppmmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 bittt_node_rpmpmmpppmmmmppStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Area7_checked :
    bittt_node_rpmpmmpppmmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 bittt_node_rpmpmmpppmmmmppStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Area8_checked :
    bittt_node_rpmpmmpppmmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 bittt_node_rpmpmmpppmmmmppStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Area9_checked :
    bittt_node_rpmpmmpppmmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 bittt_node_rpmpmmpppmmmmppStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Area10_checked :
    bittt_node_rpmpmmpppmmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 bittt_node_rpmpmmpppmmmmppStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Area11_checked :
    bittt_node_rpmpmmpppmmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 bittt_node_rpmpmmpppmmmmppStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Area12_checked :
    bittt_node_rpmpmmpppmmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 bittt_node_rpmpmmpppmmmmppStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Area13_checked :
    bittt_node_rpmpmmpppmmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 bittt_node_rpmpmmpppmmmmppStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Area14_checked :
    bittt_node_rpmpmmpppmmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 bittt_node_rpmpmmpppmmmmppStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Area15_checked :
    bittt_node_rpmpmmpppmmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 bittt_node_rpmpmmpppmmmmppStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Area16_checked :
    bittt_node_rpmpmmpppmmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 bittt_node_rpmpmmpppmmmmppStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Area17_checked :
    bittt_node_rpmpmmpppmmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 bittt_node_rpmpmmpppmmmmppStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Area18_checked :
    bittt_node_rpmpmmpppmmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 bittt_node_rpmpmmpppmmmmppStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Area19_checked :
    bittt_node_rpmpmmpppmmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 bittt_node_rpmpmmpppmmmmppStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Area20_checked :
    bittt_node_rpmpmmpppmmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 bittt_node_rpmpmmpppmmmmppStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Area21_checked :
    bittt_node_rpmpmmpppmmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 bittt_node_rpmpmmpppmmmmppStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Area22_checked :
    bittt_node_rpmpmmpppmmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 bittt_node_rpmpmmpppmmmmppStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Area23_checked :
    bittt_node_rpmpmmpppmmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 bittt_node_rpmpmmpppmmmmppStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Area24_checked :
    bittt_node_rpmpmmpppmmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 bittt_node_rpmpmmpppmmmmppStage1Records (288,10) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Area_checked :
    bittt_node_rpmpmmpppmmmmppStage1.area.check .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmmppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 10)] bittt_node_rpmpmmpppmmmmppStage1Records_eq (by decide +kernel) bittt_node_rpmpmmpppmmmmppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmppStage1Area0_checked, bittt_node_rpmpmmpppmmmmppStage1Area1_checked, bittt_node_rpmpmmpppmmmmppStage1Area2_checked, bittt_node_rpmpmmpppmmmmppStage1Area3_checked, bittt_node_rpmpmmpppmmmmppStage1Area4_checked, bittt_node_rpmpmmpppmmmmppStage1Area5_checked, bittt_node_rpmpmmpppmmmmppStage1Area6_checked, bittt_node_rpmpmmpppmmmmppStage1Area7_checked, bittt_node_rpmpmmpppmmmmppStage1Area8_checked, bittt_node_rpmpmmpppmmmmppStage1Area9_checked, bittt_node_rpmpmmpppmmmmppStage1Area10_checked, bittt_node_rpmpmmpppmmmmppStage1Area11_checked, bittt_node_rpmpmmpppmmmmppStage1Area12_checked, bittt_node_rpmpmmpppmmmmppStage1Area13_checked, bittt_node_rpmpmmpppmmmmppStage1Area14_checked, bittt_node_rpmpmmpppmmmmppStage1Area15_checked, bittt_node_rpmpmmpppmmmmppStage1Area16_checked, bittt_node_rpmpmmpppmmmmppStage1Area17_checked, bittt_node_rpmpmmpppmmmmppStage1Area18_checked, bittt_node_rpmpmmpppmmmmppStage1Area19_checked, bittt_node_rpmpmmpppmmmmppStage1Area20_checked, bittt_node_rpmpmmpppmmmmppStage1Area21_checked, bittt_node_rpmpmmpppmmmmppStage1Area22_checked, bittt_node_rpmpmmpppmmmmppStage1Area23_checked, bittt_node_rpmpmmpppmmmmppStage1Area24_checked]

theorem bittt_node_rpmpmmpppmmmmppStage1Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 bittt_node_rpmpmmpppmmmmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Factors1_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 bittt_node_rpmpmmpppmmmmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Factors2_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppStage1.coordinate.factors (16,6)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 bittt_node_rpmpmmpppmmmmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Factors_checked : bittt_node_rpmpmmpppmmmmppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 bittt_node_rpmpmmpppmmmmppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmppStage1Factors0_checked, bittt_node_rpmpmmpppmmmmppStage1Factors1_checked, bittt_node_rpmpmmpppmmmmppStage1Factors2_checked]

def bittt_node_rpmpmmpppmmmmppStage1CutData1 : List Cut := (bittt_node_rpmpmmpppmmmmppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppmmmmppStage1CutBox1 : Box := [((mkRat (499151) 1000000), (mkRat (445583) 500000)), ((mkRat (49953) 100000), (mkRat (445583) 500000)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (78971) 200000)), ((mkRat (241141) 1000000), (mkRat (302447) 500000)), ((mkRat (1471) 12500), (mkRat (255171) 500000)), ((mkRat (240311) 1000000), (mkRat (155777) 250000)), ((mkRat (5567) 15625), (mkRat (795513) 1000000)), ((mkRat (31709) 40000), 1), ((mkRat (798341) 1000000), (mkRat (440061) 500000)), ((mkRat (113103) 200000), (mkRat (880119) 1000000)), ((mkRat (918219) 1000000), 1), ((mkRat (488837) 1000000), (mkRat (430069) 500000)), ((mkRat (23381) 62500), (mkRat (741337) 1000000))]
theorem bittt_node_rpmpmmpppmmmmppStage1Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1CutData1 = some bittt_node_rpmpmmpppmmmmppStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppStage1CutData2 : List Cut := (bittt_node_rpmpmmpppmmmmppStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpppmmmmppStage1CutBox2 : Box := [((mkRat (499151) 1000000), (mkRat (11139) 12500)), ((mkRat (49953) 100000), (mkRat (445583) 500000)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (78971) 200000)), ((mkRat (241141) 1000000), (mkRat (302447) 500000)), ((mkRat (1471) 12500), (mkRat (255171) 500000)), ((mkRat (240311) 1000000), (mkRat (621027) 1000000)), ((mkRat (5567) 15625), (mkRat (795513) 1000000)), ((mkRat (792891) 1000000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918219) 1000000), 1), ((mkRat (488837) 1000000), (mkRat (430069) 500000)), ((mkRat (23381) 62500), (mkRat (741337) 1000000))]
theorem bittt_node_rpmpmmpppmmmmppStage1Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppStage1CutBox1 bittt_node_rpmpmmpppmmmmppStage1CutData2 = some bittt_node_rpmpmmpppmmmmppStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppStage1CutData3 : List Cut := (bittt_node_rpmpmmpppmmmmppStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpppmmmmppStage1CutBox3 : Box := [((mkRat (499151) 1000000), (mkRat (11139) 12500)), ((mkRat (49953) 100000), (mkRat (445583) 500000)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (78971) 200000)), ((mkRat (243917) 1000000), (mkRat (302447) 500000)), ((mkRat (29541) 250000), (mkRat (249091) 500000)), ((mkRat (120731) 500000), (mkRat (621027) 1000000)), ((mkRat (5567) 15625), (mkRat (795513) 1000000)), ((mkRat (792891) 1000000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918219) 1000000), 1), ((mkRat (488837) 1000000), (mkRat (43003) 50000)), ((mkRat (23381) 62500), (mkRat (741337) 1000000))]
theorem bittt_node_rpmpmmpppmmmmppStage1Cut3_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppStage1CutBox2 bittt_node_rpmpmmpppmmmmppStage1CutData3 = some bittt_node_rpmpmmpppmmmmppStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppStage1CutData4 : List Cut := (bittt_node_rpmpmmpppmmmmppStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpppmmmmppStage1CutBox4 : Box := [((mkRat (499151) 1000000), (mkRat (11139) 12500)), ((mkRat (49953) 100000), (mkRat (445583) 500000)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (78971) 200000)), ((mkRat (243917) 1000000), (mkRat (302447) 500000)), ((mkRat (29541) 250000), (mkRat (249091) 500000)), ((mkRat (120731) 500000), (mkRat (621027) 1000000)), ((mkRat (91633) 250000), (mkRat (159093) 200000)), ((mkRat (792891) 1000000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918219) 1000000), 1), ((mkRat (491589) 1000000), (mkRat (43003) 50000)), ((mkRat (23381) 62500), (mkRat (731623) 1000000))]
theorem bittt_node_rpmpmmpppmmmmppStage1Cut4_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppStage1CutBox3 bittt_node_rpmpmmpppmmmmppStage1CutData4 = some bittt_node_rpmpmmpppmmmmppStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppStage1CutData5 : List Cut := (bittt_node_rpmpmmpppmmmmppStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpppmmmmppStage1CutBox5 : Box := [((mkRat (49953) 100000), (mkRat (11139) 12500)), ((mkRat (49953) 100000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (243917) 1000000), (mkRat (604467) 1000000)), ((mkRat (29541) 250000), (mkRat (249091) 500000)), ((mkRat (120731) 500000), (mkRat (621027) 1000000)), ((mkRat (91633) 250000), (mkRat (159093) 200000)), ((mkRat (792891) 1000000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918219) 1000000), 1), ((mkRat (491589) 1000000), (mkRat (43003) 50000)), ((mkRat (187319) 500000), (mkRat (731623) 1000000))]
theorem bittt_node_rpmpmmpppmmmmppStage1Cut5_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppStage1CutBox4 bittt_node_rpmpmmpppmmmmppStage1CutData5 = some bittt_node_rpmpmmpppmmmmppStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppStage1CutData6 : List Cut := (bittt_node_rpmpmmpppmmmmppStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpppmmmmppStage1CutBox6 : Box := [((mkRat (49953) 100000), (mkRat (11139) 12500)), ((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (243917) 1000000), (mkRat (604467) 1000000)), ((mkRat (29541) 250000), (mkRat (249091) 500000)), ((mkRat (60547) 250000), (mkRat (621027) 1000000)), ((mkRat (91633) 250000), (mkRat (159093) 200000)), ((mkRat (79309) 100000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (491589) 1000000), (mkRat (214997) 250000)), ((mkRat (187319) 500000), (mkRat (731623) 1000000))]
theorem bittt_node_rpmpmmpppmmmmppStage1Cut6_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppStage1CutBox5 bittt_node_rpmpmmpppmmmmppStage1CutData6 = some bittt_node_rpmpmmpppmmmmppStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppStage1CutData7 : List Cut := (bittt_node_rpmpmmpppmmmmppStage1.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpppmmmmppStage1CutBox7 : Box := [((mkRat (49953) 100000), (mkRat (11139) 12500)), ((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (48841) 200000), (mkRat (604467) 1000000)), ((mkRat (59227) 500000), (mkRat (249051) 500000)), ((mkRat (60547) 250000), (mkRat (621027) 1000000)), ((mkRat (22913) 62500), (mkRat (159093) 200000)), ((mkRat (79309) 100000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (491589) 1000000), (mkRat (214997) 250000)), ((mkRat (187319) 500000), (mkRat (731593) 1000000))]
theorem bittt_node_rpmpmmpppmmmmppStage1Cut7_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppStage1CutBox6 bittt_node_rpmpmmpppmmmmppStage1CutData7 = some bittt_node_rpmpmmpppmmmmppStage1CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppStage1CutData8 : List Cut := (bittt_node_rpmpmmpppmmmmppStage1.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpppmmmmppStage1CutBox8 : Box := [((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (48841) 200000), (mkRat (604239) 1000000)), ((mkRat (59227) 500000), (mkRat (249051) 500000)), ((mkRat (60547) 250000), (mkRat (621027) 1000000)), ((mkRat (22913) 62500), (mkRat (159093) 200000)), ((mkRat (198291) 250000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (491809) 1000000), (mkRat (214997) 250000)), ((mkRat (374679) 1000000), (mkRat (731593) 1000000))]
theorem bittt_node_rpmpmmpppmmmmppStage1Cut8_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppStage1CutBox7 bittt_node_rpmpmmpppmmmmppStage1CutData8 = some bittt_node_rpmpmmpppmmmmppStage1CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppStage1CutData9 : List Cut := (bittt_node_rpmpmmpppmmmmppStage1.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpppmmmmppStage1CutBox9 : Box := [((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (122121) 500000), (mkRat (604239) 1000000)), ((mkRat (29621) 250000), (mkRat (24903) 50000)), ((mkRat (2423) 10000), (mkRat (621027) 1000000)), ((mkRat (366619) 1000000), (mkRat (159093) 200000)), ((mkRat (198291) 250000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (491809) 1000000), (mkRat (214997) 250000)), ((mkRat (374679) 1000000), (mkRat (731593) 1000000))]
theorem bittt_node_rpmpmmpppmmmmppStage1Cut9_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppStage1CutBox8 bittt_node_rpmpmmpppmmmmppStage1CutData9 = some bittt_node_rpmpmmpppmmmmppStage1CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppStage1CutData10 : List Cut := (bittt_node_rpmpmmpppmmmmppStage1.coordinate.updates.drop 45).take 2
def bittt_node_rpmpmmpppmmmmppStage1CutBox10 : Box := [((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (122121) 500000), (mkRat (75527) 125000)), ((mkRat (29621) 250000), (mkRat (24903) 50000)), ((mkRat (2423) 10000), (mkRat (621027) 1000000)), ((mkRat (366619) 1000000), (mkRat (159093) 200000)), ((mkRat (198291) 250000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (491833) 1000000), (mkRat (214997) 250000)), ((mkRat (374679) 1000000), (mkRat (731593) 1000000))]
theorem bittt_node_rpmpmmpppmmmmppStage1Cut10_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppStage1CutBox9 bittt_node_rpmpmmpppmmmmppStage1CutData10 = some bittt_node_rpmpmmpppmmmmppStage1CutBox10 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1.coordinate.updates = some bittt_node_rpmpmmpppmmmmppStage1.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppmmmmppStage1CutData1 ++ (bittt_node_rpmpmmpppmmmmppStage1CutData2 ++ (bittt_node_rpmpmmpppmmmmppStage1CutData3 ++ (bittt_node_rpmpmmpppmmmmppStage1CutData4 ++ (bittt_node_rpmpmmpppmmmmppStage1CutData5 ++ (bittt_node_rpmpmmpppmmmmppStage1CutData6 ++ (bittt_node_rpmpmmpppmmmmppStage1CutData7 ++ (bittt_node_rpmpmmpppmmmmppStage1CutData8 ++ (bittt_node_rpmpmmpppmmmmppStage1CutData9 ++ (bittt_node_rpmpmmpppmmmmppStage1CutData10)))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpppmmmmppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppmmmmppStage1CutBox10 = bittt_node_rpmpmmpppmmmmppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppmmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppStage1Input updates = some bittt_node_rpmpmmpppmmmmppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppmmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppStage1Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppStage1Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppStage1Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppStage1Cut9_checked (bittt_node_rpmpmmpppmmmmppStage1Cut10_checked)))))))))))

theorem bittt_node_rpmpmmpppmmmmppStage1Coordinate_checked :
    bittt_node_rpmpmmpppmmmmppStage1.coordinate.check .bittt bittt_node_rpmpmmpppmmmmppStage1Input bittt_node_rpmpmmpppmmmmppStage1Facts5 bittt_node_rpmpmmpppmmmmppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmmmmppStage1Factors_checked bittt_node_rpmpmmpppmmmmppStage1Cuts_checked

theorem bittt_node_rpmpmmpppmmmmppStage1_checked : bittt_node_rpmpmmpppmmmmppStage1.check .bittt bittt_node_rpmpmmpppmmmmppStage1Input (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmmmmppStage1Signs_checked bittt_node_rpmpmmpppmmmmppStage1Area_checked (bittt_node_rpmpmmpppmmmmppStage1Records_eq ▸ bittt_node_rpmpmmpppmmmmppStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
