module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmmmmmp of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rpmmmmmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-11889439313) 125000000000)),
    .box (0, 3, 8) true ((mkRat (-4769391337) 25000000000)),
    .box (0, 3, 9) true ((mkRat (-3818151639) 7812500000)),
    .box (0, 4, 6) false ((mkRat (-23313257701) 125000000000)),
    .box (0, 4, 8) false ((mkRat (-3334933311) 6250000000)),
    .box (0, 4, 9) false ((mkRat (-107232932361) 500000000000)),
    .box (0, 7, 8) false ((mkRat (52210447481) 1000000000000)),
    .box (0, 8, 9) true ((mkRat (-365045893) 250000000000)),
    .box (1, 2, 8) true ((mkRat (-96180921133) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-72868434133) 500000000000)),
    .box (1, 3, 8) true ((mkRat (56121594973) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-700369711) 200000000000)),
    .box (1, 6, 7) true ((mkRat (4492940127) 250000000000)),
    .box (1, 6, 9) true ((mkRat (26636321213) 500000000000)),
    .box (1, 7, 8) false ((mkRat (-46146597337) 500000000000)),
    .box (2, 4, 8) false ((mkRat (-4725948543) 50000000000)),
    .box (2, 4, 9) false ((mkRat (7178667727) 250000000000)),
    .box (2, 7, 9) true ((mkRat (-3302354913) 62500000000)),
    .box (2, 8, 9) true ((mkRat (31466929319) 500000000000)),
    .box (3, 6, 8) false ((mkRat (8019266773) 125000000000)),
    .box (4, 6, 9) true ((mkRat (5179495289) 62500000000)),
    .box (6, 8, 9) true ((mkRat (3182724781) 62500000000)),
    .support ⟨(1, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .support ⟨(3, 6, 8), [], 4, ((4, 6, 8), true)⟩ 7 4 true,
    .support ⟨(3, 6, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .quadrilateral ⟨(0, 2, 3, 7), [6, 8], 9, ((0, 7, 9), true), ((mkRat (992172923857) 1000000000000))⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨6, 0, 1, 2, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 0, 1, 7, 8⟩ ((6, 7, 8), false),
    .plucker ⟨6, 0, 2, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 1, 4, 9⟩ ((1, 8, 9), true),
    .capacity ⟨(2, 7, 9), [6], 8, ((2, 7, 8), false)⟩ true ((mkRat (572823708439) 1000000000000))],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (9084334451) 50000000000))),
    (.floor (0, 1, 3) false, ((mkRat (88807) 200000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (122820081) 312500000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (102293) 250000))),
    (.floor (0, 2, 7) true, ((mkRat (90698804501) 250000000000))),
    (.floor (0, 2, 8) true, ((mkRat (2016092737) 12500000000))),
    (.floor (0, 2, 9) true, ((mkRat (16336089807) 62500000000))),
    (.floor (0, 3, 4) true, ((mkRat (59420936863) 62500000000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.floor (0, 3, 8) true, ((mkRat (4769391337) 25000000000))),
    (.floor (0, 3, 9) true, ((mkRat (3818151639) 7812500000))),
    (.floor (0, 4, 7) false, ((mkRat (334169) 500000))),
    (.floor (0, 4, 8) false, ((mkRat (3334933311) 6250000000))),
    (.floor (0, 4, 9) false, ((mkRat (107232932361) 500000000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (12874602901) 100000000000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.floor (1, 3, 4) true, ((mkRat (78602347331) 500000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [8], ((mkRat (279) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (2, 8, 9) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (912637) 1000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (912637) 1000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (23191730463) 125000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (494196018737) 500000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (1404958321) 1562500000))),
    (.cap (0, 3, 9) true .box, ((mkRat (166246706997) 200000000000))),
    (.cap (0, 4, 6) false .box, ((mkRat (314112759627) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (454823939193) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (21371931741) 25000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (74409176251) 125000000000))),
    (.cap (0, 7, 8) false .box, ((mkRat (341342749) 625000000))),
    (.cap (0, 7, 9) true .box, ((mkRat (103707762333) 200000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (158049571367) 250000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (983960939467) 1000000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (886087) 1000000))),
    (.cap (1, 7, 8) false .box, ((mkRat (119330163267) 200000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (8258211889) 12500000000))),
    (.cap (2, 3, 9) true .box, ((mkRat (129844263441) 250000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (449049) 500000))),
    (.cap (2, 4, 9) false .box, ((mkRat (52077288183) 100000000000))),
    (.cap (2, 7, 9) true .box, ((mkRat (572823708439) 1000000000000))),
    (.cap (2, 8, 9) true .box, ((mkRat (429207968657) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (397896481263) 500000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (105505493003) 200000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (13602143259) 25000000000)))], #[⟨.relation (.fan (0, 3, 7) 8), [54, 43, 18], ⟨areaIndex (0, 3, 8), false, ((mkRat (263587) 500000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [73, 43, 45], ⟨areaIndex (7, 8, 9), false, ((mkRat (42691) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [10, 17, 11, 16, 60], ⟨areaIndex (0, 3, 6), true, ((mkRat (75331) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 7, 9⟩), [33, 8, 35, 6, 70], ⟨areaIndex (0, 2, 6), true, ((mkRat (12667) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [23, 77, 24, 9, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (61417) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [30, 9, 39, 4, 54], ⟨areaIndex (2, 3, 4), true, ((mkRat (183389) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [43, 12, 45, 10, 73], ⟨areaIndex (0, 3, 8), true, ((mkRat (208507) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 9⟩), [40, 25, 44, 23, 72], ⟨areaIndex (1, 3, 9), true, ((mkRat (68109) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [43, 82, 45, 25, 73], ⟨areaIndex (1, 3, 8), true, ((mkRat (73181) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [39, 45, 40, 43, 73], ⟨areaIndex (3, 4, 8), true, ((mkRat (138743) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [39, 2, 26, 9, 57], ⟨areaIndex (1, 3, 4), true, ((mkRat (168153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 8, 9⟩), [48, 2, 27, 14, 59], ⟨areaIndex (1, 4, 8), true, ((mkRat (24473) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [66, 56, 79, 5, 9], ⟨areaIndex (2, 4, 6), false, ((mkRat (95921) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 7, 8, 9⟩), [31, 48, 32, 47, 74], ⟨areaIndex (2, 4, 9), true, ((mkRat (166313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [39, 48, 84, 47, 74], ⟨areaIndex (3, 4, 9), true, ((mkRat (142339) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [39, 18, 43, 13, 54], ⟨areaIndex (4, 7, 8), true, ((mkRat (142231) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [39, 28, 44, 26, 64], ⟨areaIndex (4, 7, 9), true, ((mkRat (51061) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 7, 9⟩), [36, 45, 38, 43, 76], ⟨areaIndex (2, 3, 8), true, ((mkRat (101297) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 4, 7, 8⟩), [37, 48, 38, 91, 69], ⟨areaIndex (7, 8, 9), true, ((mkRat (20907) 200000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 9), [46, 4, 35, 9, 88, 77, 55], ⟨areaIndex (2, 4, 6), true, ((mkRat (146919) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 8 9), [48, 4, 38, 9, 88, 81, 55], ⟨areaIndex (2, 4, 8), true, ((mkRat (371233) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 2 3 6 9), [29, 15, 42, 5, 35, 9, 67], ⟨areaIndex (0, 4, 6), true, ((mkRat (70477) 250000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [39, 17, 43, 96, 84, 16, 74], ⟨areaIndex (0, 3, 6), true, ((mkRat (95263) 500000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 6), [80, 17, 79, 7, 94, 81, 58], ⟨areaIndex (2, 3, 6), true, ((mkRat (98909) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 7 9), [91, 20, 44, 21, 89, 22, 72], ⟨areaIndex (1, 2, 9), true, ((mkRat (12817) 62500))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [16, 83, 18, 24, 17, 25, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (22813) 200000))⟩⟩,
    ⟨.relation (.six 1 3 4 7 8 9), [93, 85, 48, 25, 91, 83, 74], ⟨areaIndex (1, 3, 9), true, ((mkRat (178403) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 2 4 8 9), [95, 28, 48, 22, 38, 26, 65], ⟨areaIndex (2, 4, 9), true, ((mkRat (8381) 40000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [84, 28, 48, 25, 45, 26, 65], ⟨areaIndex (3, 4, 9), true, ((mkRat (28859) 200000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 7 9), [25, 35, 28, 98, 101, 33, 73], ⟨areaIndex (1, 2, 6), true, ((mkRat (42809) 250000))⟩⟩,
    ⟨.relation (.six 2 6 3 4 7 9), [39, 35, 91, 98, 103, 33, 73], ⟨areaIndex (2, 4, 6), true, ((mkRat (166933) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 4 7 8 9), [90, 35, 48, 33, 91, 34, 87], ⟨areaIndex (7, 8, 9), true, ((mkRat (29061) 250000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 9), [85, 37, 103, 22, 27, 30, 68], ⟨areaIndex (1, 3, 9), true, ((mkRat (24079) 125000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 4 9), [9, 38, 103, 7, 15, 92, 55], ⟨areaIndex (2, 4, 8), true, ((mkRat (373243) 1000000))⟩⟩,
    ⟨.relation (.six 2 9 0 1 3 6), [1, 35, 24, 8, 97, 99, 67], ⟨areaIndex (0, 1, 6), true, ((mkRat (201539) 1000000))⟩⟩,
    ⟨.relation (.six 2 9 0 3 4 6), [9, 35, 79, 8, 97, 102, 67], ⟨areaIndex (0, 4, 6), true, ((mkRat (77229) 250000))⟩⟩,
    ⟨.relation (.six 2 9 1 3 6 8), [24, 38, 41, 99, 83, 35, 67], ⟨areaIndex (1, 6, 8), true, ((mkRat (22577) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [3, 103, 28, 9, 19, 85, 72], ⟨areaIndex (0, 1, 9), true, ((mkRat (101011) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 9), [78, 103, 35, 9, 8, 79, 66], ⟨areaIndex (0, 6, 9), true, ((mkRat (51141) 250000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 9), [33, 103, 37, 79, 35, 39, 66], ⟨areaIndex (6, 7, 9), true, ((mkRat (169879) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 1 2 7 9), [22, 48, 37, 86, 28, 108, 74], ⟨areaIndex (1, 2, 9), true, ((mkRat (11631) 50000))⟩⟩,
    ⟨.relation (.six 6 9 1 2 4 7), [21, 114, 26, 35, 22, 46, 68], ⟨areaIndex (1, 6, 9), true, ((mkRat (13231) 125000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 4 7), [21, 106, 26, 38, 22, 48, 68], ⟨areaIndex (1, 8, 9), true, ((mkRat (5871) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [24, 97, 109], ⟨areaIndex (0, 1, 3), true, ((mkRat (97013) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [80, 52, 53], ⟨areaIndex (0, 2, 4), false, ((mkRat (201787) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [39, 9, 54], ⟨areaIndex (0, 4, 7), true, ((mkRat (745561) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [39, 9, 57], ⟨areaIndex (0, 3, 7), true, ((mkRat (735087) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [84, 9, 75], ⟨areaIndex (0, 4, 8), true, ((mkRat (562303) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [103, 9, 55], ⟨areaIndex (0, 4, 9), true, ((mkRat (65949) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [16, 17, 100], ⟨areaIndex (0, 7, 8), true, ((mkRat (60013) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [17, 113, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (97641) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [34, 104, 111], ⟨areaIndex (1, 2, 8), true, ((mkRat (377121) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [28, 116, 114], ⟨areaIndex (1, 6, 7), true, ((mkRat (368727) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [28, 117, 106], ⟨areaIndex (1, 7, 8), true, ((mkRat (40833) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [98, 105, 79], ⟨areaIndex (2, 3, 4), true, ((mkRat (97169) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [92, 36, 43], ⟨areaIndex (2, 3, 7), true, ((mkRat (287297) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [33, 35, 114], ⟨areaIndex (2, 7, 9), true, ((mkRat (355879) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [43, 41, 100], ⟨areaIndex (3, 6, 7), true, ((mkRat (60013) 200000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [43, 45, 106], ⟨areaIndex (3, 7, 9), true, ((mkRat (75561) 250000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [91, 46, 114], ⟨areaIndex (4, 6, 7), true, ((mkRat (365001) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [91, 48, 106], ⟨areaIndex (4, 7, 8), true, ((mkRat (155683) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 24, 97, 109, 9, 85], ⟨areaIndex (3, 4, 6), true, ((mkRat (65993) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [50, 24, 97, 109, 122, 86, 84], ⟨areaIndex (4, 6, 8), true, ((mkRat (154237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [53, 136, 110, 97, 125, 45, 48], ⟨areaIndex (6, 8, 9), true, ((mkRat (26547) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [58, 137, 17, 110, 4, 129, 92], ⟨areaIndex (2, 3, 6), true, ((mkRat (32041) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [62, 139, 24, 104, 27, 102, 103], ⟨areaIndex (4, 6, 9), true, ((mkRat (24807) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 7, 8, true⟩, [63, 131, 28, 115, 128, 36], ⟨areaIndex (7, 8, 9), true, ((mkRat (126937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [64, 43, 128, 83, 50, 51], ⟨areaIndex (0, 1, 8), false, ((mkRat (816851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [64, 133, 28, 107, 50, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (203481) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [64, 133, 28, 107, 26, 39], ⟨areaIndex (4, 7, 9), true, ((mkRat (104561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 7), 9, 3, 6, true⟩, [65, 141, 117, 28, 24, 132, 41], ⟨areaIndex (3, 6, 9), true, ((mkRat (107) 800))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 9), 6, 0, 1, true⟩, [67, 145, 35, 139, 0, 118, 112], ⟨areaIndex (0, 1, 6), true, ((mkRat (241027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 9), 6, 0, 4, true⟩, [67, 145, 35, 139, 5, 9, 123], ⟨areaIndex (0, 4, 6), true, ((mkRat (106059) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 9), 6, 1, 4, true⟩, [67, 145, 35, 139, 21, 85, 27], ⟨areaIndex (1, 4, 6), true, ((mkRat (57831) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, false⟩, [68, 144, 131, 102, 119, 57], ⟨areaIndex (0, 4, 9), false, ((mkRat (537259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 2, 4, false⟩, [68, 144, 131, 102, 68], ⟨areaIndex (2, 4, 9), false, ((mkRat (218829) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, false⟩, [68, 144, 131, 102, 130, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (308451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 7, 8, true⟩, [68, 144, 131, 102, 36, 135], ⟨areaIndex (7, 8, 9), true, ((mkRat (2097) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 2, false⟩, [72, 135, 43, 84, 4, 5, 6], ⟨areaIndex (0, 2, 8), true, ((mkRat (88493) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [72, 135, 43, 84, 9, 121], ⟨areaIndex (0, 3, 8), true, ((mkRat (119633) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [72, 144, 151, 103, 24, 148, 127], ⟨areaIndex (1, 6, 9), true, ((mkRat (151779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 9, false⟩, [73, 152, 45, 43, 143, 61], ⟨areaIndex (0, 8, 9), false, ((mkRat (15459) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [73, 152, 45, 43, 25, 107], ⟨areaIndex (1, 3, 8), true, ((mkRat (39077) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [73, 152, 45, 43, 24, 127, 155], ⟨areaIndex (1, 6, 8), true, ((mkRat (151971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [73, 152, 45, 43, 39, 103], ⟨areaIndex (3, 4, 8), true, ((mkRat (73893) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 6, false⟩, [73, 152, 45, 43, 136, 134, 140], ⟨areaIndex (4, 6, 8), true, ((mkRat (84269) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 0, 2, false⟩, [74, 152, 48, 144, 5, 6, 153], ⟨areaIndex (0, 2, 9), true, ((mkRat (133009) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [74, 152, 48, 144, 21, 22, 126], ⟨areaIndex (1, 2, 9), true, ((mkRat (34137) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [74, 152, 48, 144, 85, 25, 157], ⟨areaIndex (1, 3, 9), true, ((mkRat (3924) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [74, 152, 48, 144, 148, 127, 158], ⟨areaIndex (1, 6, 9), true, ((mkRat (33179) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [74, 152, 48, 144, 39, 159], ⟨areaIndex (3, 4, 9), true, ((mkRat (5881) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [74, 152, 48, 144, 136, 132, 41], ⟨areaIndex (3, 6, 9), true, ((mkRat (138009) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [158, 146, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (242999) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [160, 147, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (342887) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [131, 162, 28], ⟨areaIndex (1, 2, 7), true, ((mkRat (28879) 40000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [139, 35, 166], ⟨areaIndex (2, 3, 9), true, ((mkRat (359173) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 8, 9) 6), [34, 35, 138], ⟨areaIndex (2, 8, 9), true, ((mkRat (63747) 200000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [43, 45, 152], ⟨areaIndex (3, 7, 9), true, ((mkRat (20013) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 120, 5, 121, 53], ⟨areaIndex (0, 2, 7), true, ((mkRat (18723) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [9, 17, 154, 147, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (55541) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [85, 174, 24, 9, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (27563) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [170, 9, 165, 4, 143], ⟨areaIndex (2, 3, 4), true, ((mkRat (54543) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [159, 121, 43, 9, 72], ⟨areaIndex (0, 3, 8), true, ((mkRat (247619) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [165, 177, 45, 9, 143], ⟨areaIndex (3, 4, 8), true, ((mkRat (153361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [43, 163, 45, 25, 73], ⟨areaIndex (1, 3, 8), true, ((mkRat (166621) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 7, 8, 9⟩), [130, 45, 170, 43, 73], ⟨areaIndex (2, 3, 8), true, ((mkRat (7123) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [165, 2, 27, 9, 149], ⟨areaIndex (1, 3, 4), true, ((mkRat (190023) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 8, 9⟩), [48, 2, 27, 168, 149], ⟨areaIndex (1, 4, 8), true, ((mkRat (67403) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [178, 123, 48, 9, 58], ⟨areaIndex (3, 4, 9), true, ((mkRat (150751) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [39, 28, 172, 26, 64], ⟨areaIndex (4, 7, 9), true, ((mkRat (106447) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 4, 7, 8⟩), [131, 48, 171, 184, 150], ⟨areaIndex (7, 8, 9), true, ((mkRat (19143) 125000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 9), [140, 4, 35, 9, 102, 174, 143], ⟨areaIndex (2, 4, 6), true, ((mkRat (35999) 200000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 8 9), [48, 4, 171, 9, 102, 177, 143], ⟨areaIndex (2, 4, 8), true, ((mkRat (11167) 25000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 6 9), [166, 153, 35, 177, 170, 17, 156], ⟨areaIndex (2, 3, 6), true, ((mkRat (3269) 25000))⟩⟩,
    ⟨.relation (.six 1 7 2 4 8 9), [187, 28, 48, 169, 171, 26, 65], ⟨areaIndex (2, 4, 9), true, ((mkRat (231839) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 7 9), [25, 35, 28, 188, 163, 33, 73], ⟨areaIndex (1, 2, 6), true, ((mkRat (94837) 500000))⟩⟩,
    ⟨.relation (.six 2 7 1 4 8 9), [182, 131, 48, 169, 27, 36, 68], ⟨areaIndex (1, 8, 9), true, ((mkRat (13781) 100000))⟩⟩,
    ⟨.relation (.six 2 9 0 1 6 8), [158, 161, 17, 162, 167, 35, 71], ⟨areaIndex (0, 1, 6), true, ((mkRat (64667) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [16, 178, 124, 175, 17, 39, 53], ⟨areaIndex (6, 7, 8), true, ((mkRat (121569) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 9), [33, 183, 131, 175, 35, 39, 66], ⟨areaIndex (6, 7, 9), true, ((mkRat (3018) 15625))⟩⟩,
    ⟨.relation (.six 4 8 1 2 7 9), [169, 48, 131, 182, 28, 187, 74], ⟨areaIndex (1, 2, 9), true, ((mkRat (287931) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [4, 160, 176, 17, 5, 41, 53], ⟨areaIndex (2, 6, 8), true, ((mkRat (47707) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [4, 140, 9, 35, 5, 166, 66], ⟨areaIndex (0, 6, 9), true, ((mkRat (7399) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [24, 174, 192], ⟨areaIndex (0, 1, 3), true, ((mkRat (71729) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [176, 52, 53], ⟨areaIndex (0, 2, 4), false, ((mkRat (368791) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [183, 9, 143], ⟨areaIndex (0, 4, 9), true, ((mkRat (287561) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [17, 197, 138], ⟨areaIndex (0, 8, 9), true, ((mkRat (462503) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [196, 190, 158], ⟨areaIndex (1, 2, 8), true, ((mkRat (437059) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 7, 9)), [131, 195, 28], ⟨areaIndex (1, 2, 7), true, ((mkRat (73681) 100000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [28, 164, 194], ⟨areaIndex (1, 6, 7), true, ((mkRat (452047) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [28, 191, 185], ⟨areaIndex (1, 7, 8), true, ((mkRat (191977) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [188, 186, 175], ⟨areaIndex (2, 3, 4), true, ((mkRat (44857) 100000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 9)), [188, 35, 166], ⟨areaIndex (2, 3, 9), true, ((mkRat (361769) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [180, 36, 43], ⟨areaIndex (2, 3, 7), true, ((mkRat (4687) 15625))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [33, 35, 194], ⟨areaIndex (2, 7, 9), true, ((mkRat (23697) 62500))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [43, 41, 193], ⟨areaIndex (3, 6, 7), true, ((mkRat (307569) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [43, 45, 185], ⟨areaIndex (3, 7, 9), true, ((mkRat (42393) 125000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [184, 48, 185], ⟨areaIndex (4, 7, 8), true, ((mkRat (352591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 24, 174, 192, 9, 181], ⟨areaIndex (3, 4, 6), true, ((mkRat (143139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [50, 24, 174, 192, 168, 182, 178], ⟨areaIndex (4, 6, 8), true, ((mkRat (19621) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, true⟩, [53, 213, 147, 174, 198, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (267203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [53, 213, 147, 174, 201, 45, 48], ⟨areaIndex (6, 8, 9), true, ((mkRat (146511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [143, 166, 197, 174, 2, 181, 27], ⟨areaIndex (1, 4, 6), true, ((mkRat (121223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [58, 214, 17, 147, 4, 206, 180], ⟨areaIndex (2, 3, 6), true, ((mkRat (142087) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [62, 218, 24, 190, 27, 189, 183], ⟨areaIndex (4, 6, 9), true, ((mkRat (523) 4000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 1, 2, true⟩, [63, 209, 28, 195, 63], ⟨areaIndex (1, 2, 9), false, ((mkRat (511809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 7, 8, true⟩, [63, 209, 28, 195, 205, 36], ⟨areaIndex (7, 8, 9), true, ((mkRat (156739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [64, 211, 28, 163, 50, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (162607) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [64, 211, 28, 163, 26, 39], ⟨areaIndex (4, 7, 9), true, ((mkRat (54217) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 7), 9, 3, 6, true⟩, [65, 221, 191, 28, 24, 210, 41], ⟨areaIndex (3, 6, 9), true, ((mkRat (142559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 9), 6, 0, 4, true⟩, [67, 224, 35, 218, 5, 9, 200], ⟨areaIndex (0, 4, 6), true, ((mkRat (439689) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, false⟩, [68, 223, 209, 189, 199, 57], ⟨areaIndex (0, 4, 9), false, ((mkRat (252423) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 2, 4, false⟩, [68, 223, 209, 189, 68], ⟨areaIndex (2, 4, 9), false, ((mkRat (25657) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 7, 8, true⟩, [68, 223, 209, 189, 36, 212], ⟨areaIndex (7, 8, 9), true, ((mkRat (80041) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 2, false⟩, [72, 212, 43, 178, 4, 5, 173], ⟨areaIndex (0, 2, 8), true, ((mkRat (18419) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [72, 212, 43, 178, 9, 121], ⟨areaIndex (0, 3, 8), true, ((mkRat (252769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [72, 223, 211, 183, 24, 217, 204], ⟨areaIndex (1, 6, 9), true, ((mkRat (173043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [73, 228, 45, 43, 24, 204, 231], ⟨areaIndex (1, 6, 8), true, ((mkRat (21301) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 3, false⟩, [73, 228, 45, 43, 208, 207], ⟨areaIndex (2, 3, 8), true, ((mkRat (5833) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [74, 228, 48, 223, 21, 203, 202], ⟨areaIndex (1, 2, 9), true, ((mkRat (294127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [74, 228, 48, 223, 181, 25, 179], ⟨areaIndex (1, 3, 9), true, ((mkRat (5273) 20000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [74, 228, 48, 223, 217, 204, 232], ⟨areaIndex (1, 6, 9), true, ((mkRat (46893) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [74, 228, 48, 223, 213, 210, 41], ⟨areaIndex (3, 6, 9), true, ((mkRat (36107) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [232, 215, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (530611) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [214, 225, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (728899) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [17, 197, 216], ⟨areaIndex (0, 8, 9), true, ((mkRat (476279) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [209, 234, 28], ⟨areaIndex (1, 2, 7), true, ((mkRat (766279) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [211, 235, 28], ⟨areaIndex (1, 3, 7), true, ((mkRat (347897) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [218, 186, 213], ⟨areaIndex (2, 3, 4), true, ((mkRat (465221) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [233, 36, 43], ⟨areaIndex (2, 3, 7), true, ((mkRat (15133) 50000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [218, 35, 237], ⟨areaIndex (2, 3, 9), true, ((mkRat (75903) 200000))⟩⟩,
    ⟨.relation (.fan (2, 8, 9) 6), [196, 35, 216], ⟨areaIndex (2, 8, 9), true, ((mkRat (13397) 40000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [43, 45, 228], ⟨areaIndex (3, 7, 9), true, ((mkRat (173041) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 8, 9⟩), [5, 240, 229, 200, 58], ⟨areaIndex (0, 2, 9), true, ((mkRat (289919) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [9, 17, 230, 225, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (116717) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [181, 249, 24, 9, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (72743) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [183, 230, 45, 9, 222], ⟨areaIndex (3, 4, 8), true, ((mkRat (77809) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 7, 8, 9⟩), [244, 45, 245, 43, 73], ⟨areaIndex (2, 3, 8), true, ((mkRat (120263) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [183, 2, 27, 9, 226], ⟨areaIndex (1, 3, 4), true, ((mkRat (202909) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 8, 9⟩), [48, 2, 27, 239, 226], ⟨areaIndex (1, 4, 8), true, ((mkRat (30281) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [251, 200, 48, 9, 58], ⟨areaIndex (3, 4, 9), true, ((mkRat (77887) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 7⟩), [189, 28, 209, 27, 220], ⟨areaIndex (4, 7, 9), true, ((mkRat (55511) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 4, 7, 8⟩), [209, 48, 246, 256, 227], ⟨areaIndex (7, 8, 9), true, ((mkRat (7059) 40000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 9), [219, 4, 35, 9, 189, 249, 222], ⟨areaIndex (2, 4, 6), true, ((mkRat (190271) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 8 9), [48, 4, 246, 9, 189, 230, 222], ⟨areaIndex (2, 4, 8), true, ((mkRat (94873) 200000))⟩⟩,
    ⟨.relation (.six 1 7 2 4 8 9), [259, 28, 48, 241, 246, 26, 65], ⟨areaIndex (2, 4, 9), true, ((mkRat (15349) 62500))⟩⟩,
    ⟨.relation (.six 2 6 1 3 7 9), [242, 35, 28, 218, 235, 33, 73], ⟨areaIndex (1, 2, 6), true, ((mkRat (194193) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 4 8 9), [254, 209, 48, 241, 27, 36, 68], ⟨areaIndex (1, 8, 9), true, ((mkRat (152899) 1000000))⟩⟩,
    ⟨.relation (.six 2 9 0 1 6 8), [232, 248, 17, 234, 238, 35, 71], ⟨areaIndex (0, 1, 6), true, ((mkRat (18363) 62500))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 9), [33, 255, 209, 250, 35, 39, 66], ⟨areaIndex (6, 7, 9), true, ((mkRat (50779) 250000))⟩⟩,
    ⟨.relation (.six 4 8 1 2 7 9), [241, 48, 209, 254, 28, 259, 74], ⟨areaIndex (1, 2, 9), true, ((mkRat (31757) 100000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [4, 214, 243, 17, 5, 41, 53], ⟨areaIndex (2, 6, 8), true, ((mkRat (20147) 200000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [4, 219, 9, 35, 5, 237, 66], ⟨areaIndex (0, 6, 9), true, ((mkRat (241689) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [24, 249, 263], ⟨areaIndex (0, 1, 3), true, ((mkRat (310121) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [243, 52, 53], ⟨areaIndex (0, 2, 4), false, ((mkRat (141741) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [255, 9, 222], ⟨areaIndex (0, 4, 9), true, ((mkRat (293473) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [17, 267, 216], ⟨areaIndex (0, 8, 9), true, ((mkRat (1203) 2500))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [218, 261, 24], ⟨areaIndex (1, 2, 3), true, ((mkRat (2683) 6250))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [247, 235, 28], ⟨areaIndex (1, 3, 7), true, ((mkRat (175683) 250000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [28, 236, 264], ⟨areaIndex (1, 6, 7), true, ((mkRat (60461) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [218, 258, 250], ⟨areaIndex (2, 3, 4), true, ((mkRat (119461) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [252, 36, 43], ⟨areaIndex (2, 3, 7), true, ((mkRat (306263) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [33, 35, 264], ⟨areaIndex (2, 7, 9), true, ((mkRat (97279) 250000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [43, 45, 257], ⟨areaIndex (3, 7, 9), true, ((mkRat (14499) 40000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [256, 48, 257], ⟨areaIndex (4, 7, 8), true, ((mkRat (380497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 24, 249, 263, 9, 253], ⟨areaIndex (3, 4, 6), true, ((mkRat (74391) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [50, 24, 249, 263, 239, 254, 251], ⟨areaIndex (4, 6, 8), true, ((mkRat (211609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [142, 232, 17, 263, 270, 27, 48], ⟨areaIndex (4, 6, 9), true, ((mkRat (134821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, true⟩, [53, 280, 225, 249, 268, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (7447) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [53, 280, 225, 249, 271, 45, 48], ⟨areaIndex (6, 8, 9), true, ((mkRat (30287) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [222, 237, 267, 249, 2, 253, 27], ⟨areaIndex (1, 4, 6), true, ((mkRat (15709) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [58, 281, 17, 225, 4, 275, 252], ⟨areaIndex (2, 3, 6), true, ((mkRat (18611) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [58, 281, 17, 225, 121, 39, 43], ⟨areaIndex (3, 6, 7), true, ((mkRat (158659) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 1, 2, true⟩, [63, 277, 28, 265, 63], ⟨areaIndex (1, 2, 9), false, ((mkRat (100369) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 1, 3, true⟩, [63, 277, 28, 265, 272, 64], ⟨areaIndex (1, 3, 9), false, ((mkRat (411353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [64, 278, 28, 235, 50, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (162569) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 7), 9, 3, 6, true⟩, [65, 257, 262, 28, 24, 287, 41], ⟨areaIndex (3, 6, 9), true, ((mkRat (37621) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 9), 6, 0, 4, true⟩, [67, 291, 35, 286, 5, 9, 270], ⟨areaIndex (0, 4, 6), true, ((mkRat (88937) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, false⟩, [68, 256, 277, 260, 269, 57], ⟨areaIndex (0, 4, 9), false, ((mkRat (7667) 15625))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 2, 4, false⟩, [68, 256, 277, 260, 68], ⟨areaIndex (2, 4, 9), false, ((mkRat (9949) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 2, false⟩, [72, 279, 43, 251, 4, 5, 173], ⟨areaIndex (0, 2, 8), true, ((mkRat (184989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [72, 279, 43, 251, 9, 121], ⟨areaIndex (0, 3, 8), true, ((mkRat (127427) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [72, 279, 43, 251, 54, 120], ⟨areaIndex (0, 7, 8), false, ((mkRat (531129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [73, 257, 45, 43, 273, 235], ⟨areaIndex (1, 3, 8), true, ((mkRat (170367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [73, 257, 45, 43, 24, 274, 236], ⟨areaIndex (1, 6, 8), true, ((mkRat (44637) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 9, false⟩, [73, 257, 45, 43, 289, 28], ⟨areaIndex (1, 8, 9), false, ((mkRat (781) 3125))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 3, false⟩, [73, 257, 45, 43, 276, 245], ⟨areaIndex (2, 3, 8), true, ((mkRat (60449) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [74, 257, 48, 256, 253, 273, 298], ⟨areaIndex (1, 3, 9), true, ((mkRat (135959) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [74, 257, 48, 256, 285, 274, 299], ⟨areaIndex (1, 6, 9), true, ((mkRat (24707) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [299, 283, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (142357) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [281, 292, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (374647) 500000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [17, 267, 284], ⟨areaIndex (0, 8, 9), true, ((mkRat (121531) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [277, 265, 28], ⟨areaIndex (1, 2, 7), true, ((mkRat (399843) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [278, 302, 28], ⟨areaIndex (1, 3, 7), true, ((mkRat (727393) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [64, 302, 28], ⟨areaIndex (3, 7, 9), false, ((mkRat (521169) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [286, 258, 280], ⟨areaIndex (2, 3, 4), true, ((mkRat (487941) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [301, 36, 43], ⟨areaIndex (2, 3, 7), true, ((mkRat (153449) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [286, 35, 291], ⟨areaIndex (2, 3, 9), true, ((mkRat (98093) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [258, 266, 281], ⟨areaIndex (2, 4, 8), true, ((mkRat (100523) 200000))⟩⟩,
    ⟨.relation (.fan (2, 8, 9) 6), [266, 35, 284], ⟨areaIndex (2, 8, 9), true, ((mkRat (34517) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 8, 9⟩), [5, 306, 295, 270, 58], ⟨areaIndex (0, 2, 9), true, ((mkRat (14809) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [9, 17, 296, 292, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (58999) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [253, 316, 24, 9, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (149351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [255, 296, 45, 9, 290], ⟨areaIndex (3, 4, 8), true, ((mkRat (9851) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 7, 8, 9⟩), [311, 45, 312, 43, 309], ⟨areaIndex (2, 3, 8), true, ((mkRat (124781) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [255, 2, 27, 9, 293], ⟨areaIndex (1, 3, 4), true, ((mkRat (52429) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 8, 9⟩), [48, 2, 27, 305, 293], ⟨areaIndex (1, 4, 8), true, ((mkRat (159639) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [318, 270, 48, 9, 58], ⟨areaIndex (3, 4, 9), true, ((mkRat (4923) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 7⟩), [260, 28, 277, 27, 288], ⟨areaIndex (4, 7, 9), true, ((mkRat (5881) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 8⟩), [314, 27, 48, 265, 300], ⟨areaIndex (2, 4, 9), true, ((mkRat (123309) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 4, 7, 8⟩), [277, 48, 314, 323, 294], ⟨areaIndex (7, 8, 9), true, ((mkRat (3859) 20000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 9), [282, 4, 35, 9, 324, 316, 290], ⟨areaIndex (2, 4, 6), true, ((mkRat (195803) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 2 4 8 9), [313, 28, 48, 307, 314, 26, 65], ⟨areaIndex (2, 4, 9), true, ((mkRat (256791) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 7 9), [308, 35, 28, 286, 302, 33, 309], ⟨areaIndex (1, 2, 6), true, ((mkRat (20489) 100000))⟩⟩,
    ⟨.relation (.six 2 7 1 4 8 9), [321, 277, 48, 307, 27, 36, 68], ⟨areaIndex (1, 8, 9), true, ((mkRat (32321) 200000))⟩⟩,
    ⟨.relation (.six 2 9 0 1 6 8), [299, 315, 17, 265, 304, 35, 71], ⟨areaIndex (0, 1, 6), true, ((mkRat (157701) 500000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 9), [33, 322, 277, 317, 35, 39, 66], ⟨areaIndex (6, 7, 9), true, ((mkRat (41567) 200000))⟩⟩,
    ⟨.relation (.six 4 8 1 2 7 9), [307, 48, 277, 321, 28, 313, 74], ⟨areaIndex (1, 2, 9), true, ((mkRat (33677) 100000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [4, 281, 310, 17, 5, 41, 53], ⟨areaIndex (2, 6, 8), true, ((mkRat (52161) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [4, 282, 9, 35, 5, 291, 66], ⟨areaIndex (0, 6, 9), true, ((mkRat (246013) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [299, 330, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (11739) 20000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [310, 52, 53], ⟨areaIndex (0, 2, 4), false, ((mkRat (137197) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [322, 9, 290], ⟨areaIndex (0, 4, 9), true, ((mkRat (11817) 40000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [17, 334, 284], ⟨areaIndex (0, 8, 9), true, ((mkRat (30653) 62500))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [286, 328, 24], ⟨areaIndex (1, 2, 3), true, ((mkRat (223389) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [28, 303, 331], ⟨areaIndex (1, 6, 7), true, ((mkRat (498491) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [286, 326, 317], ⟨areaIndex (2, 3, 4), true, ((mkRat (247021) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [319, 36, 43], ⟨areaIndex (2, 3, 7), true, ((mkRat (310781) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [68, 327, 323], ⟨areaIndex (2, 7, 9), false, ((mkRat (523687) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [33, 35, 331], ⟨areaIndex (2, 7, 9), true, ((mkRat (78767) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [72, 322, 323], ⟨areaIndex (3, 7, 9), false, ((mkRat (520637) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [43, 45, 325], ⟨areaIndex (3, 7, 9), true, ((mkRat (7579) 20000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [323, 48, 325], ⟨areaIndex (4, 7, 8), true, ((mkRat (40357) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 24, 316, 330, 9, 320], ⟨areaIndex (3, 4, 6), true, ((mkRat (18889) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [50, 24, 316, 330, 305, 321, 318], ⟨areaIndex (4, 6, 8), true, ((mkRat (3413) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [53, 348, 292, 316, 338, 45, 48], ⟨areaIndex (6, 8, 9), true, ((mkRat (38441) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [290, 291, 334, 316, 2, 320, 27], ⟨areaIndex (1, 4, 6), true, ((mkRat (32081) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 1, true⟩, [58, 349, 17, 292, 2, 335], ⟨areaIndex (0, 1, 6), true, ((mkRat (315433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 7, false⟩, [58, 349, 17, 292, 120, 297], ⟨areaIndex (0, 6, 7), false, ((mkRat (256531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [58, 349, 17, 292, 4, 341, 319], ⟨areaIndex (2, 3, 6), true, ((mkRat (3829) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [58, 349, 17, 292, 121, 39, 43], ⟨areaIndex (3, 6, 7), true, ((mkRat (161221) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [62, 354, 24, 328, 27, 327, 322], ⟨areaIndex (4, 6, 9), true, ((mkRat (13801) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 1, 3, true⟩, [63, 344, 28, 332, 339, 64], ⟨areaIndex (1, 3, 9), false, ((mkRat (8109) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [64, 346, 28, 302, 50, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (812719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 7), 9, 3, 6, true⟩, [65, 325, 329, 28, 24, 355, 41], ⟨areaIndex (3, 6, 9), true, ((mkRat (31029) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 9), 6, 0, 4, true⟩, [67, 359, 35, 354, 5, 9, 337], ⟨areaIndex (0, 4, 6), true, ((mkRat (446743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, false⟩, [68, 323, 344, 327, 336, 57], ⟨areaIndex (0, 4, 9), false, ((mkRat (30091) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 2, 4, false⟩, [68, 323, 344, 327, 68], ⟨areaIndex (2, 4, 9), false, ((mkRat (386643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 2, false⟩, [72, 347, 43, 318, 4, 5, 173], ⟨areaIndex (0, 2, 8), true, ((mkRat (37139) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [72, 347, 43, 318, 9, 121], ⟨areaIndex (0, 3, 8), true, ((mkRat (256699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 7, false⟩, [72, 347, 43, 318, 64, 26], ⟨areaIndex (1, 7, 8), false, ((mkRat (596167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [345, 325, 45, 43, 308, 302], ⟨areaIndex (1, 3, 8), true, ((mkRat (22313) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [345, 325, 45, 43, 24, 340, 303], ⟨areaIndex (1, 6, 8), true, ((mkRat (92063) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 9, false⟩, [345, 325, 45, 43, 357, 28], ⟨areaIndex (1, 8, 9), false, ((mkRat (243989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 3, false⟩, [345, 325, 45, 43, 342, 312], ⟨areaIndex (2, 3, 8), true, ((mkRat (62801) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 9, false⟩, [345, 325, 45, 43, 67, 343], ⟨areaIndex (2, 8, 9), false, ((mkRat (85709) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [74, 325, 48, 323, 320, 308, 366], ⟨areaIndex (1, 3, 9), true, ((mkRat (283393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [74, 325, 48, 323, 351, 340, 367], ⟨areaIndex (1, 6, 9), true, ((mkRat (203659) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [367, 352, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (592559) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [349, 360, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (30327) 40000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [17, 334, 350], ⟨areaIndex (0, 8, 9), true, ((mkRat (492777) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [344, 332, 28], ⟨areaIndex (1, 2, 7), true, ((mkRat (164721) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [346, 371, 28], ⟨areaIndex (1, 3, 7), true, ((mkRat (755343) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [64, 371, 28], ⟨areaIndex (3, 7, 9), false, ((mkRat (254847) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [28, 372, 331], ⟨areaIndex (1, 6, 7), true, ((mkRat (252247) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [354, 326, 348], ⟨areaIndex (2, 3, 4), true, ((mkRat (20003) 40000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [369, 36, 43], ⟨areaIndex (2, 3, 7), true, ((mkRat (155801) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [354, 35, 359], ⟨areaIndex (2, 3, 9), true, ((mkRat (80261) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [326, 333, 349], ⟨areaIndex (2, 4, 8), true, ((mkRat (518557) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 8, 9) 6), [333, 35, 350], ⟨areaIndex (2, 8, 9), true, ((mkRat (175543) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 8, 9⟩), [5, 375, 363, 337, 58], ⟨areaIndex (0, 2, 9), true, ((mkRat (30003) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [9, 17, 364, 360, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (118787) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [320, 386, 24, 9, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (75737) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [322, 364, 45, 9, 358], ⟨areaIndex (3, 4, 8), true, ((mkRat (158551) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [43, 371, 45, 377, 378], ⟨areaIndex (1, 3, 8), true, ((mkRat (18953) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 7, 8, 9⟩), [381, 45, 382, 43, 378], ⟨areaIndex (2, 3, 8), true, ((mkRat (65039) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [322, 2, 27, 9, 361], ⟨areaIndex (1, 3, 4), true, ((mkRat (107039) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 8, 9⟩), [48, 2, 27, 374, 361], ⟨areaIndex (1, 4, 8), true, ((mkRat (2569) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [388, 337, 48, 9, 58], ⟨areaIndex (3, 4, 9), true, ((mkRat (158219) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 8⟩), [384, 27, 48, 332, 368], ⟨areaIndex (2, 4, 9), true, ((mkRat (131093) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 7⟩), [393, 28, 346, 27, 357], ⟨areaIndex (4, 7, 9), true, ((mkRat (123213) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 4, 7, 8⟩), [344, 48, 384, 395, 362], ⟨areaIndex (7, 8, 9), true, ((mkRat (206611) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 9), [356, 4, 35, 9, 394, 386, 358], ⟨areaIndex (2, 4, 6), true, ((mkRat (50307) 250000))⟩⟩,
    ⟨.relation (.six 1 3 2 6 7 9), [33, 371, 344, 24, 35, 377, 62], ⟨areaIndex (6, 7, 9), true, ((mkRat (210739) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 2 4 8 9), [383, 28, 48, 376, 384, 26, 365], ⟨areaIndex (2, 4, 9), true, ((mkRat (13207) 50000))⟩⟩,
    ⟨.relation (.six 2 7 1 4 8 9), [392, 344, 48, 376, 27, 36, 68], ⟨areaIndex (1, 8, 9), true, ((mkRat (20877) 125000))⟩⟩,
    ⟨.relation (.six 2 9 0 1 6 8), [367, 385, 17, 332, 373, 35, 370], ⟨areaIndex (0, 1, 6), true, ((mkRat (66117) 200000))⟩⟩,
    ⟨.relation (.six 4 8 1 2 7 9), [376, 48, 344, 392, 28, 383, 74], ⟨areaIndex (1, 2, 9), true, ((mkRat (174213) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [4, 349, 380, 17, 5, 41, 53], ⟨areaIndex (2, 6, 8), true, ((mkRat (21221) 200000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [4, 356, 9, 35, 5, 359, 66], ⟨areaIndex (0, 6, 9), true, ((mkRat (249349) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [379, 401, 353], ⟨areaIndex (0, 1, 7), true, ((mkRat (144637) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [367, 401, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (607711) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [380, 52, 53], ⟨areaIndex (0, 2, 4), false, ((mkRat (673851) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [393, 9, 358], ⟨areaIndex (0, 4, 9), true, ((mkRat (148117) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [17, 404, 350], ⟨areaIndex (0, 8, 9), true, ((mkRat (496113) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [28, 372, 398], ⟨areaIndex (1, 6, 7), true, ((mkRat (253699) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [354, 397, 387], ⟨areaIndex (2, 3, 4), true, ((mkRat (252931) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [390, 36, 43], ⟨areaIndex (2, 3, 7), true, ((mkRat (158039) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [68, 399, 395], ⟨areaIndex (2, 7, 9), false, ((mkRat (102149) 200000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [33, 35, 398], ⟨areaIndex (2, 7, 9), true, ((mkRat (396739) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [43, 45, 396], ⟨areaIndex (3, 7, 9), true, ((mkRat (392611) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [395, 48, 396], ⟨areaIndex (4, 7, 8), true, ((mkRat (52853) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 24, 386, 401, 9, 391], ⟨areaIndex (3, 4, 6), true, ((mkRat (15261) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [50, 24, 386, 401, 374, 392, 388], ⟨areaIndex (4, 6, 8), true, ((mkRat (11059) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [53, 417, 360, 386, 409, 45, 48], ⟨areaIndex (6, 8, 9), true, ((mkRat (155241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [358, 359, 404, 386, 2, 391, 27], ⟨areaIndex (1, 4, 6), true, ((mkRat (130147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [58, 418, 17, 360, 4, 411, 390], ⟨areaIndex (2, 3, 6), true, ((mkRat (15729) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [58, 418, 17, 360, 121, 39, 43], ⟨areaIndex (3, 6, 7), true, ((mkRat (162253) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [64, 415, 28, 371, 50, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (162509) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 3, true⟩, [64, 415, 28, 371, 64], ⟨areaIndex (1, 3, 9), false, ((mkRat (100119) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 7), 9, 3, 6, true⟩, [365, 396, 400, 28, 24, 422, 41], ⟨areaIndex (3, 6, 9), true, ((mkRat (4933) 31250))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 9), 6, 0, 4, true⟩, [67, 425, 35, 421, 5, 9, 408], ⟨areaIndex (0, 4, 6), true, ((mkRat (89551) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, false⟩, [68, 395, 414, 399, 407, 57], ⟨areaIndex (0, 4, 9), false, ((mkRat (475457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 2, 4, false⟩, [68, 395, 414, 399, 68], ⟨areaIndex (2, 4, 9), false, ((mkRat (189073) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [72, 416, 43, 388, 9, 121], ⟨areaIndex (0, 3, 8), true, ((mkRat (257563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 7, false⟩, [72, 416, 43, 388, 64, 26], ⟨areaIndex (1, 7, 8), false, ((mkRat (297563) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [72, 395, 415, 393, 4, 5, 173], ⟨areaIndex (0, 2, 9), true, ((mkRat (60989) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [378, 396, 45, 43, 24, 410, 372], ⟨areaIndex (1, 6, 8), true, ((mkRat (188803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 9, false⟩, [378, 396, 45, 43, 424, 28], ⟨areaIndex (1, 8, 9), false, ((mkRat (59341) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 3, false⟩, [378, 396, 45, 43, 412, 382], ⟨areaIndex (2, 3, 8), true, ((mkRat (26179) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 9, false⟩, [378, 396, 45, 43, 67, 413], ⟨areaIndex (2, 8, 9), false, ((mkRat (105759) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 0, 1, true⟩, [74, 396, 48, 395, 2, 405, 406], ⟨areaIndex (0, 1, 9), true, ((mkRat (58511) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 0, 4, true⟩, [74, 396, 48, 395, 120, 374], ⟨areaIndex (0, 4, 9), true, ((mkRat (299133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [74, 396, 48, 395, 391, 377, 389], ⟨areaIndex (1, 3, 9), true, ((mkRat (59113) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [74, 396, 48, 395, 420, 410, 432], ⟨areaIndex (1, 6, 9), true, ((mkRat (207913) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [432, 401, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (153097) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [425, 386, 404], ⟨areaIndex (0, 3, 9), true, ((mkRat (644779) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [418, 426, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (152387) 200000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [17, 404, 419], ⟨areaIndex (0, 8, 9), true, ((mkRat (49759) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [414, 402, 28], ⟨areaIndex (1, 2, 7), true, ((mkRat (167633) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [415, 438, 28], ⟨areaIndex (1, 3, 7), true, ((mkRat (97647) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [64, 438, 28], ⟨areaIndex (3, 7, 9), false, ((mkRat (248761) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [421, 397, 417], ⟨areaIndex (2, 3, 4), true, ((mkRat (63891) 125000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [434, 36, 43], ⟨areaIndex (2, 3, 7), true, ((mkRat (63379) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [421, 35, 425], ⟨areaIndex (2, 3, 9), true, ((mkRat (204073) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [397, 403, 418], ⟨areaIndex (2, 4, 8), true, ((mkRat (528513) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 8, 9) 6), [403, 35, 419], ⟨areaIndex (2, 8, 9), true, ((mkRat (177173) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [9, 17, 429, 426, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (23833) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [391, 452, 24, 9, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (152787) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [43, 441, 45, 121, 446], ⟨areaIndex (0, 3, 8), true, ((mkRat (257933) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [43, 438, 45, 445, 446], ⟨areaIndex (1, 3, 8), true, ((mkRat (201271) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 7, 8, 9⟩), [448, 45, 449, 43, 446], ⟨areaIndex (2, 3, 8), true, ((mkRat (135529) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [39, 45, 393, 43, 446], ⟨areaIndex (3, 4, 8), true, ((mkRat (79651) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [393, 2, 27, 9, 427], ⟨areaIndex (1, 3, 4), true, ((mkRat (13557) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 8, 9⟩), [48, 2, 27, 442, 427], ⟨areaIndex (1, 4, 8), true, ((mkRat (83613) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [457, 437, 48, 9, 58], ⟨areaIndex (3, 4, 9), true, ((mkRat (15917) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 8⟩), [48, 436, 27, 443, 433], ⟨areaIndex (0, 4, 9), true, ((mkRat (309581) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 8⟩), [451, 27, 48, 402, 433], ⟨areaIndex (2, 4, 9), true, ((mkRat (68837) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 8⟩), [451, 27, 48, 402, 428], ⟨areaIndex (1, 8, 9), true, ((mkRat (172837) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 7⟩), [460, 28, 415, 27, 424], ⟨areaIndex (4, 7, 9), true, ((mkRat (16017) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 4, 6, 8⟩), [48, 439, 27, 419, 433], ⟨areaIndex (4, 6, 9), true, ((mkRat (35571) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 4, 7, 8⟩), [414, 48, 451, 464, 428], ⟨areaIndex (7, 8, 9), true, ((mkRat (217643) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 9), [465, 4, 35, 9, 462, 452, 423], ⟨areaIndex (2, 4, 6), true, ((mkRat (25733) 125000))⟩⟩,
    ⟨.relation (.six 1 3 2 6 7 9), [33, 438, 414, 24, 35, 445, 62], ⟨areaIndex (6, 7, 9), true, ((mkRat (216757) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [457, 28, 48, 445, 45, 26, 430], ⟨areaIndex (3, 4, 9), true, ((mkRat (161501) 1000000))⟩⟩,
    ⟨.relation (.six 2 9 0 1 6 8), [432, 431, 17, 402, 440, 35, 435], ⟨areaIndex (0, 1, 6), true, ((mkRat (347323) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 1 2 7 9), [444, 48, 414, 459, 28, 450, 74], ⟨areaIndex (1, 2, 9), true, ((mkRat (355543) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [4, 418, 447, 17, 5, 41, 53], ⟨areaIndex (2, 6, 8), true, ((mkRat (26851) 250000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [4, 465, 9, 35, 5, 425, 66], ⟨areaIndex (0, 6, 9), true, ((mkRat (251629) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [447, 52, 53], ⟨areaIndex (0, 2, 4), false, ((mkRat (331399) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [425, 452, 473], ⟨areaIndex (0, 3, 9), true, ((mkRat (129563) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [17, 473, 419], ⟨areaIndex (0, 8, 9), true, ((mkRat (49987) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 8)), [43, 64, 455], ⟨areaIndex (1, 7, 8), false, ((mkRat (73977) 125000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [28, 439, 468], ⟨areaIndex (1, 6, 7), true, ((mkRat (51767) 100000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [421, 467, 453], ⟨areaIndex (2, 3, 4), true, ((mkRat (515941) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [68, 462, 464], ⟨areaIndex (2, 7, 9), false, ((mkRat (247307) 500000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [33, 35, 468], ⟨areaIndex (2, 7, 9), true, ((mkRat (402757) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [43, 45, 466], ⟨areaIndex (3, 7, 9), true, ((mkRat (403643) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [464, 48, 466], ⟨areaIndex (4, 7, 8), true, ((mkRat (438779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 24, 452, 470, 9, 458], ⟨areaIndex (3, 4, 6), true, ((mkRat (153527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [50, 24, 452, 470, 442, 459, 457], ⟨areaIndex (4, 6, 8), true, ((mkRat (222781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [53, 484, 426, 452, 476, 45, 48], ⟨areaIndex (6, 8, 9), true, ((mkRat (156199) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [423, 425, 473, 452, 2, 458, 27], ⟨areaIndex (1, 4, 6), true, ((mkRat (131373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 3, false⟩, [58, 485, 17, 426, 9, 454], ⟨areaIndex (0, 3, 6), true, ((mkRat (59631) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [58, 485, 17, 426, 4, 479, 456], ⟨areaIndex (2, 3, 6), true, ((mkRat (32257) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [58, 485, 17, 426, 121, 39, 43], ⟨areaIndex (3, 6, 7), true, ((mkRat (325709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 7, true⟩, [64, 482, 28, 438, 51, 121], ⟨areaIndex (0, 7, 9), false, ((mkRat (217639) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 3, true⟩, [64, 482, 28, 438, 64], ⟨areaIndex (1, 3, 9), false, ((mkRat (97361) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 7), 9, 3, 6, true⟩, [477, 466, 463, 28, 24, 490, 41], ⟨areaIndex (3, 6, 9), true, ((mkRat (160961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 9), 6, 0, 4, true⟩, [67, 493, 35, 489, 5, 9, 461], ⟨areaIndex (0, 4, 6), true, ((mkRat (1821) 4000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 3, true⟩, [68, 464, 481, 462, 4, 53, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (25211) 31250))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, false⟩, [68, 464, 481, 462, 474, 57], ⟨areaIndex (0, 4, 9), false, ((mkRat (466493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 2, 4, false⟩, [68, 464, 481, 462, 68], ⟨areaIndex (2, 4, 9), false, ((mkRat (73441) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 4, 7, false⟩, [68, 464, 481, 462, 68], ⟨areaIndex (4, 7, 9), false, ((mkRat (219993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 2, false⟩, [72, 483, 43, 457, 4, 5, 173], ⟨areaIndex (0, 2, 8), true, ((mkRat (46573) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [72, 464, 482, 469, 4, 5, 173], ⟨areaIndex (0, 2, 9), true, ((mkRat (310489) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, false⟩, [446, 466, 45, 43, 121, 475], ⟨areaIndex (0, 3, 8), true, ((mkRat (517) 2000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 9, false⟩, [446, 466, 45, 43, 495, 491], ⟨areaIndex (0, 8, 9), false, ((mkRat (586511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [446, 466, 45, 43, 24, 478, 439], ⟨areaIndex (1, 6, 8), true, ((mkRat (96931) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 9, false⟩, [446, 466, 45, 43, 492, 28], ⟨areaIndex (1, 8, 9), false, ((mkRat (113233) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 9, false⟩, [446, 466, 45, 43, 67, 480], ⟨areaIndex (2, 8, 9), false, ((mkRat (417663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [446, 466, 45, 43, 72, 498], ⟨areaIndex (4, 7, 8), false, ((mkRat (539407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [506, 466, 48, 464, 458, 445, 455], ⟨areaIndex (1, 3, 9), true, ((mkRat (76891) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [506, 466, 48, 464, 487, 478, 503], ⟨areaIndex (1, 6, 9), true, ((mkRat (212819) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [503, 470, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (126837) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [493, 488, 473], ⟨areaIndex (0, 3, 9), true, ((mkRat (325557) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [485, 494, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (771031) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [17, 473, 486], ⟨areaIndex (0, 8, 9), true, ((mkRat (125207) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [481, 471, 28], ⟨areaIndex (1, 2, 7), true, ((mkRat (8513) 10000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [482, 507, 28], ⟨areaIndex (1, 3, 7), true, ((mkRat (804207) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [64, 507, 28], ⟨areaIndex (3, 7, 9), false, ((mkRat (485523) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [489, 467, 484], ⟨areaIndex (2, 3, 4), true, ((mkRat (130169) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [467, 472, 485], ⟨areaIndex (2, 4, 8), true, ((mkRat (536049) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 8, 9) 6), [472, 35, 486], ⟨areaIndex (2, 8, 9), true, ((mkRat (356603) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [515, 43, 45], ⟨areaIndex (7, 8, 9), false, ((mkRat (299523) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [9, 17, 501, 494, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (241087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [43, 510, 45, 121, 515], ⟨areaIndex (0, 3, 8), true, ((mkRat (265521) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [43, 507, 45, 514, 515], ⟨areaIndex (1, 3, 8), true, ((mkRat (42591) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [39, 45, 469, 43, 515], ⟨areaIndex (3, 4, 8), true, ((mkRat (163867) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 6, 7, 8, 9⟩), [43, 493, 45, 490, 515], ⟨areaIndex (3, 6, 8), true, ((mkRat (93219) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [516, 2, 458, 5, 53], ⟨areaIndex (1, 2, 4), true, ((mkRat (34697) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [469, 2, 27, 9, 496], ⟨areaIndex (1, 3, 4), true, ((mkRat (44347) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 8, 9⟩), [48, 2, 27, 511, 496], ⟨areaIndex (1, 4, 8), true, ((mkRat (172253) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [523, 461, 48, 9, 58], ⟨areaIndex (3, 4, 9), true, ((mkRat (16277) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 7, 9⟩), [43, 48, 45, 483, 519], ⟨areaIndex (3, 4, 8), true, ((mkRat (82557) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 8⟩), [518, 27, 48, 471, 504], ⟨areaIndex (2, 4, 9), true, ((mkRat (9139) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 8⟩), [518, 27, 48, 471, 497], ⟨areaIndex (1, 8, 9), true, ((mkRat (180361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 7⟩), [528, 28, 482, 27, 492], ⟨areaIndex (4, 7, 9), true, ((mkRat (6763) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 4, 6, 8⟩), [48, 508, 27, 486, 504], ⟨areaIndex (4, 6, 9), true, ((mkRat (7577) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 4, 7, 8⟩), [481, 48, 518, 532, 497], ⟨areaIndex (7, 8, 9), true, ((mkRat (116679) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [24, 512, 508, 521, 507, 17, 142], ⟨areaIndex (3, 6, 9), true, ((mkRat (80607) 500000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 9), [533, 499, 35, 511, 530, 17, 502], ⟨areaIndex (2, 4, 6), true, ((mkRat (216763) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 2 6 7 9), [33, 507, 481, 24, 35, 514, 62], ⟨areaIndex (6, 7, 9), true, ((mkRat (44559) 200000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 7 9), [514, 35, 28, 489, 507, 33, 515], ⟨areaIndex (1, 2, 6), true, ((mkRat (30481) 125000))⟩⟩,
    ⟨.relation (.six 2 9 0 1 6 8), [503, 500, 17, 471, 509, 35, 505], ⟨areaIndex (0, 1, 6), true, ((mkRat (22781) 62500))⟩⟩,
    ⟨.relation (.six 4 8 1 2 7 9), [513, 48, 481, 527, 28, 517, 506], ⟨areaIndex (1, 2, 9), true, ((mkRat (36781) 100000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [4, 485, 516, 17, 5, 524, 53], ⟨areaIndex (2, 6, 8), true, ((mkRat (1696) 15625))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [4, 533, 9, 35, 5, 535, 66], ⟨areaIndex (0, 6, 9), true, ((mkRat (63753) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [17, 542, 486], ⟨areaIndex (0, 8, 9), true, ((mkRat (504211) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [541, 538, 503], ⟨areaIndex (1, 2, 8), true, ((mkRat (273127) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 7, 9)), [481, 540, 28], ⟨areaIndex (1, 2, 7), true, ((mkRat (863567) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [536, 541, 485], ⟨areaIndex (2, 4, 8), true, ((mkRat (68511) 125000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [33, 35, 537], ⟨areaIndex (2, 7, 9), true, ((mkRat (81759) 200000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [43, 45, 534], ⟨areaIndex (3, 7, 9), true, ((mkRat (209679) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [50, 24, 520, 539, 511, 527, 529], ⟨areaIndex (4, 6, 8), true, ((mkRat (28593) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 8, 9, false⟩, [50, 24, 520, 539, 543, 531, 45], ⟨areaIndex (6, 8, 9), true, ((mkRat (157981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 8, false⟩, [58, 549, 17, 494, 499, 546], ⟨areaIndex (2, 6, 8), true, ((mkRat (3421) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 3, true⟩, [64, 548, 28, 507, 64], ⟨areaIndex (1, 3, 9), false, ((mkRat (373729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 2, 4, false⟩, [68, 532, 547, 530, 68], ⟨areaIndex (2, 4, 9), false, ((mkRat (354043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 4, 7, false⟩, [68, 532, 547, 530, 68], ⟨areaIndex (4, 7, 9), false, ((mkRat (39371) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 9, false⟩, [515, 534, 45, 43, 552, 28], ⟨areaIndex (1, 8, 9), false, ((mkRat (212743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [515, 534, 45, 43, 72, 554], ⟨areaIndex (4, 7, 8), false, ((mkRat (264319) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [556, 534, 48, 532, 525, 545, 544], ⟨areaIndex (1, 2, 9), true, ((mkRat (7411) 20000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [556, 534, 48, 532, 526, 514, 522], ⟨areaIndex (1, 3, 9), true, ((mkRat (160423) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [548, 558, 28], ⟨areaIndex (1, 3, 7), true, ((mkRat (208301) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [64, 558, 28], ⟨areaIndex (3, 7, 9), false, ((mkRat (472241) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 8, 9) 6), [551, 35, 550], ⟨areaIndex (2, 8, 9), true, ((mkRat (360453) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [560, 43, 45], ⟨areaIndex (7, 8, 9), false, ((mkRat (286241) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [43, 558, 45, 559, 560], ⟨areaIndex (1, 3, 8), true, ((mkRat (22727) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 8⟩), [561, 27, 48, 557, 553], ⟨areaIndex (1, 8, 9), true, ((mkRat (192019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 8⟩), [553, 555, 561, 27, 48], ⟨areaIndex (1, 2, 9), false, ((mkRat (224721) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 7, 8⟩), [547, 564, 561, 28, 565], ⟨areaIndex (7, 8, 9), true, ((mkRat (249239) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 4, 7, 8⟩), [48, 28, 27, 566, 555], ⟨areaIndex (4, 7, 9), true, ((mkRat (18701) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 4, 7, 8⟩), [547, 48, 561, 567, 553], ⟨areaIndex (7, 8, 9), true, ((mkRat (129849) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [548, 48, 45, 567, 562], ⟨areaIndex (3, 4, 9), true, ((mkRat (184857) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [28, 564, 568], ⟨areaIndex (1, 7, 8), true, ((mkRat (544717) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [72, 569, 567], ⟨areaIndex (3, 7, 9), false, ((mkRat (28833) 62500))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [43, 571, 45], ⟨areaIndex (7, 8, 9), false, ((mkRat (4302) 15625))⟩⟩]⟩, .baryZero ⟨(1, 3, 7), 8, 8, 9, false⟩ [64, 43, 570, 563, 564, 45, 572]⟩

def mmpm_node_rpmmmmmpEndInput : Box := [((mkRat (88807) 200000), (mkRat (912637) 1000000)), ((mkRat (102293) 250000), (mkRat (816409) 1000000)), ((mkRat (113913) 1000000), (mkRat (28407) 125000)), ((mkRat (50951) 500000), (mkRat (108391) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (158543) 500000), (mkRat (653041) 1000000)), ((mkRat (243523) 1000000), (mkRat (150589) 250000)), ((mkRat (2766) 3125), 1), ((mkRat (886657) 1000000), 1), ((mkRat (674567) 1000000), (mkRat (179009) 200000)), ((mkRat (19709) 50000), (mkRat (8129) 12500)), ((mkRat (80931) 200000), (mkRat (41273) 62500)), ((mkRat (159699) 250000), (mkRat (877329) 1000000))]

def mmpm_node_rpmmmmmpEndFacts0 : List SFact := (Bracket.fact (2, 6, 9) true :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))))

def mmpm_node_rpmmmmmpEndSignData1 : List SignStep := (mmpm_node_rpmmmmmpEnd.signs.drop 0).take 8
def mmpm_node_rpmmmmmpEndFacts1 : List SFact := mmpm_node_rpmmmmmpEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmmmpEndFacts0
theorem mmpm_node_rpmmmmmpEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts0 mmpm_node_rpmmmmmpEndSignData1 = some mmpm_node_rpmmmmmpEndFacts1 := by
  decide +kernel

def mmpm_node_rpmmmmmpEndSignData2 : List SignStep := (mmpm_node_rpmmmmmpEnd.signs.drop 8).take 8
def mmpm_node_rpmmmmmpEndFacts2 : List SFact := mmpm_node_rpmmmmmpEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmmmpEndFacts1
theorem mmpm_node_rpmmmmmpEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts1 mmpm_node_rpmmmmmpEndSignData2 = some mmpm_node_rpmmmmmpEndFacts2 := by
  decide +kernel

def mmpm_node_rpmmmmmpEndSignData3 : List SignStep := (mmpm_node_rpmmmmmpEnd.signs.drop 16).take 8
def mmpm_node_rpmmmmmpEndFacts3 : List SFact := mmpm_node_rpmmmmmpEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmmmpEndFacts2
theorem mmpm_node_rpmmmmmpEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts2 mmpm_node_rpmmmmmpEndSignData3 = some mmpm_node_rpmmmmmpEndFacts3 := by
  decide +kernel

def mmpm_node_rpmmmmmpEndSignData4 : List SignStep := (mmpm_node_rpmmmmmpEnd.signs.drop 24).take 8
def mmpm_node_rpmmmmmpEndFacts4 : List SFact := mmpm_node_rpmmmmmpEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmmmpEndFacts3
theorem mmpm_node_rpmmmmmpEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts3 mmpm_node_rpmmmmmpEndSignData4 = some mmpm_node_rpmmmmmpEndFacts4 := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndSigns_checked :
    replaySigns .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts0 mmpm_node_rpmmmmmpEnd.signs = some mmpm_node_rpmmmmmpEndFacts4 := by
  let chunks := mmpm_node_rpmmmmmpEndSignData1 ++ (mmpm_node_rpmmmmmpEndSignData2 ++ (mmpm_node_rpmmmmmpEndSignData3 ++ (mmpm_node_rpmmmmmpEndSignData4)))
  have hSteps : chunks = mmpm_node_rpmmmmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts0 steps = some mmpm_node_rpmmmmmpEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rpmmmmmpEndSigns1_checked (replaySigns_compose mmpm_node_rpmmmmmpEndSigns2_checked (replaySigns_compose mmpm_node_rpmmmmmpEndSigns3_checked (mmpm_node_rpmmmmmpEndSigns4_checked))))

theorem mmpm_node_rpmmmmmpEndSeeds0_checked :
    (listSlice mmpm_node_rpmmmmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndSeeds1_checked :
    (listSlice mmpm_node_rpmmmmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndSeeds2_checked :
    (listSlice mmpm_node_rpmmmmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndSeeds3_checked :
    (listSlice mmpm_node_rpmmmmmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndSeeds4_checked :
    (listSlice mmpm_node_rpmmmmmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndSeeds5_checked :
    (listSlice mmpm_node_rpmmmmmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndSeeds6_checked :
    (listSlice mmpm_node_rpmmmmmpEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndSeeds7_checked :
    (listSlice mmpm_node_rpmmmmmpEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndSeeds8_checked :
    (listSlice mmpm_node_rpmmmmmpEnd.area.seeds (64,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndSeeds9_checked :
    (listSlice mmpm_node_rpmmmmmpEnd.area.seeds (72,3)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndSeeds_checked : mmpm_node_rpmmmmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmmmmmpEndSeeds0_checked, mmpm_node_rpmmmmmpEndSeeds1_checked, mmpm_node_rpmmmmmpEndSeeds2_checked, mmpm_node_rpmmmmmpEndSeeds3_checked, mmpm_node_rpmmmmmpEndSeeds4_checked, mmpm_node_rpmmmmmpEndSeeds5_checked, mmpm_node_rpmmmmmpEndSeeds6_checked, mmpm_node_rpmmmmmpEndSeeds7_checked, mmpm_node_rpmmmmmpEndSeeds8_checked, mmpm_node_rpmmmmmpEndSeeds9_checked]

def mmpm_node_rpmmmmmpEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (9084334451) 50000000000))⟩,
    ⟨13, true, ((mkRat (88807) 200000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (122820081) 312500000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (102293) 250000))⟩,
    ⟨27, true, ((mkRat (90698804501) 250000000000))⟩,
    ⟨28, true, ((mkRat (2016092737) 12500000000))⟩,
    ⟨29, true, ((mkRat (16336089807) 62500000000))⟩,
    ⟨34, true, ((mkRat (59420936863) 62500000000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (4769391337) 25000000000))⟩,
    ⟨39, true, ((mkRat (3818151639) 7812500000))⟩,
    ⟨47, true, ((mkRat (334169) 500000))⟩,
    ⟨48, true, ((mkRat (3334933311) 6250000000))⟩,
    ⟨49, true, ((mkRat (107232932361) 500000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (12874602901) 100000000000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨134, true, ((mkRat (78602347331) 500000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (279) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨248, true, ((mkRat (279) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨279, true, ((mkRat (279) 1000))⟩,
    ⟨289, true, ((mkRat (279) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (912637) 1000000))⟩,
    ⟨17, false, ((mkRat (912637) 1000000))⟩,
    ⟨23, false, ((mkRat (23191730463) 125000000000))⟩,
    ⟨34, false, ((mkRat (494196018737) 500000000000))⟩,
    ⟨37, false, ((mkRat (1404958321) 1562500000))⟩,
    ⟨39, false, ((mkRat (166246706997) 200000000000))⟩,
    ⟨46, false, ((mkRat (314112759627) 500000000000))⟩,
    ⟨47, false, ((mkRat (454823939193) 500000000000))⟩,
    ⟨48, false, ((mkRat (21371931741) 25000000000))⟩,
    ⟨49, false, ((mkRat (74409176251) 125000000000))⟩,
    ⟨78, false, ((mkRat (341342749) 625000000))⟩,
    ⟨79, false, ((mkRat (103707762333) 200000000000))⟩,
    ⟨123, false, ((mkRat (158049571367) 250000000000))⟩,
    ⟨127, false, ((mkRat (983960939467) 1000000000000))⟩,
    ⟨137, false, ((mkRat (886087) 1000000))⟩,
    ⟨178, false, ((mkRat (119330163267) 200000000000))⟩,
    ⟨234, false, ((mkRat (8258211889) 12500000000))⟩,
    ⟨239, false, ((mkRat (129844263441) 250000000000))⟩,
    ⟨247, false, ((mkRat (449049) 500000))⟩,
    ⟨249, false, ((mkRat (52077288183) 100000000000))⟩,
    ⟨279, false, ((mkRat (572823708439) 1000000000000))⟩,
    ⟨289, false, ((mkRat (429207968657) 1000000000000))⟩,
    ⟨347, false, ((mkRat (397896481263) 500000000000))⟩,
    ⟨379, false, ((mkRat (105505493003) 200000000000))⟩,
    ⟨478, false, ((mkRat (13602143259) 25000000000))⟩,
    ⟨38, false, ((mkRat (263587) 500000))⟩,
    ⟨789, false, ((mkRat (42691) 125000))⟩,
    ⟨36, true, ((mkRat (75331) 500000))⟩,
    ⟨26, true, ((mkRat (12667) 125000))⟩,
    ⟨346, true, ((mkRat (61417) 500000))⟩,
    ⟨234, true, ((mkRat (183389) 500000))⟩,
    ⟨38, true, ((mkRat (208507) 1000000))⟩,
    ⟨139, true, ((mkRat (68109) 500000))⟩,
    ⟨138, true, ((mkRat (73181) 500000))⟩,
    ⟨348, true, ((mkRat (138743) 1000000))⟩,
    ⟨134, true, ((mkRat (168153) 1000000))⟩,
    ⟨148, true, ((mkRat (24473) 250000))⟩,
    ⟨246, false, ((mkRat (95921) 250000))⟩,
    ⟨249, true, ((mkRat (166313) 1000000))⟩,
    ⟨349, true, ((mkRat (142339) 1000000))⟩,
    ⟨478, true, ((mkRat (142231) 500000))⟩,
    ⟨479, true, ((mkRat (51061) 500000))⟩,
    ⟨238, true, ((mkRat (101297) 1000000))⟩,
    ⟨789, true, ((mkRat (20907) 200000))⟩,
    ⟨246, true, ((mkRat (146919) 1000000))⟩,
    ⟨248, true, ((mkRat (371233) 1000000))⟩,
    ⟨46, true, ((mkRat (70477) 250000))⟩,
    ⟨36, true, ((mkRat (95263) 500000))⟩,
    ⟨236, true, ((mkRat (98909) 1000000))⟩,
    ⟨129, true, ((mkRat (12817) 62500))⟩,
    ⟨678, true, ((mkRat (22813) 200000))⟩,
    ⟨139, true, ((mkRat (178403) 1000000))⟩,
    ⟨249, true, ((mkRat (8381) 40000))⟩,
    ⟨349, true, ((mkRat (28859) 200000))⟩,
    ⟨126, true, ((mkRat (42809) 250000))⟩,
    ⟨246, true, ((mkRat (166933) 1000000))⟩,
    ⟨789, true, ((mkRat (29061) 250000))⟩,
    ⟨139, true, ((mkRat (24079) 125000))⟩,
    ⟨248, true, ((mkRat (373243) 1000000))⟩,
    ⟨16, true, ((mkRat (201539) 1000000))⟩,
    ⟨46, true, ((mkRat (77229) 250000))⟩,
    ⟨168, true, ((mkRat (22577) 200000))⟩,
    ⟨19, true, ((mkRat (101011) 500000))⟩,
    ⟨69, true, ((mkRat (51141) 250000))⟩,
    ⟨679, true, ((mkRat (169879) 1000000))⟩,
    ⟨129, true, ((mkRat (11631) 50000))⟩,
    ⟨169, true, ((mkRat (13231) 125000))⟩,
    ⟨189, true, ((mkRat (5871) 50000))⟩,
    ⟨13, true, ((mkRat (97013) 200000))⟩,
    ⟨24, false, ((mkRat (201787) 250000))⟩,
    ⟨47, true, ((mkRat (745561) 1000000))⟩,
    ⟨37, true, ((mkRat (735087) 1000000))⟩,
    ⟨48, true, ((mkRat (562303) 1000000))⟩,
    ⟨49, true, ((mkRat (65949) 250000))⟩,
    ⟨78, true, ((mkRat (60013) 200000))⟩,
    ⟨89, true, ((mkRat (97641) 250000))⟩,
    ⟨128, true, ((mkRat (377121) 1000000))⟩,
    ⟨167, true, ((mkRat (368727) 1000000))⟩,
    ⟨178, true, ((mkRat (40833) 125000))⟩,
    ⟨234, true, ((mkRat (97169) 250000))⟩,
    ⟨237, true, ((mkRat (287297) 1000000))⟩,
    ⟨279, true, ((mkRat (355879) 1000000))⟩,
    ⟨367, true, ((mkRat (60013) 200000))⟩,
    ⟨379, true, ((mkRat (75561) 250000))⟩,
    ⟨467, true, ((mkRat (365001) 1000000))⟩,
    ⟨478, true, ((mkRat (155683) 500000))⟩,
    ⟨346, true, ((mkRat (65993) 500000))⟩,
    ⟨468, true, ((mkRat (154237) 1000000))⟩,
    ⟨689, true, ((mkRat (26547) 200000))⟩,
    ⟨236, true, ((mkRat (32041) 250000))⟩,
    ⟨469, true, ((mkRat (24807) 200000))⟩,
    ⟨789, true, ((mkRat (126937) 1000000))⟩,
    ⟨18, false, ((mkRat (816851) 1000000))⟩,
    ⟨39, false, ((mkRat (203481) 250000))⟩,
    ⟨479, true, ((mkRat (104561) 1000000))⟩,
    ⟨369, true, ((mkRat (107) 800))⟩,
    ⟨16, true, ((mkRat (241027) 1000000))⟩,
    ⟨46, true, ((mkRat (106059) 250000))⟩,
    ⟨146, true, ((mkRat (57831) 500000))⟩,
    ⟨49, false, ((mkRat (537259) 1000000))⟩,
    ⟨249, false, ((mkRat (218829) 500000))⟩,
    ⟨379, true, ((mkRat (308451) 1000000))⟩,
    ⟨789, true, ((mkRat (2097) 15625))⟩,
    ⟨28, true, ((mkRat (88493) 500000))⟩,
    ⟨38, true, ((mkRat (119633) 500000))⟩,
    ⟨169, true, ((mkRat (151779) 1000000))⟩,
    ⟨89, false, ((mkRat (15459) 25000))⟩,
    ⟨138, true, ((mkRat (39077) 250000))⟩,
    ⟨168, true, ((mkRat (151971) 1000000))⟩,
    ⟨348, true, ((mkRat (73893) 500000))⟩,
    ⟨468, true, ((mkRat (84269) 500000))⟩,
    ⟨29, true, ((mkRat (133009) 500000))⟩,
    ⟨129, true, ((mkRat (34137) 125000))⟩,
    ⟨139, true, ((mkRat (3924) 15625))⟩,
    ⟨169, true, ((mkRat (33179) 200000))⟩,
    ⟨349, true, ((mkRat (5881) 40000))⟩,
    ⟨369, true, ((mkRat (138009) 1000000))⟩,
    ⟨18, true, ((mkRat (242999) 500000))⟩,
    ⟨48, true, ((mkRat (342887) 500000))⟩,
    ⟨127, true, ((mkRat (28879) 40000))⟩,
    ⟨239, true, ((mkRat (359173) 1000000))⟩,
    ⟨289, true, ((mkRat (63747) 200000))⟩,
    ⟨379, true, ((mkRat (20013) 62500))⟩,
    ⟨27, true, ((mkRat (18723) 50000))⟩,
    ⟨36, true, ((mkRat (55541) 250000))⟩,
    ⟨346, true, ((mkRat (27563) 200000))⟩,
    ⟨234, true, ((mkRat (54543) 125000))⟩,
    ⟨38, true, ((mkRat (247619) 1000000))⟩,
    ⟨348, true, ((mkRat (153361) 1000000))⟩,
    ⟨138, true, ((mkRat (166621) 1000000))⟩,
    ⟨238, true, ((mkRat (7123) 62500))⟩,
    ⟨134, true, ((mkRat (190023) 1000000))⟩,
    ⟨148, true, ((mkRat (67403) 500000))⟩,
    ⟨349, true, ((mkRat (150751) 1000000))⟩,
    ⟨479, true, ((mkRat (106447) 1000000))⟩,
    ⟨789, true, ((mkRat (19143) 125000))⟩,
    ⟨246, true, ((mkRat (35999) 200000))⟩,
    ⟨248, true, ((mkRat (11167) 25000))⟩,
    ⟨236, true, ((mkRat (3269) 25000))⟩,
    ⟨249, true, ((mkRat (231839) 1000000))⟩,
    ⟨126, true, ((mkRat (94837) 500000))⟩,
    ⟨189, true, ((mkRat (13781) 100000))⟩,
    ⟨16, true, ((mkRat (64667) 250000))⟩,
    ⟨678, true, ((mkRat (121569) 1000000))⟩,
    ⟨679, true, ((mkRat (3018) 15625))⟩,
    ⟨129, true, ((mkRat (287931) 1000000))⟩,
    ⟨268, true, ((mkRat (47707) 500000))⟩,
    ⟨69, true, ((mkRat (7399) 31250))⟩,
    ⟨13, true, ((mkRat (71729) 125000))⟩,
    ⟨24, false, ((mkRat (368791) 500000))⟩,
    ⟨49, true, ((mkRat (287561) 1000000))⟩,
    ⟨89, true, ((mkRat (462503) 1000000))⟩,
    ⟨128, true, ((mkRat (437059) 1000000))⟩,
    ⟨127, true, ((mkRat (73681) 100000))⟩,
    ⟨167, true, ((mkRat (452047) 1000000))⟩,
    ⟨178, true, ((mkRat (191977) 500000))⟩,
    ⟨234, true, ((mkRat (44857) 100000))⟩,
    ⟨239, true, ((mkRat (361769) 1000000))⟩,
    ⟨237, true, ((mkRat (4687) 15625))⟩,
    ⟨279, true, ((mkRat (23697) 62500))⟩,
    ⟨367, true, ((mkRat (307569) 1000000))⟩,
    ⟨379, true, ((mkRat (42393) 125000))⟩,
    ⟨478, true, ((mkRat (352591) 1000000))⟩,
    ⟨346, true, ((mkRat (143139) 1000000))⟩,
    ⟨468, true, ((mkRat (19621) 100000))⟩,
    ⟨16, true, ((mkRat (267203) 1000000))⟩,
    ⟨689, true, ((mkRat (146511) 1000000))⟩,
    ⟨146, true, ((mkRat (121223) 1000000))⟩,
    ⟨236, true, ((mkRat (142087) 1000000))⟩,
    ⟨469, true, ((mkRat (523) 4000))⟩,
    ⟨129, false, ((mkRat (511809) 1000000))⟩,
    ⟨789, true, ((mkRat (156739) 1000000))⟩,
    ⟨39, false, ((mkRat (162607) 200000))⟩,
    ⟨479, true, ((mkRat (54217) 500000))⟩,
    ⟨369, true, ((mkRat (142559) 1000000))⟩,
    ⟨46, true, ((mkRat (439689) 1000000))⟩,
    ⟨49, false, ((mkRat (252423) 500000))⟩,
    ⟨249, false, ((mkRat (25657) 62500))⟩,
    ⟨789, true, ((mkRat (80041) 500000))⟩,
    ⟨28, true, ((mkRat (18419) 100000))⟩,
    ⟨38, true, ((mkRat (252769) 1000000))⟩,
    ⟨169, true, ((mkRat (173043) 1000000))⟩,
    ⟨168, true, ((mkRat (21301) 125000))⟩,
    ⟨238, true, ((mkRat (5833) 50000))⟩,
    ⟨129, true, ((mkRat (294127) 1000000))⟩,
    ⟨139, true, ((mkRat (5273) 20000))⟩,
    ⟨169, true, ((mkRat (46893) 250000))⟩,
    ⟨369, true, ((mkRat (36107) 250000))⟩,
    ⟨18, true, ((mkRat (530611) 1000000))⟩,
    ⟨48, true, ((mkRat (728899) 1000000))⟩,
    ⟨89, true, ((mkRat (476279) 1000000))⟩,
    ⟨127, true, ((mkRat (766279) 1000000))⟩,
    ⟨137, true, ((mkRat (347897) 500000))⟩,
    ⟨234, true, ((mkRat (465221) 1000000))⟩,
    ⟨237, true, ((mkRat (15133) 50000))⟩,
    ⟨239, true, ((mkRat (75903) 200000))⟩,
    ⟨289, true, ((mkRat (13397) 40000))⟩,
    ⟨379, true, ((mkRat (173041) 500000))⟩,
    ⟨29, true, ((mkRat (289919) 1000000))⟩,
    ⟨36, true, ((mkRat (116717) 500000))⟩,
    ⟨346, true, ((mkRat (72743) 500000))⟩,
    ⟨348, true, ((mkRat (77809) 500000))⟩,
    ⟨238, true, ((mkRat (120263) 1000000))⟩,
    ⟨134, true, ((mkRat (202909) 1000000))⟩,
    ⟨148, true, ((mkRat (30281) 200000))⟩,
    ⟨349, true, ((mkRat (77887) 500000))⟩,
    ⟨479, true, ((mkRat (55511) 500000))⟩,
    ⟨789, true, ((mkRat (7059) 40000))⟩,
    ⟨246, true, ((mkRat (190271) 1000000))⟩,
    ⟨248, true, ((mkRat (94873) 200000))⟩,
    ⟨249, true, ((mkRat (15349) 62500))⟩,
    ⟨126, true, ((mkRat (194193) 1000000))⟩,
    ⟨189, true, ((mkRat (152899) 1000000))⟩,
    ⟨16, true, ((mkRat (18363) 62500))⟩,
    ⟨679, true, ((mkRat (50779) 250000))⟩,
    ⟨129, true, ((mkRat (31757) 100000))⟩,
    ⟨268, true, ((mkRat (20147) 200000))⟩,
    ⟨69, true, ((mkRat (241689) 1000000))⟩,
    ⟨13, true, ((mkRat (310121) 500000))⟩,
    ⟨24, false, ((mkRat (141741) 200000))⟩,
    ⟨49, true, ((mkRat (293473) 1000000))⟩,
    ⟨89, true, ((mkRat (1203) 2500))⟩,
    ⟨123, true, ((mkRat (2683) 6250))⟩,
    ⟨137, true, ((mkRat (175683) 250000))⟩,
    ⟨167, true, ((mkRat (60461) 125000))⟩,
    ⟨234, true, ((mkRat (119461) 250000))⟩,
    ⟨237, true, ((mkRat (306263) 1000000))⟩,
    ⟨279, true, ((mkRat (97279) 250000))⟩,
    ⟨379, true, ((mkRat (14499) 40000))⟩,
    ⟨478, true, ((mkRat (380497) 1000000))⟩,
    ⟨346, true, ((mkRat (74391) 500000))⟩,
    ⟨468, true, ((mkRat (211609) 1000000))⟩,
    ⟨469, true, ((mkRat (134821) 1000000))⟩,
    ⟨16, true, ((mkRat (7447) 25000))⟩,
    ⟨689, true, ((mkRat (30287) 200000))⟩,
    ⟨146, true, ((mkRat (15709) 125000))⟩,
    ⟨236, true, ((mkRat (18611) 125000))⟩,
    ⟨367, true, ((mkRat (158659) 500000))⟩,
    ⟨129, false, ((mkRat (100369) 200000))⟩,
    ⟨139, false, ((mkRat (411353) 1000000))⟩,
    ⟨39, false, ((mkRat (162569) 200000))⟩,
    ⟨369, true, ((mkRat (37621) 250000))⟩,
    ⟨46, true, ((mkRat (88937) 200000))⟩,
    ⟨49, false, ((mkRat (7667) 15625))⟩,
    ⟨249, false, ((mkRat (9949) 25000))⟩,
    ⟨28, true, ((mkRat (184989) 1000000))⟩,
    ⟨38, true, ((mkRat (127427) 500000))⟩,
    ⟨78, false, ((mkRat (531129) 1000000))⟩,
    ⟨138, true, ((mkRat (170367) 1000000))⟩,
    ⟨168, true, ((mkRat (44637) 250000))⟩,
    ⟨189, false, ((mkRat (781) 3125))⟩,
    ⟨238, true, ((mkRat (60449) 500000))⟩,
    ⟨139, true, ((mkRat (135959) 500000))⟩,
    ⟨169, true, ((mkRat (24707) 125000))⟩,
    ⟨18, true, ((mkRat (142357) 250000))⟩,
    ⟨48, true, ((mkRat (374647) 500000))⟩,
    ⟨89, true, ((mkRat (121531) 250000))⟩,
    ⟨127, true, ((mkRat (399843) 500000))⟩,
    ⟨137, true, ((mkRat (727393) 1000000))⟩,
    ⟨379, false, ((mkRat (521169) 1000000))⟩,
    ⟨234, true, ((mkRat (487941) 1000000))⟩,
    ⟨237, true, ((mkRat (153449) 500000))⟩,
    ⟨239, true, ((mkRat (98093) 250000))⟩,
    ⟨248, true, ((mkRat (100523) 200000))⟩,
    ⟨289, true, ((mkRat (34517) 100000))⟩,
    ⟨29, true, ((mkRat (14809) 50000))⟩,
    ⟨36, true, ((mkRat (58999) 250000))⟩,
    ⟨346, true, ((mkRat (149351) 1000000))⟩,
    ⟨348, true, ((mkRat (9851) 62500))⟩,
    ⟨238, true, ((mkRat (124781) 1000000))⟩,
    ⟨134, true, ((mkRat (52429) 250000))⟩,
    ⟨148, true, ((mkRat (159639) 1000000))⟩,
    ⟨349, true, ((mkRat (4923) 31250))⟩,
    ⟨479, true, ((mkRat (5881) 50000))⟩,
    ⟨249, true, ((mkRat (123309) 500000))⟩,
    ⟨789, true, ((mkRat (3859) 20000))⟩,
    ⟨246, true, ((mkRat (195803) 1000000))⟩,
    ⟨249, true, ((mkRat (256791) 1000000))⟩,
    ⟨126, true, ((mkRat (20489) 100000))⟩,
    ⟨189, true, ((mkRat (32321) 200000))⟩,
    ⟨16, true, ((mkRat (157701) 500000))⟩,
    ⟨679, true, ((mkRat (41567) 200000))⟩,
    ⟨129, true, ((mkRat (33677) 100000))⟩,
    ⟨268, true, ((mkRat (52161) 500000))⟩,
    ⟨69, true, ((mkRat (246013) 1000000))⟩,
    ⟨18, true, ((mkRat (11739) 20000))⟩,
    ⟨24, false, ((mkRat (137197) 200000))⟩,
    ⟨49, true, ((mkRat (11817) 40000))⟩,
    ⟨89, true, ((mkRat (30653) 62500))⟩,
    ⟨123, true, ((mkRat (223389) 500000))⟩,
    ⟨167, true, ((mkRat (498491) 1000000))⟩,
    ⟨234, true, ((mkRat (247021) 500000))⟩,
    ⟨237, true, ((mkRat (310781) 1000000))⟩,
    ⟨279, false, ((mkRat (523687) 1000000))⟩,
    ⟨279, true, ((mkRat (78767) 200000))⟩,
    ⟨379, false, ((mkRat (520637) 1000000))⟩,
    ⟨379, true, ((mkRat (7579) 20000))⟩,
    ⟨478, true, ((mkRat (40357) 100000))⟩,
    ⟨346, true, ((mkRat (18889) 125000))⟩,
    ⟨468, true, ((mkRat (3413) 15625))⟩,
    ⟨689, true, ((mkRat (38441) 250000))⟩,
    ⟨146, true, ((mkRat (32081) 250000))⟩,
    ⟨16, true, ((mkRat (315433) 1000000))⟩,
    ⟨67, false, ((mkRat (256531) 1000000))⟩,
    ⟨236, true, ((mkRat (3829) 25000))⟩,
    ⟨367, true, ((mkRat (161221) 500000))⟩,
    ⟨469, true, ((mkRat (13801) 100000))⟩,
    ⟨139, false, ((mkRat (8109) 20000))⟩,
    ⟨39, false, ((mkRat (812719) 1000000))⟩,
    ⟨369, true, ((mkRat (31029) 200000))⟩,
    ⟨46, true, ((mkRat (446743) 1000000))⟩,
    ⟨49, false, ((mkRat (30091) 62500))⟩,
    ⟨249, false, ((mkRat (386643) 1000000))⟩,
    ⟨28, true, ((mkRat (37139) 200000))⟩,
    ⟨38, true, ((mkRat (256699) 1000000))⟩,
    ⟨178, false, ((mkRat (596167) 1000000))⟩,
    ⟨138, true, ((mkRat (22313) 125000))⟩,
    ⟨168, true, ((mkRat (92063) 500000))⟩,
    ⟨189, false, ((mkRat (243989) 1000000))⟩,
    ⟨238, true, ((mkRat (62801) 500000))⟩,
    ⟨289, false, ((mkRat (85709) 200000))⟩,
    ⟨139, true, ((mkRat (283393) 1000000))⟩,
    ⟨169, true, ((mkRat (203659) 1000000))⟩,
    ⟨18, true, ((mkRat (592559) 1000000))⟩,
    ⟨48, true, ((mkRat (30327) 40000))⟩,
    ⟨89, true, ((mkRat (492777) 1000000))⟩,
    ⟨127, true, ((mkRat (164721) 200000))⟩,
    ⟨137, true, ((mkRat (755343) 1000000))⟩,
    ⟨379, false, ((mkRat (254847) 500000))⟩,
    ⟨167, true, ((mkRat (252247) 500000))⟩,
    ⟨234, true, ((mkRat (20003) 40000))⟩,
    ⟨237, true, ((mkRat (155801) 500000))⟩,
    ⟨239, true, ((mkRat (80261) 200000))⟩,
    ⟨248, true, ((mkRat (518557) 1000000))⟩,
    ⟨289, true, ((mkRat (175543) 500000))⟩,
    ⟨29, true, ((mkRat (30003) 100000))⟩,
    ⟨36, true, ((mkRat (118787) 500000))⟩,
    ⟨346, true, ((mkRat (75737) 500000))⟩,
    ⟨348, true, ((mkRat (158551) 1000000))⟩,
    ⟨138, true, ((mkRat (18953) 100000))⟩,
    ⟨238, true, ((mkRat (65039) 500000))⟩,
    ⟨134, true, ((mkRat (107039) 500000))⟩,
    ⟨148, true, ((mkRat (2569) 15625))⟩,
    ⟨349, true, ((mkRat (158219) 1000000))⟩,
    ⟨249, true, ((mkRat (131093) 500000))⟩,
    ⟨479, true, ((mkRat (123213) 1000000))⟩,
    ⟨789, true, ((mkRat (206611) 1000000))⟩,
    ⟨246, true, ((mkRat (50307) 250000))⟩,
    ⟨679, true, ((mkRat (210739) 1000000))⟩,
    ⟨249, true, ((mkRat (13207) 50000))⟩,
    ⟨189, true, ((mkRat (20877) 125000))⟩,
    ⟨16, true, ((mkRat (66117) 200000))⟩,
    ⟨129, true, ((mkRat (174213) 500000))⟩,
    ⟨268, true, ((mkRat (21221) 200000))⟩,
    ⟨69, true, ((mkRat (249349) 1000000))⟩,
    ⟨17, true, ((mkRat (144637) 250000))⟩,
    ⟨18, true, ((mkRat (607711) 1000000))⟩,
    ⟨24, false, ((mkRat (673851) 1000000))⟩,
    ⟨49, true, ((mkRat (148117) 500000))⟩,
    ⟨89, true, ((mkRat (496113) 1000000))⟩,
    ⟨167, true, ((mkRat (253699) 500000))⟩,
    ⟨234, true, ((mkRat (252931) 500000))⟩,
    ⟨237, true, ((mkRat (158039) 500000))⟩,
    ⟨279, false, ((mkRat (102149) 200000))⟩,
    ⟨279, true, ((mkRat (396739) 1000000))⟩,
    ⟨379, true, ((mkRat (392611) 1000000))⟩,
    ⟨478, true, ((mkRat (52853) 125000))⟩,
    ⟨346, true, ((mkRat (15261) 100000))⟩,
    ⟨468, true, ((mkRat (11059) 50000))⟩,
    ⟨689, true, ((mkRat (155241) 1000000))⟩,
    ⟨146, true, ((mkRat (130147) 1000000))⟩,
    ⟨236, true, ((mkRat (15729) 100000))⟩,
    ⟨367, true, ((mkRat (162253) 500000))⟩,
    ⟨39, false, ((mkRat (162509) 200000))⟩,
    ⟨139, false, ((mkRat (100119) 250000))⟩,
    ⟨369, true, ((mkRat (4933) 31250))⟩,
    ⟨46, true, ((mkRat (89551) 200000))⟩,
    ⟨49, false, ((mkRat (475457) 1000000))⟩,
    ⟨249, false, ((mkRat (189073) 500000))⟩,
    ⟨38, true, ((mkRat (257563) 1000000))⟩,
    ⟨178, false, ((mkRat (297563) 500000))⟩,
    ⟨29, true, ((mkRat (60989) 200000))⟩,
    ⟨168, true, ((mkRat (188803) 1000000))⟩,
    ⟨189, false, ((mkRat (59341) 250000))⟩,
    ⟨238, true, ((mkRat (26179) 200000))⟩,
    ⟨289, false, ((mkRat (105759) 250000))⟩,
    ⟨19, true, ((mkRat (58511) 200000))⟩,
    ⟨49, true, ((mkRat (299133) 1000000))⟩,
    ⟨139, true, ((mkRat (59113) 200000))⟩,
    ⟨169, true, ((mkRat (207913) 1000000))⟩,
    ⟨18, true, ((mkRat (153097) 250000))⟩,
    ⟨39, true, ((mkRat (644779) 1000000))⟩,
    ⟨48, true, ((mkRat (152387) 200000))⟩,
    ⟨89, true, ((mkRat (49759) 100000))⟩,
    ⟨127, true, ((mkRat (167633) 200000))⟩,
    ⟨137, true, ((mkRat (97647) 125000))⟩,
    ⟨379, false, ((mkRat (248761) 500000))⟩,
    ⟨234, true, ((mkRat (63891) 125000))⟩,
    ⟨237, true, ((mkRat (63379) 200000))⟩,
    ⟨239, true, ((mkRat (204073) 500000))⟩,
    ⟨248, true, ((mkRat (528513) 1000000))⟩,
    ⟨289, true, ((mkRat (177173) 500000))⟩,
    ⟨36, true, ((mkRat (23833) 100000))⟩,
    ⟨346, true, ((mkRat (152787) 1000000))⟩,
    ⟨38, true, ((mkRat (257933) 1000000))⟩,
    ⟨138, true, ((mkRat (201271) 1000000))⟩,
    ⟨238, true, ((mkRat (135529) 1000000))⟩,
    ⟨348, true, ((mkRat (79651) 500000))⟩,
    ⟨134, true, ((mkRat (13557) 62500))⟩,
    ⟨148, true, ((mkRat (83613) 500000))⟩,
    ⟨349, true, ((mkRat (15917) 100000))⟩,
    ⟨49, true, ((mkRat (309581) 1000000))⟩,
    ⟨249, true, ((mkRat (68837) 250000))⟩,
    ⟨189, true, ((mkRat (172837) 1000000))⟩,
    ⟨479, true, ((mkRat (16017) 125000))⟩,
    ⟨469, true, ((mkRat (35571) 250000))⟩,
    ⟨789, true, ((mkRat (217643) 1000000))⟩,
    ⟨246, true, ((mkRat (25733) 125000))⟩,
    ⟨679, true, ((mkRat (216757) 1000000))⟩,
    ⟨349, true, ((mkRat (161501) 1000000))⟩,
    ⟨16, true, ((mkRat (347323) 1000000))⟩,
    ⟨129, true, ((mkRat (355543) 1000000))⟩,
    ⟨268, true, ((mkRat (26851) 250000))⟩,
    ⟨69, true, ((mkRat (251629) 1000000))⟩,
    ⟨24, false, ((mkRat (331399) 500000))⟩,
    ⟨39, true, ((mkRat (129563) 200000))⟩,
    ⟨89, true, ((mkRat (49987) 100000))⟩,
    ⟨178, false, ((mkRat (73977) 125000))⟩,
    ⟨167, true, ((mkRat (51767) 100000))⟩,
    ⟨234, true, ((mkRat (515941) 1000000))⟩,
    ⟨279, false, ((mkRat (247307) 500000))⟩,
    ⟨279, true, ((mkRat (402757) 1000000))⟩,
    ⟨379, true, ((mkRat (403643) 1000000))⟩,
    ⟨478, true, ((mkRat (438779) 1000000))⟩,
    ⟨346, true, ((mkRat (153527) 1000000))⟩,
    ⟨468, true, ((mkRat (222781) 1000000))⟩,
    ⟨689, true, ((mkRat (156199) 1000000))⟩,
    ⟨146, true, ((mkRat (131373) 1000000))⟩,
    ⟨36, true, ((mkRat (59631) 250000))⟩,
    ⟨236, true, ((mkRat (32257) 200000))⟩,
    ⟨367, true, ((mkRat (325709) 1000000))⟩,
    ⟨79, false, ((mkRat (217639) 500000))⟩,
    ⟨139, false, ((mkRat (97361) 250000))⟩,
    ⟨369, true, ((mkRat (160961) 1000000))⟩,
    ⟨46, true, ((mkRat (1821) 4000))⟩,
    ⟨39, false, ((mkRat (25211) 31250))⟩,
    ⟨49, false, ((mkRat (466493) 1000000))⟩,
    ⟨249, false, ((mkRat (73441) 200000))⟩,
    ⟨479, false, ((mkRat (219993) 1000000))⟩,
    ⟨28, true, ((mkRat (46573) 250000))⟩,
    ⟨29, true, ((mkRat (310489) 1000000))⟩,
    ⟨38, true, ((mkRat (517) 2000))⟩,
    ⟨89, false, ((mkRat (586511) 1000000))⟩,
    ⟨168, true, ((mkRat (96931) 500000))⟩,
    ⟨189, false, ((mkRat (113233) 500000))⟩,
    ⟨289, false, ((mkRat (417663) 1000000))⟩,
    ⟨478, false, ((mkRat (539407) 1000000))⟩,
    ⟨139, true, ((mkRat (76891) 250000))⟩,
    ⟨169, true, ((mkRat (212819) 1000000))⟩,
    ⟨18, true, ((mkRat (126837) 200000))⟩,
    ⟨39, true, ((mkRat (325557) 500000))⟩,
    ⟨48, true, ((mkRat (771031) 1000000))⟩,
    ⟨89, true, ((mkRat (125207) 250000))⟩,
    ⟨127, true, ((mkRat (8513) 10000))⟩,
    ⟨137, true, ((mkRat (804207) 1000000))⟩,
    ⟨379, false, ((mkRat (485523) 1000000))⟩,
    ⟨234, true, ((mkRat (130169) 250000))⟩,
    ⟨248, true, ((mkRat (536049) 1000000))⟩,
    ⟨289, true, ((mkRat (356603) 1000000))⟩,
    ⟨789, false, ((mkRat (299523) 1000000))⟩,
    ⟨36, true, ((mkRat (241087) 1000000))⟩,
    ⟨38, true, ((mkRat (265521) 1000000))⟩,
    ⟨138, true, ((mkRat (42591) 200000))⟩,
    ⟨348, true, ((mkRat (163867) 1000000))⟩,
    ⟨368, true, ((mkRat (93219) 1000000))⟩,
    ⟨124, true, ((mkRat (34697) 250000))⟩,
    ⟨134, true, ((mkRat (44347) 200000))⟩,
    ⟨148, true, ((mkRat (172253) 1000000))⟩,
    ⟨349, true, ((mkRat (16277) 100000))⟩,
    ⟨348, true, ((mkRat (82557) 500000))⟩,
    ⟨249, true, ((mkRat (9139) 31250))⟩,
    ⟨189, true, ((mkRat (180361) 1000000))⟩,
    ⟨479, true, ((mkRat (6763) 50000))⟩,
    ⟨469, true, ((mkRat (7577) 50000))⟩,
    ⟨789, true, ((mkRat (116679) 500000))⟩,
    ⟨369, true, ((mkRat (80607) 500000))⟩,
    ⟨246, true, ((mkRat (216763) 1000000))⟩,
    ⟨679, true, ((mkRat (44559) 200000))⟩,
    ⟨126, true, ((mkRat (30481) 125000))⟩,
    ⟨16, true, ((mkRat (22781) 62500))⟩,
    ⟨129, true, ((mkRat (36781) 100000))⟩,
    ⟨268, true, ((mkRat (1696) 15625))⟩,
    ⟨69, true, ((mkRat (63753) 250000))⟩,
    ⟨89, true, ((mkRat (504211) 1000000))⟩,
    ⟨128, true, ((mkRat (273127) 500000))⟩,
    ⟨127, true, ((mkRat (863567) 1000000))⟩,
    ⟨248, true, ((mkRat (68511) 125000))⟩,
    ⟨279, true, ((mkRat (81759) 200000))⟩,
    ⟨379, true, ((mkRat (209679) 500000))⟩,
    ⟨468, true, ((mkRat (28593) 125000))⟩,
    ⟨689, true, ((mkRat (157981) 1000000))⟩,
    ⟨268, true, ((mkRat (3421) 31250))⟩,
    ⟨139, false, ((mkRat (373729) 1000000))⟩,
    ⟨249, false, ((mkRat (354043) 1000000))⟩,
    ⟨479, false, ((mkRat (39371) 200000))⟩,
    ⟨189, false, ((mkRat (212743) 1000000))⟩,
    ⟨478, false, ((mkRat (264319) 500000))⟩,
    ⟨129, true, ((mkRat (7411) 20000))⟩,
    ⟨139, true, ((mkRat (160423) 500000))⟩,
    ⟨137, true, ((mkRat (208301) 250000))⟩,
    ⟨379, false, ((mkRat (472241) 1000000))⟩,
    ⟨289, true, ((mkRat (360453) 1000000))⟩,
    ⟨789, false, ((mkRat (286241) 1000000))⟩,
    ⟨138, true, ((mkRat (22727) 100000))⟩,
    ⟨189, true, ((mkRat (192019) 1000000))⟩,
    ⟨129, false, ((mkRat (224721) 500000))⟩,
    ⟨789, true, ((mkRat (249239) 1000000))⟩,
    ⟨479, true, ((mkRat (18701) 125000))⟩,
    ⟨789, true, ((mkRat (129849) 500000))⟩,
    ⟨349, true, ((mkRat (184857) 1000000))⟩,
    ⟨178, true, ((mkRat (544717) 1000000))⟩,
    ⟨379, false, ((mkRat (28833) 62500))⟩,
    ⟨789, false, ((mkRat (4302) 15625))⟩]
theorem mmpm_node_rpmmmmmpEndRecords_eq : mmpm_node_rpmmmmmpEndRecords = mmpm_node_rpmmmmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rpmmmmmpEndArea0_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (0,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea1_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (12,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea2_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (24,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea3_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (36,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea4_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (48,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea5_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (60,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea6_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (72,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea7_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (84,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea8_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (96,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea9_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (108,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea10_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (120,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea11_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (132,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea12_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (144,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea13_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (156,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea14_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (168,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea15_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (180,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea16_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (192,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea17_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (204,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea18_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (216,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea19_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (228,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea20_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (240,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea21_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (252,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea22_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (264,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea23_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (276,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea24_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (288,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea25_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (300,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea26_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (312,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea27_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (324,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea28_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (336,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea29_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (348,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea30_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (360,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea31_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (372,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea32_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (384,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea33_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (396,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea34_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (408,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea35_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (420,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea36_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (432,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea37_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (444,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea38_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (456,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea39_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (468,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea40_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (480,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea41_checked :
    mmpm_node_rpmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 mmpm_node_rpmmmmmpEndRecords (492,6) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmpEndArea_checked :
    mmpm_node_rpmmmmmpEnd.area.check .mmpm mmpm_node_rpmmmmmpEndInput mmpm_node_rpmmmmmpEndFacts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rpmmmmmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 6)] mmpm_node_rpmmmmmpEndRecords_eq (by decide +kernel) mmpm_node_rpmmmmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmmmmmpEndArea0_checked, mmpm_node_rpmmmmmpEndArea1_checked, mmpm_node_rpmmmmmpEndArea2_checked, mmpm_node_rpmmmmmpEndArea3_checked, mmpm_node_rpmmmmmpEndArea4_checked, mmpm_node_rpmmmmmpEndArea5_checked, mmpm_node_rpmmmmmpEndArea6_checked, mmpm_node_rpmmmmmpEndArea7_checked, mmpm_node_rpmmmmmpEndArea8_checked, mmpm_node_rpmmmmmpEndArea9_checked, mmpm_node_rpmmmmmpEndArea10_checked, mmpm_node_rpmmmmmpEndArea11_checked, mmpm_node_rpmmmmmpEndArea12_checked, mmpm_node_rpmmmmmpEndArea13_checked, mmpm_node_rpmmmmmpEndArea14_checked, mmpm_node_rpmmmmmpEndArea15_checked, mmpm_node_rpmmmmmpEndArea16_checked, mmpm_node_rpmmmmmpEndArea17_checked, mmpm_node_rpmmmmmpEndArea18_checked, mmpm_node_rpmmmmmpEndArea19_checked, mmpm_node_rpmmmmmpEndArea20_checked, mmpm_node_rpmmmmmpEndArea21_checked, mmpm_node_rpmmmmmpEndArea22_checked, mmpm_node_rpmmmmmpEndArea23_checked, mmpm_node_rpmmmmmpEndArea24_checked, mmpm_node_rpmmmmmpEndArea25_checked, mmpm_node_rpmmmmmpEndArea26_checked, mmpm_node_rpmmmmmpEndArea27_checked, mmpm_node_rpmmmmmpEndArea28_checked, mmpm_node_rpmmmmmpEndArea29_checked, mmpm_node_rpmmmmmpEndArea30_checked, mmpm_node_rpmmmmmpEndArea31_checked, mmpm_node_rpmmmmmpEndArea32_checked, mmpm_node_rpmmmmmpEndArea33_checked, mmpm_node_rpmmmmmpEndArea34_checked, mmpm_node_rpmmmmmpEndArea35_checked, mmpm_node_rpmmmmmpEndArea36_checked, mmpm_node_rpmmmmmpEndArea37_checked, mmpm_node_rpmmmmmpEndArea38_checked, mmpm_node_rpmmmmmpEndArea39_checked, mmpm_node_rpmmmmmpEndArea40_checked, mmpm_node_rpmmmmmpEndArea41_checked]

theorem mmpm_node_rpmmmmmpEnd_checked : mmpm_node_rpmmmmmpEnd.check .mmpm mmpm_node_rpmmmmmpEndInput (Bracket.fact (2, 6, 9) true :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rpmmmmmpEndSigns_checked mmpm_node_rpmmmmmpEndArea_checked
  rw [← mmpm_node_rpmmmmmpEndRecords_eq]
  decide +kernel

def mmpm_node_rpmmmmmp : Branch :=
  .area mmpm_node_rpmmmmmpEnd

theorem mmpm_node_rpmmmmmp_checked : mmpm_node_rpmmmmmp.check .mmpm [((mkRat (88807) 200000), (mkRat (912637) 1000000)), ((mkRat (102293) 250000), (mkRat (816409) 1000000)), ((mkRat (113913) 1000000), (mkRat (28407) 125000)), ((mkRat (50951) 500000), (mkRat (108391) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (158543) 500000), (mkRat (653041) 1000000)), ((mkRat (243523) 1000000), (mkRat (150589) 250000)), ((mkRat (2766) 3125), 1), ((mkRat (886657) 1000000), 1), ((mkRat (674567) 1000000), (mkRat (179009) 200000)), ((mkRat (19709) 50000), (mkRat (8129) 12500)), ((mkRat (80931) 200000), (mkRat (41273) 62500)), ((mkRat (159699) 250000), (mkRat (877329) 1000000))] (Bracket.fact (2, 6, 9) true :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))))) = true := by
  change mmpm_node_rpmmmmmpEnd.check .mmpm mmpm_node_rpmmmmmpEndInput (Bracket.fact (2, 6, 9) true :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))))) = true
  rw [mmpm_node_rpmmmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
