module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpppmmmmp of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rpppmmmmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (3808614243) 50000000000)),
    .box (0, 3, 8) true ((mkRat (-2097099371) 6250000000)),
    .box (0, 3, 9) true ((mkRat (-1213045977) 3125000000)),
    .box (0, 4, 6) false ((mkRat (-36198415083) 500000000000)),
    .box (0, 4, 8) false ((mkRat (-211174536261) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-98403243267) 500000000000)),
    .box (1, 2, 8) true ((mkRat (-106890358983) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-1510522291) 250000000000)),
    .box (1, 3, 8) true ((mkRat (-2172426579) 50000000000)),
    .box (1, 6, 7) true ((mkRat (19691048101) 250000000000)),
    .box (2, 4, 8) false ((mkRat (-32715957197) 500000000000)),
    .box (2, 7, 9) true ((mkRat (178608719) 31250000000)),
    .support ⟨(0, 1, 8), [], 7, ((1, 7, 8), false)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .support ⟨(4, 6, 7), [], 2, ((2, 6, 7), false)⟩ 0 2 true,
    .line ⟨1, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨1, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .line ⟨2, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨2, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .quadrilateral ⟨(0, 2, 3, 7), [6, 8], 9, ((0, 7, 9), true), ((mkRat (3155608887) 3125000000))⟩,
    .plucker ⟨0, 1, 7, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 1, 2, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), true)],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (166876335021) 1000000000000))),
    (.floor (0, 1, 3) false, ((mkRat (408507) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (14277728157) 40000000000))),
    (.floor (0, 1, 9) false, ((mkRat (78383097639) 500000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 7) true, ((mkRat (14277588353) 40000000000))),
    (.floor (0, 3, 4) true, ((mkRat (23704284493) 25000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.floor (0, 3, 9) true, ((mkRat (1213045977) 3125000000))),
    (.floor (0, 4, 7) false, ((mkRat (646117) 1000000))),
    (.floor (0, 4, 8) false, ((mkRat (211174536261) 500000000000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 2, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (573) 625))),
    (.cap (0, 1, 4) false .box, ((mkRat (65224017) 312500000))),
    (.cap (0, 1, 7) false .box, ((mkRat (573) 625))),
    (.cap (0, 1, 8) false .box, ((mkRat (64212099) 78125000))),
    (.cap (0, 2, 3) true .box, ((mkRat (10435923017) 50000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (916799) 1000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (916799) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (197942228729) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (7290949063) 8000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (78225091301) 100000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (36454815217) 40000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (420883652239) 500000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (31764212129) 50000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (635280077513) 1000000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (155168387) 156250000))),
    (.cap (1, 2, 8) true .box, ((mkRat (784737417673) 1000000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (10334381209) 15625000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (179713) 200000))),
    (.cap (1, 3, 8) true .box, ((mkRat (2705372173) 3906250000))),
    (.cap (2, 3, 7) true .box, ((mkRat (13607553367) 25000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (898567) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (161484171271) 200000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (139471128653) 250000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (55373708699) 100000000000)))], #[⟨.relation (.fan (0, 1, 8) 9), [31, 4, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (171383) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 8), [55, 41, 15], ⟨areaIndex (0, 3, 8), false, ((mkRat (725369) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [8, 14, 9, 13, 72], ⟨areaIndex (0, 4, 6), true, ((mkRat (35143) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [10, 14, 9, 15, 72], ⟨areaIndex (0, 6, 7), true, ((mkRat (100901) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 7⟩), [18, 27, 19, 25, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (221103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 7, 8, 9⟩), [21, 31, 23, 30, 62], ⟨areaIndex (1, 7, 9), true, ((mkRat (115311) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 8⟩), [36, 20, 35, 22, 60], ⟨areaIndex (2, 6, 8), true, ((mkRat (142439) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [40, 1, 75, 11, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (7819) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [33, 75, 38, 18, 64], ⟨areaIndex (2, 3, 4), true, ((mkRat (238367) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 9⟩), [33, 78, 42, 18, 64], ⟨areaIndex (2, 3, 9), true, ((mkRat (12447) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 9⟩), [40, 25, 42, 75, 68], ⟨areaIndex (1, 3, 9), true, ((mkRat (9771) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [40, 13, 43, 8, 69], ⟨areaIndex (0, 4, 9), true, ((mkRat (228467) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [79, 27, 38, 19, 67], ⟨areaIndex (1, 3, 4), true, ((mkRat (240153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 8, 9⟩), [41, 76, 25, 46, 70], ⟨areaIndex (1, 7, 8), true, ((mkRat (135923) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [19, 74, 35, 3, 20, 12, 53], ⟨areaIndex (1, 4, 6), true, ((mkRat (16557) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 8 9), [22, 16, 31, 7, 23, 15, 49], ⟨areaIndex (2, 8, 9), true, ((mkRat (33727) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [26, 16, 31, 10, 81, 15, 49], ⟨areaIndex (3, 8, 9), true, ((mkRat (114559) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [79, 74, 35, 10, 32, 12, 53], ⟨areaIndex (3, 4, 6), true, ((mkRat (6487) 40000))⟩⟩,
    ⟨.relation (.six 1 2 0 7 8 9), [15, 23, 46, 0, 16, 22, 61], ⟨areaIndex (0, 8, 9), true, ((mkRat (106747) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [38, 20, 27, 32, 25, 35, 63], ⟨areaIndex (2, 6, 7), true, ((mkRat (52061) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [71, 40, 31, 8, 89, 83, 69], ⟨areaIndex (0, 1, 9), true, ((mkRat (8161) 31250))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [15, 40, 46, 8, 16, 39, 68], ⟨areaIndex (0, 8, 9), true, ((mkRat (152059) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 6 8 9), [29, 40, 45, 83, 31, 88, 69], ⟨areaIndex (1, 6, 9), true, ((mkRat (56789) 500000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [84, 40, 46, 83, 31, 38, 69], ⟨areaIndex (1, 7, 9), true, ((mkRat (89191) 500000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [19, 42, 27, 80, 21, 40, 67], ⟨areaIndex (1, 3, 9), true, ((mkRat (168761) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 8), [18, 43, 34, 28, 22, 40, 65], ⟨areaIndex (2, 4, 9), true, ((mkRat (17893) 125000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [8, 46, 40, 15, 82, 41, 56], ⟨areaIndex (4, 7, 8), true, ((mkRat (4717) 31250))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [83, 46, 38, 31, 27, 87, 64], ⟨areaIndex (4, 8, 9), true, ((mkRat (108539) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [31, 91, 92], ⟨areaIndex (0, 1, 8), true, ((mkRat (506211) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [77, 6, 14], ⟨areaIndex (0, 2, 8), true, ((mkRat (328439) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [38, 8, 55], ⟨areaIndex (0, 4, 7), true, ((mkRat (365401) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [38, 8, 57], ⟨areaIndex (0, 3, 7), true, ((mkRat (1827) 2500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [39, 8, 58], ⟨areaIndex (0, 3, 8), true, ((mkRat (96351) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [35, 20, 85], ⟨areaIndex (1, 2, 4), true, ((mkRat (39807) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [37, 20, 93], ⟨areaIndex (1, 2, 9), true, ((mkRat (149789) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 8)), [41, 64, 84], ⟨areaIndex (1, 3, 8), false, ((mkRat (334821) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [87, 95, 31], ⟨areaIndex (1, 3, 8), true, ((mkRat (1176) 3125))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [94, 93, 44], ⟨areaIndex (1, 6, 7), true, ((mkRat (1203) 3125))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [31, 93, 45], ⟨areaIndex (1, 6, 8), true, ((mkRat (149789) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [96, 86, 98], ⟨areaIndex (2, 4, 8), true, ((mkRat (386591) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [40, 87, 98], ⟨areaIndex (3, 4, 8), true, ((mkRat (158049) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [41, 87, 46], ⟨areaIndex (3, 7, 9), true, ((mkRat (300559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 3, false⟩, [50, 31, 92, 91, 5, 18, 34], ⟨areaIndex (2, 3, 9), true, ((mkRat (127411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 8, false⟩, [50, 31, 92, 91, 100, 22], ⟨areaIndex (2, 8, 9), true, ((mkRat (165557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [52, 35, 73, 6, 103, 34, 111], ⟨areaIndex (3, 6, 8), true, ((mkRat (36323) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 2, true⟩, [55, 41, 15, 103, 51, 53], ⟨areaIndex (0, 2, 8), false, ((mkRat (75099) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 4, true⟩, [55, 41, 15, 103, 2, 83, 27], ⟨areaIndex (1, 4, 8), true, ((mkRat (6751) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 2, 3, true⟩, [55, 41, 15, 103, 51, 66], ⟨areaIndex (2, 3, 8), false, ((mkRat (90903) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 3, 4, false⟩, [55, 41, 15, 103, 8, 68], ⟨areaIndex (3, 4, 8), false, ((mkRat (13647) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [72, 115, 14, 9, 16, 112, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (119611) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [60, 35, 85, 20, 61, 27], ⟨areaIndex (1, 6, 7), false, ((mkRat (344353) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 8, false⟩, [60, 35, 85, 20, 22, 110], ⟨areaIndex (2, 6, 8), true, ((mkRat (15819) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 8, false⟩, [60, 35, 85, 20, 107, 34, 111], ⟨areaIndex (3, 6, 8), true, ((mkRat (33427) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 1, 4, true⟩, [62, 122, 109, 20, 104, 117], ⟨areaIndex (1, 4, 6), true, ((mkRat (134373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 1, 8, false⟩, [62, 122, 109, 20, 62], ⟨areaIndex (1, 6, 8), false, ((mkRat (133387) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [62, 114, 31, 105, 47, 5, 72], ⟨areaIndex (0, 3, 9), false, ((mkRat (45253) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 1, 2, true⟩, [62, 114, 31, 105, 62], ⟨areaIndex (1, 2, 9), false, ((mkRat (526181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 2, 3, true⟩, [62, 114, 31, 105, 59, 118], ⟨areaIndex (2, 3, 9), false, ((mkRat (490987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [64, 41, 84, 107, 47, 49], ⟨areaIndex (0, 1, 8), false, ((mkRat (821913) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [106, 87, 31, 95, 27, 38, 97], ⟨areaIndex (4, 7, 9), true, ((mkRat (191069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 7, false⟩, [121, 120, 94, 93, 21, 90], ⟨areaIndex (2, 7, 9), true, ((mkRat (174467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [68, 130, 112, 40, 8, 101], ⟨areaIndex (0, 4, 9), true, ((mkRat (308551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 3, false⟩, [68, 130, 112, 40, 83, 25], ⟨areaIndex (1, 3, 9), true, ((mkRat (169331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [68, 130, 112, 40, 24, 124, 108], ⟨areaIndex (1, 6, 9), true, ((mkRat (142029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [68, 130, 112, 40, 32, 35, 90], ⟨areaIndex (2, 6, 9), true, ((mkRat (106273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 7, true⟩, [68, 130, 112, 40, 68], ⟨areaIndex (3, 7, 9), false, ((mkRat (65419) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 2, false⟩, [119, 98, 87, 40, 18, 104, 22], ⟨areaIndex (1, 2, 9), true, ((mkRat (178991) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, true⟩, [136, 46, 87, 41, 55, 126], ⟨areaIndex (0, 3, 8), false, ((mkRat (716131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [136, 46, 87, 41, 25, 94], ⟨areaIndex (1, 7, 8), true, ((mkRat (77511) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 3, true⟩, [136, 46, 87, 41, 66, 128], ⟨areaIndex (2, 3, 8), false, ((mkRat (219053) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [98, 132, 92], ⟨areaIndex (0, 4, 8), true, ((mkRat (569149) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [35, 20, 124], ⟨areaIndex (1, 2, 4), true, ((mkRat (320373) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [131, 137, 94], ⟨areaIndex (1, 2, 7), true, ((mkRat (710831) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 8), [64, 41, 139], ⟨areaIndex (1, 3, 8), false, ((mkRat (650543) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [87, 133, 31], ⟨areaIndex (1, 3, 8), true, ((mkRat (37689) 100000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [31, 134, 45], ⟨areaIndex (1, 6, 8), true, ((mkRat (328029) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 6, 8⟩), [20, 99, 146, 0, 62], ⟨areaIndex (0, 1, 6), true, ((mkRat (129747) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 7⟩), [18, 27, 142, 25, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (7813) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 6, 8, 9⟩), [114, 20, 135, 22, 127], ⟨areaIndex (2, 6, 8), true, ((mkRat (42357) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [33, 148, 38, 18, 64], ⟨areaIndex (2, 3, 4), true, ((mkRat (241359) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 9⟩), [40, 25, 112, 148, 68], ⟨areaIndex (1, 3, 9), true, ((mkRat (173003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [150, 27, 38, 142, 67], ⟨areaIndex (1, 3, 4), true, ((mkRat (272417) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [145, 16, 31, 102, 151, 15, 49], ⟨areaIndex (3, 8, 9), true, ((mkRat (129913) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 6), [142, 14, 35, 99, 20, 141, 116], ⟨areaIndex (1, 4, 6), true, ((mkRat (86421) 500000))⟩⟩,
    ⟨.relation (.six 1 8 2 6 7 9), [90, 31, 120, 22, 135, 139, 125], ⟨areaIndex (2, 7, 9), true, ((mkRat (55689) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [99, 40, 31, 8, 92, 152, 119], ⟨areaIndex (0, 1, 9), true, ((mkRat (161831) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [15, 40, 46, 8, 16, 111, 68], ⟨areaIndex (0, 8, 9), true, ((mkRat (39083) 250000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [139, 40, 46, 152, 31, 38, 119], ⟨areaIndex (1, 7, 9), true, ((mkRat (11941) 62500))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [142, 112, 27, 113, 143, 40, 67], ⟨areaIndex (1, 3, 9), true, ((mkRat (193917) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [8, 46, 40, 15, 132, 41, 126], ⟨areaIndex (4, 7, 8), true, ((mkRat (43341) 250000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [152, 46, 38, 31, 27, 153, 64], ⟨areaIndex (4, 8, 9), true, ((mkRat (28367) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [31, 156, 157], ⟨areaIndex (0, 1, 8), true, ((mkRat (286497) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [149, 6, 14], ⟨areaIndex (0, 2, 8), true, ((mkRat (88857) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [40, 8, 126], ⟨areaIndex (0, 4, 9), true, ((mkRat (317123) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [35, 20, 154], ⟨areaIndex (1, 2, 4), true, ((mkRat (179421) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [153, 159, 31], ⟨areaIndex (1, 3, 8), true, ((mkRat (41683) 100000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [158, 134, 120], ⟨areaIndex (1, 6, 7), true, ((mkRat (56587) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [68, 41, 160], ⟨areaIndex (3, 4, 8), false, ((mkRat (541057) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [40, 153, 161], ⟨areaIndex (3, 4, 8), true, ((mkRat (336381) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [41, 153, 46], ⟨areaIndex (3, 7, 9), true, ((mkRat (315913) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [47, 24, 9, 147, 164, 28, 40], ⟨areaIndex (4, 6, 9), true, ((mkRat (57867) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [129, 31, 157, 156, 2, 58], ⟨areaIndex (0, 4, 9), false, ((mkRat (142181) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 3, false⟩, [129, 31, 157, 156, 5, 18, 34], ⟨areaIndex (2, 3, 9), true, ((mkRat (64189) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 8, false⟩, [129, 31, 157, 156, 163, 22], ⟨areaIndex (2, 8, 9), true, ((mkRat (172219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 2, 3, true⟩, [138, 123, 14, 9, 51, 140], ⟨areaIndex (2, 3, 6), false, ((mkRat (81919) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [138, 123, 14, 9, 16, 170, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (30487) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 8, false⟩, [60, 35, 154, 20, 166, 34, 169], ⟨areaIndex (3, 6, 8), true, ((mkRat (35207) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 2, 7, true⟩, [61, 90, 167, 20, 61], ⟨areaIndex (2, 6, 7), false, ((mkRat (223691) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [61, 155, 158, 137, 64, 66], ⟨areaIndex (3, 7, 9), false, ((mkRat (506497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [62, 174, 31, 137, 47, 5, 138], ⟨areaIndex (0, 3, 9), false, ((mkRat (705587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 1, 2, true⟩, [62, 174, 31, 137, 62], ⟨areaIndex (1, 2, 9), false, ((mkRat (519519) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 2, 8, false⟩, [181, 135, 134, 20, 22, 174], ⟨areaIndex (2, 6, 8), true, ((mkRat (86397) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 4, false⟩, [64, 41, 139, 166, 2, 54, 57], ⟨areaIndex (0, 4, 8), false, ((mkRat (26291) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 3, true⟩, [64, 170, 158, 159, 64], ⟨areaIndex (1, 3, 9), false, ((mkRat (97899) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [144, 153, 31, 159, 27, 38, 160], ⟨areaIndex (4, 7, 9), true, ((mkRat (25359) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [68, 185, 170, 40, 8, 101], ⟨areaIndex (0, 4, 9), true, ((mkRat (322411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [68, 185, 170, 40, 24, 154, 167], ⟨areaIndex (1, 6, 9), true, ((mkRat (165669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 2, false⟩, [168, 161, 153, 40, 18, 165, 22], ⟨areaIndex (1, 2, 9), true, ((mkRat (369503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 6, true⟩, [168, 161, 153, 40, 32, 35, 182], ⟨areaIndex (2, 6, 9), true, ((mkRat (21343) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, true⟩, [179, 46, 153, 41, 55, 180], ⟨areaIndex (0, 3, 8), false, ((mkRat (141249) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [179, 46, 153, 41, 64, 184], ⟨areaIndex (1, 3, 8), false, ((mkRat (64049) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [155, 188, 158], ⟨areaIndex (1, 2, 7), true, ((mkRat (156663) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [62, 182, 20], ⟨areaIndex (1, 6, 8), false, ((mkRat (16217) 31250))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [170, 159, 158], ⟨areaIndex (1, 3, 7), true, ((mkRat (350443) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [158, 187, 176], ⟨areaIndex (1, 6, 7), true, ((mkRat (478673) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [185, 171, 176], ⟨areaIndex (4, 6, 7), true, ((mkRat (220277) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [8, 162, 190, 48, 183], ⟨areaIndex (0, 1, 3), true, ((mkRat (117641) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 6, 8, 9⟩), [174, 20, 189, 22, 181], ⟨areaIndex (2, 6, 8), true, ((mkRat (21673) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 4, 7⟩), [35, 195, 196, 20, 178], ⟨areaIndex (1, 4, 6), true, ((mkRat (38217) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 8, 9⟩), [41, 158, 194, 46, 179], ⟨areaIndex (1, 7, 8), true, ((mkRat (163773) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [166, 16, 31, 102, 159, 15, 49], ⟨areaIndex (3, 8, 9), true, ((mkRat (68043) 500000))⟩⟩,
    ⟨.relation (.six 1 8 2 6 7 9), [90, 31, 176, 22, 189, 200, 193], ⟨areaIndex (2, 7, 9), true, ((mkRat (117041) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [197, 35, 8, 20, 48, 175, 63], ⟨areaIndex (0, 2, 6), true, ((mkRat (19217) 200000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [38, 20, 27, 32, 194, 35, 178], ⟨areaIndex (1, 3, 4), true, ((mkRat (61859) 200000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [38, 20, 27, 32, 194, 35, 63], ⟨areaIndex (2, 6, 7), true, ((mkRat (52303) 250000))⟩⟩,
    ⟨.relation (.six 2 6 1 4 7 9), [27, 189, 185, 20, 158, 35, 178], ⟨areaIndex (1, 4, 9), true, ((mkRat (104071) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [162, 40, 31, 8, 157, 204, 168], ⟨areaIndex (0, 1, 9), true, ((mkRat (350833) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [15, 40, 46, 8, 16, 169, 68], ⟨areaIndex (0, 8, 9), true, ((mkRat (39667) 250000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [200, 40, 46, 204, 31, 38, 168], ⟨areaIndex (1, 7, 9), true, ((mkRat (100301) 500000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [165, 170, 27, 173, 192, 40, 67], ⟨areaIndex (1, 3, 9), true, ((mkRat (110259) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [8, 46, 40, 15, 186, 41, 180], ⟨areaIndex (4, 7, 8), true, ((mkRat (179727) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [204, 46, 38, 31, 27, 201, 64], ⟨areaIndex (4, 8, 9), true, ((mkRat (29481) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [204, 54, 48], ⟨areaIndex (0, 1, 3), false, ((mkRat (889133) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [193, 162, 14], ⟨areaIndex (0, 1, 6), true, ((mkRat (2941) 20000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [209, 207, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (128887) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [31, 207, 208], ⟨areaIndex (0, 1, 8), true, ((mkRat (602501) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [198, 203, 14], ⟨areaIndex (0, 2, 8), true, ((mkRat (362469) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [169, 8, 183], ⟨areaIndex (0, 3, 8), true, ((mkRat (11081) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [40, 8, 180], ⟨areaIndex (0, 4, 9), true, ((mkRat (10487) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [40, 8, 172], ⟨areaIndex (0, 3, 9), true, ((mkRat (472447) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [35, 20, 199], ⟨areaIndex (1, 2, 4), true, ((mkRat (75417) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 7, 9)), [202, 188, 209], ⟨areaIndex (1, 2, 7), true, ((mkRat (804187) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [38, 204, 64], ⟨areaIndex (1, 4, 7), true, ((mkRat (10473) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [64, 210, 209], ⟨areaIndex (3, 7, 9), false, ((mkRat (95489) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [201, 210, 31], ⟨areaIndex (1, 3, 8), true, ((mkRat (112401) 250000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [209, 187, 176], ⟨areaIndex (1, 6, 7), true, ((mkRat (488219) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [68, 41, 211], ⟨areaIndex (3, 4, 8), false, ((mkRat (267347) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [40, 201, 212], ⟨areaIndex (3, 4, 8), true, ((mkRat (34701) 100000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [41, 201, 46], ⟨areaIndex (3, 7, 9), true, ((mkRat (161043) 500000))⟩⟩,
    ⟨.relation (.anchorQuad true), [221], ⟨areaIndex (2, 3, 4), false, ((mkRat (124583) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [213, 24, 9, 214, 219, 206, 40], ⟨areaIndex (4, 6, 9), true, ((mkRat (119531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 3, false⟩, [129, 31, 208, 207, 5, 18, 34], ⟨areaIndex (2, 3, 9), true, ((mkRat (64453) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 8, false⟩, [129, 31, 208, 207, 217, 22], ⟨areaIndex (2, 8, 9), true, ((mkRat (43747) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 4, false⟩, [129, 31, 208, 207, 8, 204, 227], ⟨areaIndex (3, 4, 9), false, ((mkRat (101989) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [129, 31, 208, 207, 218, 225], ⟨areaIndex (3, 8, 9), true, ((mkRat (136947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [190, 177, 14, 9, 16, 229, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (61583) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 8, false⟩, [60, 35, 199, 20, 225, 34, 228], ⟨areaIndex (3, 6, 8), true, ((mkRat (182389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 1, 4, true⟩, [61, 205, 226, 20, 221, 223], ⟨areaIndex (1, 4, 6), true, ((mkRat (195191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 2, 3, true⟩, [61, 205, 226, 20, 59, 66], ⟨areaIndex (2, 3, 6), false, ((mkRat (62889) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 2, 7, true⟩, [61, 205, 226, 20, 61], ⟨areaIndex (2, 6, 7), false, ((mkRat (411859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 1, 4, true⟩, [61, 202, 209, 188, 221, 223], ⟨areaIndex (1, 4, 9), true, ((mkRat (115139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [62, 233, 31, 188, 213, 5, 190], ⟨areaIndex (0, 3, 9), false, ((mkRat (5493) 8000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 1, 2, true⟩, [62, 233, 31, 188, 62], ⟨areaIndex (1, 2, 9), false, ((mkRat (2067) 4000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 2, 8, false⟩, [243, 189, 187, 20, 22, 233], ⟨areaIndex (2, 6, 8), true, ((mkRat (174811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [64, 41, 200, 225, 213, 49], ⟨areaIndex (0, 1, 8), false, ((mkRat (816871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 4, false⟩, [64, 41, 200, 225, 2, 54, 57], ⟨areaIndex (0, 4, 8), false, ((mkRat (419227) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 3, true⟩, [64, 229, 209, 210, 64], ⟨areaIndex (1, 3, 9), false, ((mkRat (375877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 7, false⟩, [64, 229, 209, 210, 64], ⟨areaIndex (1, 7, 9), false, ((mkRat (355961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [191, 235, 31, 210, 223, 38, 211], ⟨areaIndex (4, 7, 9), true, ((mkRat (216113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [68, 249, 229, 40, 18, 221, 222], ⟨areaIndex (1, 2, 9), true, ((mkRat (189309) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [68, 249, 229, 40, 24, 238, 226], ⟨areaIndex (1, 6, 9), true, ((mkRat (89643) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 6, true⟩, [227, 212, 235, 40, 32, 35, 244], ⟨areaIndex (2, 6, 9), true, ((mkRat (107229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, true⟩, [224, 46, 235, 41, 55, 242], ⟨areaIndex (0, 3, 8), false, ((mkRat (690069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [224, 46, 235, 41, 64, 247], ⟨areaIndex (1, 3, 8), false, ((mkRat (155431) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 4, true⟩, [224, 46, 235, 41, 204, 223, 241], ⟨areaIndex (1, 4, 8), true, ((mkRat (36651) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 9, true⟩, [224, 46, 235, 41, 210, 248], ⟨areaIndex (1, 8, 9), false, ((mkRat (87167) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, false⟩, [224, 46, 235, 41, 68, 234], ⟨areaIndex (3, 4, 8), false, ((mkRat (133151) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [245, 31, 208], ⟨areaIndex (0, 1, 9), false, ((mkRat (565203) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [246, 212, 208], ⟨areaIndex (0, 4, 9), false, ((mkRat (280931) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [35, 20, 238], ⟨areaIndex (1, 2, 4), true, ((mkRat (381191) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [202, 250, 209], ⟨areaIndex (1, 2, 7), true, ((mkRat (406651) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [62, 244, 20], ⟨areaIndex (1, 6, 8), false, ((mkRat (516927) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [252, 20, 251], ⟨areaIndex (1, 2, 9), true, ((mkRat (75903) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [229, 210, 209], ⟨areaIndex (1, 3, 7), true, ((mkRat (371603) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [235, 210, 31], ⟨areaIndex (1, 3, 8), true, ((mkRat (90093) 200000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [209, 251, 236], ⟨areaIndex (1, 6, 7), true, ((mkRat (251527) 500000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [41, 235, 46], ⟨areaIndex (3, 7, 9), true, ((mkRat (322947) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [249, 231, 236], ⟨areaIndex (4, 6, 7), true, ((mkRat (45881) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [8, 216, 253, 48, 246], ⟨areaIndex (0, 1, 3), true, ((mkRat (509563) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 7⟩), [18, 223, 260, 264, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (314701) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 6, 7, 9⟩), [202, 20, 252, 261, 243], ⟨areaIndex (2, 6, 7), true, ((mkRat (210893) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 6, 8, 9⟩), [233, 20, 252, 22, 243], ⟨areaIndex (2, 6, 8), true, ((mkRat (87751) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [230, 55, 38, 5, 8], ⟨areaIndex (2, 3, 7), false, ((mkRat (530667) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [33, 270, 38, 18, 64], ⟨areaIndex (2, 3, 4), true, ((mkRat (124027) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [274, 223, 38, 260, 67], ⟨areaIndex (1, 3, 4), true, ((mkRat (8083) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 4, 7⟩), [35, 266, 268, 20, 240], ⟨areaIndex (1, 4, 6), true, ((mkRat (108597) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 8, 9⟩), [41, 209, 264, 46, 224], ⟨areaIndex (1, 7, 8), true, ((mkRat (183841) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [247, 57, 275, 16, 40, 215, 102], ⟨areaIndex (1, 4, 9), false, ((mkRat (345597) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [265, 16, 31, 102, 210, 15, 49], ⟨areaIndex (3, 8, 9), true, ((mkRat (35549) 250000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [8, 31, 40, 216, 220, 255, 254], ⟨areaIndex (0, 4, 9), true, ((mkRat (343359) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 2 6 7 9), [271, 31, 236, 22, 252, 277, 262], ⟨areaIndex (2, 7, 9), true, ((mkRat (241433) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [269, 35, 8, 20, 48, 239, 63], ⟨areaIndex (0, 2, 6), true, ((mkRat (6609) 62500))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [38, 20, 223, 32, 264, 35, 240], ⟨areaIndex (1, 3, 4), true, ((mkRat (348177) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [38, 20, 223, 32, 264, 35, 63], ⟨areaIndex (2, 6, 7), true, ((mkRat (54203) 250000))⟩⟩,
    ⟨.relation (.six 2 6 1 4 7 9), [223, 252, 249, 20, 209, 35, 240], ⟨areaIndex (1, 4, 9), true, ((mkRat (121363) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [216, 40, 31, 8, 208, 283, 257], ⟨areaIndex (0, 1, 9), true, ((mkRat (187247) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [216, 40, 31, 8, 208, 283, 258], ⟨areaIndex (3, 4, 8), true, ((mkRat (176447) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [15, 40, 46, 8, 16, 287, 68], ⟨areaIndex (0, 8, 9), true, ((mkRat (16057) 100000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [277, 40, 46, 283, 31, 38, 257], ⟨areaIndex (1, 7, 9), true, ((mkRat (214079) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [260, 267, 223, 232, 261, 40, 67], ⟨areaIndex (1, 3, 9), true, ((mkRat (1181) 5000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [8, 46, 40, 15, 280, 41, 242], ⟨areaIndex (4, 7, 8), true, ((mkRat (187527) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [283, 46, 38, 31, 223, 279, 64], ⟨areaIndex (4, 8, 9), true, ((mkRat (31109) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [283, 54, 48], ⟨areaIndex (0, 1, 3), false, ((mkRat (850251) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [262, 216, 14], ⟨areaIndex (0, 1, 6), true, ((mkRat (89287) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [31, 286, 288], ⟨areaIndex (0, 1, 8), true, ((mkRat (19627) 31250))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [272, 282, 14], ⟨areaIndex (0, 2, 8), true, ((mkRat (187123) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [287, 8, 246], ⟨areaIndex (0, 3, 8), true, ((mkRat (462611) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [40, 8, 242], ⟨areaIndex (0, 4, 9), true, ((mkRat (177273) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [40, 8, 259], ⟨areaIndex (0, 3, 9), true, ((mkRat (479309) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [35, 20, 276], ⟨areaIndex (1, 2, 4), true, ((mkRat (201597) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 7, 9)), [281, 263, 289], ⟨areaIndex (1, 2, 7), true, ((mkRat (835027) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [38, 283, 64], ⟨areaIndex (1, 4, 7), true, ((mkRat (35903) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 9)), [40, 247, 278], ⟨areaIndex (1, 3, 4), false, ((mkRat (314237) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [64, 290, 289], ⟨areaIndex (3, 7, 9), false, ((mkRat (224143) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [279, 290, 31], ⟨areaIndex (1, 3, 8), true, ((mkRat (117849) 250000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [289, 251, 236], ⟨areaIndex (1, 6, 7), true, ((mkRat (516531) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [68, 41, 291], ⟨areaIndex (3, 4, 8), false, ((mkRat (263447) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [41, 279, 46], ⟨areaIndex (3, 7, 9), true, ((mkRat (82049) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [293, 24, 9, 294, 298, 285, 40], ⟨areaIndex (4, 6, 9), true, ((mkRat (12471) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 3, false⟩, [245, 31, 288, 286, 5, 18, 34], ⟨areaIndex (2, 3, 9), true, ((mkRat (129561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 8, false⟩, [245, 31, 288, 286, 296, 22], ⟨areaIndex (2, 8, 9), true, ((mkRat (7161) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 4, false⟩, [245, 31, 288, 286, 8, 283, 307], ⟨areaIndex (3, 4, 9), false, ((mkRat (186949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [245, 31, 288, 286, 297, 305], ⟨areaIndex (3, 8, 9), true, ((mkRat (9083) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [253, 237, 14, 9, 16, 308, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (124697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 1, 4, true⟩, [61, 284, 306, 20, 300, 302], ⟨areaIndex (1, 4, 6), true, ((mkRat (111581) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 2, 3, true⟩, [61, 284, 306, 20, 59, 273], ⟨areaIndex (2, 3, 6), false, ((mkRat (18441) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 2, 7, true⟩, [61, 284, 306, 20, 61], ⟨areaIndex (2, 6, 7), false, ((mkRat (383547) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 1, 4, true⟩, [61, 281, 289, 263, 300, 302], ⟨areaIndex (1, 4, 9), true, ((mkRat (141799) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [62, 311, 31, 263, 293, 5, 253], ⟨areaIndex (0, 3, 9), false, ((mkRat (660999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 1, 2, true⟩, [62, 311, 31, 263, 62], ⟨areaIndex (1, 2, 9), false, ((mkRat (512713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 1, 8, false⟩, [320, 252, 251, 20, 62, 256], ⟨areaIndex (1, 6, 8), false, ((mkRat (254949) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 2, 8, false⟩, [320, 252, 251, 20, 22, 311], ⟨areaIndex (2, 6, 8), true, ((mkRat (11101) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [64, 41, 277, 305, 293, 49], ⟨areaIndex (0, 1, 8), false, ((mkRat (404149) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 4, false⟩, [64, 41, 277, 305, 2, 54, 57], ⟨areaIndex (0, 4, 8), false, ((mkRat (418277) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 2, 6, false⟩, [64, 41, 277, 305, 20, 316, 317], ⟨areaIndex (2, 6, 8), false, ((mkRat (316121) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, false⟩, [64, 41, 277, 305, 283, 68], ⟨areaIndex (3, 4, 8), false, ((mkRat (4181) 8000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 3, true⟩, [64, 308, 289, 290, 64], ⟨areaIndex (1, 3, 9), false, ((mkRat (35629) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 7, false⟩, [64, 308, 289, 290, 64], ⟨areaIndex (1, 7, 9), false, ((mkRat (334169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [254, 313, 31, 290, 302, 38, 291], ⟨areaIndex (4, 7, 9), true, ((mkRat (1941) 8000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [68, 329, 308, 40, 8, 101], ⟨areaIndex (0, 4, 9), true, ((mkRat (184547) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [68, 329, 308, 40, 18, 300, 301], ⟨areaIndex (1, 2, 9), true, ((mkRat (15741) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [68, 329, 308, 40, 24, 315, 306], ⟨areaIndex (1, 6, 9), true, ((mkRat (19469) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 6, true⟩, [326, 292, 313, 40, 32, 35, 322], ⟨areaIndex (2, 6, 9), true, ((mkRat (108057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [304, 46, 313, 41, 64, 327], ⟨areaIndex (1, 3, 8), false, ((mkRat (599653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 4, true⟩, [304, 46, 313, 41, 283, 302, 318], ⟨areaIndex (1, 4, 8), true, ((mkRat (185201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, false⟩, [304, 46, 313, 41, 68, 312], ⟨areaIndex (3, 4, 8), false, ((mkRat (102239) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [323, 31, 288], ⟨areaIndex (0, 1, 9), false, ((mkRat (69341) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [292, 330, 288], ⟨areaIndex (0, 4, 8), true, ((mkRat (6541) 10000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [324, 292, 288], ⟨areaIndex (0, 4, 9), false, ((mkRat (137887) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [35, 20, 315], ⟨areaIndex (1, 2, 4), true, ((mkRat (204581) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [281, 331, 289], ⟨areaIndex (1, 2, 7), true, ((mkRat (849037) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [333, 20, 332], ⟨areaIndex (1, 2, 9), true, ((mkRat (395747) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [308, 290, 289], ⟨areaIndex (1, 3, 7), true, ((mkRat (31139) 40000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [289, 332, 314], ⟨areaIndex (1, 6, 7), true, ((mkRat (266733) 500000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [41, 313, 46], ⟨areaIndex (3, 7, 9), true, ((mkRat (5177) 15625))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [329, 309, 314], ⟨areaIndex (4, 6, 7), true, ((mkRat (7688) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 7⟩), [18, 302, 340, 343, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (361089) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 6, 7, 9⟩), [281, 20, 333, 341, 320], ⟨areaIndex (2, 6, 7), true, ((mkRat (55683) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 6, 8, 9⟩), [311, 20, 333, 22, 320], ⟨areaIndex (2, 6, 8), true, ((mkRat (178737) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 9⟩), [40, 343, 345, 347, 68], ⟨areaIndex (1, 3, 9), true, ((mkRat (2973) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 4, 7⟩), [35, 344, 346, 20, 317], ⟨areaIndex (1, 4, 6), true, ((mkRat (15541) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 8, 9⟩), [41, 289, 343, 46, 304], ⟨areaIndex (1, 7, 8), true, ((mkRat (25739) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 7, 8⟩), [345, 31, 350, 46, 328], ⟨areaIndex (3, 8, 9), true, ((mkRat (99) 625))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [8, 31, 40, 295, 299, 335, 334], ⟨areaIndex (0, 4, 9), true, ((mkRat (39249) 100000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [339, 334, 8, 31, 40, 295, 299], ⟨areaIndex (1, 4, 8), false, ((mkRat (192097) 500000))⟩⟩,
    ⟨.relation (.six 1 8 2 6 7 9), [348, 31, 314, 22, 333, 352, 321], ⟨areaIndex (2, 7, 9), true, ((mkRat (12699) 50000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 4 8), [338, 20, 295, 35, 48, 325, 355], ⟨areaIndex (0, 2, 6), true, ((mkRat (138631) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [38, 20, 302, 32, 343, 35, 317], ⟨areaIndex (1, 3, 4), true, ((mkRat (195929) 500000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [38, 20, 302, 32, 343, 35, 303], ⟨areaIndex (2, 6, 7), true, ((mkRat (29893) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [295, 40, 31, 8, 288, 358, 336], ⟨areaIndex (0, 1, 9), true, ((mkRat (102461) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [295, 40, 31, 8, 288, 358, 337], ⟨areaIndex (3, 4, 8), true, ((mkRat (377681) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [15, 40, 46, 8, 16, 361, 68], ⟨areaIndex (0, 8, 9), true, ((mkRat (6537) 40000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [352, 40, 46, 358, 31, 38, 336], ⟨areaIndex (1, 7, 9), true, ((mkRat (235007) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [340, 345, 302, 310, 341, 40, 67], ⟨areaIndex (1, 3, 9), true, ((mkRat (5189) 20000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [8, 46, 40, 15, 354, 41, 319], ⟨areaIndex (4, 7, 8), true, ((mkRat (20171) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [363, 360, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (737851) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [349, 357, 14], ⟨areaIndex (0, 2, 8), true, ((mkRat (6412) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [361, 8, 324], ⟨areaIndex (0, 3, 8), true, ((mkRat (244649) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [35, 20, 351], ⟨areaIndex (1, 2, 4), true, ((mkRat (13583) 31250))⟩⟩,
    ⟨.relation (.affine (1, 2, 7, 9)), [356, 342, 363], ⟨areaIndex (1, 2, 7), true, ((mkRat (442367) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [38, 358, 64], ⟨areaIndex (1, 4, 7), true, ((mkRat (187293) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [345, 364, 363], ⟨areaIndex (1, 3, 7), true, ((mkRat (165157) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [64, 364, 363], ⟨areaIndex (3, 7, 9), false, ((mkRat (101027) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [353, 364, 31], ⟨areaIndex (1, 3, 8), true, ((mkRat (10217) 20000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [363, 332, 314], ⟨areaIndex (1, 6, 7), true, ((mkRat (277197) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [41, 353, 46], ⟨areaIndex (3, 7, 9), true, ((mkRat (861) 2500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 8, false⟩, [323, 31, 362, 360, 367, 22], ⟨areaIndex (2, 8, 9), true, ((mkRat (187531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [323, 31, 362, 360, 368, 374], ⟨areaIndex (3, 8, 9), true, ((mkRat (79791) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 1, 4, true⟩, [61, 359, 375, 20, 369, 371], ⟨areaIndex (1, 4, 6), true, ((mkRat (26019) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 4, false⟩, [64, 41, 352, 374, 2, 54, 57], ⟨areaIndex (0, 4, 8), false, ((mkRat (166623) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 1, 7, false⟩, [64, 41, 352, 374, 64], ⟨areaIndex (1, 7, 8), false, ((mkRat (58943) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 3, true⟩, [64, 376, 363, 364, 64], ⟨areaIndex (1, 3, 9), false, ((mkRat (159579) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [334, 378, 31, 364, 371, 38, 365], ⟨areaIndex (4, 7, 9), true, ((mkRat (54423) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [68, 383, 376, 40, 8, 101], ⟨areaIndex (0, 4, 9), true, ((mkRat (16149) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [68, 383, 376, 40, 18, 369, 370], ⟨areaIndex (1, 2, 9), true, ((mkRat (415163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 3, false⟩, [68, 383, 376, 40, 358, 372], ⟨areaIndex (1, 3, 9), true, ((mkRat (262259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [373, 46, 378, 41, 64, 382], ⟨areaIndex (1, 3, 8), false, ((mkRat (55843) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [373, 46, 378, 41, 372, 363], ⟨areaIndex (1, 7, 8), true, ((mkRat (122063) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [383, 384, 16], ⟨areaIndex (0, 4, 7), true, ((mkRat (19221) 25000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [35, 20, 379], ⟨areaIndex (1, 2, 4), true, ((mkRat (44619) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [377, 385, 31], ⟨areaIndex (1, 2, 8), true, ((mkRat (347847) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 8), [41, 374, 388], ⟨areaIndex (1, 3, 7), true, ((mkRat (105997) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [64, 376, 386], ⟨areaIndex (1, 7, 9), false, ((mkRat (145953) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [387, 386, 31], ⟨areaIndex (3, 8, 9), false, ((mkRat (203171) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [41, 378, 46], ⟨areaIndex (3, 7, 9), true, ((mkRat (172791) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 7⟩), [18, 371, 390, 392, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (216807) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [390, 388, 391, 371, 61], ⟨areaIndex (1, 4, 8), true, ((mkRat (60223) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 8, 9⟩), [396, 31, 386, 397, 387], ⟨areaIndex (1, 4, 9), true, ((mkRat (2896) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 7, 8, 9⟩), [392, 31, 386, 388, 387], ⟨areaIndex (1, 7, 9), true, ((mkRat (25587) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 9⟩), [40, 392, 395, 396, 68], ⟨areaIndex (1, 3, 9), true, ((mkRat (283261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 8, 9⟩), [41, 399, 392, 46, 381], ⟨areaIndex (3, 7, 9), true, ((mkRat (43541) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 7, 8⟩), [401, 31, 400, 46, 393], ⟨areaIndex (3, 8, 9), true, ((mkRat (201221) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 7, 8⟩), [401, 31, 400, 46, 394], ⟨areaIndex (1, 7, 9), true, ((mkRat (57821) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 7, 8⟩), [394, 393, 400, 46, 31], ⟨areaIndex (3, 7, 9), false, ((mkRat (354447) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 7, 8⟩), [394, 393, 401, 31, 46], ⟨areaIndex (1, 3, 9), false, ((mkRat (14469) 50000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 9), [403, 8, 400, 389, 404, 48, 64], ⟨areaIndex (0, 4, 9), true, ((mkRat (232551) 500000))⟩⟩,
    ⟨.relation (.six 0 4 3 7 8 9), [404, 380, 41, 406, 46, 8, 402], ⟨areaIndex (0, 4, 7), false, ((mkRat (203583) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [405, 407, 40, 366, 398, 102, 16], ⟨areaIndex (1, 3, 4), false, ((mkRat (33959) 100000))⟩⟩]⟩, .interval 396 408⟩

def mmmm_node_rpppmmmmpEndInput : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205047) 1000000), (mkRat (834421) 1000000)), ((mkRat (1778) 15625), (mkRat (582673) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (825791) 1000000)), ((mkRat (191877) 500000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821177) 1000000))]

def mmmm_node_rpppmmmmpEndFacts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))))))))

def mmmm_node_rpppmmmmpEndSignData1 : List SignStep := (mmmm_node_rpppmmmmpEnd.signs.drop 0).take 8
def mmmm_node_rpppmmmmpEndFacts1 : List SFact := mmmm_node_rpppmmmmpEndSignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmpEndFacts0
theorem mmmm_node_rpppmmmmpEndSigns1_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts0 mmmm_node_rpppmmmmpEndSignData1 = some mmmm_node_rpppmmmmpEndFacts1 := by
  decide +kernel

def mmmm_node_rpppmmmmpEndSignData2 : List SignStep := (mmmm_node_rpppmmmmpEnd.signs.drop 8).take 8
def mmmm_node_rpppmmmmpEndFacts2 : List SFact := mmmm_node_rpppmmmmpEndSignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmpEndFacts1
theorem mmmm_node_rpppmmmmpEndSigns2_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts1 mmmm_node_rpppmmmmpEndSignData2 = some mmmm_node_rpppmmmmpEndFacts2 := by
  decide +kernel

def mmmm_node_rpppmmmmpEndSignData3 : List SignStep := (mmmm_node_rpppmmmmpEnd.signs.drop 16).take 8
def mmmm_node_rpppmmmmpEndFacts3 : List SFact := mmmm_node_rpppmmmmpEndSignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmpEndFacts2
theorem mmmm_node_rpppmmmmpEndSigns3_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts2 mmmm_node_rpppmmmmpEndSignData3 = some mmmm_node_rpppmmmmpEndFacts3 := by
  decide +kernel

def mmmm_node_rpppmmmmpEndSignData4 : List SignStep := (mmmm_node_rpppmmmmpEnd.signs.drop 24).take 5
def mmmm_node_rpppmmmmpEndFacts4 : List SFact := mmmm_node_rpppmmmmpEndSignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmpEndFacts3
theorem mmmm_node_rpppmmmmpEndSigns4_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts3 mmmm_node_rpppmmmmpEndSignData4 = some mmmm_node_rpppmmmmpEndFacts4 := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndSigns_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts0 mmmm_node_rpppmmmmpEnd.signs = some mmmm_node_rpppmmmmpEndFacts4 := by
  change replaySigns .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts0 (mmmm_node_rpppmmmmpEndSignData1 ++ (mmmm_node_rpppmmmmpEndSignData2 ++ (mmmm_node_rpppmmmmpEndSignData3 ++ (mmmm_node_rpppmmmmpEndSignData4)))) = some mmmm_node_rpppmmmmpEndFacts4
  simp only [replaySigns_append, mmmm_node_rpppmmmmpEndSigns1_checked, mmmm_node_rpppmmmmpEndSigns2_checked, mmmm_node_rpppmmmmpEndSigns3_checked, mmmm_node_rpppmmmmpEndSigns4_checked, Option.bind_some]

theorem mmmm_node_rpppmmmmpEndSeeds0_checked :
    (listSlice mmmm_node_rpppmmmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndSeeds1_checked :
    (listSlice mmmm_node_rpppmmmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndSeeds2_checked :
    (listSlice mmmm_node_rpppmmmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndSeeds3_checked :
    (listSlice mmmm_node_rpppmmmmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndSeeds4_checked :
    (listSlice mmmm_node_rpppmmmmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndSeeds5_checked :
    (listSlice mmmm_node_rpppmmmmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndSeeds6_checked :
    (listSlice mmmm_node_rpppmmmmpEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndSeeds7_checked :
    (listSlice mmmm_node_rpppmmmmpEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndSeeds8_checked :
    (listSlice mmmm_node_rpppmmmmpEnd.area.seeds (64,7)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndSeeds_checked : mmmm_node_rpppmmmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmmmpEndSeeds0_checked, mmmm_node_rpppmmmmpEndSeeds1_checked, mmmm_node_rpppmmmmpEndSeeds2_checked, mmmm_node_rpppmmmmpEndSeeds3_checked, mmmm_node_rpppmmmmpEndSeeds4_checked, mmmm_node_rpppmmmmpEndSeeds5_checked, mmmm_node_rpppmmmmpEndSeeds6_checked, mmmm_node_rpppmmmmpEndSeeds7_checked, mmmm_node_rpppmmmmpEndSeeds8_checked]

def mmmm_node_rpppmmmmpEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (166876335021) 1000000000000))⟩,
    ⟨13, true, ((mkRat (408507) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (14277728157) 40000000000))⟩,
    ⟨19, true, ((mkRat (78383097639) 500000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨27, true, ((mkRat (14277588353) 40000000000))⟩,
    ⟨34, true, ((mkRat (23704284493) 25000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (1213045977) 3125000000))⟩,
    ⟨47, true, ((mkRat (646117) 1000000))⟩,
    ⟨48, true, ((mkRat (211174536261) 500000000000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨128, true, ((mkRat (347) 500))⟩,
    ⟨129, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (279) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨248, true, ((mkRat (279) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (573) 625))⟩,
    ⟨14, false, ((mkRat (65224017) 312500000))⟩,
    ⟨17, false, ((mkRat (573) 625))⟩,
    ⟨18, false, ((mkRat (64212099) 78125000))⟩,
    ⟨23, false, ((mkRat (10435923017) 50000000000))⟩,
    ⟨24, false, ((mkRat (916799) 1000000))⟩,
    ⟨27, false, ((mkRat (916799) 1000000))⟩,
    ⟨34, false, ((mkRat (197942228729) 200000000000))⟩,
    ⟨37, false, ((mkRat (7290949063) 8000000000))⟩,
    ⟨39, false, ((mkRat (78225091301) 100000000000))⟩,
    ⟨47, false, ((mkRat (36454815217) 40000000000))⟩,
    ⟨48, false, ((mkRat (420883652239) 500000000000))⟩,
    ⟨123, false, ((mkRat (31764212129) 50000000000))⟩,
    ⟨124, false, ((mkRat (635280077513) 1000000000000))⟩,
    ⟨127, false, ((mkRat (155168387) 156250000))⟩,
    ⟨128, false, ((mkRat (784737417673) 1000000000000))⟩,
    ⟨134, false, ((mkRat (10334381209) 15625000000))⟩,
    ⟨137, false, ((mkRat (179713) 200000))⟩,
    ⟨138, false, ((mkRat (2705372173) 3906250000))⟩,
    ⟨237, false, ((mkRat (13607553367) 25000000000))⟩,
    ⟨247, false, ((mkRat (898567) 1000000))⟩,
    ⟨347, false, ((mkRat (161484171271) 200000000000))⟩,
    ⟨348, false, ((mkRat (139471128653) 250000000000))⟩,
    ⟨379, false, ((mkRat (55373708699) 100000000000))⟩,
    ⟨18, true, ((mkRat (171383) 500000))⟩,
    ⟨38, false, ((mkRat (725369) 1000000))⟩,
    ⟨46, true, ((mkRat (35143) 200000))⟩,
    ⟨67, true, ((mkRat (100901) 1000000))⟩,
    ⟨134, true, ((mkRat (221103) 1000000))⟩,
    ⟨179, true, ((mkRat (115311) 1000000))⟩,
    ⟨268, true, ((mkRat (142439) 1000000))⟩,
    ⟨139, true, ((mkRat (7819) 62500))⟩,
    ⟨234, true, ((mkRat (238367) 1000000))⟩,
    ⟨239, true, ((mkRat (12447) 125000))⟩,
    ⟨139, true, ((mkRat (9771) 62500))⟩,
    ⟨49, true, ((mkRat (228467) 1000000))⟩,
    ⟨134, true, ((mkRat (240153) 1000000))⟩,
    ⟨178, true, ((mkRat (135923) 1000000))⟩,
    ⟨146, true, ((mkRat (16557) 125000))⟩,
    ⟨289, true, ((mkRat (33727) 250000))⟩,
    ⟨389, true, ((mkRat (114559) 1000000))⟩,
    ⟨346, true, ((mkRat (6487) 40000))⟩,
    ⟨89, true, ((mkRat (106747) 1000000))⟩,
    ⟨267, true, ((mkRat (52061) 250000))⟩,
    ⟨19, true, ((mkRat (8161) 31250))⟩,
    ⟨89, true, ((mkRat (152059) 1000000))⟩,
    ⟨169, true, ((mkRat (56789) 500000))⟩,
    ⟨179, true, ((mkRat (89191) 500000))⟩,
    ⟨139, true, ((mkRat (168761) 1000000))⟩,
    ⟨249, true, ((mkRat (17893) 125000))⟩,
    ⟨478, true, ((mkRat (4717) 31250))⟩,
    ⟨489, true, ((mkRat (108539) 1000000))⟩,
    ⟨18, true, ((mkRat (506211) 1000000))⟩,
    ⟨28, true, ((mkRat (328439) 1000000))⟩,
    ⟨47, true, ((mkRat (365401) 500000))⟩,
    ⟨37, true, ((mkRat (1827) 2500))⟩,
    ⟨38, true, ((mkRat (96351) 250000))⟩,
    ⟨124, true, ((mkRat (39807) 125000))⟩,
    ⟨129, true, ((mkRat (149789) 500000))⟩,
    ⟨138, false, ((mkRat (334821) 500000))⟩,
    ⟨138, true, ((mkRat (1176) 3125))⟩,
    ⟨167, true, ((mkRat (1203) 3125))⟩,
    ⟨168, true, ((mkRat (149789) 500000))⟩,
    ⟨248, true, ((mkRat (386591) 1000000))⟩,
    ⟨348, true, ((mkRat (158049) 500000))⟩,
    ⟨379, true, ((mkRat (300559) 1000000))⟩,
    ⟨239, true, ((mkRat (127411) 1000000))⟩,
    ⟨289, true, ((mkRat (165557) 1000000))⟩,
    ⟨368, true, ((mkRat (36323) 250000))⟩,
    ⟨28, false, ((mkRat (75099) 100000))⟩,
    ⟨148, true, ((mkRat (6751) 62500))⟩,
    ⟨238, false, ((mkRat (90903) 200000))⟩,
    ⟨348, false, ((mkRat (13647) 25000))⟩,
    ⟨679, true, ((mkRat (119611) 1000000))⟩,
    ⟨167, false, ((mkRat (344353) 500000))⟩,
    ⟨268, true, ((mkRat (15819) 100000))⟩,
    ⟨368, true, ((mkRat (33427) 200000))⟩,
    ⟨146, true, ((mkRat (134373) 1000000))⟩,
    ⟨168, false, ((mkRat (133387) 250000))⟩,
    ⟨39, false, ((mkRat (45253) 62500))⟩,
    ⟨129, false, ((mkRat (526181) 1000000))⟩,
    ⟨239, false, ((mkRat (490987) 1000000))⟩,
    ⟨18, false, ((mkRat (821913) 1000000))⟩,
    ⟨479, true, ((mkRat (191069) 1000000))⟩,
    ⟨279, true, ((mkRat (174467) 1000000))⟩,
    ⟨49, true, ((mkRat (308551) 1000000))⟩,
    ⟨139, true, ((mkRat (169331) 1000000))⟩,
    ⟨169, true, ((mkRat (142029) 1000000))⟩,
    ⟨269, true, ((mkRat (106273) 1000000))⟩,
    ⟨379, false, ((mkRat (65419) 125000))⟩,
    ⟨129, true, ((mkRat (178991) 500000))⟩,
    ⟨38, false, ((mkRat (716131) 1000000))⟩,
    ⟨178, true, ((mkRat (77511) 500000))⟩,
    ⟨238, false, ((mkRat (219053) 500000))⟩,
    ⟨48, true, ((mkRat (569149) 1000000))⟩,
    ⟨124, true, ((mkRat (320373) 1000000))⟩,
    ⟨127, true, ((mkRat (710831) 1000000))⟩,
    ⟨138, false, ((mkRat (650543) 1000000))⟩,
    ⟨138, true, ((mkRat (37689) 100000))⟩,
    ⟨168, true, ((mkRat (328029) 1000000))⟩,
    ⟨16, true, ((mkRat (129747) 1000000))⟩,
    ⟨134, true, ((mkRat (7813) 31250))⟩,
    ⟨268, true, ((mkRat (42357) 250000))⟩,
    ⟨234, true, ((mkRat (241359) 1000000))⟩,
    ⟨139, true, ((mkRat (173003) 1000000))⟩,
    ⟨134, true, ((mkRat (272417) 1000000))⟩,
    ⟨389, true, ((mkRat (129913) 1000000))⟩,
    ⟨146, true, ((mkRat (86421) 500000))⟩,
    ⟨279, true, ((mkRat (55689) 250000))⟩,
    ⟨19, true, ((mkRat (161831) 500000))⟩,
    ⟨89, true, ((mkRat (39083) 250000))⟩,
    ⟨179, true, ((mkRat (11941) 62500))⟩,
    ⟨139, true, ((mkRat (193917) 1000000))⟩,
    ⟨478, true, ((mkRat (43341) 250000))⟩,
    ⟨489, true, ((mkRat (28367) 250000))⟩,
    ⟨18, true, ((mkRat (286497) 500000))⟩,
    ⟨28, true, ((mkRat (88857) 250000))⟩,
    ⟨49, true, ((mkRat (317123) 1000000))⟩,
    ⟨124, true, ((mkRat (179421) 500000))⟩,
    ⟨138, true, ((mkRat (41683) 100000))⟩,
    ⟨167, true, ((mkRat (56587) 125000))⟩,
    ⟨348, false, ((mkRat (541057) 1000000))⟩,
    ⟨348, true, ((mkRat (336381) 1000000))⟩,
    ⟨379, true, ((mkRat (315913) 1000000))⟩,
    ⟨469, true, ((mkRat (57867) 500000))⟩,
    ⟨49, false, ((mkRat (142181) 250000))⟩,
    ⟨239, true, ((mkRat (64189) 500000))⟩,
    ⟨289, true, ((mkRat (172219) 1000000))⟩,
    ⟨236, false, ((mkRat (81919) 250000))⟩,
    ⟨679, true, ((mkRat (30487) 250000))⟩,
    ⟨368, true, ((mkRat (35207) 200000))⟩,
    ⟨267, false, ((mkRat (223691) 500000))⟩,
    ⟨379, false, ((mkRat (506497) 1000000))⟩,
    ⟨39, false, ((mkRat (705587) 1000000))⟩,
    ⟨129, false, ((mkRat (519519) 1000000))⟩,
    ⟨268, true, ((mkRat (86397) 500000))⟩,
    ⟨48, false, ((mkRat (26291) 31250))⟩,
    ⟨139, false, ((mkRat (97899) 250000))⟩,
    ⟨479, true, ((mkRat (25359) 125000))⟩,
    ⟨49, true, ((mkRat (322411) 1000000))⟩,
    ⟨169, true, ((mkRat (165669) 1000000))⟩,
    ⟨129, true, ((mkRat (369503) 1000000))⟩,
    ⟨269, true, ((mkRat (21343) 200000))⟩,
    ⟨38, false, ((mkRat (141249) 200000))⟩,
    ⟨138, false, ((mkRat (64049) 100000))⟩,
    ⟨127, true, ((mkRat (156663) 200000))⟩,
    ⟨168, false, ((mkRat (16217) 31250))⟩,
    ⟨137, true, ((mkRat (350443) 500000))⟩,
    ⟨167, true, ((mkRat (478673) 1000000))⟩,
    ⟨467, true, ((mkRat (220277) 500000))⟩,
    ⟨13, true, ((mkRat (117641) 250000))⟩,
    ⟨268, true, ((mkRat (21673) 125000))⟩,
    ⟨146, true, ((mkRat (38217) 200000))⟩,
    ⟨178, true, ((mkRat (163773) 1000000))⟩,
    ⟨389, true, ((mkRat (68043) 500000))⟩,
    ⟨279, true, ((mkRat (117041) 500000))⟩,
    ⟨26, true, ((mkRat (19217) 200000))⟩,
    ⟨134, true, ((mkRat (61859) 200000))⟩,
    ⟨267, true, ((mkRat (52303) 250000))⟩,
    ⟨149, true, ((mkRat (104071) 1000000))⟩,
    ⟨19, true, ((mkRat (350833) 1000000))⟩,
    ⟨89, true, ((mkRat (39667) 250000))⟩,
    ⟨179, true, ((mkRat (100301) 500000))⟩,
    ⟨139, true, ((mkRat (110259) 500000))⟩,
    ⟨478, true, ((mkRat (179727) 1000000))⟩,
    ⟨489, true, ((mkRat (29481) 250000))⟩,
    ⟨13, false, ((mkRat (889133) 1000000))⟩,
    ⟨16, true, ((mkRat (2941) 20000))⟩,
    ⟨17, true, ((mkRat (128887) 200000))⟩,
    ⟨18, true, ((mkRat (602501) 1000000))⟩,
    ⟨28, true, ((mkRat (362469) 1000000))⟩,
    ⟨38, true, ((mkRat (11081) 25000))⟩,
    ⟨49, true, ((mkRat (10487) 31250))⟩,
    ⟨39, true, ((mkRat (472447) 1000000))⟩,
    ⟨124, true, ((mkRat (75417) 200000))⟩,
    ⟨127, true, ((mkRat (804187) 1000000))⟩,
    ⟨147, true, ((mkRat (10473) 100000))⟩,
    ⟨379, false, ((mkRat (95489) 200000))⟩,
    ⟨138, true, ((mkRat (112401) 250000))⟩,
    ⟨167, true, ((mkRat (488219) 1000000))⟩,
    ⟨348, false, ((mkRat (267347) 500000))⟩,
    ⟨348, true, ((mkRat (34701) 100000))⟩,
    ⟨379, true, ((mkRat (161043) 500000))⟩,
    ⟨234, false, ((mkRat (124583) 200000))⟩,
    ⟨469, true, ((mkRat (119531) 1000000))⟩,
    ⟨239, true, ((mkRat (64453) 500000))⟩,
    ⟨289, true, ((mkRat (43747) 250000))⟩,
    ⟨349, false, ((mkRat (101989) 500000))⟩,
    ⟨389, true, ((mkRat (136947) 1000000))⟩,
    ⟨679, true, ((mkRat (61583) 500000))⟩,
    ⟨368, true, ((mkRat (182389) 1000000))⟩,
    ⟨146, true, ((mkRat (195191) 1000000))⟩,
    ⟨236, false, ((mkRat (62889) 200000))⟩,
    ⟨267, false, ((mkRat (411859) 1000000))⟩,
    ⟨149, true, ((mkRat (115139) 1000000))⟩,
    ⟨39, false, ((mkRat (5493) 8000))⟩,
    ⟨129, false, ((mkRat (2067) 4000))⟩,
    ⟨268, true, ((mkRat (174811) 1000000))⟩,
    ⟨18, false, ((mkRat (816871) 1000000))⟩,
    ⟨48, false, ((mkRat (419227) 500000))⟩,
    ⟨139, false, ((mkRat (375877) 1000000))⟩,
    ⟨179, false, ((mkRat (355961) 1000000))⟩,
    ⟨479, true, ((mkRat (216113) 1000000))⟩,
    ⟨129, true, ((mkRat (189309) 500000))⟩,
    ⟨169, true, ((mkRat (89643) 500000))⟩,
    ⟨269, true, ((mkRat (107229) 1000000))⟩,
    ⟨38, false, ((mkRat (690069) 1000000))⟩,
    ⟨138, false, ((mkRat (155431) 250000))⟩,
    ⟨148, true, ((mkRat (36651) 250000))⟩,
    ⟨189, false, ((mkRat (87167) 500000))⟩,
    ⟨348, false, ((mkRat (133151) 250000))⟩,
    ⟨19, false, ((mkRat (565203) 1000000))⟩,
    ⟨49, false, ((mkRat (280931) 500000))⟩,
    ⟨124, true, ((mkRat (381191) 1000000))⟩,
    ⟨127, true, ((mkRat (406651) 500000))⟩,
    ⟨168, false, ((mkRat (516927) 1000000))⟩,
    ⟨129, true, ((mkRat (75903) 200000))⟩,
    ⟨137, true, ((mkRat (371603) 500000))⟩,
    ⟨138, true, ((mkRat (90093) 200000))⟩,
    ⟨167, true, ((mkRat (251527) 500000))⟩,
    ⟨379, true, ((mkRat (322947) 1000000))⟩,
    ⟨467, true, ((mkRat (45881) 100000))⟩,
    ⟨13, true, ((mkRat (509563) 1000000))⟩,
    ⟨134, true, ((mkRat (314701) 1000000))⟩,
    ⟨267, true, ((mkRat (210893) 1000000))⟩,
    ⟨268, true, ((mkRat (87751) 500000))⟩,
    ⟨237, false, ((mkRat (530667) 1000000))⟩,
    ⟨234, true, ((mkRat (124027) 500000))⟩,
    ⟨134, true, ((mkRat (8083) 25000))⟩,
    ⟨146, true, ((mkRat (108597) 500000))⟩,
    ⟨178, true, ((mkRat (183841) 1000000))⟩,
    ⟨149, false, ((mkRat (345597) 1000000))⟩,
    ⟨389, true, ((mkRat (35549) 250000))⟩,
    ⟨49, true, ((mkRat (343359) 1000000))⟩,
    ⟨279, true, ((mkRat (241433) 1000000))⟩,
    ⟨26, true, ((mkRat (6609) 62500))⟩,
    ⟨134, true, ((mkRat (348177) 1000000))⟩,
    ⟨267, true, ((mkRat (54203) 250000))⟩,
    ⟨149, true, ((mkRat (121363) 1000000))⟩,
    ⟨19, true, ((mkRat (187247) 500000))⟩,
    ⟨348, true, ((mkRat (176447) 500000))⟩,
    ⟨89, true, ((mkRat (16057) 100000))⟩,
    ⟨179, true, ((mkRat (214079) 1000000))⟩,
    ⟨139, true, ((mkRat (1181) 5000))⟩,
    ⟨478, true, ((mkRat (187527) 1000000))⟩,
    ⟨489, true, ((mkRat (31109) 250000))⟩,
    ⟨13, false, ((mkRat (850251) 1000000))⟩,
    ⟨16, true, ((mkRat (89287) 500000))⟩,
    ⟨18, true, ((mkRat (19627) 31250))⟩,
    ⟨28, true, ((mkRat (187123) 500000))⟩,
    ⟨38, true, ((mkRat (462611) 1000000))⟩,
    ⟨49, true, ((mkRat (177273) 500000))⟩,
    ⟨39, true, ((mkRat (479309) 1000000))⟩,
    ⟨124, true, ((mkRat (201597) 500000))⟩,
    ⟨127, true, ((mkRat (835027) 1000000))⟩,
    ⟨147, true, ((mkRat (35903) 250000))⟩,
    ⟨134, false, ((mkRat (314237) 500000))⟩,
    ⟨379, false, ((mkRat (224143) 500000))⟩,
    ⟨138, true, ((mkRat (117849) 250000))⟩,
    ⟨167, true, ((mkRat (516531) 1000000))⟩,
    ⟨348, false, ((mkRat (263447) 500000))⟩,
    ⟨379, true, ((mkRat (82049) 250000))⟩,
    ⟨469, true, ((mkRat (12471) 100000))⟩,
    ⟨239, true, ((mkRat (129561) 1000000))⟩,
    ⟨289, true, ((mkRat (7161) 40000))⟩,
    ⟨349, false, ((mkRat (186949) 1000000))⟩,
    ⟨389, true, ((mkRat (9083) 62500))⟩,
    ⟨679, true, ((mkRat (124697) 1000000))⟩,
    ⟨146, true, ((mkRat (111581) 500000))⟩,
    ⟨236, false, ((mkRat (18441) 62500))⟩,
    ⟨267, false, ((mkRat (383547) 1000000))⟩,
    ⟨149, true, ((mkRat (141799) 1000000))⟩,
    ⟨39, false, ((mkRat (660999) 1000000))⟩,
    ⟨129, false, ((mkRat (512713) 1000000))⟩,
    ⟨168, false, ((mkRat (254949) 500000))⟩,
    ⟨268, true, ((mkRat (11101) 62500))⟩,
    ⟨18, false, ((mkRat (404149) 500000))⟩,
    ⟨48, false, ((mkRat (418277) 500000))⟩,
    ⟨268, false, ((mkRat (316121) 1000000))⟩,
    ⟨348, false, ((mkRat (4181) 8000))⟩,
    ⟨139, false, ((mkRat (35629) 100000))⟩,
    ⟨179, false, ((mkRat (334169) 1000000))⟩,
    ⟨479, true, ((mkRat (1941) 8000))⟩,
    ⟨49, true, ((mkRat (184547) 500000))⟩,
    ⟨129, true, ((mkRat (15741) 40000))⟩,
    ⟨169, true, ((mkRat (19469) 100000))⟩,
    ⟨269, true, ((mkRat (108057) 1000000))⟩,
    ⟨138, false, ((mkRat (599653) 1000000))⟩,
    ⟨148, true, ((mkRat (185201) 1000000))⟩,
    ⟨348, false, ((mkRat (102239) 200000))⟩,
    ⟨19, false, ((mkRat (69341) 125000))⟩,
    ⟨48, true, ((mkRat (6541) 10000))⟩,
    ⟨49, false, ((mkRat (137887) 250000))⟩,
    ⟨124, true, ((mkRat (204581) 500000))⟩,
    ⟨127, true, ((mkRat (849037) 1000000))⟩,
    ⟨129, true, ((mkRat (395747) 1000000))⟩,
    ⟨137, true, ((mkRat (31139) 40000))⟩,
    ⟨167, true, ((mkRat (266733) 500000))⟩,
    ⟨379, true, ((mkRat (5177) 15625))⟩,
    ⟨467, true, ((mkRat (7688) 15625))⟩,
    ⟨134, true, ((mkRat (361089) 1000000))⟩,
    ⟨267, true, ((mkRat (55683) 250000))⟩,
    ⟨268, true, ((mkRat (178737) 1000000))⟩,
    ⟨139, true, ((mkRat (2973) 12500))⟩,
    ⟨146, true, ((mkRat (15541) 62500))⟩,
    ⟨178, true, ((mkRat (25739) 125000))⟩,
    ⟨389, true, ((mkRat (99) 625))⟩,
    ⟨49, true, ((mkRat (39249) 100000))⟩,
    ⟨148, false, ((mkRat (192097) 500000))⟩,
    ⟨279, true, ((mkRat (12699) 50000))⟩,
    ⟨26, true, ((mkRat (138631) 1000000))⟩,
    ⟨134, true, ((mkRat (195929) 500000))⟩,
    ⟨267, true, ((mkRat (29893) 125000))⟩,
    ⟨19, true, ((mkRat (102461) 250000))⟩,
    ⟨348, true, ((mkRat (377681) 1000000))⟩,
    ⟨89, true, ((mkRat (6537) 40000))⟩,
    ⟨179, true, ((mkRat (235007) 1000000))⟩,
    ⟨139, true, ((mkRat (5189) 20000))⟩,
    ⟨478, true, ((mkRat (20171) 100000))⟩,
    ⟨17, true, ((mkRat (737851) 1000000))⟩,
    ⟨28, true, ((mkRat (6412) 15625))⟩,
    ⟨38, true, ((mkRat (244649) 500000))⟩,
    ⟨124, true, ((mkRat (13583) 31250))⟩,
    ⟨127, true, ((mkRat (442367) 500000))⟩,
    ⟨147, true, ((mkRat (187293) 1000000))⟩,
    ⟨137, true, ((mkRat (165157) 200000))⟩,
    ⟨379, false, ((mkRat (101027) 250000))⟩,
    ⟨138, true, ((mkRat (10217) 20000))⟩,
    ⟨167, true, ((mkRat (277197) 500000))⟩,
    ⟨379, true, ((mkRat (861) 2500))⟩,
    ⟨289, true, ((mkRat (187531) 1000000))⟩,
    ⟨389, true, ((mkRat (79791) 500000))⟩,
    ⟨146, true, ((mkRat (26019) 100000))⟩,
    ⟨48, false, ((mkRat (166623) 200000))⟩,
    ⟨178, false, ((mkRat (58943) 200000))⟩,
    ⟨139, false, ((mkRat (159579) 500000))⟩,
    ⟨479, true, ((mkRat (54423) 200000))⟩,
    ⟨49, true, ((mkRat (16149) 40000))⟩,
    ⟨129, true, ((mkRat (415163) 1000000))⟩,
    ⟨139, true, ((mkRat (262259) 1000000))⟩,
    ⟨138, false, ((mkRat (55843) 100000))⟩,
    ⟨178, true, ((mkRat (122063) 500000))⟩,
    ⟨47, true, ((mkRat (19221) 25000))⟩,
    ⟨124, true, ((mkRat (44619) 100000))⟩,
    ⟨128, true, ((mkRat (347847) 500000))⟩,
    ⟨137, true, ((mkRat (105997) 125000))⟩,
    ⟨179, false, ((mkRat (145953) 500000))⟩,
    ⟨389, false, ((mkRat (203171) 1000000))⟩,
    ⟨379, true, ((mkRat (172791) 500000))⟩,
    ⟨134, true, ((mkRat (216807) 500000))⟩,
    ⟨148, true, ((mkRat (60223) 250000))⟩,
    ⟨149, true, ((mkRat (2896) 15625))⟩,
    ⟨179, true, ((mkRat (25587) 100000))⟩,
    ⟨139, true, ((mkRat (283261) 1000000))⟩,
    ⟨379, true, ((mkRat (43541) 125000))⟩,
    ⟨389, true, ((mkRat (201221) 1000000))⟩,
    ⟨179, true, ((mkRat (57821) 200000))⟩,
    ⟨379, false, ((mkRat (354447) 1000000))⟩,
    ⟨139, false, ((mkRat (14469) 50000))⟩,
    ⟨49, true, ((mkRat (232551) 500000))⟩,
    ⟨47, false, ((mkRat (203583) 250000))⟩,
    ⟨134, false, ((mkRat (33959) 100000))⟩]
theorem mmmm_node_rpppmmmmpEndRecords_eq : mmmm_node_rpppmmmmpEndRecords = mmmm_node_rpppmmmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rpppmmmmpEndArea0_checked :
    mmmm_node_rpppmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 mmmm_node_rpppmmmmpEndRecords (0,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndArea1_checked :
    mmmm_node_rpppmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 mmmm_node_rpppmmmmpEndRecords (12,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndArea2_checked :
    mmmm_node_rpppmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 mmmm_node_rpppmmmmpEndRecords (24,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndArea3_checked :
    mmmm_node_rpppmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 mmmm_node_rpppmmmmpEndRecords (36,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndArea4_checked :
    mmmm_node_rpppmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 mmmm_node_rpppmmmmpEndRecords (48,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndArea5_checked :
    mmmm_node_rpppmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 mmmm_node_rpppmmmmpEndRecords (60,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndArea6_checked :
    mmmm_node_rpppmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 mmmm_node_rpppmmmmpEndRecords (72,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndArea7_checked :
    mmmm_node_rpppmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 mmmm_node_rpppmmmmpEndRecords (84,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndArea8_checked :
    mmmm_node_rpppmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 mmmm_node_rpppmmmmpEndRecords (96,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndArea9_checked :
    mmmm_node_rpppmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 mmmm_node_rpppmmmmpEndRecords (108,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndArea10_checked :
    mmmm_node_rpppmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 mmmm_node_rpppmmmmpEndRecords (120,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndArea11_checked :
    mmmm_node_rpppmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 mmmm_node_rpppmmmmpEndRecords (132,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndArea12_checked :
    mmmm_node_rpppmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 mmmm_node_rpppmmmmpEndRecords (144,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndArea13_checked :
    mmmm_node_rpppmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 mmmm_node_rpppmmmmpEndRecords (156,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndArea14_checked :
    mmmm_node_rpppmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 mmmm_node_rpppmmmmpEndRecords (168,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndArea15_checked :
    mmmm_node_rpppmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 mmmm_node_rpppmmmmpEndRecords (180,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndArea16_checked :
    mmmm_node_rpppmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 mmmm_node_rpppmmmmpEndRecords (192,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndArea17_checked :
    mmmm_node_rpppmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 mmmm_node_rpppmmmmpEndRecords (204,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndArea18_checked :
    mmmm_node_rpppmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 mmmm_node_rpppmmmmpEndRecords (216,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndArea19_checked :
    mmmm_node_rpppmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 mmmm_node_rpppmmmmpEndRecords (228,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndArea20_checked :
    mmmm_node_rpppmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 mmmm_node_rpppmmmmpEndRecords (240,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndArea21_checked :
    mmmm_node_rpppmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 mmmm_node_rpppmmmmpEndRecords (252,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndArea22_checked :
    mmmm_node_rpppmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 mmmm_node_rpppmmmmpEndRecords (264,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndArea23_checked :
    mmmm_node_rpppmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 mmmm_node_rpppmmmmpEndRecords (276,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndArea24_checked :
    mmmm_node_rpppmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 mmmm_node_rpppmmmmpEndRecords (288,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndArea25_checked :
    mmmm_node_rpppmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 mmmm_node_rpppmmmmpEndRecords (300,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndArea26_checked :
    mmmm_node_rpppmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 mmmm_node_rpppmmmmpEndRecords (312,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndArea27_checked :
    mmmm_node_rpppmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 mmmm_node_rpppmmmmpEndRecords (324,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndArea28_checked :
    mmmm_node_rpppmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 mmmm_node_rpppmmmmpEndRecords (336,2) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmpEndArea_checked :
    mmmm_node_rpppmmmmpEnd.area.check .mmmm mmmm_node_rpppmmmmpEndInput mmmm_node_rpppmmmmpEndFacts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rpppmmmmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 2)] mmmm_node_rpppmmmmpEndRecords_eq (by decide +kernel) mmmm_node_rpppmmmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmmmpEndArea0_checked, mmmm_node_rpppmmmmpEndArea1_checked, mmmm_node_rpppmmmmpEndArea2_checked, mmmm_node_rpppmmmmpEndArea3_checked, mmmm_node_rpppmmmmpEndArea4_checked, mmmm_node_rpppmmmmpEndArea5_checked, mmmm_node_rpppmmmmpEndArea6_checked, mmmm_node_rpppmmmmpEndArea7_checked, mmmm_node_rpppmmmmpEndArea8_checked, mmmm_node_rpppmmmmpEndArea9_checked, mmmm_node_rpppmmmmpEndArea10_checked, mmmm_node_rpppmmmmpEndArea11_checked, mmmm_node_rpppmmmmpEndArea12_checked, mmmm_node_rpppmmmmpEndArea13_checked, mmmm_node_rpppmmmmpEndArea14_checked, mmmm_node_rpppmmmmpEndArea15_checked, mmmm_node_rpppmmmmpEndArea16_checked, mmmm_node_rpppmmmmpEndArea17_checked, mmmm_node_rpppmmmmpEndArea18_checked, mmmm_node_rpppmmmmpEndArea19_checked, mmmm_node_rpppmmmmpEndArea20_checked, mmmm_node_rpppmmmmpEndArea21_checked, mmmm_node_rpppmmmmpEndArea22_checked, mmmm_node_rpppmmmmpEndArea23_checked, mmmm_node_rpppmmmmpEndArea24_checked, mmmm_node_rpppmmmmpEndArea25_checked, mmmm_node_rpppmmmmpEndArea26_checked, mmmm_node_rpppmmmmpEndArea27_checked, mmmm_node_rpppmmmmpEndArea28_checked]

theorem mmmm_node_rpppmmmmpEnd_checked : mmmm_node_rpppmmmmpEnd.check .mmmm mmmm_node_rpppmmmmpEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))) = true := by
  apply AreaLeaf.check_of_parts mmmm_node_rpppmmmmpEndSigns_checked mmmm_node_rpppmmmmpEndArea_checked
  rw [← mmmm_node_rpppmmmmpEndRecords_eq]
  decide +kernel

def mmmm_node_rpppmmmmp : Branch :=
  .area mmmm_node_rpppmmmmpEnd

theorem mmmm_node_rpppmmmmp_checked : mmmm_node_rpppmmmmp.check .mmmm [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205047) 1000000), (mkRat (834421) 1000000)), ((mkRat (1778) 15625), (mkRat (582673) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (825791) 1000000)), ((mkRat (191877) 500000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821177) 1000000))] (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))) = true := by
  change mmmm_node_rpppmmmmpEnd.check .mmmm mmmm_node_rpppmmmmpEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))) = true
  rw [mmmm_node_rpppmmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
