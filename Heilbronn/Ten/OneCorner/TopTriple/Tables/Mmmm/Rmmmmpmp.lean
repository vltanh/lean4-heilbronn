module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmmmpmp of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rmmmmpmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-1156963843) 10000000000)),
    .box (0, 3, 8) true ((mkRat (-2097099371) 6250000000)),
    .box (0, 3, 9) true ((mkRat (-1213045977) 3125000000)),
    .box (0, 4, 6) false ((mkRat (38069857351) 500000000000)),
    .box (0, 4, 8) false ((mkRat (-70147892989) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-3092154289) 15625000000)),
    .box (1, 2, 8) true ((mkRat (-170327876583) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-1714281091) 250000000000)),
    .box (1, 3, 8) true ((mkRat (-216903011) 1562500000)),
    .box (1, 7, 8) false ((mkRat (1046345293) 15625000000)),
    .box (2, 4, 8) false ((mkRat (-101910457197) 500000000000)),
    .box (2, 6, 7) false ((mkRat (535074751) 125000000000)),
    .box (2, 6, 8) false ((mkRat (13628030649) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (178608719) 31250000000)),
    .box (2, 8, 9) true ((mkRat (698833569) 25000000000)),
    .box (3, 6, 8) false ((mkRat (3283398053) 500000000000)),
    .support ⟨(0, 6, 8), [], 7, ((6, 7, 8), false)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 8), [], 4, ((4, 6, 8), true)⟩ 7 4 true,
    .support ⟨(3, 6, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 1, ((1, 8, 9), true)⟩ 4 1 true,
    .line ⟨1, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .plucker ⟨6, 0, 1, 2, 9⟩ ((2, 6, 9), false),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), true)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (408507) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (14277728157) 40000000000))),
    (.cost (0, 1, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (408503) 1000000))),
    (.floor (0, 2, 7) true, ((mkRat (14277588353) 40000000000))),
    (.floor (0, 2, 8) true, ((mkRat (110221053951) 500000000000))),
    (.floor (0, 3, 4) true, ((mkRat (23704284493) 25000000000))),
    (.floor (0, 3, 7) true, ((mkRat (129223) 200000))),
    (.floor (0, 3, 8) true, ((mkRat (2097099371) 6250000000))),
    (.floor (0, 3, 9) true, ((mkRat (1213045977) 3125000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (547006577729) 1000000000000))),
    (.floor (1, 2, 8) true, ((mkRat (170327876583) 500000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 7) true, ((mkRat (1118256607) 2000000000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.floor (2, 4, 7) false, ((mkRat (22365207091) 40000000000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (65224017) 312500000))),
    (.cap (0, 1, 7) false .box, ((mkRat (573) 625))),
    (.cap (0, 2, 3) true .box, ((mkRat (10435923017) 50000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (197942228729) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (7290949063) 8000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (156254347459) 200000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (36454815217) 40000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (420883652239) 500000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (152639775403) 250000000000))),
    (.cap (0, 7, 9) true .box, ((mkRat (19367862507) 40000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (155168387) 156250000))),
    (.cap (1, 3, 4) true .box, ((mkRat (10334381209) 15625000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (179713) 200000))),
    (.cap (1, 3, 9) true .box, ((mkRat (9626168333) 15625000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (136074867739) 250000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (516975235481) 1000000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (3307022781) 5000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (13607553367) 25000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (452784988137) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (161484171271) 200000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (556127816127) 1000000000000)))], #[⟨.relation (.fan (0, 3, 7) 8), [46, 36, 18], ⟨areaIndex (0, 3, 8), false, ((mkRat (725369) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [49, 40, 16], ⟨areaIndex (0, 8, 9), false, ((mkRat (58721) 125000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [57, 40, 30], ⟨areaIndex (1, 4, 9), false, ((mkRat (10343) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [9, 17, 12, 13, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (203551) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 7⟩), [24, 1, 26, 0, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (90517) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [31, 67, 33, 19, 54], ⟨areaIndex (2, 3, 4), true, ((mkRat (11711) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [68, 15, 34, 6, 45], ⟨areaIndex (2, 4, 8), true, ((mkRat (55879) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [68, 16, 35, 6, 45], ⟨areaIndex (2, 4, 9), true, ((mkRat (26103) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [33, 40, 35, 39, 62], ⟨areaIndex (4, 7, 9), true, ((mkRat (16451) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [36, 3, 24, 18, 46], ⟨areaIndex (1, 7, 8), true, ((mkRat (93479) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [33, 18, 36, 14, 46], ⟨areaIndex (4, 7, 8), true, ((mkRat (141637) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 9⟩), [32, 29, 71, 21, 56], ⟨areaIndex (2, 7, 9), true, ((mkRat (56949) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [71, 4, 29, 16, 51], ⟨areaIndex (1, 4, 9), true, ((mkRat (129421) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 4 7 9), [71, 0, 29, 9, 75, 10, 47], ⟨areaIndex (1, 4, 7), true, ((mkRat (288713) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 7 8 9), [72, 16, 41, 1, 29, 15, 48], ⟨areaIndex (1, 8, 9), true, ((mkRat (4357) 40000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 9), [24, 17, 37, 2, 29, 66, 55], ⟨areaIndex (0, 6, 7), true, ((mkRat (157247) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 1 4 8 9), [27, 17, 40, 2, 77, 13, 65], ⟨areaIndex (0, 6, 8), true, ((mkRat (135133) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [19, 78, 23, 7, 20, 10, 43], ⟨areaIndex (2, 3, 6), true, ((mkRat (74801) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [33, 2, 14, 23, 10, 25, 45], ⟨areaIndex (1, 6, 7), true, ((mkRat (191139) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [34, 2, 15, 23, 11, 25, 45], ⟨areaIndex (1, 6, 8), true, ((mkRat (61479) 500000))⟩⟩,
    ⟨.relation (.six 1 7 0 4 6 9), [13, 29, 17, 76, 16, 81, 43], ⟨areaIndex (4, 6, 9), true, ((mkRat (12111) 125000))⟩⟩,
    ⟨.relation (.six 1 7 2 4 8 9), [69, 29, 40, 21, 70, 72, 56], ⟨areaIndex (2, 8, 9), true, ((mkRat (39783) 250000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [34, 29, 40, 24, 35, 72, 56], ⟨areaIndex (3, 8, 9), true, ((mkRat (19897) 125000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [9, 29, 33, 4, 10, 75, 48], ⟨areaIndex (1, 3, 9), true, ((mkRat (100241) 250000))⟩⟩,
    ⟨.relation (.six 1 9 0 4 7 8), [73, 4, 18, 75, 15, 29, 48], ⟨areaIndex (1, 8, 9), true, ((mkRat (15923) 125000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 7 9), [3, 40, 29, 15, 4, 73, 57], ⟨areaIndex (0, 7, 9), true, ((mkRat (53099) 200000))⟩⟩,
    ⟨.relation (.six 4 8 1 6 7 9), [81, 40, 29, 38, 28, 73, 57], ⟨areaIndex (6, 7, 9), true, ((mkRat (110053) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [19, 71, 31, 75, 21, 35, 54], ⟨areaIndex (2, 4, 9), true, ((mkRat (13859) 125000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 4 7), [6, 89, 32, 17, 7, 83, 48], ⟨areaIndex (2, 6, 9), true, ((mkRat (144331) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 9), [0, 41, 86, 18, 4, 36, 47], ⟨areaIndex (1, 7, 8), true, ((mkRat (129567) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [9, 41, 35, 18, 16, 36, 47], ⟨areaIndex (4, 7, 8), true, ((mkRat (39287) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 40, 9, 87, 1, 85, 64], ⟨areaIndex (1, 3, 4), true, ((mkRat (369493) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 40, 9, 87, 1, 85, 53], ⟨areaIndex (0, 8, 9), true, ((mkRat (262437) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [53, 64, 0, 40, 1, 85, 9], ⟨areaIndex (1, 8, 9), false, ((mkRat (272009) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [94, 45, 42], ⟨areaIndex (0, 1, 3), false, ((mkRat (165787) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [76, 48, 42], ⟨areaIndex (0, 1, 7), false, ((mkRat (6651) 8000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [82, 2, 79], ⟨areaIndex (0, 1, 8), true, ((mkRat (351091) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [33, 9, 46], ⟨areaIndex (0, 4, 7), true, ((mkRat (365401) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [33, 9, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (1827) 2500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [34, 9, 49], ⟨areaIndex (0, 3, 8), true, ((mkRat (96351) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [83, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (35361) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [40, 49, 95], ⟨areaIndex (0, 4, 9), false, ((mkRat (486331) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [80, 20, 23], ⟨areaIndex (1, 2, 3), true, ((mkRat (167801) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [91, 20, 28], ⟨areaIndex (1, 2, 9), true, ((mkRat (330331) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [85, 86, 96], ⟨areaIndex (1, 3, 8), true, ((mkRat (288131) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [71, 75, 29], ⟨areaIndex (1, 4, 7), true, ((mkRat (354029) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [56, 75, 29], ⟨areaIndex (4, 7, 9), false, ((mkRat (321879) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [40, 75, 87], ⟨areaIndex (1, 4, 8), true, ((mkRat (69961) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [40, 57, 87], ⟨areaIndex (1, 4, 9), false, ((mkRat (18537) 62500))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [90, 84, 40], ⟨areaIndex (2, 4, 8), true, ((mkRat (90751) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 85, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (43147) 125000))⟩⟩,
    ⟨.relation (.anchorQuad false), [94], ⟨areaIndex (1, 2, 3), false, ((mkRat (630507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [97, 23, 66, 2, 100, 108, 33], ⟨areaIndex (4, 6, 7), true, ((mkRat (217221) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [97, 23, 66, 2, 15, 110, 113], ⟨areaIndex (4, 6, 8), true, ((mkRat (385447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [97, 23, 66, 2, 103, 75, 35], ⟨areaIndex (4, 6, 9), true, ((mkRat (123247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 9, true⟩, [46, 36, 18, 102, 4, 86, 29], ⟨areaIndex (1, 8, 9), true, ((mkRat (71703) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 3, 4, false⟩, [46, 36, 18, 102, 9, 61], ⟨areaIndex (3, 4, 8), false, ((mkRat (13647) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 3, false⟩, [48, 71, 88, 103, 9, 101], ⟨areaIndex (0, 3, 9), true, ((mkRat (251527) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 3, true⟩, [49, 116, 79, 13, 45, 63], ⟨areaIndex (0, 3, 6), false, ((mkRat (126829) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 7, true⟩, [49, 116, 79, 13, 48, 18], ⟨areaIndex (0, 6, 7), false, ((mkRat (23943) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 8, true⟩, [49, 116, 79, 13, 49], ⟨areaIndex (0, 6, 8), false, ((mkRat (363321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, true⟩, [49, 116, 79, 13, 44, 58, 60], ⟨areaIndex (2, 3, 6), false, ((mkRat (43107) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 1, 8, true⟩, [49, 40, 95, 103, 99, 57], ⟨areaIndex (1, 8, 9), false, ((mkRat (247333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [49, 40, 95, 103, 101, 33, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (175419) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 4, 7, true⟩, [49, 40, 95, 103, 100, 93], ⟨areaIndex (4, 7, 9), true, ((mkRat (8347) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [104, 117, 17, 13, 9, 120], ⟨areaIndex (0, 3, 6), true, ((mkRat (138757) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 7, false⟩, [104, 117, 17, 13, 100, 88], ⟨areaIndex (0, 6, 7), true, ((mkRat (190519) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 1, 4, false⟩, [104, 117, 17, 13, 42, 111], ⟨areaIndex (1, 4, 6), false, ((mkRat (108803) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 7, false⟩, [104, 117, 17, 13, 7, 32, 74], ⟨areaIndex (2, 6, 7), true, ((mkRat (80971) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 8, false⟩, [104, 117, 17, 13, 8, 112, 84], ⟨areaIndex (2, 6, 8), true, ((mkRat (42731) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [104, 117, 17, 13, 101, 33, 126], ⟨areaIndex (3, 6, 7), true, ((mkRat (2051) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 8, false⟩, [104, 117, 17, 13, 102, 113, 85], ⟨areaIndex (3, 6, 8), true, ((mkRat (10083) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 4, 7, false⟩, [104, 117, 17, 13, 48, 109], ⟨areaIndex (4, 6, 7), false, ((mkRat (156091) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, true⟩, [104, 117, 17, 13, 18, 93, 41], ⟨areaIndex (6, 7, 8), true, ((mkRat (52633) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 1, 9, true⟩, [114, 80, 23, 20, 106, 86], ⟨areaIndex (1, 6, 9), true, ((mkRat (53933) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 3, 7, true⟩, [114, 80, 23, 20, 54, 59], ⟨areaIndex (3, 6, 7), false, ((mkRat (713773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [114, 80, 23, 20, 29, 74, 126], ⟨areaIndex (6, 7, 9), true, ((mkRat (150913) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 3, 4, true⟩, [52, 131, 81, 20, 53, 58, 33], ⟨areaIndex (3, 4, 6), false, ((mkRat (66809) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [54, 36, 92, 107, 97, 98], ⟨areaIndex (0, 1, 8), false, ((mkRat (372489) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [56, 127, 29, 75, 0, 9, 101], ⟨areaIndex (0, 3, 9), true, ((mkRat (144337) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 6, 8, false⟩, [56, 127, 29, 75, 82, 116, 136], ⟨areaIndex (6, 8, 9), true, ((mkRat (157479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 1, false⟩, [57, 40, 118, 75, 42, 141], ⟨areaIndex (0, 1, 9), false, ((mkRat (462207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 4, false⟩, [57, 40, 118, 75, 1, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (440109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 2, 8, false⟩, [57, 40, 118, 75, 22, 112], ⟨areaIndex (2, 8, 9), true, ((mkRat (20247) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 2, false⟩, [61, 93, 36, 113, 5, 6, 7], ⟨areaIndex (0, 2, 8), true, ((mkRat (9687) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [61, 93, 36, 113, 9, 101], ⟨areaIndex (0, 3, 8), true, ((mkRat (6588) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 6, false⟩, [61, 93, 36, 113, 23, 25, 81], ⟨areaIndex (1, 6, 8), true, ((mkRat (67477) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, true⟩, [119, 40, 85, 35, 45, 63], ⟨areaIndex (0, 3, 9), false, ((mkRat (388031) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [119, 40, 85, 35, 33, 93], ⟨areaIndex (4, 7, 9), true, ((mkRat (145007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 0, 3, true⟩, [138, 136, 36, 134, 121, 46], ⟨areaIndex (0, 3, 8), false, ((mkRat (724317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 3, true⟩, [138, 136, 36, 134, 23, 54], ⟨areaIndex (1, 3, 8), false, ((mkRat (159213) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 3, 6, false⟩, [138, 136, 36, 134, 138], ⟨areaIndex (3, 6, 8), false, ((mkRat (515507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 4, 6, true⟩, [138, 136, 36, 134, 140, 135], ⟨areaIndex (4, 6, 8), false, ((mkRat (529757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 4, 7, true⟩, [138, 136, 36, 134, 33, 115], ⟨areaIndex (4, 7, 8), true, ((mkRat (79477) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 1, 3, true⟩, [155, 143, 40, 117, 53, 23, 153], ⟨areaIndex (1, 3, 9), false, ((mkRat (523253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 3, 6, false⟩, [155, 143, 40, 117, 140, 154], ⟨areaIndex (3, 6, 9), false, ((mkRat (436233) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [23, 128, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (231757) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [81, 2, 129], ⟨areaIndex (0, 1, 7), true, ((mkRat (237329) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [137, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (146933) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [144, 137, 17], ⟨areaIndex (0, 1, 6), false, ((mkRat (261341) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [117, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (309247) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [131, 20, 81], ⟨areaIndex (1, 2, 7), true, ((mkRat (608023) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [132, 20, 149], ⟨areaIndex (1, 2, 8), true, ((mkRat (441609) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [91, 20, 137], ⟨areaIndex (1, 2, 9), true, ((mkRat (345197) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [151, 75, 29], ⟨areaIndex (1, 4, 7), true, ((mkRat (91857) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [40, 75, 118], ⟨areaIndex (1, 4, 8), true, ((mkRat (365827) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [90, 146, 40], ⟨areaIndex (2, 4, 8), true, ((mkRat (45731) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 100, 6, 101, 45], ⟨areaIndex (0, 2, 7), true, ((mkRat (92577) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 9⟩), [5, 163, 6, 142, 45], ⟨areaIndex (0, 2, 9), true, ((mkRat (267359) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 6, 9⟩), [6, 17, 171, 13, 145], ⟨areaIndex (0, 2, 6), true, ((mkRat (142817) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [9, 17, 142, 13, 145], ⟨areaIndex (0, 3, 6), true, ((mkRat (322359) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 6, 9⟩), [166, 23, 20, 86, 114], ⟨areaIndex (1, 6, 9), true, ((mkRat (110059) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [31, 94, 33, 105, 54], ⟨areaIndex (2, 3, 4), true, ((mkRat (297441) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [33, 1, 167, 9, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (453083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [175, 163, 35, 6, 45], ⟨areaIndex (2, 4, 9), true, ((mkRat (32831) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [35, 15, 40, 9, 145], ⟨areaIndex (3, 4, 8), true, ((mkRat (347009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 2, 3⟩), [20, 173, 23, 172, 124], ⟨areaIndex (0, 1, 6), true, ((mkRat (50179) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 7, 9⟩), [133, 17, 173, 139, 158], ⟨areaIndex (0, 6, 7), true, ((mkRat (220831) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 7, 9⟩), [115, 17, 13, 139, 122], ⟨areaIndex (4, 6, 9), true, ((mkRat (142103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 4⟩), [33, 160, 167, 101, 48], ⟨areaIndex (1, 3, 7), true, ((mkRat (164019) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 6⟩), [33, 180, 115, 101, 48], ⟨areaIndex (3, 6, 7), true, ((mkRat (258263) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 7⟩), [126, 161, 29, 142, 157], ⟨areaIndex (0, 7, 9), true, ((mkRat (299649) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 9), [182, 17, 126, 179, 29, 173, 157], ⟨areaIndex (0, 6, 7), true, ((mkRat (24119) 100000))⟩⟩,
    ⟨.relation (.six 0 6 1 4 8 9), [168, 17, 40, 179, 118, 13, 123], ⟨areaIndex (1, 4, 9), true, ((mkRat (78019) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [178, 184, 40, 101, 35, 18, 48], ⟨areaIndex (3, 8, 9), true, ((mkRat (49539) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [105, 17, 23, 171, 20, 142, 144], ⟨areaIndex (2, 3, 6), true, ((mkRat (14843) 62500))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [9, 20, 6, 23, 44, 130, 162], ⟨areaIndex (2, 3, 4), true, ((mkRat (4828) 15625))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [9, 20, 6, 23, 44, 130, 58], ⟨areaIndex (0, 1, 6), true, ((mkRat (30523) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [33, 190, 100, 23, 101, 25, 45], ⟨areaIndex (1, 6, 7), true, ((mkRat (111477) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [178, 190, 15, 23, 148, 25, 45], ⟨areaIndex (1, 6, 8), true, ((mkRat (147639) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 6 9), [173, 29, 17, 182, 142, 191, 158], ⟨areaIndex (0, 1, 7), true, ((mkRat (503667) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 2 4 8 9), [169, 29, 40, 164, 177, 92, 56], ⟨areaIndex (2, 8, 9), true, ((mkRat (98829) 500000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [48, 157, 9, 29, 101, 186, 33], ⟨areaIndex (0, 1, 9), false, ((mkRat (395771) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [9, 29, 33, 161, 101, 186, 48], ⟨areaIndex (1, 3, 9), true, ((mkRat (445653) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 0 1 6 9), [190, 194, 174, 147, 17, 165, 195], ⟨areaIndex (2, 6, 8), true, ((mkRat (58023) 250000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 7 9), [193, 40, 29, 15, 161, 156, 57], ⟨areaIndex (0, 7, 9), true, ((mkRat (152903) 500000))⟩⟩,
    ⟨.relation (.six 4 8 1 2 7 9), [164, 40, 29, 169, 166, 156, 57], ⟨areaIndex (2, 7, 9), true, ((mkRat (281329) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [101, 40, 36, 163, 18, 35, 152], ⟨areaIndex (4, 7, 9), true, ((mkRat (145479) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 115, 189, 185, 6, 183, 45], ⟨areaIndex (2, 6, 7), true, ((mkRat (329319) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 4 7), [6, 139, 32, 17, 170, 181, 48], ⟨areaIndex (2, 6, 9), true, ((mkRat (91219) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [9, 41, 35, 18, 163, 36, 150], ⟨areaIndex (4, 7, 8), true, ((mkRat (40457) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [159, 40, 9, 118, 1, 187, 53], ⟨areaIndex (0, 8, 9), true, ((mkRat (149311) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [23, 173, 190], ⟨areaIndex (0, 1, 3), true, ((mkRat (537451) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 9)), [196, 150, 195], ⟨areaIndex (0, 1, 3), false, ((mkRat (36309) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [167, 48, 42], ⟨areaIndex (0, 1, 7), false, ((mkRat (37633) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [174, 190, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (325151) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [178, 9, 49], ⟨areaIndex (0, 3, 8), true, ((mkRat (453413) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [35, 9, 145], ⟨areaIndex (0, 3, 9), true, ((mkRat (300531) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [48, 13, 185], ⟨areaIndex (4, 6, 7), false, ((mkRat (577181) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [181, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (328103) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [200, 212, 198], ⟨areaIndex (0, 4, 7), true, ((mkRat (194847) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [40, 212, 204], ⟨areaIndex (0, 4, 8), true, ((mkRat (28789) 40000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [188, 20, 23], ⟨areaIndex (1, 2, 3), true, ((mkRat (6617) 15625))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [201, 20, 191], ⟨areaIndex (1, 2, 7), true, ((mkRat (645273) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [197, 20, 192], ⟨areaIndex (1, 2, 8), true, ((mkRat (472731) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [202, 20, 174], ⟨areaIndex (1, 2, 9), true, ((mkRat (385497) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [187, 196, 125], ⟨areaIndex (1, 3, 8), true, ((mkRat (99119) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [200, 186, 29], ⟨areaIndex (1, 4, 7), true, ((mkRat (394517) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [40, 186, 118], ⟨areaIndex (1, 4, 8), true, ((mkRat (98111) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 187, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (96039) 250000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [36, 187, 41], ⟨areaIndex (3, 7, 9), true, ((mkRat (96039) 250000))⟩⟩,
    ⟨.relation (.anchorQuad false), [176], ⟨areaIndex (1, 2, 3), false, ((mkRat (546917) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad false), [215], ⟨areaIndex (1, 3, 4), false, ((mkRat (9008) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 1, 9, true⟩, [206, 23, 173, 190, 208, 196], ⟨areaIndex (1, 6, 9), true, ((mkRat (14571) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [206, 23, 173, 190, 213, 220, 33], ⟨areaIndex (4, 6, 7), true, ((mkRat (247079) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [206, 23, 173, 190, 214, 221, 222], ⟨areaIndex (4, 6, 8), true, ((mkRat (43081) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [206, 23, 173, 190, 212, 186, 35], ⟨areaIndex (4, 6, 9), true, ((mkRat (37773) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 7, false⟩, [195, 226, 17, 190, 170, 216, 199], ⟨areaIndex (2, 6, 7), true, ((mkRat (393057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [48, 227, 185, 13, 48], ⟨areaIndex (0, 4, 6), false, ((mkRat (176023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 3, 7, false⟩, [48, 227, 185, 13, 101, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (289957) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 7, true⟩, [49, 40, 204, 212, 48, 18], ⟨areaIndex (0, 7, 9), false, ((mkRat (419199) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 1, 4, true⟩, [49, 40, 204, 212, 1, 221], ⟨areaIndex (1, 4, 9), true, ((mkRat (163241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 4, 7, true⟩, [49, 40, 204, 212, 213, 203], ⟨areaIndex (4, 7, 9), true, ((mkRat (29837) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [145, 229, 17, 13, 9, 210], ⟨areaIndex (0, 3, 6), true, ((mkRat (32737) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 8, false⟩, [145, 229, 17, 13, 209, 222, 187], ⟨areaIndex (3, 6, 8), true, ((mkRat (325091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, true⟩, [145, 229, 17, 13, 18, 203, 41], ⟨areaIndex (6, 7, 8), true, ((mkRat (13443) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 0, 7, true⟩, [224, 188, 23, 20, 207, 170, 101], ⟨areaIndex (0, 6, 7), false, ((mkRat (309453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 1, 8, true⟩, [224, 188, 23, 20, 217, 219], ⟨areaIndex (1, 6, 8), true, ((mkRat (147803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 1, 9, true⟩, [224, 188, 23, 20, 218, 196], ⟨areaIndex (1, 6, 9), true, ((mkRat (35333) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 2, 3, true⟩, [224, 188, 23, 20, 224], ⟨areaIndex (2, 3, 6), false, ((mkRat (360917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 3, 7, true⟩, [224, 188, 23, 20, 54, 59], ⟨areaIndex (3, 6, 7), false, ((mkRat (68553) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [224, 188, 23, 20, 29, 199, 223], ⟨areaIndex (6, 7, 9), true, ((mkRat (174533) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 3, 4, true⟩, [52, 230, 191, 20, 225, 58, 33], ⟨areaIndex (3, 4, 6), false, ((mkRat (250437) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [56, 235, 29, 234, 205, 9, 101], ⟨areaIndex (0, 3, 9), true, ((mkRat (332807) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 6, 8, false⟩, [56, 235, 29, 234, 240, 228, 238], ⟨areaIndex (6, 8, 9), true, ((mkRat (43453) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [61, 203, 36, 222, 45, 48], ⟨areaIndex (0, 4, 8), false, ((mkRat (419221) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 3, true⟩, [243, 238, 36, 237, 23, 54], ⟨areaIndex (1, 3, 8), false, ((mkRat (155771) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 3, 6, false⟩, [243, 238, 36, 237, 243], ⟨areaIndex (3, 6, 8), false, ((mkRat (242493) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 4, 6, true⟩, [243, 238, 36, 237, 245, 211], ⟨areaIndex (4, 6, 8), false, ((mkRat (486909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 4, 7, true⟩, [243, 238, 36, 237, 33, 227], ⟨areaIndex (4, 7, 8), true, ((mkRat (17591) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 4, false⟩, [251, 247, 40, 229, 231, 248], ⟨areaIndex (0, 4, 9), false, ((mkRat (412621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 1, 3, true⟩, [251, 247, 40, 229, 225, 23, 249], ⟨areaIndex (1, 3, 9), false, ((mkRat (469687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 3, 6, false⟩, [251, 247, 40, 229, 245, 250], ⟨areaIndex (3, 6, 9), false, ((mkRat (400277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 3, 7, false⟩, [251, 247, 40, 229, 33, 232, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (20027) 50000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [23, 236, 190], ⟨areaIndex (0, 1, 3), true, ((mkRat (271231) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [241, 190, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (44553) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [227, 13, 185], ⟨areaIndex (0, 4, 7), true, ((mkRat (207087) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [229, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (84273) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [235, 234, 29], ⟨areaIndex (1, 4, 7), true, ((mkRat (202713) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 9⟩), [5, 260, 6, 246, 45], ⟨areaIndex (0, 2, 9), true, ((mkRat (306407) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 6, 9⟩), [6, 17, 262, 13, 253], ⟨areaIndex (0, 2, 6), true, ((mkRat (40283) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [9, 17, 246, 13, 253], ⟨areaIndex (0, 3, 6), true, ((mkRat (22733) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 9⟩), [259, 17, 13, 198, 239], ⟨areaIndex (0, 4, 9), true, ((mkRat (340847) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 7, 9⟩), [182, 258, 29, 257, 254], ⟨areaIndex (0, 1, 7), true, ((mkRat (24211) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 7, 9⟩), [254, 207, 29, 257, 258], ⟨areaIndex (1, 3, 7), false, ((mkRat (106287) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [252, 265, 40, 259, 248], ⟨areaIndex (4, 7, 9), true, ((mkRat (2553) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 7, 9⟩), [230, 17, 263, 244, 239], ⟨areaIndex (2, 6, 9), true, ((mkRat (52251) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 7, 9⟩), [232, 17, 264, 244, 239], ⟨areaIndex (3, 6, 9), true, ((mkRat (189713) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 7, 9⟩), [232, 17, 264, 244, 255], ⟨areaIndex (0, 6, 7), true, ((mkRat (293333) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 7, 9⟩), [255, 239, 264, 244, 17], ⟨areaIndex (3, 6, 7), false, ((mkRat (129859) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 7, 9⟩), [255, 239, 232, 17, 264], ⟨areaIndex (6, 7, 9), false, ((mkRat (192273) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 9⟩), [269, 23, 270, 20, 242], ⟨areaIndex (1, 6, 9), true, ((mkRat (18953) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 7, 9⟩), [232, 274, 23, 244, 255], ⟨areaIndex (1, 6, 7), true, ((mkRat (13011) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 4⟩), [33, 266, 261, 101, 48], ⟨areaIndex (1, 3, 7), true, ((mkRat (786009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 4⟩), [33, 266, 261, 101, 267], ⟨areaIndex (0, 4, 7), true, ((mkRat (421233) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 4⟩), [267, 48, 261, 101, 33], ⟨areaIndex (0, 1, 7), false, ((mkRat (689697) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 6⟩), [276, 271, 275, 101, 272], ⟨areaIndex (0, 1, 7), true, ((mkRat (647981) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 9⟩), [256, 279, 29, 101, 267], ⟨areaIndex (0, 7, 9), true, ((mkRat (385167) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [268, 279, 29, 277, 233], ⟨areaIndex (1, 4, 7), true, ((mkRat (439467) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 6, 9⟩), [29, 271, 275, 280, 278], ⟨areaIndex (6, 7, 9), true, ((mkRat (1479) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 6, 9⟩), [278, 273, 29, 271, 275], ⟨areaIndex (0, 7, 9), false, ((mkRat (202387) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 6⟩), [272, 48, 33, 271, 101], ⟨areaIndex (4, 6, 7), false, ((mkRat (106233) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [33, 280, 268, 101, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (1326) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 9⟩), [285, 271, 101, 282, 283], ⟨areaIndex (3, 6, 7), true, ((mkRat (2004) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 6⟩), [33, 275, 286, 281, 267], ⟨areaIndex (4, 6, 7), true, ((mkRat (543827) 1000000))⟩⟩]⟩, .interval 287 284⟩

def mmmm_node_rmmmmpmpEndInput : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (58391) 500000), (mkRat (104379) 200000)), ((mkRat (234511) 1000000), (mkRat (847419) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (11699) 15625), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (205959) 250000)), ((mkRat (384643) 1000000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (12817) 15625))]

def mmmm_node_rmmmmpmpEndFacts0 : List SFact := (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))))

def mmmm_node_rmmmmpmpEndSignData1 : List SignStep := (mmmm_node_rmmmmpmpEnd.signs.drop 0).take 8
def mmmm_node_rmmmmpmpEndFacts1 : List SFact := mmmm_node_rmmmmpmpEndSignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmpmpEndFacts0
theorem mmmm_node_rmmmmpmpEndSigns1_checked :
    replaySigns .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts0 mmmm_node_rmmmmpmpEndSignData1 = some mmmm_node_rmmmmpmpEndFacts1 := by
  decide +kernel

def mmmm_node_rmmmmpmpEndSignData2 : List SignStep := (mmmm_node_rmmmmpmpEnd.signs.drop 8).take 8
def mmmm_node_rmmmmpmpEndFacts2 : List SFact := mmmm_node_rmmmmpmpEndSignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmpmpEndFacts1
theorem mmmm_node_rmmmmpmpEndSigns2_checked :
    replaySigns .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts1 mmmm_node_rmmmmpmpEndSignData2 = some mmmm_node_rmmmmpmpEndFacts2 := by
  decide +kernel

def mmmm_node_rmmmmpmpEndSignData3 : List SignStep := (mmmm_node_rmmmmpmpEnd.signs.drop 16).take 8
def mmmm_node_rmmmmpmpEndFacts3 : List SFact := mmmm_node_rmmmmpmpEndSignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmpmpEndFacts2
theorem mmmm_node_rmmmmpmpEndSigns3_checked :
    replaySigns .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts2 mmmm_node_rmmmmpmpEndSignData3 = some mmmm_node_rmmmmpmpEndFacts3 := by
  decide +kernel

def mmmm_node_rmmmmpmpEndSignData4 : List SignStep := (mmmm_node_rmmmmpmpEnd.signs.drop 24).take 6
def mmmm_node_rmmmmpmpEndFacts4 : List SFact := mmmm_node_rmmmmpmpEndSignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmpmpEndFacts3
theorem mmmm_node_rmmmmpmpEndSigns4_checked :
    replaySigns .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts3 mmmm_node_rmmmmpmpEndSignData4 = some mmmm_node_rmmmmpmpEndFacts4 := by
  decide +kernel

theorem mmmm_node_rmmmmpmpEndSigns_checked :
    replaySigns .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts0 mmmm_node_rmmmmpmpEnd.signs = some mmmm_node_rmmmmpmpEndFacts4 := by
  change replaySigns .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts0 (mmmm_node_rmmmmpmpEndSignData1 ++ (mmmm_node_rmmmmpmpEndSignData2 ++ (mmmm_node_rmmmmpmpEndSignData3 ++ (mmmm_node_rmmmmpmpEndSignData4)))) = some mmmm_node_rmmmmpmpEndFacts4
  simp only [replaySigns_append, mmmm_node_rmmmmpmpEndSigns1_checked, mmmm_node_rmmmmpmpEndSigns2_checked, mmmm_node_rmmmmpmpEndSigns3_checked, mmmm_node_rmmmmpmpEndSigns4_checked, Option.bind_some]

theorem mmmm_node_rmmmmpmpEndSeeds0_checked :
    (listSlice mmmm_node_rmmmmpmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmpEndSeeds1_checked :
    (listSlice mmmm_node_rmmmmpmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmpEndSeeds2_checked :
    (listSlice mmmm_node_rmmmmpmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmpEndSeeds3_checked :
    (listSlice mmmm_node_rmmmmpmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmpEndSeeds4_checked :
    (listSlice mmmm_node_rmmmmpmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmpEndSeeds5_checked :
    (listSlice mmmm_node_rmmmmpmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmpEndSeeds6_checked :
    (listSlice mmmm_node_rmmmmpmpEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmpEndSeeds7_checked :
    (listSlice mmmm_node_rmmmmpmpEnd.area.seeds (56,7)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmpEndSeeds_checked : mmmm_node_rmmmmpmpEnd.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmpmpEndSeeds0_checked, mmmm_node_rmmmmpmpEndSeeds1_checked, mmmm_node_rmmmmpmpEndSeeds2_checked, mmmm_node_rmmmmpmpEndSeeds3_checked, mmmm_node_rmmmmpmpEndSeeds4_checked, mmmm_node_rmmmmpmpEndSeeds5_checked, mmmm_node_rmmmmpmpEndSeeds6_checked, mmmm_node_rmmmmpmpEndSeeds7_checked]

def mmmm_node_rmmmmpmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (408507) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (14277728157) 40000000000))⟩,
    ⟨19, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (408503) 1000000))⟩,
    ⟨27, true, ((mkRat (14277588353) 40000000000))⟩,
    ⟨28, true, ((mkRat (110221053951) 500000000000))⟩,
    ⟨34, true, ((mkRat (23704284493) 25000000000))⟩,
    ⟨37, true, ((mkRat (129223) 200000))⟩,
    ⟨38, true, ((mkRat (2097099371) 6250000000))⟩,
    ⟨39, true, ((mkRat (1213045977) 3125000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (547006577729) 1000000000000))⟩,
    ⟨128, true, ((mkRat (170327876583) 500000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (1118256607) 2000000000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (279) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (22365207091) 40000000000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (65224017) 312500000))⟩,
    ⟨17, false, ((mkRat (573) 625))⟩,
    ⟨23, false, ((mkRat (10435923017) 50000000000))⟩,
    ⟨34, false, ((mkRat (197942228729) 200000000000))⟩,
    ⟨37, false, ((mkRat (7290949063) 8000000000))⟩,
    ⟨39, false, ((mkRat (156254347459) 200000000000))⟩,
    ⟨47, false, ((mkRat (36454815217) 40000000000))⟩,
    ⟨48, false, ((mkRat (420883652239) 500000000000))⟩,
    ⟨49, false, ((mkRat (152639775403) 250000000000))⟩,
    ⟨79, false, ((mkRat (19367862507) 40000000000))⟩,
    ⟨127, false, ((mkRat (155168387) 156250000))⟩,
    ⟨134, false, ((mkRat (10334381209) 15625000000))⟩,
    ⟨137, false, ((mkRat (179713) 200000))⟩,
    ⟨139, false, ((mkRat (9626168333) 15625000000))⟩,
    ⟨147, false, ((mkRat (136074867739) 250000000000))⟩,
    ⟨148, false, ((mkRat (516975235481) 1000000000000))⟩,
    ⟨234, false, ((mkRat (3307022781) 5000000000))⟩,
    ⟨237, false, ((mkRat (13607553367) 25000000000))⟩,
    ⟨238, false, ((mkRat (452784988137) 1000000000000))⟩,
    ⟨347, false, ((mkRat (161484171271) 200000000000))⟩,
    ⟨348, false, ((mkRat (556127816127) 1000000000000))⟩,
    ⟨38, false, ((mkRat (725369) 1000000))⟩,
    ⟨89, false, ((mkRat (58721) 125000))⟩,
    ⟨149, false, ((mkRat (10343) 31250))⟩,
    ⟨36, true, ((mkRat (203551) 1000000))⟩,
    ⟨134, true, ((mkRat (90517) 500000))⟩,
    ⟨234, true, ((mkRat (11711) 50000))⟩,
    ⟨248, true, ((mkRat (55879) 200000))⟩,
    ⟨249, true, ((mkRat (26103) 250000))⟩,
    ⟨479, true, ((mkRat (16451) 125000))⟩,
    ⟨178, true, ((mkRat (93479) 1000000))⟩,
    ⟨478, true, ((mkRat (141637) 1000000))⟩,
    ⟨279, true, ((mkRat (56949) 250000))⟩,
    ⟨149, true, ((mkRat (129421) 1000000))⟩,
    ⟨147, true, ((mkRat (288713) 1000000))⟩,
    ⟨189, true, ((mkRat (4357) 40000))⟩,
    ⟨67, true, ((mkRat (157247) 1000000))⟩,
    ⟨68, true, ((mkRat (135133) 1000000))⟩,
    ⟨236, true, ((mkRat (74801) 500000))⟩,
    ⟨167, true, ((mkRat (191139) 1000000))⟩,
    ⟨168, true, ((mkRat (61479) 500000))⟩,
    ⟨469, true, ((mkRat (12111) 125000))⟩,
    ⟨289, true, ((mkRat (39783) 250000))⟩,
    ⟨389, true, ((mkRat (19897) 125000))⟩,
    ⟨139, true, ((mkRat (100241) 250000))⟩,
    ⟨189, true, ((mkRat (15923) 125000))⟩,
    ⟨79, true, ((mkRat (53099) 200000))⟩,
    ⟨679, true, ((mkRat (110053) 1000000))⟩,
    ⟨249, true, ((mkRat (13859) 125000))⟩,
    ⟨269, true, ((mkRat (144331) 1000000))⟩,
    ⟨178, true, ((mkRat (129567) 1000000))⟩,
    ⟨478, true, ((mkRat (39287) 250000))⟩,
    ⟨134, true, ((mkRat (369493) 1000000))⟩,
    ⟨89, true, ((mkRat (262437) 1000000))⟩,
    ⟨189, false, ((mkRat (272009) 1000000))⟩,
    ⟨13, false, ((mkRat (165787) 200000))⟩,
    ⟨17, false, ((mkRat (6651) 8000))⟩,
    ⟨18, true, ((mkRat (351091) 1000000))⟩,
    ⟨47, true, ((mkRat (365401) 500000))⟩,
    ⟨37, true, ((mkRat (1827) 2500))⟩,
    ⟨38, true, ((mkRat (96351) 250000))⟩,
    ⟨49, true, ((mkRat (35361) 125000))⟩,
    ⟨49, false, ((mkRat (486331) 1000000))⟩,
    ⟨123, true, ((mkRat (167801) 500000))⟩,
    ⟨129, true, ((mkRat (330331) 1000000))⟩,
    ⟨138, true, ((mkRat (288131) 1000000))⟩,
    ⟨147, true, ((mkRat (354029) 1000000))⟩,
    ⟨479, false, ((mkRat (321879) 1000000))⟩,
    ⟨148, true, ((mkRat (69961) 200000))⟩,
    ⟨149, false, ((mkRat (18537) 62500))⟩,
    ⟨248, true, ((mkRat (90751) 250000))⟩,
    ⟨348, true, ((mkRat (43147) 125000))⟩,
    ⟨123, false, ((mkRat (630507) 1000000))⟩,
    ⟨467, true, ((mkRat (217221) 500000))⟩,
    ⟨468, true, ((mkRat (385447) 1000000))⟩,
    ⟨469, true, ((mkRat (123247) 1000000))⟩,
    ⟨189, true, ((mkRat (71703) 500000))⟩,
    ⟨348, false, ((mkRat (13647) 25000))⟩,
    ⟨39, true, ((mkRat (251527) 500000))⟩,
    ⟨36, false, ((mkRat (126829) 250000))⟩,
    ⟨67, false, ((mkRat (23943) 62500))⟩,
    ⟨68, false, ((mkRat (363321) 1000000))⟩,
    ⟨236, false, ((mkRat (43107) 100000))⟩,
    ⟨189, false, ((mkRat (247333) 1000000))⟩,
    ⟨379, true, ((mkRat (175419) 500000))⟩,
    ⟨479, true, ((mkRat (8347) 62500))⟩,
    ⟨36, true, ((mkRat (138757) 500000))⟩,
    ⟨67, true, ((mkRat (190519) 1000000))⟩,
    ⟨146, false, ((mkRat (108803) 500000))⟩,
    ⟨267, true, ((mkRat (80971) 250000))⟩,
    ⟨268, true, ((mkRat (42731) 200000))⟩,
    ⟨367, true, ((mkRat (2051) 4000))⟩,
    ⟨368, true, ((mkRat (10083) 40000))⟩,
    ⟨467, false, ((mkRat (156091) 250000))⟩,
    ⟨678, true, ((mkRat (52633) 500000))⟩,
    ⟨169, true, ((mkRat (53933) 500000))⟩,
    ⟨367, false, ((mkRat (713773) 1000000))⟩,
    ⟨679, true, ((mkRat (150913) 1000000))⟩,
    ⟨346, false, ((mkRat (66809) 125000))⟩,
    ⟨18, false, ((mkRat (372489) 500000))⟩,
    ⟨39, true, ((mkRat (144337) 250000))⟩,
    ⟨689, true, ((mkRat (157479) 1000000))⟩,
    ⟨19, false, ((mkRat (462207) 1000000))⟩,
    ⟨49, false, ((mkRat (440109) 1000000))⟩,
    ⟨289, true, ((mkRat (20247) 125000))⟩,
    ⟨28, true, ((mkRat (9687) 40000))⟩,
    ⟨38, true, ((mkRat (6588) 15625))⟩,
    ⟨168, true, ((mkRat (67477) 500000))⟩,
    ⟨39, false, ((mkRat (388031) 500000))⟩,
    ⟨479, true, ((mkRat (145007) 1000000))⟩,
    ⟨38, false, ((mkRat (724317) 1000000))⟩,
    ⟨138, false, ((mkRat (159213) 250000))⟩,
    ⟨368, false, ((mkRat (515507) 1000000))⟩,
    ⟨468, false, ((mkRat (529757) 1000000))⟩,
    ⟨478, true, ((mkRat (79477) 500000))⟩,
    ⟨139, false, ((mkRat (523253) 1000000))⟩,
    ⟨369, false, ((mkRat (436233) 1000000))⟩,
    ⟨13, true, ((mkRat (231757) 500000))⟩,
    ⟨17, true, ((mkRat (237329) 500000))⟩,
    ⟨19, true, ((mkRat (146933) 500000))⟩,
    ⟨16, false, ((mkRat (261341) 1000000))⟩,
    ⟨49, true, ((mkRat (309247) 1000000))⟩,
    ⟨127, true, ((mkRat (608023) 1000000))⟩,
    ⟨128, true, ((mkRat (441609) 1000000))⟩,
    ⟨129, true, ((mkRat (345197) 1000000))⟩,
    ⟨147, true, ((mkRat (91857) 250000))⟩,
    ⟨148, true, ((mkRat (365827) 1000000))⟩,
    ⟨248, true, ((mkRat (45731) 125000))⟩,
    ⟨27, true, ((mkRat (92577) 250000))⟩,
    ⟨29, true, ((mkRat (267359) 1000000))⟩,
    ⟨26, true, ((mkRat (142817) 1000000))⟩,
    ⟨36, true, ((mkRat (322359) 1000000))⟩,
    ⟨169, true, ((mkRat (110059) 1000000))⟩,
    ⟨234, true, ((mkRat (297441) 1000000))⟩,
    ⟨134, true, ((mkRat (453083) 1000000))⟩,
    ⟨249, true, ((mkRat (32831) 250000))⟩,
    ⟨348, true, ((mkRat (347009) 1000000))⟩,
    ⟨16, true, ((mkRat (50179) 500000))⟩,
    ⟨67, true, ((mkRat (220831) 1000000))⟩,
    ⟨469, true, ((mkRat (142103) 1000000))⟩,
    ⟨137, true, ((mkRat (164019) 250000))⟩,
    ⟨367, true, ((mkRat (258263) 500000))⟩,
    ⟨79, true, ((mkRat (299649) 1000000))⟩,
    ⟨67, true, ((mkRat (24119) 100000))⟩,
    ⟨149, true, ((mkRat (78019) 500000))⟩,
    ⟨389, true, ((mkRat (49539) 250000))⟩,
    ⟨236, true, ((mkRat (14843) 62500))⟩,
    ⟨234, true, ((mkRat (4828) 15625))⟩,
    ⟨16, true, ((mkRat (30523) 250000))⟩,
    ⟨167, true, ((mkRat (111477) 500000))⟩,
    ⟨168, true, ((mkRat (147639) 1000000))⟩,
    ⟨17, true, ((mkRat (503667) 1000000))⟩,
    ⟨289, true, ((mkRat (98829) 500000))⟩,
    ⟨19, false, ((mkRat (395771) 1000000))⟩,
    ⟨139, true, ((mkRat (445653) 1000000))⟩,
    ⟨268, true, ((mkRat (58023) 250000))⟩,
    ⟨79, true, ((mkRat (152903) 500000))⟩,
    ⟨279, true, ((mkRat (281329) 1000000))⟩,
    ⟨479, true, ((mkRat (145479) 1000000))⟩,
    ⟨267, true, ((mkRat (329319) 1000000))⟩,
    ⟨269, true, ((mkRat (91219) 500000))⟩,
    ⟨478, true, ((mkRat (40457) 250000))⟩,
    ⟨89, true, ((mkRat (149311) 500000))⟩,
    ⟨13, true, ((mkRat (537451) 1000000))⟩,
    ⟨13, false, ((mkRat (36309) 50000))⟩,
    ⟨17, false, ((mkRat (37633) 50000))⟩,
    ⟨19, true, ((mkRat (325151) 1000000))⟩,
    ⟨38, true, ((mkRat (453413) 1000000))⟩,
    ⟨39, true, ((mkRat (300531) 500000))⟩,
    ⟨467, false, ((mkRat (577181) 1000000))⟩,
    ⟨49, true, ((mkRat (328103) 1000000))⟩,
    ⟨47, true, ((mkRat (194847) 250000))⟩,
    ⟨48, true, ((mkRat (28789) 40000))⟩,
    ⟨123, true, ((mkRat (6617) 15625))⟩,
    ⟨127, true, ((mkRat (645273) 1000000))⟩,
    ⟨128, true, ((mkRat (472731) 1000000))⟩,
    ⟨129, true, ((mkRat (385497) 1000000))⟩,
    ⟨138, true, ((mkRat (99119) 250000))⟩,
    ⟨147, true, ((mkRat (394517) 1000000))⟩,
    ⟨148, true, ((mkRat (98111) 250000))⟩,
    ⟨348, true, ((mkRat (96039) 250000))⟩,
    ⟨379, true, ((mkRat (96039) 250000))⟩,
    ⟨123, false, ((mkRat (546917) 1000000))⟩,
    ⟨134, false, ((mkRat (9008) 15625))⟩,
    ⟨169, true, ((mkRat (14571) 125000))⟩,
    ⟨467, true, ((mkRat (247079) 500000))⟩,
    ⟨468, true, ((mkRat (43081) 100000))⟩,
    ⟨469, true, ((mkRat (37773) 250000))⟩,
    ⟨267, true, ((mkRat (393057) 1000000))⟩,
    ⟨46, false, ((mkRat (176023) 1000000))⟩,
    ⟨367, true, ((mkRat (289957) 500000))⟩,
    ⟨79, false, ((mkRat (419199) 1000000))⟩,
    ⟨149, true, ((mkRat (163241) 1000000))⟩,
    ⟨479, true, ((mkRat (29837) 200000))⟩,
    ⟨36, true, ((mkRat (32737) 100000))⟩,
    ⟨368, true, ((mkRat (325091) 1000000))⟩,
    ⟨678, true, ((mkRat (13443) 125000))⟩,
    ⟨67, false, ((mkRat (309453) 1000000))⟩,
    ⟨168, true, ((mkRat (147803) 1000000))⟩,
    ⟨169, true, ((mkRat (35333) 250000))⟩,
    ⟨236, false, ((mkRat (360917) 1000000))⟩,
    ⟨367, false, ((mkRat (68553) 100000))⟩,
    ⟨679, true, ((mkRat (174533) 1000000))⟩,
    ⟨346, false, ((mkRat (250437) 500000))⟩,
    ⟨39, true, ((mkRat (332807) 500000))⟩,
    ⟨689, true, ((mkRat (43453) 250000))⟩,
    ⟨48, false, ((mkRat (419221) 500000))⟩,
    ⟨138, false, ((mkRat (155771) 250000))⟩,
    ⟨368, false, ((mkRat (242493) 500000))⟩,
    ⟨468, false, ((mkRat (486909) 1000000))⟩,
    ⟨478, true, ((mkRat (17591) 100000))⟩,
    ⟨49, false, ((mkRat (412621) 1000000))⟩,
    ⟨139, false, ((mkRat (469687) 1000000))⟩,
    ⟨369, false, ((mkRat (400277) 1000000))⟩,
    ⟨379, true, ((mkRat (20027) 50000))⟩,
    ⟨13, true, ((mkRat (271231) 500000))⟩,
    ⟨19, true, ((mkRat (44553) 125000))⟩,
    ⟨47, true, ((mkRat (207087) 250000))⟩,
    ⟨49, true, ((mkRat (84273) 250000))⟩,
    ⟨147, true, ((mkRat (202713) 500000))⟩,
    ⟨29, true, ((mkRat (306407) 1000000))⟩,
    ⟨26, true, ((mkRat (40283) 250000))⟩,
    ⟨36, true, ((mkRat (22733) 62500))⟩,
    ⟨49, true, ((mkRat (340847) 1000000))⟩,
    ⟨17, true, ((mkRat (24211) 40000))⟩,
    ⟨137, false, ((mkRat (106287) 125000))⟩,
    ⟨479, true, ((mkRat (2553) 15625))⟩,
    ⟨269, true, ((mkRat (52251) 250000))⟩,
    ⟨369, true, ((mkRat (189713) 500000))⟩,
    ⟨67, true, ((mkRat (293333) 1000000))⟩,
    ⟨367, false, ((mkRat (129859) 200000))⟩,
    ⟨679, false, ((mkRat (192273) 1000000))⟩,
    ⟨169, true, ((mkRat (18953) 125000))⟩,
    ⟨167, true, ((mkRat (13011) 50000))⟩,
    ⟨137, true, ((mkRat (786009) 1000000))⟩,
    ⟨47, true, ((mkRat (421233) 500000))⟩,
    ⟨17, false, ((mkRat (689697) 1000000))⟩,
    ⟨17, true, ((mkRat (647981) 1000000))⟩,
    ⟨79, true, ((mkRat (385167) 1000000))⟩,
    ⟨147, true, ((mkRat (439467) 1000000))⟩,
    ⟨679, true, ((mkRat (1479) 8000))⟩,
    ⟨79, false, ((mkRat (202387) 500000))⟩,
    ⟨467, false, ((mkRat (106233) 200000))⟩,
    ⟨379, true, ((mkRat (1326) 3125))⟩,
    ⟨367, true, ((mkRat (2004) 3125))⟩,
    ⟨467, true, ((mkRat (543827) 1000000))⟩]
theorem mmmm_node_rmmmmpmpEndRecords_eq : mmmm_node_rmmmmpmpEndRecords = mmmm_node_rmmmmpmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rmmmmpmpEndArea0_checked :
    mmmm_node_rmmmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts4 mmmm_node_rmmmmpmpEndRecords (0,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmpEndArea1_checked :
    mmmm_node_rmmmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts4 mmmm_node_rmmmmpmpEndRecords (12,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmpEndArea2_checked :
    mmmm_node_rmmmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts4 mmmm_node_rmmmmpmpEndRecords (24,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmpEndArea3_checked :
    mmmm_node_rmmmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts4 mmmm_node_rmmmmpmpEndRecords (36,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmpEndArea4_checked :
    mmmm_node_rmmmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts4 mmmm_node_rmmmmpmpEndRecords (48,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmpEndArea5_checked :
    mmmm_node_rmmmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts4 mmmm_node_rmmmmpmpEndRecords (60,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmpEndArea6_checked :
    mmmm_node_rmmmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts4 mmmm_node_rmmmmpmpEndRecords (72,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmpEndArea7_checked :
    mmmm_node_rmmmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts4 mmmm_node_rmmmmpmpEndRecords (84,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmpEndArea8_checked :
    mmmm_node_rmmmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts4 mmmm_node_rmmmmpmpEndRecords (96,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmpEndArea9_checked :
    mmmm_node_rmmmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts4 mmmm_node_rmmmmpmpEndRecords (108,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmpEndArea10_checked :
    mmmm_node_rmmmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts4 mmmm_node_rmmmmpmpEndRecords (120,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmpEndArea11_checked :
    mmmm_node_rmmmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts4 mmmm_node_rmmmmpmpEndRecords (132,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmpEndArea12_checked :
    mmmm_node_rmmmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts4 mmmm_node_rmmmmpmpEndRecords (144,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmpEndArea13_checked :
    mmmm_node_rmmmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts4 mmmm_node_rmmmmpmpEndRecords (156,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmpEndArea14_checked :
    mmmm_node_rmmmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts4 mmmm_node_rmmmmpmpEndRecords (168,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmpEndArea15_checked :
    mmmm_node_rmmmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts4 mmmm_node_rmmmmpmpEndRecords (180,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmpEndArea16_checked :
    mmmm_node_rmmmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts4 mmmm_node_rmmmmpmpEndRecords (192,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmpEndArea17_checked :
    mmmm_node_rmmmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts4 mmmm_node_rmmmmpmpEndRecords (204,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmpEndArea18_checked :
    mmmm_node_rmmmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts4 mmmm_node_rmmmmpmpEndRecords (216,9) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmpEndArea_checked :
    mmmm_node_rmmmmpmpEnd.area.check .mmmm mmmm_node_rmmmmpmpEndInput mmmm_node_rmmmmpmpEndFacts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rmmmmpmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 9)] mmmm_node_rmmmmpmpEndRecords_eq (by decide +kernel) mmmm_node_rmmmmpmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmpmpEndArea0_checked, mmmm_node_rmmmmpmpEndArea1_checked, mmmm_node_rmmmmpmpEndArea2_checked, mmmm_node_rmmmmpmpEndArea3_checked, mmmm_node_rmmmmpmpEndArea4_checked, mmmm_node_rmmmmpmpEndArea5_checked, mmmm_node_rmmmmpmpEndArea6_checked, mmmm_node_rmmmmpmpEndArea7_checked, mmmm_node_rmmmmpmpEndArea8_checked, mmmm_node_rmmmmpmpEndArea9_checked, mmmm_node_rmmmmpmpEndArea10_checked, mmmm_node_rmmmmpmpEndArea11_checked, mmmm_node_rmmmmpmpEndArea12_checked, mmmm_node_rmmmmpmpEndArea13_checked, mmmm_node_rmmmmpmpEndArea14_checked, mmmm_node_rmmmmpmpEndArea15_checked, mmmm_node_rmmmmpmpEndArea16_checked, mmmm_node_rmmmmpmpEndArea17_checked, mmmm_node_rmmmmpmpEndArea18_checked]

theorem mmmm_node_rmmmmpmpEnd_checked : mmmm_node_rmmmmpmpEnd.check .mmmm mmmm_node_rmmmmpmpEndInput (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))))) = true := by
  apply AreaLeaf.check_of_parts mmmm_node_rmmmmpmpEndSigns_checked mmmm_node_rmmmmpmpEndArea_checked
  rw [← mmmm_node_rmmmmpmpEndRecords_eq]
  decide +kernel

def mmmm_node_rmmmmpmp : Branch :=
  .area mmmm_node_rmmmmpmpEnd

theorem mmmm_node_rmmmmpmp_checked : mmmm_node_rmmmmpmp.check .mmmm [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (58391) 500000), (mkRat (104379) 200000)), ((mkRat (234511) 1000000), (mkRat (847419) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (11699) 15625), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (205959) 250000)), ((mkRat (384643) 1000000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (12817) 15625))] (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))))) = true := by
  change mmmm_node_rmmmmpmpEnd.check .mmmm mmmm_node_rmmmmpmpEndInput (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))))) = true
  rw [mmmm_node_rmmmmpmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
