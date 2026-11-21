module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmmmpppp of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rmmmmppppStage0 : Stage :=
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
    .support ⟨(3, 6, 8), [], 4, ((4, 6, 8), true)⟩ 7 4 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), true)⟩ 0 2 true,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .capacity ⟨(1, 3, 8), [6], 9, ((1, 8, 9), true)⟩ true ((mkRat (10790941817) 15625000000)),
    .plucker ⟨1, 0, 6, 8, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 1, 2, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (408507) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (23704284493) 25000000000))),
    (.floor (0, 3, 8) true, ((mkRat (2097099371) 6250000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (65224017) 312500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (197942228729) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (7290949063) 8000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (36454815217) 40000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (420883652239) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (10334381209) 15625000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (179713) 200000))),
    (.cap (1, 3, 9) true .box, ((mkRat (9626168333) 15625000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (516975235481) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (161484171271) 200000000000)))], #[⟨.relation (.fan (0, 3, 7) 8), [31, 23, 10], ⟨areaIndex (0, 3, 8), false, ((mkRat (725369) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [33, 26, 8], ⟨areaIndex (0, 8, 9), false, ((mkRat (58721) 125000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [37, 26, 18], ⟨areaIndex (1, 4, 9), false, ((mkRat (10343) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [12, 2, 17, 0, 36], ⟨areaIndex (0, 1, 6), true, ((mkRat (103783) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 8⟩), [26, 2, 18, 8, 40], ⟨areaIndex (1, 4, 9), true, ((mkRat (110467) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 8⟩), [22, 18, 26, 14, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (104527) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 8), [4, 27, 21, 9, 5, 25, 33], ⟨areaIndex (3, 6, 9), true, ((mkRat (3453) 20000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 26, 4, 18, 1, 44, 34], ⟨areaIndex (0, 8, 9), true, ((mkRat (205461) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 8)), [15, 33, 29], ⟨areaIndex (0, 1, 8), false, ((mkRat (154297) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [17, 42, 9], ⟨areaIndex (0, 1, 9), true, ((mkRat (289783) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [20, 4, 31], ⟨areaIndex (0, 4, 7), true, ((mkRat (365401) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [20, 4, 32], ⟨areaIndex (0, 3, 7), true, ((mkRat (1827) 2500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [21, 4, 33], ⟨areaIndex (0, 3, 8), true, ((mkRat (96351) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [26, 33, 46], ⟨areaIndex (0, 4, 9), false, ((mkRat (543307) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [45, 12, 17], ⟨areaIndex (1, 3, 9), true, ((mkRat (7173) 20000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [26, 43, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (296467) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 44, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (290527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 3, true⟩, [31, 23, 10, 51, 0, 35], ⟨areaIndex (1, 3, 8), false, ((mkRat (673493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 3, 4, false⟩, [31, 23, 10, 51, 4, 38], ⟨areaIndex (3, 4, 8), false, ((mkRat (13647) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 1, 3, true⟩, [33, 26, 46, 8, 0, 34, 56], ⟨areaIndex (1, 3, 9), false, ((mkRat (551001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [33, 26, 46, 8, 51, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (28373) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 8, false⟩, [52, 25, 9, 6, 51, 55, 59], ⟨areaIndex (3, 6, 8), true, ((mkRat (9517) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 1, true⟩, [58, 45, 17, 12, 0, 48], ⟨areaIndex (0, 1, 6), true, ((mkRat (117859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 1, false⟩, [37, 26, 18, 43, 29, 47], ⟨areaIndex (0, 1, 9), false, ((mkRat (531463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 4, false⟩, [37, 26, 18, 43, 1, 33], ⟨areaIndex (0, 4, 9), false, ((mkRat (261091) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 1, 3, true⟩, [37, 26, 18, 43, 34, 56], ⟨areaIndex (1, 3, 9), false, ((mkRat (275081) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, true⟩, [57, 26, 59, 22, 30, 39], ⟨areaIndex (0, 3, 9), false, ((mkRat (388031) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [57, 26, 59, 22, 4, 7], ⟨areaIndex (0, 4, 9), true, ((mkRat (279771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 8, true⟩, [57, 26, 59, 22, 57], ⟨areaIndex (3, 8, 9), false, ((mkRat (8997) 25000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [17, 61, 9], ⟨areaIndex (0, 1, 9), true, ((mkRat (303859) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [60, 12, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (18817) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [22, 59, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (74873) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [12, 68, 17, 0, 64], ⟨areaIndex (0, 1, 6), true, ((mkRat (120419) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 8⟩), [22, 18, 26, 53, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (126907) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 8⟩), [22, 18, 26, 53, 67], ⟨areaIndex (1, 4, 9), true, ((mkRat (23343) 200000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 8), [4, 27, 70, 9, 51, 25, 33], ⟨areaIndex (3, 6, 9), true, ((mkRat (22553) 125000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [4, 28, 22, 10, 66, 23, 65], ⟨areaIndex (4, 7, 8), true, ((mkRat (19787) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 26, 4, 18, 1, 72, 34], ⟨areaIndex (0, 8, 9), true, ((mkRat (6519) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 8)), [54, 33, 29], ⟨areaIndex (0, 1, 8), false, ((mkRat (377009) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [17, 71, 9], ⟨areaIndex (0, 1, 9), true, ((mkRat (306419) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [70, 4, 33], ⟨areaIndex (0, 3, 8), true, ((mkRat (50737) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [22, 4, 63], ⟨areaIndex (0, 3, 9), true, ((mkRat (518989) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [74, 12, 17], ⟨areaIndex (1, 3, 9), true, ((mkRat (45803) 125000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [26, 73, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (60543) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 72, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (312907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 8, false⟩, [62, 17, 9, 71, 79, 69, 72], ⟨areaIndex (3, 6, 8), true, ((mkRat (109687) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 1, true⟩, [64, 74, 17, 12, 0, 78], ⟨areaIndex (0, 1, 6), true, ((mkRat (120851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 1, false⟩, [37, 26, 18, 73, 29, 77], ⟨areaIndex (0, 1, 9), false, ((mkRat (520281) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [17, 85, 9], ⟨areaIndex (0, 1, 9), true, ((mkRat (306851) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [84, 12, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (202687) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [12, 87, 17, 0, 64], ⟨areaIndex (0, 1, 6), true, ((mkRat (30231) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [22, 76, 26, 80, 63], ⟨areaIndex (3, 8, 9), true, ((mkRat (8099) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 8⟩), [22, 18, 26, 81, 67], ⟨areaIndex (1, 4, 9), true, ((mkRat (29681) 250000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 8), [4, 27, 83, 9, 79, 25, 33], ⟨areaIndex (3, 6, 9), true, ((mkRat (18417) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 8)), [82, 33, 29], ⟨areaIndex (0, 1, 8), false, ((mkRat (74777) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [17, 89, 9], ⟨areaIndex (0, 1, 9), true, ((mkRat (76731) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [83, 4, 33], ⟨areaIndex (0, 3, 8), true, ((mkRat (419311) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [92, 12, 17], ⟨areaIndex (1, 3, 9), true, ((mkRat (37017) 100000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [26, 91, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (76181) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 90, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (4931) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 8, false⟩, [86, 17, 9, 89, 95, 88, 90], ⟨areaIndex (3, 6, 8), true, ((mkRat (230669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 1, true⟩, [64, 92, 17, 12, 0, 94], ⟨areaIndex (0, 1, 6), true, ((mkRat (120937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 1, false⟩, [37, 26, 18, 91, 29, 93], ⟨areaIndex (0, 1, 9), false, ((mkRat (516281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 3, 8, false⟩, [37, 26, 18, 91, 88, 98], ⟨areaIndex (3, 8, 9), true, ((mkRat (64847) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [17, 100, 9], ⟨areaIndex (0, 1, 9), true, ((mkRat (306937) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [99, 12, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (416669) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [22, 102, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (157847) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [12, 103, 17, 0, 64], ⟨areaIndex (0, 1, 6), true, ((mkRat (120939) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 9⟩), [105, 18, 26, 104, 37], ⟨areaIndex (3, 8, 9), true, ((mkRat (65873) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 8⟩), [22, 18, 26, 96, 67], ⟨areaIndex (1, 4, 9), true, ((mkRat (29923) 250000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 8), [4, 27, 105, 9, 95, 25, 33], ⟨areaIndex (3, 6, 9), true, ((mkRat (4649) 25000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 9), [0, 28, 96, 10, 103, 23, 65], ⟨areaIndex (1, 7, 8), true, ((mkRat (26019) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 8)), [97, 33, 29], ⟨areaIndex (0, 1, 8), false, ((mkRat (745761) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [17, 106, 9], ⟨areaIndex (0, 1, 9), true, ((mkRat (306939) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [105, 4, 33], ⟨areaIndex (0, 3, 8), true, ((mkRat (211049) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [109, 12, 17], ⟨areaIndex (1, 3, 9), true, ((mkRat (9299) 25000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [26, 108, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (76423) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 107, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (158873) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 8, false⟩, [101, 17, 9, 106, 113, 104, 107], ⟨areaIndex (3, 6, 8), true, ((mkRat (58843) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 4, false⟩, [35, 23, 110, 104, 1, 30, 32], ⟨areaIndex (0, 4, 8), false, ((mkRat (420663) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 1, false⟩, [37, 26, 18, 108, 29, 111], ⟨areaIndex (0, 1, 9), false, ((mkRat (257497) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 3, 8, false⟩, [37, 26, 18, 108, 104, 116], ⟨areaIndex (3, 8, 9), true, ((mkRat (26423) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [117, 12, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (105343) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [22, 120, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (63623) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 9⟩), [122, 18, 26, 121, 37], ⟨areaIndex (3, 8, 9), true, ((mkRat (33257) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 8⟩), [22, 18, 26, 114, 67], ⟨areaIndex (1, 4, 9), true, ((mkRat (60077) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 8), [4, 27, 122, 9, 113, 25, 118], ⟨areaIndex (3, 6, 9), true, ((mkRat (186633) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 9), [0, 28, 114, 10, 112, 23, 65], ⟨areaIndex (1, 7, 8), true, ((mkRat (13031) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 8)), [115, 118, 29], ⟨areaIndex (0, 1, 8), false, ((mkRat (744351) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [122, 4, 118], ⟨areaIndex (0, 3, 8), true, ((mkRat (1328) 3125))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [125, 12, 17], ⟨areaIndex (1, 3, 9), true, ((mkRat (372633) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [26, 124, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (153077) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 123, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (79757) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 8, false⟩, [119, 17, 9, 106, 128, 121, 123], ⟨areaIndex (3, 6, 8), true, ((mkRat (29727) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 4, false⟩, [35, 23, 126, 121, 1, 30, 32], ⟨areaIndex (0, 4, 8), false, ((mkRat (210229) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 1, false⟩, [37, 26, 18, 124, 29, 127], ⟨areaIndex (0, 1, 9), false, ((mkRat (128523) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 3, 8, false⟩, [37, 26, 18, 124, 121, 131], ⟨areaIndex (3, 8, 9), true, ((mkRat (16649) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [132, 12, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (52977) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [22, 135, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (39899) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 9⟩), [137, 18, 26, 136, 37], ⟨areaIndex (3, 8, 9), true, ((mkRat (133661) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 8⟩), [22, 18, 26, 129, 67], ⟨areaIndex (1, 4, 9), true, ((mkRat (15041) 125000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 8), [4, 27, 137, 9, 128, 25, 133], ⟨areaIndex (3, 6, 9), true, ((mkRat (4679) 25000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 9), [0, 28, 129, 10, 112, 23, 65], ⟨areaIndex (1, 7, 8), true, ((mkRat (13039) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 8)), [130, 133, 29], ⟨areaIndex (0, 1, 8), false, ((mkRat (743479) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [137, 4, 133], ⟨areaIndex (0, 3, 8), true, ((mkRat (426447) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [140, 12, 17], ⟨areaIndex (1, 3, 9), true, ((mkRat (9329) 25000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [26, 139, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (38291) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 138, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (319661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 8, false⟩, [134, 17, 9, 106, 143, 136, 138], ⟨areaIndex (3, 6, 8), true, ((mkRat (47823) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 4, false⟩, [35, 23, 141, 136, 1, 30, 32], ⟨areaIndex (0, 4, 8), false, ((mkRat (840703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 1, false⟩, [37, 26, 18, 139, 29, 142], ⟨areaIndex (0, 1, 9), false, ((mkRat (513533) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 3, 8, false⟩, [37, 26, 18, 139, 136, 146], ⟨areaIndex (3, 8, 9), true, ((mkRat (26749) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [147, 12, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (85023) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [22, 150, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (63949) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 9⟩), [152, 18, 26, 151, 37], ⟨areaIndex (3, 8, 9), true, ((mkRat (66997) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 8⟩), [22, 18, 26, 144, 67], ⟨areaIndex (1, 4, 9), true, ((mkRat (7529) 62500))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 8), [4, 27, 152, 9, 143, 25, 148], ⟨areaIndex (3, 6, 9), true, ((mkRat (187433) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 9), [0, 28, 144, 10, 112, 23, 65], ⟨areaIndex (1, 7, 8), true, ((mkRat (130453) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 8)), [145, 148, 29], ⟨areaIndex (0, 1, 8), false, ((mkRat (185773) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [152, 4, 148], ⟨areaIndex (0, 3, 8), true, ((mkRat (427213) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [155, 12, 17], ⟨areaIndex (1, 3, 9), true, ((mkRat (373433) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [26, 154, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (9577) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 153, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (159997) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 8, false⟩, [149, 17, 9, 106, 158, 151, 153], ⟨areaIndex (3, 6, 8), true, ((mkRat (239817) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 4, false⟩, [35, 23, 156, 151, 1, 30, 32], ⟨areaIndex (0, 4, 8), false, ((mkRat (840589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 1, false⟩, [37, 26, 18, 154, 29, 157], ⟨areaIndex (0, 1, 9), false, ((mkRat (256643) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 3, 8, false⟩, [37, 26, 18, 154, 151, 161], ⟨areaIndex (3, 8, 9), true, ((mkRat (134039) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [162, 12, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (425817) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [22, 165, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (320039) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 9⟩), [167, 18, 26, 166, 37], ⟨areaIndex (3, 8, 9), true, ((mkRat (134173) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 8⟩), [22, 18, 26, 159, 67], ⟨areaIndex (1, 4, 9), true, ((mkRat (24107) 200000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 8), [4, 27, 167, 9, 158, 25, 163], ⟨areaIndex (3, 6, 9), true, ((mkRat (23447) 125000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 9), [0, 28, 159, 10, 112, 23, 65], ⟨areaIndex (1, 7, 8), true, ((mkRat (65243) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 8)), [160, 163, 29], ⟨areaIndex (0, 1, 8), false, ((mkRat (371421) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [167, 4, 163], ⟨areaIndex (0, 3, 8), true, ((mkRat (427621) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [170, 12, 17], ⟨areaIndex (1, 3, 9), true, ((mkRat (46697) 125000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [26, 169, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (61307) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 168, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (320173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 8, false⟩, [164, 17, 9, 106, 173, 166, 168], ⟨areaIndex (3, 6, 8), true, ((mkRat (240183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 4, false⟩, [35, 23, 171, 166, 1, 30, 32], ⟨areaIndex (0, 4, 8), false, ((mkRat (52533) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 1, false⟩, [37, 26, 18, 169, 29, 172], ⟨areaIndex (0, 1, 9), false, ((mkRat (256563) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 3, 8, false⟩, [37, 26, 18, 169, 166, 176], ⟨areaIndex (3, 8, 9), true, ((mkRat (67099) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [177, 12, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (426183) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [22, 180, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (160099) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 9⟩), [182, 18, 26, 181, 37], ⟨areaIndex (3, 8, 9), true, ((mkRat (33567) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 8⟩), [22, 18, 26, 174, 67], ⟨areaIndex (1, 4, 9), true, ((mkRat (30143) 250000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 8), [4, 27, 182, 9, 173, 25, 178], ⟨areaIndex (3, 6, 9), true, ((mkRat (46913) 250000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 9), [0, 28, 174, 10, 112, 23, 65], ⟨areaIndex (1, 7, 8), true, ((mkRat (130503) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 26, 4, 18, 1, 183, 34], ⟨areaIndex (0, 8, 9), true, ((mkRat (209643) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 8)), [175, 178, 29], ⟨areaIndex (0, 1, 8), false, ((mkRat (74271) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [182, 4, 178], ⟨areaIndex (0, 3, 8), true, ((mkRat (427841) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [185, 12, 17], ⟨areaIndex (1, 3, 9), true, ((mkRat (93413) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [26, 184, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (76643) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 183, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (80067) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 8, false⟩, [179, 17, 9, 106, 189, 181, 183], ⟨areaIndex (3, 6, 8), true, ((mkRat (240383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 4, false⟩, [35, 23, 186, 181, 1, 30, 32], ⟨areaIndex (0, 4, 8), false, ((mkRat (52531) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 1, false⟩, [37, 26, 18, 184, 29, 188], ⟨areaIndex (0, 1, 9), false, ((mkRat (513041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 4, false⟩, [37, 26, 18, 184, 1, 194], ⟨areaIndex (0, 4, 9), false, ((mkRat (521369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 3, 8, false⟩, [37, 26, 18, 184, 181, 192], ⟨areaIndex (3, 8, 9), true, ((mkRat (3357) 25000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [193, 12, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (426383) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [22, 197, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (8007) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 9⟩), [49, 9, 6, 11, 196], ⟨areaIndex (0, 6, 7), true, ((mkRat (73473) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [199, 1, 191, 4, 194], ⟨areaIndex (1, 3, 4), true, ((mkRat (76257) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 6, 7, 8⟩), [75, 6, 24, 49, 194], ⟨areaIndex (4, 6, 7), true, ((mkRat (130051) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 9⟩), [199, 18, 26, 198, 37], ⟨areaIndex (3, 8, 9), true, ((mkRat (134319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 8⟩), [22, 18, 26, 190, 67], ⟨areaIndex (1, 4, 9), true, ((mkRat (120591) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [27, 0, 187, 12, 9, 198, 64], ⟨areaIndex (0, 6, 8), true, ((mkRat (176569) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 8), [4, 27, 199, 9, 189, 25, 194], ⟨areaIndex (3, 6, 9), true, ((mkRat (46923) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [201, 30, 29], ⟨areaIndex (0, 1, 3), false, ((mkRat (817143) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [16, 106, 205], ⟨areaIndex (0, 1, 8), true, ((mkRat (97627) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [206, 12, 17], ⟨areaIndex (1, 3, 9), true, ((mkRat (93423) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [26, 204, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (306591) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 203, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (320319) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [23, 203, 28], ⟨areaIndex (3, 7, 9), true, ((mkRat (320319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 0, 4, false⟩, [195, 17, 9, 106, 1, 196], ⟨areaIndex (0, 4, 6), false, ((mkRat (78873) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 7, false⟩, [195, 17, 9, 106, 50, 13, 212], ⟨areaIndex (3, 6, 7), true, ((mkRat (92493) 200000))⟩⟩]⟩,
   ⟨[⟨.endpoint 207 (0, 1, 3) false, [((mkRat (817143) 1000000), []), (-1, [0])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 20 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 201 (1, 3, 4) true, [((mkRat (123743) 200000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 214 (3, 6, 7) false, [((mkRat (-92493) 200000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 202 (4, 6, 7) true, [((mkRat (-130051) 500000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 106 (0, 1, 6) false, [((mkRat (-120939) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 75 (4, 7, 8) false, [((mkRat (-19787) 125000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 211 (3, 4, 8) false, [((mkRat (-1320319) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 210 (1, 4, 8) false, [((mkRat (-306591) 1000000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 208 (0, 1, 8) false, [((mkRat (-97627) 250000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 212 (3, 7, 9) true, [((mkRat (-320319) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 22 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 112 (0, 1, 9) false, [((mkRat (-306939) 1000000), []), (1, [0, 12])]⟩,
    ⟨.endpoint 26 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 28 (7, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [8, 11]), (1, [8, 13]), (1, [9, 10]), (-1, [9, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 200 (0, 6, 7) false, [((mkRat (-73473) 500000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 205 (0, 6, 8) false, [((mkRat (-176569) 1000000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 12 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 16 (1, 6, 8) true, [((mkRat (-93) 1000), []), (-1, [0, 6]), (1, [0, 10]), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 213 (0, 4, 6) false, [((mkRat (78873) 250000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 7 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 209 (1, 3, 9) true, [((mkRat (-93423) 250000), []), (-1, [0]), (1, [0, 12]), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 24 (4, 6, 8) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 18 (1, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [0, 10]), (1, [0, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 17 (1, 6, 9) true, [((mkRat (-93) 1000), []), (-1, [0, 6]), (1, [0, 12]), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.relation (.quad (1, 6, 8, 4) [9] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 11]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 19 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 23 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩],
    [⟨0, 0, false, ((mkRat (817143) 1000000))⟩,
    ⟨1, 3, true, ((mkRat (113811) 1000000))⟩,
    ⟨2, 2, false, ((mkRat (27109) 125000))⟩,
    ⟨2, 8, true, ((mkRat (886153) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (884563) 1000000))⟩,
    ⟨3, 0, false, ((mkRat (771191) 1000000))⟩,
    ⟨4, 6, false, ((mkRat (48533) 100000))⟩,
    ⟨5, 7, false, ((mkRat (353247) 500000))⟩,
    ⟨6, 6, true, ((mkRat (156821) 1000000))⟩,
    ⟨7, 11, false, ((mkRat (6571) 8000))⟩,
    ⟨8, 11, true, ((mkRat (567833) 1000000))⟩,
    ⟨9, 0, false, ((mkRat (688711) 1000000))⟩,
    ⟨10, 0, true, ((mkRat (435589) 1000000))⟩,
    ⟨11, 12, false, ((mkRat (321761) 500000))⟩,
    ⟨12, 12, true, ((mkRat (197273) 500000))⟩,
    ⟨12, 13, true, ((mkRat (113567) 200000))⟩,
    ⟨13, 0, true, ((mkRat (476967) 1000000))⟩,
    ⟨13, 12, true, ((mkRat (445671) 1000000))⟩,
    ⟨14, 13, false, ((mkRat (805443) 1000000))⟩,
    ⟨15, 11, false, ((mkRat (49939) 62500))⟩,
    ⟨16, 7, true, ((mkRat (8927) 31250))⟩,
    ⟨17, 7, true, ((mkRat (296281) 1000000))⟩,
    ⟨18, 7, true, ((mkRat (38771) 100000))⟩,
    ⟨19, 7, false, ((mkRat (322347) 500000))⟩,
    ⟨20, 6, false, ((mkRat (231131) 500000))⟩,
    ⟨21, 10, true, ((mkRat (6069) 8000))⟩,
    ⟨22, 13, true, ((mkRat (121799) 200000))⟩,
    ⟨23, 7, false, ((mkRat (126499) 200000))⟩,
    ⟨24, 13, true, ((mkRat (312937) 500000))⟩,
    ⟨25, 7, false, ((mkRat (628047) 1000000))⟩,
    ⟨26, 7, false, ((mkRat (312171) 500000))⟩,
    ⟨27, 1, true, ((mkRat (53603) 125000))⟩,
    ⟨1, 3, true, ((mkRat (67517) 500000))⟩,
    ⟨28, 1, false, ((mkRat (456387) 500000))⟩,
    ⟨2, 2, false, ((mkRat (197657) 1000000))⟩,
    ⟨2, 8, true, ((mkRat (56711) 62500))⟩,
    ⟨2, 9, true, ((mkRat (451889) 500000))⟩,
    ⟨6, 6, true, ((mkRat (175601) 1000000))⟩,
    ⟨8, 11, true, ((mkRat (144819) 250000))⟩,
    ⟨9, 0, false, ((mkRat (42801) 62500))⟩,
    ⟨13, 12, true, ((mkRat (224103) 500000))⟩,
    ⟨14, 13, false, ((mkRat (198803) 250000))⟩,
    ⟨15, 11, false, ((mkRat (793049) 1000000))⟩,
    ⟨18, 7, true, ((mkRat (99093) 250000))⟩,
    ⟨20, 6, false, ((mkRat (457629) 1000000))⟩,
    ⟨21, 10, true, ((mkRat (772221) 1000000))⟩,
    ⟨23, 7, false, ((mkRat (622579) 1000000))⟩,
    ⟨24, 13, true, ((mkRat (157963) 250000))⟩,
    ⟨25, 7, false, ((mkRat (123761) 200000))⟩,
    ⟨26, 7, false, ((mkRat (76613) 125000))⟩,
    ⟨27, 1, true, ((mkRat (29407) 62500))⟩,
    ⟨27, 2, true, ((mkRat (101887) 1000000))⟩,
    ⟨1, 3, true, ((mkRat (67901) 500000))⟩,
    ⟨28, 1, false, ((mkRat (453479) 500000))⟩,
    ⟨2, 2, false, ((mkRat (12309) 62500))⟩,
    ⟨2, 3, false, ((mkRat (227269) 1000000))⟩,
    ⟨2, 8, true, ((mkRat (908533) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (904943) 1000000))⟩,
    ⟨6, 6, true, ((mkRat (883) 5000))⟩,
    ⟨29, 10, false, ((mkRat (17929) 20000))⟩,
    ⟨8, 11, true, ((mkRat (116031) 200000))⟩,
    ⟨9, 0, false, ((mkRat (684431) 1000000))⟩,
    ⟨11, 12, false, ((mkRat (643343) 1000000))⟩,
    ⟨13, 0, true, ((mkRat (4771) 10000))⟩,
    ⟨13, 12, true, ((mkRat (224229) 500000))⟩,
    ⟨14, 13, false, ((mkRat (792671) 1000000))⟩,
    ⟨15, 11, false, ((mkRat (792457) 1000000))⟩,
    ⟨18, 7, true, ((mkRat (398391) 1000000))⟩,
    ⟨20, 6, false, ((mkRat (454787) 1000000))⟩,
    ⟨21, 10, true, ((mkRat (386393) 500000))⟩,
    ⟨24, 13, true, ((mkRat (158099) 250000))⟩,
    ⟨26, 7, false, ((mkRat (12227) 20000))⟩],
    [((mkRat (4771) 10000), (mkRat (684431) 1000000)), ((mkRat (29407) 62500), (mkRat (453479) 500000)), ((mkRat (101887) 1000000), (mkRat (12309) 62500)), ((mkRat (67901) 500000), (mkRat (227269) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (883) 5000), (mkRat (454787) 1000000)), ((mkRat (398391) 1000000), (mkRat (12227) 20000)), ((mkRat (908533) 1000000), 1), ((mkRat (904943) 1000000), 1), ((mkRat (386393) 500000), (mkRat (17929) 20000)), ((mkRat (116031) 200000), (mkRat (792457) 1000000)), ((mkRat (224229) 500000), (mkRat (643343) 1000000)), ((mkRat (158099) 250000), (mkRat (792671) 1000000))]⟩⟩

def mmmm_node_rmmmmppppEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-19301464317) 62500000000)),
    .box (0, 3, 8) true ((mkRat (-504505689) 1250000000)),
    .box (0, 3, 9) true ((mkRat (-31605841013) 62500000000)),
    .box (0, 4, 6) false ((mkRat (-753181937) 20000000000)),
    .box (0, 4, 8) false ((mkRat (-592685090067) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-268308454501) 1000000000000)),
    .box (0, 8, 9) true ((mkRat (4222977699) 200000000000)),
    .box (1, 2, 8) true ((mkRat (-10429620369) 25000000000)),
    .box (1, 2, 9) true ((mkRat (-64936249467) 250000000000)),
    .box (1, 3, 8) true ((mkRat (-136223564391) 500000000000)),
    .box (1, 3, 9) true ((mkRat (-83291222523) 500000000000)),
    .box (1, 6, 9) true ((mkRat (1178870483) 20000000000)),
    .box (1, 7, 8) false ((mkRat (-7637040299) 500000000000)),
    .box (2, 4, 8) false ((mkRat (-52030594359) 200000000000)),
    .box (2, 4, 9) false ((mkRat (7166848789) 250000000000)),
    .box (2, 6, 7) false ((mkRat (-94366926443) 500000000000)),
    .box (2, 6, 8) false ((mkRat (-129546178509) 1000000000000)),
    .box (2, 6, 9) false ((mkRat (17691429) 5000000000)),
    .box (2, 7, 9) true ((mkRat (-26042932079) 250000000000)),
    .box (2, 8, 9) true ((mkRat (-46583306913) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-114772774059) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (-8250161471) 1000000000000)),
    .box (4, 6, 8) true ((mkRat (-4545582971) 40000000000)),
    .box (4, 6, 9) true ((mkRat (-1164288989) 500000000000)),
    .box (6, 7, 8) false ((mkRat (5376687661) 100000000000)),
    .box (6, 8, 9) true ((mkRat (14396618789) 200000000000)),
    .capacity ⟨(0, 1, 7), [6], 9, ((1, 7, 9), true)⟩ false ((mkRat (684431) 1000000)),
    .capacity ⟨(0, 1, 8), [6], 9, ((1, 8, 9), true)⟩ false ((mkRat (12271163399) 20000000000)),
    .capacity ⟨(1, 6, 9), [], 7, ((6, 7, 9), true)⟩ true ((mkRat (1166239883) 5000000000)),
    .capacity ⟨(2, 4, 8), [9], 6, ((2, 4, 6), true)⟩ false ((mkRat (69118128247) 100000000000))],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (4771) 10000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (4334610943) 10000000000))),
    (.cost (0, 1, 9) false [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (59702545879) 62500000000))),
    (.floor (0, 3, 6) true, ((mkRat (19301464317) 62500000000))),
    (.floor (0, 3, 7) true, ((mkRat (707999) 1000000))),
    (.floor (0, 3, 8) true, ((mkRat (504505689) 1250000000))),
    (.cost (0, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.floor (1, 4, 9) false, ((mkRat (58459923021) 500000000000))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (155549948939) 1000000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (684431) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (493081770813) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (356860076409) 500000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (373489479877) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (438553465357) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (81766379069) 100000000000))),
    (.cap (0, 7, 9) true .box, ((mkRat (193421036053) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (608174283297) 1000000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (13034333877) 20000000000))),
    (.cap (1, 3, 9) true .box, ((mkRat (556961657059) 1000000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (232399032457) 500000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (45475862989) 100000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (50378961171) 100000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (247673520123) 500000000000)))], #[⟨.relation (.fan (1, 3, 8) 6), [33, 11, 14], ⟨areaIndex (3, 6, 8), false, ((mkRat (465717) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [34, 11, 15], ⟨areaIndex (3, 6, 9), false, ((mkRat (185481) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [35, 13, 16], ⟨areaIndex (4, 7, 9), false, ((mkRat (254879) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [7, 1, 8, 0, 26], ⟨areaIndex (0, 1, 8), true, ((mkRat (186907) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [11, 3, 15, 0, 34], ⟨areaIndex (0, 1, 6), true, ((mkRat (126251) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [19, 8, 22, 4, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (304451) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [18, 22, 19, 21, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (287159) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [18, 22, 19, 21, 37], ⟨areaIndex (4, 7, 9), true, ((mkRat (454) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 8, 9⟩), [16, 10, 2, 23, 31], ⟨areaIndex (1, 7, 8), true, ((mkRat (25313) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 3, 4, 8, 9⟩), [18, 23, 20, 46, 38], ⟨areaIndex (4, 7, 8), true, ((mkRat (39393) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 9⟩), [22, 42, 17, 8, 36], ⟨areaIndex (0, 8, 9), true, ((mkRat (54593) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [46, 3, 16, 44, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (44493) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 7, 8⟩), [16, 49, 3, 23, 31], ⟨areaIndex (1, 8, 9), true, ((mkRat (29893) 250000))⟩⟩,
    ⟨.relation (.six 0 3 1 4 7 9), [46, 0, 16, 4, 50, 6, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (95101) 250000))⟩⟩,
    ⟨.relation (.six 0 3 1 4 7 9), [46, 0, 16, 4, 50, 6, 35], ⟨areaIndex (0, 3, 9), true, ((mkRat (12227) 20000))⟩⟩,
    ⟨.relation (.six 0 3 1 4 7 9), [35, 28, 46, 0, 16, 4, 6], ⟨areaIndex (1, 4, 9), false, ((mkRat (66753) 250000))⟩⟩,
    ⟨.relation (.six 0 3 1 4 8 9), [22, 0, 51, 4, 50, 7, 28], ⟨areaIndex (1, 4, 8), true, ((mkRat (30847) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [11, 8, 14, 4, 39, 24, 33], ⟨areaIndex (0, 4, 6), true, ((mkRat (12419) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 7 8 9), [47, 44, 23, 1, 16, 8, 29], ⟨areaIndex (1, 8, 9), true, ((mkRat (127377) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 1 4 8 9), [55, 9, 22, 43, 57, 56, 54], ⟨areaIndex (0, 6, 8), true, ((mkRat (210657) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 7 8), [6, 14, 20, 43, 10, 11, 27], ⟨areaIndex (1, 6, 7), true, ((mkRat (120823) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 6 9), [5, 16, 9, 12, 53, 59, 40], ⟨areaIndex (0, 1, 7), true, ((mkRat (18021) 40000))⟩⟩,
    ⟨.relation (.six 1 7 0 4 6 9), [56, 16, 9, 52, 44, 59, 25], ⟨areaIndex (4, 6, 9), true, ((mkRat (30577) 250000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [45, 16, 22, 12, 19, 47, 35], ⟨areaIndex (3, 8, 9), true, ((mkRat (221641) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 4 7 8), [48, 3, 10, 50, 8, 16, 29], ⟨areaIndex (1, 8, 9), true, ((mkRat (142577) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 7 9), [60, 22, 16, 8, 3, 48, 36], ⟨areaIndex (0, 7, 9), true, ((mkRat (82683) 250000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 7 9), [60, 22, 16, 8, 3, 48, 31], ⟨areaIndex (1, 4, 8), true, ((mkRat (388797) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [4, 23, 19, 10, 44, 20, 28], ⟨areaIndex (4, 7, 8), true, ((mkRat (42103) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 22, 4, 63, 1, 62, 32], ⟨areaIndex (0, 8, 9), true, ((mkRat (33079) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 8)), [65, 30, 24], ⟨areaIndex (0, 1, 8), false, ((mkRat (584417) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [61, 56, 9], ⟨areaIndex (0, 4, 9), true, ((mkRat (169749) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [46, 69, 64], ⟨areaIndex (0, 4, 7), true, ((mkRat (81551) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [22, 30, 67], ⟨areaIndex (0, 4, 9), false, ((mkRat (196937) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 7, 9, false⟩, [68, 14, 58, 43, 64, 16, 23], ⟨areaIndex (6, 7, 9), true, ((mkRat (13083) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 7, true⟩, [30, 22, 67, 69, 29, 10], ⟨areaIndex (0, 7, 9), false, ((mkRat (374553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 4, 7, true⟩, [30, 22, 67, 69, 70, 66], ⟨areaIndex (4, 7, 9), true, ((mkRat (4067) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 9, true⟩, [71, 61, 9, 56, 73, 74], ⟨areaIndex (6, 7, 9), false, ((mkRat (64803) 500000))⟩⟩]⟩, .interval 72 75⟩

def mmmm_node_rmmmmppppStage0Input : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (58391) 500000), (mkRat (104379) 200000)), ((mkRat (234511) 1000000), (mkRat (847419) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (11699) 15625), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (205959) 250000)), ((mkRat (384643) 1000000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (12817) 15625))]

def mmmm_node_rmmmmppppStage0Facts0 : List SFact := (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))))))

def mmmm_node_rmmmmppppStage0SignData1 : List SignStep := (mmmm_node_rmmmmppppStage0.signs.drop 0).take 8
def mmmm_node_rmmmmppppStage0Facts1 : List SFact := mmmm_node_rmmmmppppStage0SignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmppppStage0Facts0
theorem mmmm_node_rmmmmppppStage0Signs1_checked :
    replaySigns .mmmm mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0Facts0 mmmm_node_rmmmmppppStage0SignData1 = some mmmm_node_rmmmmppppStage0Facts1 := by
  decide +kernel

def mmmm_node_rmmmmppppStage0SignData2 : List SignStep := (mmmm_node_rmmmmppppStage0.signs.drop 8).take 8
def mmmm_node_rmmmmppppStage0Facts2 : List SFact := mmmm_node_rmmmmppppStage0SignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmppppStage0Facts1
theorem mmmm_node_rmmmmppppStage0Signs2_checked :
    replaySigns .mmmm mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0Facts1 mmmm_node_rmmmmppppStage0SignData2 = some mmmm_node_rmmmmppppStage0Facts2 := by
  decide +kernel

def mmmm_node_rmmmmppppStage0SignData3 : List SignStep := (mmmm_node_rmmmmppppStage0.signs.drop 16).take 8
def mmmm_node_rmmmmppppStage0Facts3 : List SFact := mmmm_node_rmmmmppppStage0SignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmppppStage0Facts2
theorem mmmm_node_rmmmmppppStage0Signs3_checked :
    replaySigns .mmmm mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0Facts2 mmmm_node_rmmmmppppStage0SignData3 = some mmmm_node_rmmmmppppStage0Facts3 := by
  decide +kernel

def mmmm_node_rmmmmppppStage0SignData4 : List SignStep := (mmmm_node_rmmmmppppStage0.signs.drop 24).take 3
def mmmm_node_rmmmmppppStage0Facts4 : List SFact := mmmm_node_rmmmmppppStage0SignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmppppStage0Facts3
theorem mmmm_node_rmmmmppppStage0Signs4_checked :
    replaySigns .mmmm mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0Facts3 mmmm_node_rmmmmppppStage0SignData4 = some mmmm_node_rmmmmppppStage0Facts4 := by
  decide +kernel

theorem mmmm_node_rmmmmppppStage0Signs_checked :
    replaySigns .mmmm mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0Facts0 mmmm_node_rmmmmppppStage0.signs = some mmmm_node_rmmmmppppStage0Facts4 := by
  change replaySigns .mmmm mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0Facts0 (mmmm_node_rmmmmppppStage0SignData1 ++ (mmmm_node_rmmmmppppStage0SignData2 ++ (mmmm_node_rmmmmppppStage0SignData3 ++ (mmmm_node_rmmmmppppStage0SignData4)))) = some mmmm_node_rmmmmppppStage0Facts4
  simp only [replaySigns_append, mmmm_node_rmmmmppppStage0Signs1_checked, mmmm_node_rmmmmppppStage0Signs2_checked, mmmm_node_rmmmmppppStage0Signs3_checked, mmmm_node_rmmmmppppStage0Signs4_checked, Option.bind_some]

theorem mmmm_node_rmmmmppppStage0Seeds0_checked :
    (listSlice mmmm_node_rmmmmppppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppppStage0Seeds1_checked :
    (listSlice mmmm_node_rmmmmppppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppppStage0Seeds2_checked :
    (listSlice mmmm_node_rmmmmppppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppppStage0Seeds3_checked :
    (listSlice mmmm_node_rmmmmppppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppppStage0Seeds4_checked :
    (listSlice mmmm_node_rmmmmppppStage0.area.seeds (32,7)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppppStage0Seeds_checked : mmmm_node_rmmmmppppStage0.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmppppStage0Seeds0_checked, mmmm_node_rmmmmppppStage0Seeds1_checked, mmmm_node_rmmmmppppStage0Seeds2_checked, mmmm_node_rmmmmppppStage0Seeds3_checked, mmmm_node_rmmmmppppStage0Seeds4_checked]

def mmmm_node_rmmmmppppStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (408507) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨19, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (23704284493) 25000000000))⟩,
    ⟨38, true, ((mkRat (2097099371) 6250000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (279) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (65224017) 312500000))⟩,
    ⟨34, false, ((mkRat (197942228729) 200000000000))⟩,
    ⟨37, false, ((mkRat (7290949063) 8000000000))⟩,
    ⟨47, false, ((mkRat (36454815217) 40000000000))⟩,
    ⟨48, false, ((mkRat (420883652239) 500000000000))⟩,
    ⟨134, false, ((mkRat (10334381209) 15625000000))⟩,
    ⟨137, false, ((mkRat (179713) 200000))⟩,
    ⟨139, false, ((mkRat (9626168333) 15625000000))⟩,
    ⟨148, false, ((mkRat (516975235481) 1000000000000))⟩,
    ⟨347, false, ((mkRat (161484171271) 200000000000))⟩,
    ⟨38, false, ((mkRat (725369) 1000000))⟩,
    ⟨89, false, ((mkRat (58721) 125000))⟩,
    ⟨149, false, ((mkRat (10343) 31250))⟩,
    ⟨16, true, ((mkRat (103783) 1000000))⟩,
    ⟨149, true, ((mkRat (110467) 1000000))⟩,
    ⟨389, true, ((mkRat (104527) 1000000))⟩,
    ⟨369, true, ((mkRat (3453) 20000))⟩,
    ⟨89, true, ((mkRat (205461) 1000000))⟩,
    ⟨18, false, ((mkRat (154297) 200000))⟩,
    ⟨19, true, ((mkRat (289783) 1000000))⟩,
    ⟨47, true, ((mkRat (365401) 500000))⟩,
    ⟨37, true, ((mkRat (1827) 2500))⟩,
    ⟨38, true, ((mkRat (96351) 250000))⟩,
    ⟨49, false, ((mkRat (543307) 1000000))⟩,
    ⟨139, true, ((mkRat (7173) 20000))⟩,
    ⟨148, true, ((mkRat (296467) 1000000))⟩,
    ⟨348, true, ((mkRat (290527) 1000000))⟩,
    ⟨138, false, ((mkRat (673493) 1000000))⟩,
    ⟨348, false, ((mkRat (13647) 25000))⟩,
    ⟨139, false, ((mkRat (551001) 1000000))⟩,
    ⟨389, true, ((mkRat (28373) 250000))⟩,
    ⟨368, true, ((mkRat (9517) 50000))⟩,
    ⟨16, true, ((mkRat (117859) 1000000))⟩,
    ⟨19, false, ((mkRat (531463) 1000000))⟩,
    ⟨49, false, ((mkRat (261091) 500000))⟩,
    ⟨139, false, ((mkRat (275081) 500000))⟩,
    ⟨39, false, ((mkRat (388031) 500000))⟩,
    ⟨49, true, ((mkRat (279771) 1000000))⟩,
    ⟨389, false, ((mkRat (8997) 25000))⟩,
    ⟨19, true, ((mkRat (303859) 1000000))⟩,
    ⟨138, true, ((mkRat (18817) 50000))⟩,
    ⟨348, true, ((mkRat (74873) 250000))⟩,
    ⟨16, true, ((mkRat (120419) 1000000))⟩,
    ⟨389, true, ((mkRat (126907) 1000000))⟩,
    ⟨149, true, ((mkRat (23343) 200000))⟩,
    ⟨369, true, ((mkRat (22553) 125000))⟩,
    ⟨478, true, ((mkRat (19787) 125000))⟩,
    ⟨89, true, ((mkRat (6519) 31250))⟩,
    ⟨18, false, ((mkRat (377009) 500000))⟩,
    ⟨19, true, ((mkRat (306419) 1000000))⟩,
    ⟨38, true, ((mkRat (50737) 125000))⟩,
    ⟨39, true, ((mkRat (518989) 1000000))⟩,
    ⟨139, true, ((mkRat (45803) 125000))⟩,
    ⟨148, true, ((mkRat (60543) 200000))⟩,
    ⟨348, true, ((mkRat (312907) 1000000))⟩,
    ⟨368, true, ((mkRat (109687) 500000))⟩,
    ⟨16, true, ((mkRat (120851) 1000000))⟩,
    ⟨19, false, ((mkRat (520281) 1000000))⟩,
    ⟨19, true, ((mkRat (306851) 1000000))⟩,
    ⟨138, true, ((mkRat (202687) 500000))⟩,
    ⟨16, true, ((mkRat (30231) 250000))⟩,
    ⟨389, true, ((mkRat (8099) 62500))⟩,
    ⟨149, true, ((mkRat (29681) 250000))⟩,
    ⟨369, true, ((mkRat (18417) 100000))⟩,
    ⟨18, false, ((mkRat (74777) 100000))⟩,
    ⟨19, true, ((mkRat (76731) 250000))⟩,
    ⟨38, true, ((mkRat (419311) 1000000))⟩,
    ⟨139, true, ((mkRat (37017) 100000))⟩,
    ⟨148, true, ((mkRat (76181) 250000))⟩,
    ⟨348, true, ((mkRat (4931) 15625))⟩,
    ⟨368, true, ((mkRat (230669) 1000000))⟩,
    ⟨16, true, ((mkRat (120937) 1000000))⟩,
    ⟨19, false, ((mkRat (516281) 1000000))⟩,
    ⟨389, true, ((mkRat (64847) 500000))⟩,
    ⟨19, true, ((mkRat (306937) 1000000))⟩,
    ⟨138, true, ((mkRat (416669) 1000000))⟩,
    ⟨348, true, ((mkRat (157847) 500000))⟩,
    ⟨16, true, ((mkRat (120939) 1000000))⟩,
    ⟨389, true, ((mkRat (65873) 500000))⟩,
    ⟨149, true, ((mkRat (29923) 250000))⟩,
    ⟨369, true, ((mkRat (4649) 25000))⟩,
    ⟨178, true, ((mkRat (26019) 200000))⟩,
    ⟨18, false, ((mkRat (745761) 1000000))⟩,
    ⟨19, true, ((mkRat (306939) 1000000))⟩,
    ⟨38, true, ((mkRat (211049) 500000))⟩,
    ⟨139, true, ((mkRat (9299) 25000))⟩,
    ⟨148, true, ((mkRat (76423) 250000))⟩,
    ⟨348, true, ((mkRat (158873) 500000))⟩,
    ⟨368, true, ((mkRat (58843) 250000))⟩,
    ⟨48, false, ((mkRat (420663) 500000))⟩,
    ⟨19, false, ((mkRat (257497) 500000))⟩,
    ⟨389, true, ((mkRat (26423) 200000))⟩,
    ⟨138, true, ((mkRat (105343) 250000))⟩,
    ⟨348, true, ((mkRat (63623) 200000))⟩,
    ⟨389, true, ((mkRat (33257) 250000))⟩,
    ⟨149, true, ((mkRat (60077) 500000))⟩,
    ⟨369, true, ((mkRat (186633) 1000000))⟩,
    ⟨178, true, ((mkRat (13031) 100000))⟩,
    ⟨18, false, ((mkRat (744351) 1000000))⟩,
    ⟨38, true, ((mkRat (1328) 3125))⟩,
    ⟨139, true, ((mkRat (372633) 1000000))⟩,
    ⟨148, true, ((mkRat (153077) 500000))⟩,
    ⟨348, true, ((mkRat (79757) 250000))⟩,
    ⟨368, true, ((mkRat (29727) 125000))⟩,
    ⟨48, false, ((mkRat (210229) 250000))⟩,
    ⟨19, false, ((mkRat (128523) 250000))⟩,
    ⟨389, true, ((mkRat (16649) 125000))⟩,
    ⟨138, true, ((mkRat (52977) 125000))⟩,
    ⟨348, true, ((mkRat (39899) 125000))⟩,
    ⟨389, true, ((mkRat (133661) 1000000))⟩,
    ⟨149, true, ((mkRat (15041) 125000))⟩,
    ⟨369, true, ((mkRat (4679) 25000))⟩,
    ⟨178, true, ((mkRat (13039) 100000))⟩,
    ⟨18, false, ((mkRat (743479) 1000000))⟩,
    ⟨38, true, ((mkRat (426447) 1000000))⟩,
    ⟨139, true, ((mkRat (9329) 25000))⟩,
    ⟨148, true, ((mkRat (38291) 125000))⟩,
    ⟨348, true, ((mkRat (319661) 1000000))⟩,
    ⟨368, true, ((mkRat (47823) 200000))⟩,
    ⟨48, false, ((mkRat (840703) 1000000))⟩,
    ⟨19, false, ((mkRat (513533) 1000000))⟩,
    ⟨389, true, ((mkRat (26749) 200000))⟩,
    ⟨138, true, ((mkRat (85023) 200000))⟩,
    ⟨348, true, ((mkRat (63949) 200000))⟩,
    ⟨389, true, ((mkRat (66997) 500000))⟩,
    ⟨149, true, ((mkRat (7529) 62500))⟩,
    ⟨369, true, ((mkRat (187433) 1000000))⟩,
    ⟨178, true, ((mkRat (130453) 1000000))⟩,
    ⟨18, false, ((mkRat (185773) 250000))⟩,
    ⟨38, true, ((mkRat (427213) 1000000))⟩,
    ⟨139, true, ((mkRat (373433) 1000000))⟩,
    ⟨148, true, ((mkRat (9577) 31250))⟩,
    ⟨348, true, ((mkRat (159997) 500000))⟩,
    ⟨368, true, ((mkRat (239817) 1000000))⟩,
    ⟨48, false, ((mkRat (840589) 1000000))⟩,
    ⟨19, false, ((mkRat (256643) 500000))⟩,
    ⟨389, true, ((mkRat (134039) 1000000))⟩,
    ⟨138, true, ((mkRat (425817) 1000000))⟩,
    ⟨348, true, ((mkRat (320039) 1000000))⟩,
    ⟨389, true, ((mkRat (134173) 1000000))⟩,
    ⟨149, true, ((mkRat (24107) 200000))⟩,
    ⟨369, true, ((mkRat (23447) 125000))⟩,
    ⟨178, true, ((mkRat (65243) 500000))⟩,
    ⟨18, false, ((mkRat (371421) 500000))⟩,
    ⟨38, true, ((mkRat (427621) 1000000))⟩,
    ⟨139, true, ((mkRat (46697) 125000))⟩,
    ⟨148, true, ((mkRat (61307) 200000))⟩,
    ⟨348, true, ((mkRat (320173) 1000000))⟩,
    ⟨368, true, ((mkRat (240183) 1000000))⟩,
    ⟨48, false, ((mkRat (52533) 62500))⟩,
    ⟨19, false, ((mkRat (256563) 500000))⟩,
    ⟨389, true, ((mkRat (67099) 500000))⟩,
    ⟨138, true, ((mkRat (426183) 1000000))⟩,
    ⟨348, true, ((mkRat (160099) 500000))⟩,
    ⟨389, true, ((mkRat (33567) 250000))⟩,
    ⟨149, true, ((mkRat (30143) 250000))⟩,
    ⟨369, true, ((mkRat (46913) 250000))⟩,
    ⟨178, true, ((mkRat (130503) 1000000))⟩,
    ⟨89, true, ((mkRat (209643) 1000000))⟩,
    ⟨18, false, ((mkRat (74271) 100000))⟩,
    ⟨38, true, ((mkRat (427841) 1000000))⟩,
    ⟨139, true, ((mkRat (93413) 250000))⟩,
    ⟨148, true, ((mkRat (76643) 250000))⟩,
    ⟨348, true, ((mkRat (80067) 250000))⟩,
    ⟨368, true, ((mkRat (240383) 1000000))⟩,
    ⟨48, false, ((mkRat (52531) 62500))⟩,
    ⟨19, false, ((mkRat (513041) 1000000))⟩,
    ⟨49, false, ((mkRat (521369) 1000000))⟩,
    ⟨389, true, ((mkRat (3357) 25000))⟩,
    ⟨138, true, ((mkRat (426383) 1000000))⟩,
    ⟨348, true, ((mkRat (8007) 25000))⟩,
    ⟨67, true, ((mkRat (73473) 500000))⟩,
    ⟨134, true, ((mkRat (76257) 200000))⟩,
    ⟨467, true, ((mkRat (130051) 500000))⟩,
    ⟨389, true, ((mkRat (134319) 1000000))⟩,
    ⟨149, true, ((mkRat (120591) 1000000))⟩,
    ⟨68, true, ((mkRat (176569) 1000000))⟩,
    ⟨369, true, ((mkRat (46923) 250000))⟩,
    ⟨13, false, ((mkRat (817143) 1000000))⟩,
    ⟨18, true, ((mkRat (97627) 250000))⟩,
    ⟨139, true, ((mkRat (93423) 250000))⟩,
    ⟨148, true, ((mkRat (306591) 1000000))⟩,
    ⟨348, true, ((mkRat (320319) 1000000))⟩,
    ⟨379, true, ((mkRat (320319) 1000000))⟩,
    ⟨46, false, ((mkRat (78873) 250000))⟩,
    ⟨367, true, ((mkRat (92493) 200000))⟩]
theorem mmmm_node_rmmmmppppStage0Records_eq : mmmm_node_rmmmmppppStage0Records = mmmm_node_rmmmmppppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rmmmmppppStage0Area0_checked :
    mmmm_node_rmmmmppppStage0.area.checkSlice .mmmm mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0Facts4 mmmm_node_rmmmmppppStage0Records (0,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppppStage0Area1_checked :
    mmmm_node_rmmmmppppStage0.area.checkSlice .mmmm mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0Facts4 mmmm_node_rmmmmppppStage0Records (12,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppppStage0Area2_checked :
    mmmm_node_rmmmmppppStage0.area.checkSlice .mmmm mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0Facts4 mmmm_node_rmmmmppppStage0Records (24,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppppStage0Area3_checked :
    mmmm_node_rmmmmppppStage0.area.checkSlice .mmmm mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0Facts4 mmmm_node_rmmmmppppStage0Records (36,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppppStage0Area4_checked :
    mmmm_node_rmmmmppppStage0.area.checkSlice .mmmm mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0Facts4 mmmm_node_rmmmmppppStage0Records (48,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppppStage0Area5_checked :
    mmmm_node_rmmmmppppStage0.area.checkSlice .mmmm mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0Facts4 mmmm_node_rmmmmppppStage0Records (60,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppppStage0Area6_checked :
    mmmm_node_rmmmmppppStage0.area.checkSlice .mmmm mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0Facts4 mmmm_node_rmmmmppppStage0Records (72,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppppStage0Area7_checked :
    mmmm_node_rmmmmppppStage0.area.checkSlice .mmmm mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0Facts4 mmmm_node_rmmmmppppStage0Records (84,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppppStage0Area8_checked :
    mmmm_node_rmmmmppppStage0.area.checkSlice .mmmm mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0Facts4 mmmm_node_rmmmmppppStage0Records (96,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppppStage0Area9_checked :
    mmmm_node_rmmmmppppStage0.area.checkSlice .mmmm mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0Facts4 mmmm_node_rmmmmppppStage0Records (108,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppppStage0Area10_checked :
    mmmm_node_rmmmmppppStage0.area.checkSlice .mmmm mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0Facts4 mmmm_node_rmmmmppppStage0Records (120,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppppStage0Area11_checked :
    mmmm_node_rmmmmppppStage0.area.checkSlice .mmmm mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0Facts4 mmmm_node_rmmmmppppStage0Records (132,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppppStage0Area12_checked :
    mmmm_node_rmmmmppppStage0.area.checkSlice .mmmm mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0Facts4 mmmm_node_rmmmmppppStage0Records (144,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppppStage0Area13_checked :
    mmmm_node_rmmmmppppStage0.area.checkSlice .mmmm mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0Facts4 mmmm_node_rmmmmppppStage0Records (156,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppppStage0Area14_checked :
    mmmm_node_rmmmmppppStage0.area.checkSlice .mmmm mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0Facts4 mmmm_node_rmmmmppppStage0Records (168,8) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppppStage0Area_checked :
    mmmm_node_rmmmmppppStage0.area.check .mmmm mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rmmmmppppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 8)] mmmm_node_rmmmmppppStage0Records_eq (by decide +kernel) mmmm_node_rmmmmppppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmppppStage0Area0_checked, mmmm_node_rmmmmppppStage0Area1_checked, mmmm_node_rmmmmppppStage0Area2_checked, mmmm_node_rmmmmppppStage0Area3_checked, mmmm_node_rmmmmppppStage0Area4_checked, mmmm_node_rmmmmppppStage0Area5_checked, mmmm_node_rmmmmppppStage0Area6_checked, mmmm_node_rmmmmppppStage0Area7_checked, mmmm_node_rmmmmppppStage0Area8_checked, mmmm_node_rmmmmppppStage0Area9_checked, mmmm_node_rmmmmppppStage0Area10_checked, mmmm_node_rmmmmppppStage0Area11_checked, mmmm_node_rmmmmppppStage0Area12_checked, mmmm_node_rmmmmppppStage0Area13_checked, mmmm_node_rmmmmppppStage0Area14_checked]

theorem mmmm_node_rmmmmppppStage0Factors0_checked :
    (listSlice mmmm_node_rmmmmppppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0Facts4 mmmm_node_rmmmmppppStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppppStage0Factors1_checked :
    (listSlice mmmm_node_rmmmmppppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0Facts4 mmmm_node_rmmmmppppStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppppStage0Factors2_checked :
    (listSlice mmmm_node_rmmmmppppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0Facts4 mmmm_node_rmmmmppppStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppppStage0Factors3_checked :
    (listSlice mmmm_node_rmmmmppppStage0.coordinate.factors (24,6)).all (CoordinateFactor.check .mmmm mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0Facts4 mmmm_node_rmmmmppppStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppppStage0Factors_checked : mmmm_node_rmmmmppppStage0.coordinate.factors.all (CoordinateFactor.check .mmmm mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0Facts4 mmmm_node_rmmmmppppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmppppStage0Factors0_checked, mmmm_node_rmmmmppppStage0Factors1_checked, mmmm_node_rmmmmppppStage0Factors2_checked, mmmm_node_rmmmmppppStage0Factors3_checked]

def mmmm_node_rmmmmppppStage0CutData1 : List Cut := (mmmm_node_rmmmmppppStage0.coordinate.updates.drop 0).take 5
def mmmm_node_rmmmmppppStage0CutBox1 : Box := [((mkRat (408507) 1000000), (mkRat (817143) 1000000)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (27109) 125000)), ((mkRat (113811) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (58391) 500000), (mkRat (104379) 200000)), ((mkRat (234511) 1000000), (mkRat (847419) 1000000)), ((mkRat (886153) 1000000), 1), ((mkRat (884563) 1000000), 1), ((mkRat (11699) 15625), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (205959) 250000)), ((mkRat (384643) 1000000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (12817) 15625))]
theorem mmmm_node_rmmmmppppStage0Cut1_checked : fastRefineBox (mmmm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0CutData1 = some mmmm_node_rmmmmppppStage0CutBox1 := by
  decide +kernel

def mmmm_node_rmmmmppppStage0CutData2 : List Cut := (mmmm_node_rmmmmppppStage0.coordinate.updates.drop 5).take 5
def mmmm_node_rmmmmppppStage0CutBox2 : Box := [((mkRat (408507) 1000000), (mkRat (771191) 1000000)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (27109) 125000)), ((mkRat (113811) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (156821) 1000000), (mkRat (48533) 100000)), ((mkRat (234511) 1000000), (mkRat (353247) 500000)), ((mkRat (886153) 1000000), 1), ((mkRat (884563) 1000000), 1), ((mkRat (11699) 15625), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (6571) 8000)), ((mkRat (384643) 1000000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (12817) 15625))]
theorem mmmm_node_rmmmmppppStage0Cut2_checked : fastRefineBox (mmmm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmppppStage0CutBox1 mmmm_node_rmmmmppppStage0CutData2 = some mmmm_node_rmmmmppppStage0CutBox2 := by
  decide +kernel

def mmmm_node_rmmmmppppStage0CutData3 : List Cut := (mmmm_node_rmmmmppppStage0.coordinate.updates.drop 10).take 5
def mmmm_node_rmmmmppppStage0CutBox3 : Box := [((mkRat (435589) 1000000), (mkRat (688711) 1000000)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (27109) 125000)), ((mkRat (113811) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (156821) 1000000), (mkRat (48533) 100000)), ((mkRat (234511) 1000000), (mkRat (353247) 500000)), ((mkRat (886153) 1000000), 1), ((mkRat (884563) 1000000), 1), ((mkRat (11699) 15625), (mkRat (112063) 125000)), ((mkRat (567833) 1000000), (mkRat (6571) 8000)), ((mkRat (197273) 500000), (mkRat (321761) 500000)), ((mkRat (134909) 250000), (mkRat (12817) 15625))]
theorem mmmm_node_rmmmmppppStage0Cut3_checked : fastRefineBox (mmmm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmppppStage0CutBox2 mmmm_node_rmmmmppppStage0CutData3 = some mmmm_node_rmmmmppppStage0CutBox3 := by
  decide +kernel

def mmmm_node_rmmmmppppStage0CutData4 : List Cut := (mmmm_node_rmmmmppppStage0.coordinate.updates.drop 15).take 5
def mmmm_node_rmmmmppppStage0CutBox4 : Box := [((mkRat (476967) 1000000), (mkRat (688711) 1000000)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (27109) 125000)), ((mkRat (113811) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (156821) 1000000), (mkRat (48533) 100000)), ((mkRat (234511) 1000000), (mkRat (353247) 500000)), ((mkRat (886153) 1000000), 1), ((mkRat (884563) 1000000), 1), ((mkRat (11699) 15625), (mkRat (112063) 125000)), ((mkRat (567833) 1000000), (mkRat (49939) 62500)), ((mkRat (445671) 1000000), (mkRat (321761) 500000)), ((mkRat (113567) 200000), (mkRat (805443) 1000000))]
theorem mmmm_node_rmmmmppppStage0Cut4_checked : fastRefineBox (mmmm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmppppStage0CutBox3 mmmm_node_rmmmmppppStage0CutData4 = some mmmm_node_rmmmmppppStage0CutBox4 := by
  decide +kernel

def mmmm_node_rmmmmppppStage0CutData5 : List Cut := (mmmm_node_rmmmmppppStage0.coordinate.updates.drop 20).take 5
def mmmm_node_rmmmmppppStage0CutBox5 : Box := [((mkRat (476967) 1000000), (mkRat (688711) 1000000)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (27109) 125000)), ((mkRat (113811) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (156821) 1000000), (mkRat (231131) 500000)), ((mkRat (38771) 100000), (mkRat (322347) 500000)), ((mkRat (886153) 1000000), 1), ((mkRat (884563) 1000000), 1), ((mkRat (11699) 15625), (mkRat (112063) 125000)), ((mkRat (567833) 1000000), (mkRat (49939) 62500)), ((mkRat (445671) 1000000), (mkRat (321761) 500000)), ((mkRat (113567) 200000), (mkRat (805443) 1000000))]
theorem mmmm_node_rmmmmppppStage0Cut5_checked : fastRefineBox (mmmm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmppppStage0CutBox4 mmmm_node_rmmmmppppStage0CutData5 = some mmmm_node_rmmmmppppStage0CutBox5 := by
  decide +kernel

def mmmm_node_rmmmmppppStage0CutData6 : List Cut := (mmmm_node_rmmmmppppStage0.coordinate.updates.drop 25).take 5
def mmmm_node_rmmmmppppStage0CutBox6 : Box := [((mkRat (476967) 1000000), (mkRat (688711) 1000000)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (27109) 125000)), ((mkRat (113811) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (156821) 1000000), (mkRat (231131) 500000)), ((mkRat (38771) 100000), (mkRat (628047) 1000000)), ((mkRat (886153) 1000000), 1), ((mkRat (884563) 1000000), 1), ((mkRat (6069) 8000), (mkRat (112063) 125000)), ((mkRat (567833) 1000000), (mkRat (49939) 62500)), ((mkRat (445671) 1000000), (mkRat (321761) 500000)), ((mkRat (312937) 500000), (mkRat (805443) 1000000))]
theorem mmmm_node_rmmmmppppStage0Cut6_checked : fastRefineBox (mmmm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmppppStage0CutBox5 mmmm_node_rmmmmppppStage0CutData6 = some mmmm_node_rmmmmppppStage0CutBox6 := by
  decide +kernel

def mmmm_node_rmmmmppppStage0CutData7 : List Cut := (mmmm_node_rmmmmppppStage0.coordinate.updates.drop 30).take 5
def mmmm_node_rmmmmppppStage0CutBox7 : Box := [((mkRat (476967) 1000000), (mkRat (688711) 1000000)), ((mkRat (53603) 125000), (mkRat (456387) 500000)), ((mkRat (20287) 200000), (mkRat (197657) 1000000)), ((mkRat (67517) 500000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (156821) 1000000), (mkRat (231131) 500000)), ((mkRat (38771) 100000), (mkRat (312171) 500000)), ((mkRat (886153) 1000000), 1), ((mkRat (884563) 1000000), 1), ((mkRat (6069) 8000), (mkRat (112063) 125000)), ((mkRat (567833) 1000000), (mkRat (49939) 62500)), ((mkRat (445671) 1000000), (mkRat (321761) 500000)), ((mkRat (312937) 500000), (mkRat (805443) 1000000))]
theorem mmmm_node_rmmmmppppStage0Cut7_checked : fastRefineBox (mmmm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmppppStage0CutBox6 mmmm_node_rmmmmppppStage0CutData7 = some mmmm_node_rmmmmppppStage0CutBox7 := by
  decide +kernel

def mmmm_node_rmmmmppppStage0CutData8 : List Cut := (mmmm_node_rmmmmppppStage0.coordinate.updates.drop 35).take 5
def mmmm_node_rmmmmppppStage0CutBox8 : Box := [((mkRat (476967) 1000000), (mkRat (42801) 62500)), ((mkRat (53603) 125000), (mkRat (456387) 500000)), ((mkRat (20287) 200000), (mkRat (197657) 1000000)), ((mkRat (67517) 500000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (175601) 1000000), (mkRat (231131) 500000)), ((mkRat (38771) 100000), (mkRat (312171) 500000)), ((mkRat (56711) 62500), 1), ((mkRat (451889) 500000), 1), ((mkRat (6069) 8000), (mkRat (112063) 125000)), ((mkRat (144819) 250000), (mkRat (49939) 62500)), ((mkRat (445671) 1000000), (mkRat (321761) 500000)), ((mkRat (312937) 500000), (mkRat (805443) 1000000))]
theorem mmmm_node_rmmmmppppStage0Cut8_checked : fastRefineBox (mmmm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmppppStage0CutBox7 mmmm_node_rmmmmppppStage0CutData8 = some mmmm_node_rmmmmppppStage0CutBox8 := by
  decide +kernel

def mmmm_node_rmmmmppppStage0CutData9 : List Cut := (mmmm_node_rmmmmppppStage0.coordinate.updates.drop 40).take 5
def mmmm_node_rmmmmppppStage0CutBox9 : Box := [((mkRat (476967) 1000000), (mkRat (42801) 62500)), ((mkRat (53603) 125000), (mkRat (456387) 500000)), ((mkRat (20287) 200000), (mkRat (197657) 1000000)), ((mkRat (67517) 500000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (175601) 1000000), (mkRat (457629) 1000000)), ((mkRat (99093) 250000), (mkRat (312171) 500000)), ((mkRat (56711) 62500), 1), ((mkRat (451889) 500000), 1), ((mkRat (6069) 8000), (mkRat (112063) 125000)), ((mkRat (144819) 250000), (mkRat (793049) 1000000)), ((mkRat (224103) 500000), (mkRat (321761) 500000)), ((mkRat (312937) 500000), (mkRat (198803) 250000))]
theorem mmmm_node_rmmmmppppStage0Cut9_checked : fastRefineBox (mmmm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmppppStage0CutBox8 mmmm_node_rmmmmppppStage0CutData9 = some mmmm_node_rmmmmppppStage0CutBox9 := by
  decide +kernel

def mmmm_node_rmmmmppppStage0CutData10 : List Cut := (mmmm_node_rmmmmppppStage0.coordinate.updates.drop 45).take 5
def mmmm_node_rmmmmppppStage0CutBox10 : Box := [((mkRat (476967) 1000000), (mkRat (42801) 62500)), ((mkRat (53603) 125000), (mkRat (456387) 500000)), ((mkRat (20287) 200000), (mkRat (197657) 1000000)), ((mkRat (67517) 500000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (175601) 1000000), (mkRat (457629) 1000000)), ((mkRat (99093) 250000), (mkRat (76613) 125000)), ((mkRat (56711) 62500), 1), ((mkRat (451889) 500000), 1), ((mkRat (772221) 1000000), (mkRat (112063) 125000)), ((mkRat (144819) 250000), (mkRat (793049) 1000000)), ((mkRat (224103) 500000), (mkRat (321761) 500000)), ((mkRat (157963) 250000), (mkRat (198803) 250000))]
theorem mmmm_node_rmmmmppppStage0Cut10_checked : fastRefineBox (mmmm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmppppStage0CutBox9 mmmm_node_rmmmmppppStage0CutData10 = some mmmm_node_rmmmmppppStage0CutBox10 := by
  decide +kernel

def mmmm_node_rmmmmppppStage0CutData11 : List Cut := (mmmm_node_rmmmmppppStage0.coordinate.updates.drop 50).take 5
def mmmm_node_rmmmmppppStage0CutBox11 : Box := [((mkRat (476967) 1000000), (mkRat (42801) 62500)), ((mkRat (29407) 62500), (mkRat (453479) 500000)), ((mkRat (101887) 1000000), (mkRat (12309) 62500)), ((mkRat (67901) 500000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (175601) 1000000), (mkRat (457629) 1000000)), ((mkRat (99093) 250000), (mkRat (76613) 125000)), ((mkRat (56711) 62500), 1), ((mkRat (451889) 500000), 1), ((mkRat (772221) 1000000), (mkRat (112063) 125000)), ((mkRat (144819) 250000), (mkRat (793049) 1000000)), ((mkRat (224103) 500000), (mkRat (321761) 500000)), ((mkRat (157963) 250000), (mkRat (198803) 250000))]
theorem mmmm_node_rmmmmppppStage0Cut11_checked : fastRefineBox (mmmm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmppppStage0CutBox10 mmmm_node_rmmmmppppStage0CutData11 = some mmmm_node_rmmmmppppStage0CutBox11 := by
  decide +kernel

def mmmm_node_rmmmmppppStage0CutData12 : List Cut := (mmmm_node_rmmmmppppStage0.coordinate.updates.drop 55).take 5
def mmmm_node_rmmmmppppStage0CutBox12 : Box := [((mkRat (476967) 1000000), (mkRat (42801) 62500)), ((mkRat (29407) 62500), (mkRat (453479) 500000)), ((mkRat (101887) 1000000), (mkRat (12309) 62500)), ((mkRat (67901) 500000), (mkRat (227269) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (883) 5000), (mkRat (457629) 1000000)), ((mkRat (99093) 250000), (mkRat (76613) 125000)), ((mkRat (908533) 1000000), 1), ((mkRat (904943) 1000000), 1), ((mkRat (772221) 1000000), (mkRat (17929) 20000)), ((mkRat (144819) 250000), (mkRat (793049) 1000000)), ((mkRat (224103) 500000), (mkRat (321761) 500000)), ((mkRat (157963) 250000), (mkRat (198803) 250000))]
theorem mmmm_node_rmmmmppppStage0Cut12_checked : fastRefineBox (mmmm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmppppStage0CutBox11 mmmm_node_rmmmmppppStage0CutData12 = some mmmm_node_rmmmmppppStage0CutBox12 := by
  decide +kernel

def mmmm_node_rmmmmppppStage0CutData13 : List Cut := (mmmm_node_rmmmmppppStage0.coordinate.updates.drop 60).take 5
def mmmm_node_rmmmmppppStage0CutBox13 : Box := [((mkRat (4771) 10000), (mkRat (684431) 1000000)), ((mkRat (29407) 62500), (mkRat (453479) 500000)), ((mkRat (101887) 1000000), (mkRat (12309) 62500)), ((mkRat (67901) 500000), (mkRat (227269) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (883) 5000), (mkRat (457629) 1000000)), ((mkRat (99093) 250000), (mkRat (76613) 125000)), ((mkRat (908533) 1000000), 1), ((mkRat (904943) 1000000), 1), ((mkRat (772221) 1000000), (mkRat (17929) 20000)), ((mkRat (116031) 200000), (mkRat (793049) 1000000)), ((mkRat (224229) 500000), (mkRat (643343) 1000000)), ((mkRat (157963) 250000), (mkRat (198803) 250000))]
theorem mmmm_node_rmmmmppppStage0Cut13_checked : fastRefineBox (mmmm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmppppStage0CutBox12 mmmm_node_rmmmmppppStage0CutData13 = some mmmm_node_rmmmmppppStage0CutBox13 := by
  decide +kernel

def mmmm_node_rmmmmppppStage0CutData14 : List Cut := (mmmm_node_rmmmmppppStage0.coordinate.updates.drop 65).take 5
def mmmm_node_rmmmmppppStage0CutBox14 : Box := [((mkRat (4771) 10000), (mkRat (684431) 1000000)), ((mkRat (29407) 62500), (mkRat (453479) 500000)), ((mkRat (101887) 1000000), (mkRat (12309) 62500)), ((mkRat (67901) 500000), (mkRat (227269) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (883) 5000), (mkRat (454787) 1000000)), ((mkRat (398391) 1000000), (mkRat (76613) 125000)), ((mkRat (908533) 1000000), 1), ((mkRat (904943) 1000000), 1), ((mkRat (386393) 500000), (mkRat (17929) 20000)), ((mkRat (116031) 200000), (mkRat (792457) 1000000)), ((mkRat (224229) 500000), (mkRat (643343) 1000000)), ((mkRat (157963) 250000), (mkRat (792671) 1000000))]
theorem mmmm_node_rmmmmppppStage0Cut14_checked : fastRefineBox (mmmm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmppppStage0CutBox13 mmmm_node_rmmmmppppStage0CutData14 = some mmmm_node_rmmmmppppStage0CutBox14 := by
  decide +kernel

def mmmm_node_rmmmmppppStage0CutData15 : List Cut := (mmmm_node_rmmmmppppStage0.coordinate.updates.drop 70).take 2
def mmmm_node_rmmmmppppStage0CutBox15 : Box := [((mkRat (4771) 10000), (mkRat (684431) 1000000)), ((mkRat (29407) 62500), (mkRat (453479) 500000)), ((mkRat (101887) 1000000), (mkRat (12309) 62500)), ((mkRat (67901) 500000), (mkRat (227269) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (883) 5000), (mkRat (454787) 1000000)), ((mkRat (398391) 1000000), (mkRat (12227) 20000)), ((mkRat (908533) 1000000), 1), ((mkRat (904943) 1000000), 1), ((mkRat (386393) 500000), (mkRat (17929) 20000)), ((mkRat (116031) 200000), (mkRat (792457) 1000000)), ((mkRat (224229) 500000), (mkRat (643343) 1000000)), ((mkRat (158099) 250000), (mkRat (792671) 1000000))]
theorem mmmm_node_rmmmmppppStage0Cut15_checked : fastRefineBox (mmmm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmppppStage0CutBox14 mmmm_node_rmmmmppppStage0CutData15 = some mmmm_node_rmmmmppppStage0CutBox15 := by
  decide +kernel

theorem mmmm_node_rmmmmppppStage0Cuts_checked :
    fastRefineBox (mmmm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0.coordinate.updates = some mmmm_node_rmmmmppppStage0.coordinate.final := by
  let chunks := (mmmm_node_rmmmmppppStage0CutData1 ++ (mmmm_node_rmmmmppppStage0CutData2 ++ (mmmm_node_rmmmmppppStage0CutData3 ++ (mmmm_node_rmmmmppppStage0CutData4 ++ (mmmm_node_rmmmmppppStage0CutData5 ++ (mmmm_node_rmmmmppppStage0CutData6 ++ (mmmm_node_rmmmmppppStage0CutData7 ++ (mmmm_node_rmmmmppppStage0CutData8 ++ (mmmm_node_rmmmmppppStage0CutData9 ++ (mmmm_node_rmmmmppppStage0CutData10 ++ (mmmm_node_rmmmmppppStage0CutData11 ++ (mmmm_node_rmmmmppppStage0CutData12 ++ (mmmm_node_rmmmmppppStage0CutData13 ++ (mmmm_node_rmmmmppppStage0CutData14 ++ (mmmm_node_rmmmmppppStage0CutData15)))))))))))))))
  have hUpdates : chunks = mmmm_node_rmmmmppppStage0.coordinate.updates := by rfl
  have hFinal : mmmm_node_rmmmmppppStage0CutBox15 = mmmm_node_rmmmmppppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmmm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmppppStage0Input updates = some mmmm_node_rmmmmppppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmmm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmppppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmmm_node_rmmmmppppStage0Cut1_checked (fastRefineBox_compose mmmm_node_rmmmmppppStage0Cut2_checked (fastRefineBox_compose mmmm_node_rmmmmppppStage0Cut3_checked (fastRefineBox_compose mmmm_node_rmmmmppppStage0Cut4_checked (fastRefineBox_compose mmmm_node_rmmmmppppStage0Cut5_checked (fastRefineBox_compose mmmm_node_rmmmmppppStage0Cut6_checked (fastRefineBox_compose mmmm_node_rmmmmppppStage0Cut7_checked (fastRefineBox_compose mmmm_node_rmmmmppppStage0Cut8_checked (fastRefineBox_compose mmmm_node_rmmmmppppStage0Cut9_checked (fastRefineBox_compose mmmm_node_rmmmmppppStage0Cut10_checked (fastRefineBox_compose mmmm_node_rmmmmppppStage0Cut11_checked (fastRefineBox_compose mmmm_node_rmmmmppppStage0Cut12_checked (fastRefineBox_compose mmmm_node_rmmmmppppStage0Cut13_checked (fastRefineBox_compose mmmm_node_rmmmmppppStage0Cut14_checked (mmmm_node_rmmmmppppStage0Cut15_checked))))))))))))))))

theorem mmmm_node_rmmmmppppStage0Coordinate_checked :
    mmmm_node_rmmmmppppStage0.coordinate.check .mmmm mmmm_node_rmmmmppppStage0Input mmmm_node_rmmmmppppStage0Facts4 mmmm_node_rmmmmppppStage0Records = true := by
  exact CoordinateStage.check_of_parts mmmm_node_rmmmmppppStage0Factors_checked mmmm_node_rmmmmppppStage0Cuts_checked

theorem mmmm_node_rmmmmppppStage0_checked : mmmm_node_rmmmmppppStage0.check .mmmm mmmm_node_rmmmmppppStage0Input (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))))) = true := by
  exact Stage.check_of_parts mmmm_node_rmmmmppppStage0Signs_checked mmmm_node_rmmmmppppStage0Area_checked (mmmm_node_rmmmmppppStage0Records_eq ▸ mmmm_node_rmmmmppppStage0Coordinate_checked)

def mmmm_node_rmmmmppppEndInput : Box := [((mkRat (4771) 10000), (mkRat (684431) 1000000)), ((mkRat (29407) 62500), (mkRat (453479) 500000)), ((mkRat (101887) 1000000), (mkRat (12309) 62500)), ((mkRat (67901) 500000), (mkRat (227269) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (883) 5000), (mkRat (454787) 1000000)), ((mkRat (398391) 1000000), (mkRat (12227) 20000)), ((mkRat (908533) 1000000), 1), ((mkRat (904943) 1000000), 1), ((mkRat (386393) 500000), (mkRat (17929) 20000)), ((mkRat (116031) 200000), (mkRat (792457) 1000000)), ((mkRat (224229) 500000), (mkRat (643343) 1000000)), ((mkRat (158099) 250000), (mkRat (792671) 1000000))]

def mmmm_node_rmmmmppppEndFacts0 : List SFact := (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))))))

def mmmm_node_rmmmmppppEndSignData1 : List SignStep := (mmmm_node_rmmmmppppEnd.signs.drop 0).take 8
def mmmm_node_rmmmmppppEndFacts1 : List SFact := mmmm_node_rmmmmppppEndSignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmppppEndFacts0
theorem mmmm_node_rmmmmppppEndSigns1_checked :
    replaySigns .mmmm mmmm_node_rmmmmppppEndInput mmmm_node_rmmmmppppEndFacts0 mmmm_node_rmmmmppppEndSignData1 = some mmmm_node_rmmmmppppEndFacts1 := by
  decide +kernel

def mmmm_node_rmmmmppppEndSignData2 : List SignStep := (mmmm_node_rmmmmppppEnd.signs.drop 8).take 8
def mmmm_node_rmmmmppppEndFacts2 : List SFact := mmmm_node_rmmmmppppEndSignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmppppEndFacts1
theorem mmmm_node_rmmmmppppEndSigns2_checked :
    replaySigns .mmmm mmmm_node_rmmmmppppEndInput mmmm_node_rmmmmppppEndFacts1 mmmm_node_rmmmmppppEndSignData2 = some mmmm_node_rmmmmppppEndFacts2 := by
  decide +kernel

def mmmm_node_rmmmmppppEndSignData3 : List SignStep := (mmmm_node_rmmmmppppEnd.signs.drop 16).take 8
def mmmm_node_rmmmmppppEndFacts3 : List SFact := mmmm_node_rmmmmppppEndSignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmppppEndFacts2
theorem mmmm_node_rmmmmppppEndSigns3_checked :
    replaySigns .mmmm mmmm_node_rmmmmppppEndInput mmmm_node_rmmmmppppEndFacts2 mmmm_node_rmmmmppppEndSignData3 = some mmmm_node_rmmmmppppEndFacts3 := by
  decide +kernel

def mmmm_node_rmmmmppppEndSignData4 : List SignStep := (mmmm_node_rmmmmppppEnd.signs.drop 24).take 6
def mmmm_node_rmmmmppppEndFacts4 : List SFact := mmmm_node_rmmmmppppEndSignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmppppEndFacts3
theorem mmmm_node_rmmmmppppEndSigns4_checked :
    replaySigns .mmmm mmmm_node_rmmmmppppEndInput mmmm_node_rmmmmppppEndFacts3 mmmm_node_rmmmmppppEndSignData4 = some mmmm_node_rmmmmppppEndFacts4 := by
  decide +kernel

theorem mmmm_node_rmmmmppppEndSigns_checked :
    replaySigns .mmmm mmmm_node_rmmmmppppEndInput mmmm_node_rmmmmppppEndFacts0 mmmm_node_rmmmmppppEnd.signs = some mmmm_node_rmmmmppppEndFacts4 := by
  change replaySigns .mmmm mmmm_node_rmmmmppppEndInput mmmm_node_rmmmmppppEndFacts0 (mmmm_node_rmmmmppppEndSignData1 ++ (mmmm_node_rmmmmppppEndSignData2 ++ (mmmm_node_rmmmmppppEndSignData3 ++ (mmmm_node_rmmmmppppEndSignData4)))) = some mmmm_node_rmmmmppppEndFacts4
  simp only [replaySigns_append, mmmm_node_rmmmmppppEndSigns1_checked, mmmm_node_rmmmmppppEndSigns2_checked, mmmm_node_rmmmmppppEndSigns3_checked, mmmm_node_rmmmmppppEndSigns4_checked, Option.bind_some]

theorem mmmm_node_rmmmmppppEndSeeds0_checked :
    (listSlice mmmm_node_rmmmmppppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmppppEndInput mmmm_node_rmmmmppppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppppEndSeeds1_checked :
    (listSlice mmmm_node_rmmmmppppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmppppEndInput mmmm_node_rmmmmppppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppppEndSeeds2_checked :
    (listSlice mmmm_node_rmmmmppppEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmppppEndInput mmmm_node_rmmmmppppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppppEndSeeds3_checked :
    (listSlice mmmm_node_rmmmmppppEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmppppEndInput mmmm_node_rmmmmppppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppppEndSeeds4_checked :
    (listSlice mmmm_node_rmmmmppppEnd.area.seeds (32,7)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmppppEndInput mmmm_node_rmmmmppppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppppEndSeeds_checked : mmmm_node_rmmmmppppEnd.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmppppEndInput mmmm_node_rmmmmppppEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmppppEndSeeds0_checked, mmmm_node_rmmmmppppEndSeeds1_checked, mmmm_node_rmmmmppppEndSeeds2_checked, mmmm_node_rmmmmppppEndSeeds3_checked, mmmm_node_rmmmmppppEndSeeds4_checked]

def mmmm_node_rmmmmppppEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (4771) 10000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (4334610943) 10000000000))⟩,
    ⟨19, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (59702545879) 62500000000))⟩,
    ⟨36, true, ((mkRat (19301464317) 62500000000))⟩,
    ⟨37, true, ((mkRat (707999) 1000000))⟩,
    ⟨38, true, ((mkRat (504505689) 1250000000))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨149, true, ((mkRat (58459923021) 500000000000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (155549948939) 1000000000000))⟩,
    ⟨17, false, ((mkRat (684431) 1000000))⟩,
    ⟨34, false, ((mkRat (493081770813) 500000000000))⟩,
    ⟨38, false, ((mkRat (356860076409) 500000000000))⟩,
    ⟨39, false, ((mkRat (373489479877) 500000000000))⟩,
    ⟨47, false, ((mkRat (438553465357) 500000000000))⟩,
    ⟨48, false, ((mkRat (81766379069) 100000000000))⟩,
    ⟨79, false, ((mkRat (193421036053) 500000000000))⟩,
    ⟨134, false, ((mkRat (608174283297) 1000000000000))⟩,
    ⟨138, false, ((mkRat (13034333877) 20000000000))⟩,
    ⟨139, false, ((mkRat (556961657059) 1000000000000))⟩,
    ⟨147, false, ((mkRat (232399032457) 500000000000))⟩,
    ⟨148, false, ((mkRat (45475862989) 100000000000))⟩,
    ⟨348, false, ((mkRat (50378961171) 100000000000))⟩,
    ⟨379, false, ((mkRat (247673520123) 500000000000))⟩,
    ⟨368, false, ((mkRat (465717) 1000000))⟩,
    ⟨369, false, ((mkRat (185481) 500000))⟩,
    ⟨479, false, ((mkRat (254879) 1000000))⟩,
    ⟨18, true, ((mkRat (186907) 500000))⟩,
    ⟨16, true, ((mkRat (126251) 1000000))⟩,
    ⟨49, true, ((mkRat (304451) 1000000))⟩,
    ⟨348, true, ((mkRat (287159) 1000000))⟩,
    ⟨479, true, ((mkRat (454) 3125))⟩,
    ⟨178, true, ((mkRat (25313) 200000))⟩,
    ⟨478, true, ((mkRat (39393) 250000))⟩,
    ⟨89, true, ((mkRat (54593) 250000))⟩,
    ⟨149, true, ((mkRat (44493) 250000))⟩,
    ⟨189, true, ((mkRat (29893) 250000))⟩,
    ⟨147, true, ((mkRat (95101) 250000))⟩,
    ⟨39, true, ((mkRat (12227) 20000))⟩,
    ⟨149, false, ((mkRat (66753) 250000))⟩,
    ⟨148, true, ((mkRat (30847) 100000))⟩,
    ⟨46, true, ((mkRat (12419) 100000))⟩,
    ⟨189, true, ((mkRat (127377) 1000000))⟩,
    ⟨68, true, ((mkRat (210657) 1000000))⟩,
    ⟨167, true, ((mkRat (120823) 1000000))⟩,
    ⟨17, true, ((mkRat (18021) 40000))⟩,
    ⟨469, true, ((mkRat (30577) 250000))⟩,
    ⟨389, true, ((mkRat (221641) 1000000))⟩,
    ⟨189, true, ((mkRat (142577) 1000000))⟩,
    ⟨79, true, ((mkRat (82683) 250000))⟩,
    ⟨148, true, ((mkRat (388797) 1000000))⟩,
    ⟨478, true, ((mkRat (42103) 250000))⟩,
    ⟨89, true, ((mkRat (33079) 100000))⟩,
    ⟨18, false, ((mkRat (584417) 1000000))⟩,
    ⟨49, true, ((mkRat (169749) 500000))⟩,
    ⟨47, true, ((mkRat (81551) 100000))⟩,
    ⟨49, false, ((mkRat (196937) 500000))⟩,
    ⟨679, true, ((mkRat (13083) 100000))⟩,
    ⟨79, false, ((mkRat (374553) 1000000))⟩,
    ⟨479, true, ((mkRat (4067) 25000))⟩,
    ⟨679, false, ((mkRat (64803) 500000))⟩]
theorem mmmm_node_rmmmmppppEndRecords_eq : mmmm_node_rmmmmppppEndRecords = mmmm_node_rmmmmppppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rmmmmppppEndArea0_checked :
    mmmm_node_rmmmmppppEnd.area.checkSlice .mmmm mmmm_node_rmmmmppppEndInput mmmm_node_rmmmmppppEndFacts4 mmmm_node_rmmmmppppEndRecords (0,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppppEndArea1_checked :
    mmmm_node_rmmmmppppEnd.area.checkSlice .mmmm mmmm_node_rmmmmppppEndInput mmmm_node_rmmmmppppEndFacts4 mmmm_node_rmmmmppppEndRecords (12,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppppEndArea2_checked :
    mmmm_node_rmmmmppppEnd.area.checkSlice .mmmm mmmm_node_rmmmmppppEndInput mmmm_node_rmmmmppppEndFacts4 mmmm_node_rmmmmppppEndRecords (24,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppppEndArea3_checked :
    mmmm_node_rmmmmppppEnd.area.checkSlice .mmmm mmmm_node_rmmmmppppEndInput mmmm_node_rmmmmppppEndFacts4 mmmm_node_rmmmmppppEndRecords (36,1) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppppEndArea_checked :
    mmmm_node_rmmmmppppEnd.area.check .mmmm mmmm_node_rmmmmppppEndInput mmmm_node_rmmmmppppEndFacts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rmmmmppppEndRecords [(0, 12), (12, 12), (24, 12), (36, 1)] mmmm_node_rmmmmppppEndRecords_eq (by decide +kernel) mmmm_node_rmmmmppppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmppppEndArea0_checked, mmmm_node_rmmmmppppEndArea1_checked, mmmm_node_rmmmmppppEndArea2_checked, mmmm_node_rmmmmppppEndArea3_checked]

theorem mmmm_node_rmmmmppppEnd_checked : mmmm_node_rmmmmppppEnd.check .mmmm mmmm_node_rmmmmppppEndInput (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))))) = true := by
  apply AreaLeaf.check_of_parts mmmm_node_rmmmmppppEndSigns_checked mmmm_node_rmmmmppppEndArea_checked
  rw [← mmmm_node_rmmmmppppEndRecords_eq]
  decide +kernel

def mmmm_node_rmmmmpppp : Branch :=
  .refine mmmm_node_rmmmmppppStage0 (.area mmmm_node_rmmmmppppEnd)

theorem mmmm_node_rmmmmpppp_checked : mmmm_node_rmmmmpppp.check .mmmm [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (58391) 500000), (mkRat (104379) 200000)), ((mkRat (234511) 1000000), (mkRat (847419) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (11699) 15625), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (205959) 250000)), ((mkRat (384643) 1000000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (12817) 15625))] (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))))) = true := by
  change mmmm_node_rmmmmppppStage0.check .mmmm mmmm_node_rmmmmppppStage0Input (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))))) && (mmmm_node_rmmmmppppEnd.check .mmmm mmmm_node_rmmmmppppEndInput (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))))))) = true
  rw [mmmm_node_rmmmmppppStage0_checked, mmmm_node_rmmmmppppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
