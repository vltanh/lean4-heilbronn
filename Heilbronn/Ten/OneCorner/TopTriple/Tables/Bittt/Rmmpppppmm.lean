module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmpppppmm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmpppppmmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (-26492652543) 62500000000)),
    .box (0, 3, 6) true ((mkRat (-2545550687) 20000000000)),
    .box (0, 3, 9) true ((mkRat (-79823277137) 200000000000)),
    .box (0, 4, 6) false ((mkRat (-146314681) 3125000000)),
    .box (0, 4, 9) false ((mkRat (-2576580417) 12500000000)),
    .box (0, 5, 7) false ((mkRat (-60635991693) 250000000000)),
    .box (0, 5, 8) false ((mkRat (-19033781787) 200000000000)),
    .box (0, 5, 9) false ((mkRat (-25064547597) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-170025728377) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-125460893) 50000000000)),
    .box (1, 5, 6) true ((mkRat (2119922313) 31250000000)),
    .box (1, 5, 7) true ((mkRat (5008487247) 250000000000)),
    .box (1, 5, 8) true ((mkRat (-11636144367) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (580783203) 50000000000)),
    .box (1, 6, 7) true ((mkRat (24086589847) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-11120345103) 250000000000)),
    .box (1, 6, 9) true ((mkRat (8770971213) 100000000000)),
    .box (2, 4, 5) true ((mkRat (-2542291423) 20000000000)),
    .box (2, 4, 9) false ((mkRat (69415367543) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-64745826053) 200000000000)),
    .box (2, 5, 8) false ((mkRat (-61567764149) 250000000000)),
    .box (2, 5, 9) false ((mkRat (-177470504211) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-36987246289) 125000000000)),
    .box (3, 5, 8) false ((mkRat (-230901111489) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (-20766504759) 250000000000)),
    .box (3, 6, 8) false ((mkRat (19620278083) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-21454978561) 125000000000)),
    .box (4, 5, 9) true ((mkRat (-10072672509) 125000000000)),
    .box (4, 6, 7) true ((mkRat (-673648701) 125000000000)),
    .box (4, 6, 9) true ((mkRat (8463820113) 100000000000)),
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(1, 5, 6), [], 2, ((2, 5, 6), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(4, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .capacity ⟨(0, 4, 8), [6], 9, ((0, 8, 9), false)⟩ false ((mkRat (166171053) 250000000)),
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (61439516673) 250000000000)),
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (10509409) 15625000)),
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 6, 9), false),
    .plucker ⟨6, 0, 1, 2, 9⟩ ((2, 6, 9), false),
    .plucker ⟨7, 0, 3, 5, 9⟩ ((0, 7, 9), true),
    .plucker ⟨7, 0, 5, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨7, 2, 3, 5, 9⟩ ((2, 7, 9), true),
    .plucker ⟨8, 0, 1, 5, 9⟩ ((5, 8, 9), false),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), false)],
    ⟨[(.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 8) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (11270363267) 12500000000))),
    (.floor (0, 3, 5) true, ((mkRat (26492652543) 62500000000))),
    (.floor (0, 3, 7) true, ((mkRat (288839) 1000000))),
    (.floor (0, 3, 9) true, ((mkRat (79823277137) 200000000000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 5, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (4953) 12500))),
    (.cap (0, 1, 5) false .box, ((mkRat (11337) 62500))),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 1, 8) false .box, ((mkRat (218649) 250000))),
    (.cap (0, 2, 4) true .box, ((mkRat (909019) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (485731103) 500000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (340928701) 500000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (94694719583) 125000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (469836421173) 500000000000))),
    (.cap (0, 4, 5) true .box, ((mkRat (226185561) 1250000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (8501491) 10000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (166171053) 250000000))),
    (.cap (0, 5, 7) false .box, ((mkRat (6414197) 10000000))),
    (.cap (0, 5, 8) false .box, ((mkRat (13367471013) 25000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (6832243281) 10000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (6685021411) 12500000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (205583821463) 250000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (1852720853) 3125000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (10509409) 15625000))),
    (.cap (3, 5, 8) false .box, ((mkRat (192062463721) 250000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (93802337) 200000000)))], #[⟨.relation (.fan (0, 3, 8) 9), [32, 9, 17], ⟨areaIndex (0, 3, 8), true, ((mkRat (146279) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [55, 32, 17], ⟨areaIndex (0, 3, 9), false, ((mkRat (753673) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 6), [66, 27, 37], ⟨areaIndex (3, 6, 8), false, ((mkRat (2329) 4000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [66, 32, 41], ⟨areaIndex (3, 5, 9), false, ((mkRat (2329) 4000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [67, 35, 40], ⟨areaIndex (4, 5, 9), false, ((mkRat (70753) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [6, 4, 69, 47, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (65419) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 6, 8, 9⟩), [4, 15, 2, 17, 50], ⟨areaIndex (0, 6, 9), true, ((mkRat (103463) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 6, 24, 5, 54], ⟨areaIndex (2, 3, 4), true, ((mkRat (144937) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [25, 0, 21, 6, 58], ⟨areaIndex (1, 3, 4), true, ((mkRat (121631) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [25, 0, 21, 6, 62], ⟨areaIndex (0, 4, 8), true, ((mkRat (302341) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 8⟩), [29, 1, 19, 13, 53], ⟨areaIndex (1, 5, 8), true, ((mkRat (132709) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 9⟩), [27, 14, 7, 38, 71], ⟨areaIndex (0, 5, 6), true, ((mkRat (28067) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [29, 36, 27, 39, 65], ⟨areaIndex (5, 6, 8), true, ((mkRat (26907) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [34, 3, 21, 16, 58], ⟨areaIndex (1, 7, 8), true, ((mkRat (68069) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [81, 17, 3, 45, 61], ⟨areaIndex (1, 8, 9), true, ((mkRat (112997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 7⟩), [31, 15, 68, 42, 70], ⟨areaIndex (0, 7, 8), true, ((mkRat (295227) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 5⟩), [25, 78, 29, 21, 63], ⟨areaIndex (4, 5, 8), true, ((mkRat (123511) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 5, 6, 9⟩), [32, 80, 29, 44, 70], ⟨areaIndex (5, 8, 9), true, ((mkRat (132337) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 5, 7⟩), [26, 40, 30, 35, 72], ⟨areaIndex (3, 7, 9), true, ((mkRat (61121) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [27, 83, 36, 68, 28, 15, 60], ⟨areaIndex (3, 6, 7), true, ((mkRat (50411) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 20, 75, 1, 6, 18, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (58293) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [24, 1, 12, 88, 8, 20, 52], ⟨areaIndex (1, 5, 7), true, ((mkRat (137647) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 0 1 8 9), [82, 10, 17, 20, 4, 84, 50], ⟨areaIndex (4, 5, 9), true, ((mkRat (119911) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 1 6 8), [2, 39, 15, 89, 3, 36, 59], ⟨areaIndex (1, 6, 8), true, ((mkRat (120969) 500000))⟩⟩,
    ⟨.relation (.six 5 7 0 1 6 9), [2, 40, 74, 89, 4, 36, 59], ⟨areaIndex (1, 6, 9), true, ((mkRat (163279) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 4 6 8), [11, 39, 15, 33, 77, 36, 59], ⟨areaIndex (4, 6, 8), true, ((mkRat (124741) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 4 6 9), [11, 40, 74, 33, 73, 36, 59], ⟨areaIndex (4, 6, 9), true, ((mkRat (105913) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [6, 42, 24, 15, 8, 93, 57], ⟨areaIndex (3, 6, 8), true, ((mkRat (73759) 200000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [6, 43, 24, 74, 8, 94, 57], ⟨areaIndex (3, 6, 9), true, ((mkRat (168569) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 5), [6, 40, 10, 86, 7, 35, 64], ⟨areaIndex (0, 7, 9), true, ((mkRat (2271) 10000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [22, 1, 79], ⟨areaIndex (0, 1, 6), true, ((mkRat (74567) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [91, 50, 15], ⟨areaIndex (0, 1, 6), false, ((mkRat (269829) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [24, 6, 57], ⟨areaIndex (0, 3, 7), true, ((mkRat (330479) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [79, 74, 38], ⟨areaIndex (0, 5, 9), true, ((mkRat (308731) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [26, 86, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (154121) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [27, 87, 36], ⟨areaIndex (3, 5, 7), true, ((mkRat (96911) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [35, 90, 40], ⟨areaIndex (4, 5, 7), true, ((mkRat (305911) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 7, 8, 9)), [45, 40, 85], ⟨areaIndex (5, 7, 8), true, ((mkRat (318337) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 9, 8, 4, 1) true)) ⟨areaIndex (0, 1, 9), areaIndex (0, 1, 4), areaIndex (0, 4, 9), (mkRat (1023) 1000)⟩, [4, 47], ⟨areaIndex (0, 4, 9), true, ((mkRat (53149) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 9, true⟩, [99, 22, 79, 1, 4, 92], ⟨areaIndex (1, 5, 9), true, ((mkRat (18467) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 0, 9, false⟩, [50, 91, 15, 98, 4, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (13189) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [55, 32, 17, 9, 0, 76, 21], ⟨areaIndex (1, 4, 9), true, ((mkRat (3157) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 5, false⟩, [57, 35, 97, 106, 56, 59], ⟨areaIndex (0, 5, 9), false, ((mkRat (56031) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 7, true⟩, [57, 35, 97, 106, 57], ⟨areaIndex (0, 7, 9), false, ((mkRat (165979) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 5, false⟩, [57, 35, 97, 106, 7, 64, 65], ⟨areaIndex (3, 5, 9), false, ((mkRat (531357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 4, 5, false⟩, [57, 35, 97, 106, 10, 104], ⟨areaIndex (4, 5, 9), true, ((mkRat (163171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 1, 4, true⟩, [110, 38, 108, 79, 0, 20, 109], ⟨areaIndex (1, 4, 6), true, ((mkRat (5597) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 1, 9, true⟩, [110, 38, 108, 79, 4, 107], ⟨areaIndex (1, 6, 9), true, ((mkRat (89381) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 3, 7, false⟩, [110, 38, 108, 79, 100, 103, 86], ⟨areaIndex (3, 6, 7), true, ((mkRat (113959) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 5, 8, true⟩, [65, 36, 116, 27, 29, 105], ⟨areaIndex (5, 6, 8), true, ((mkRat (69987) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 3, 8, true⟩, [66, 117, 95, 27, 66], ⟨areaIndex (3, 6, 8), false, ((mkRat (133819) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 5, true⟩, [112, 38, 96, 27, 7, 101], ⟨areaIndex (0, 5, 6), true, ((mkRat (4007) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 5, 8, true⟩, [112, 38, 96, 27, 29, 85], ⟨areaIndex (5, 6, 8), true, ((mkRat (36157) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [118, 44, 32, 96, 76, 114, 21], ⟨areaIndex (1, 4, 9), true, ((mkRat (127259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 5, 8, true⟩, [118, 44, 32, 96, 29, 120], ⟨areaIndex (5, 8, 9), true, ((mkRat (29141) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 1, false⟩, [67, 40, 35, 113, 47, 48, 49], ⟨areaIndex (0, 1, 9), false, ((mkRat (17949) 25000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 4, false⟩, [67, 40, 35, 113, 10, 57], ⟨areaIndex (0, 4, 9), false, ((mkRat (247279) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 5, false⟩, [67, 40, 35, 113, 56, 59], ⟨areaIndex (0, 5, 9), false, ((mkRat (422927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 5, false⟩, [67, 40, 35, 113, 64, 65], ⟨areaIndex (3, 5, 9), false, ((mkRat (523423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 7, false⟩, [67, 40, 35, 113, 102, 103], ⟨areaIndex (3, 7, 9), true, ((mkRat (68993) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [22, 1, 119], ⟨areaIndex (0, 1, 6), true, ((mkRat (19639) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [123, 115, 108], ⟨areaIndex (0, 1, 6), false, ((mkRat (216843) 500000))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [119, 108, 38], ⟨areaIndex (0, 5, 9), true, ((mkRat (20421) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [26, 127, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (161993) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 6), [66, 27, 120], ⟨areaIndex (3, 6, 8), false, ((mkRat (265311) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 6, 8, 9⟩), [4, 15, 128, 17, 50], ⟨areaIndex (0, 6, 9), true, ((mkRat (107209) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 9⟩), [22, 4, 115, 1, 129], ⟨areaIndex (1, 5, 9), true, ((mkRat (37431) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [26, 0, 121, 6, 124], ⟨areaIndex (1, 3, 4), true, ((mkRat (284471) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 9⟩), [27, 130, 7, 38, 126], ⟨areaIndex (0, 5, 6), true, ((mkRat (133367) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 8, 9⟩), [29, 38, 27, 122, 126], ⟨areaIndex (5, 6, 8), true, ((mkRat (29839) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 5, 6, 9⟩), [32, 137, 29, 44, 132], ⟨areaIndex (5, 8, 9), true, ((mkRat (147783) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 5, 6⟩), [134, 133, 4, 38, 125], ⟨areaIndex (1, 6, 9), true, ((mkRat (4001) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 5, 7⟩), [35, 130, 106, 40, 111], ⟨areaIndex (4, 5, 9), true, ((mkRat (210657) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 5, 7⟩), [35, 130, 106, 40, 72], ⟨areaIndex (0, 7, 9), true, ((mkRat (247089) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 7⟩), [35, 133, 106, 43, 111], ⟨areaIndex (4, 6, 9), true, ((mkRat (29831) 200000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 5 9), [1, 44, 134, 15, 4, 137, 125], ⟨areaIndex (1, 6, 8), true, ((mkRat (12257) 40000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [6, 43, 131, 133, 100, 142, 57], ⟨areaIndex (3, 6, 9), true, ((mkRat (197469) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 9)), [121, 124, 4], ⟨areaIndex (0, 1, 4), true, ((mkRat (326701) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [22, 1, 136], ⟨areaIndex (0, 1, 6), true, ((mkRat (319367) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [139, 123, 133], ⟨areaIndex (0, 1, 6), false, ((mkRat (410701) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [26, 6, 124], ⟨areaIndex (0, 3, 9), true, ((mkRat (500071) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [32, 148, 17], ⟨areaIndex (0, 3, 8), true, ((mkRat (686071) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [136, 133, 38], ⟨areaIndex (0, 5, 9), true, ((mkRat (41697) 125000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [66, 27, 137], ⟨areaIndex (3, 6, 8), false, ((mkRat (105211) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [27, 144, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (383469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 9, true⟩, [147, 22, 136, 1, 4, 139], ⟨areaIndex (1, 5, 9), true, ((mkRat (4049) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 0, 9, false⟩, [50, 143, 15, 146, 4, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (26939) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 4, true⟩, [123, 153, 150, 1, 47, 106], ⟨areaIndex (0, 4, 5), false, ((mkRat (89053) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 7, true⟩, [123, 153, 150, 1, 49, 111], ⟨areaIndex (0, 5, 7), false, ((mkRat (631487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 8, true⟩, [123, 153, 150, 1, 50, 17], ⟨areaIndex (0, 5, 8), false, ((mkRat (251321) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 9, true⟩, [123, 153, 150, 1, 123], ⟨areaIndex (0, 5, 9), false, ((mkRat (42251) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 1, 4, true⟩, [123, 153, 150, 1, 145, 121], ⟨areaIndex (1, 4, 5), true, ((mkRat (108607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 1, false⟩, [57, 35, 141, 106, 47, 49], ⟨areaIndex (0, 1, 9), false, ((mkRat (71513) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 5), 6, 1, 4, true⟩, [157, 137, 15, 136, 145, 159, 21], ⟨areaIndex (1, 4, 6), true, ((mkRat (33051) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 1, 9, true⟩, [158, 38, 154, 136, 4, 153], ⟨areaIndex (1, 6, 9), true, ((mkRat (20439) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 3, 9, false⟩, [158, 38, 154, 136, 148, 152], ⟨areaIndex (3, 6, 9), true, ((mkRat (207871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 5, true⟩, [126, 38, 163, 27, 7, 150], ⟨areaIndex (0, 5, 6), true, ((mkRat (67291) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 5, 8, true⟩, [126, 38, 163, 27, 29, 138], ⟨areaIndex (5, 6, 8), true, ((mkRat (29913) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [151, 44, 32, 163, 135, 161, 21], ⟨areaIndex (1, 4, 9), true, ((mkRat (139623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 5, 8, true⟩, [151, 44, 32, 163, 29, 165], ⟨areaIndex (5, 8, 9), true, ((mkRat (149131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 5, false⟩, [67, 40, 35, 140, 155, 156], ⟨areaIndex (0, 5, 9), false, ((mkRat (41637) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [22, 1, 164], ⟨areaIndex (0, 1, 6), true, ((mkRat (160291) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [160, 169, 154], ⟨areaIndex (1, 6, 9), false, ((mkRat (35849) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [160, 162, 154], ⟨areaIndex (0, 1, 6), false, ((mkRat (50373) 125000))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [164, 154, 38], ⟨areaIndex (0, 5, 9), true, ((mkRat (167669) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [27, 163, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (393871) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 6, 8, 9⟩), [4, 15, 169, 17, 50], ⟨areaIndex (0, 6, 9), true, ((mkRat (21577) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 9⟩), [22, 4, 162, 1, 171], ⟨areaIndex (1, 5, 9), true, ((mkRat (207329) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [26, 145, 166, 6, 124], ⟨areaIndex (1, 3, 4), true, ((mkRat (315981) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 8, 9⟩), [29, 38, 27, 167, 126], ⟨areaIndex (5, 6, 8), true, ((mkRat (37451) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 5, 9⟩), [22, 174, 169, 38, 170], ⟨areaIndex (0, 5, 6), true, ((mkRat (138941) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 5, 6⟩), [175, 174, 4, 38, 168], ⟨areaIndex (1, 6, 9), true, ((mkRat (208731) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 5, 7⟩), [35, 172, 106, 40, 111], ⟨areaIndex (4, 5, 9), true, ((mkRat (106533) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 5, 7⟩), [35, 172, 106, 40, 72], ⟨areaIndex (0, 7, 9), true, ((mkRat (62479) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 9), [27, 17, 38, 149, 173, 15, 157], ⟨areaIndex (3, 6, 9), true, ((mkRat (10851) 50000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [15, 173, 44, 7, 17, 27, 66], ⟨areaIndex (0, 6, 9), true, ((mkRat (441) 4000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 9)), [166, 124, 4], ⟨areaIndex (0, 1, 4), true, ((mkRat (67813) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 9)), [166, 47, 4], ⟨areaIndex (0, 4, 9), true, ((mkRat (437383) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [179, 160, 183], ⟨areaIndex (0, 1, 6), false, ((mkRat (396149) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [35, 57, 185], ⟨areaIndex (0, 7, 9), false, ((mkRat (319767) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [178, 183, 38], ⟨areaIndex (0, 5, 9), true, ((mkRat (342191) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [66, 27, 177], ⟨areaIndex (3, 6, 8), false, ((mkRat (262723) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [27, 182, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (20151) 50000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [35, 180, 40], ⟨areaIndex (4, 5, 7), true, ((mkRat (199533) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 9, true⟩, [186, 22, 178, 1, 4, 179], ⟨areaIndex (1, 5, 9), true, ((mkRat (8477) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 4, true⟩, [160, 192, 188, 1, 47, 185], ⟨areaIndex (0, 4, 5), false, ((mkRat (170407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 7, true⟩, [160, 192, 188, 1, 49, 187], ⟨areaIndex (0, 5, 7), false, ((mkRat (307597) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 9, true⟩, [160, 192, 188, 1, 160], ⟨areaIndex (0, 5, 9), false, ((mkRat (82041) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 1, 4, true⟩, [160, 192, 188, 1, 184, 166], ⟨areaIndex (1, 4, 5), true, ((mkRat (118637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 1, false⟩, [57, 35, 181, 185, 47, 49], ⟨areaIndex (0, 1, 9), false, ((mkRat (356561) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 4, 5, false⟩, [57, 35, 181, 185, 10, 191], ⟨areaIndex (4, 5, 9), true, ((mkRat (53871) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 1, 4, true⟩, [195, 38, 183, 178, 184, 196, 166], ⟨areaIndex (1, 4, 6), true, ((mkRat (175719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 1, 9, true⟩, [195, 38, 183, 178, 4, 192], ⟨areaIndex (1, 6, 9), true, ((mkRat (214299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 3, 9, false⟩, [195, 38, 183, 178, 148, 190], ⟨areaIndex (3, 6, 9), true, ((mkRat (55423) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [189, 44, 32, 201, 176, 199, 21], ⟨areaIndex (1, 4, 9), true, ((mkRat (73553) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 5, false⟩, [67, 40, 35, 198, 193, 194], ⟨areaIndex (0, 5, 9), false, ((mkRat (101253) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [197, 1, 188], ⟨areaIndex (1, 5, 9), false, ((mkRat (277931) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [197, 200, 183], ⟨areaIndex (0, 1, 6), false, ((mkRat (388573) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [27, 201, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (101923) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 9⟩), [22, 4, 200, 1, 205], ⟨areaIndex (1, 5, 9), true, ((mkRat (217389) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 6, 9⟩), [22, 188, 1, 38, 204], ⟨areaIndex (0, 5, 6), true, ((mkRat (145621) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 5, 6⟩), [207, 183, 4, 38, 203], ⟨areaIndex (1, 6, 9), true, ((mkRat (109267) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 5, 7⟩), [35, 188, 185, 40, 72], ⟨areaIndex (0, 7, 9), true, ((mkRat (128087) 500000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [15, 206, 44, 7, 17, 27, 66], ⟨areaIndex (0, 6, 9), true, ((mkRat (111923) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 9)), [202, 47, 4], ⟨areaIndex (0, 4, 9), true, ((mkRat (222433) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [22, 1, 208], ⟨areaIndex (0, 1, 6), true, ((mkRat (331621) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [50, 213, 15], ⟨areaIndex (1, 6, 8), false, ((mkRat (17999) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [209, 197, 211], ⟨areaIndex (0, 1, 6), false, ((mkRat (76533) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [208, 211, 38], ⟨areaIndex (0, 5, 9), true, ((mkRat (21909) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 9, true⟩, [215, 22, 208, 1, 4, 209], ⟨areaIndex (1, 5, 9), true, ((mkRat (8871) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 9, true⟩, [197, 217, 216, 1, 197], ⟨areaIndex (0, 5, 9), false, ((mkRat (398347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 1, false⟩, [57, 35, 210, 212, 47, 49], ⟨areaIndex (0, 1, 9), false, ((mkRat (354339) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 1, 9, true⟩, [218, 38, 211, 208, 4, 217], ⟨areaIndex (1, 6, 9), true, ((mkRat (14021) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [219, 1, 216], ⟨areaIndex (1, 5, 9), false, ((mkRat (132567) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [219, 217, 1], ⟨areaIndex (0, 5, 9), false, ((mkRat (393903) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [219, 220, 211], ⟨areaIndex (0, 1, 6), false, ((mkRat (372419) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 9⟩), [22, 4, 220, 1, 223], ⟨areaIndex (1, 5, 9), true, ((mkRat (9173) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 6, 9⟩), [22, 216, 1, 38, 221], ⟨areaIndex (0, 5, 6), true, ((mkRat (7779) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 8, 9⟩), [220, 15, 213, 44, 214], ⟨areaIndex (0, 6, 9), true, ((mkRat (14363) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 5, 6⟩), [224, 226, 4, 38, 222], ⟨areaIndex (1, 6, 9), true, ((mkRat (57687) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [227, 219, 226], ⟨areaIndex (0, 1, 6), false, ((mkRat (181513) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [225, 226, 38], ⟨areaIndex (0, 5, 9), true, ((mkRat (90871) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 9, true⟩, [228, 22, 225, 1, 4, 227], ⟨areaIndex (1, 5, 9), true, ((mkRat (236901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 9, true⟩, [219, 230, 229, 1, 219], ⟨areaIndex (0, 5, 9), false, ((mkRat (378777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 1, 9, false⟩, [219, 230, 229, 1, 219], ⟨areaIndex (1, 5, 9), false, ((mkRat (126097) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 1, 5, true⟩, [231, 38, 226, 225, 1, 232], ⟨areaIndex (1, 5, 6), false, ((mkRat (11367) 125000))⟩⟩]⟩, .interval 22 233⟩

def bittt_node_rmmpppppmmEndInput : Box := [((mkRat (703373) 1000000), 1), ((mkRat (74921) 200000), (mkRat (909019) 1000000)), ((mkRat (51143) 500000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (4953) 12500)), ((mkRat (93) 1000), (mkRat (11337) 62500)), ((mkRat (93783) 200000), (mkRat (69137) 100000)), ((mkRat (4541) 15625), (mkRat (14733) 20000)), ((mkRat (310159) 1000000), (mkRat (153823) 250000)), ((mkRat (210919) 250000), 1), ((mkRat (5371) 10000), (mkRat (421927) 500000)), ((mkRat (589789) 1000000), (mkRat (218649) 250000)), ((mkRat (188093) 250000), 1), ((mkRat (26487) 50000), (mkRat (165283) 200000)), ((mkRat (604283) 1000000), (mkRat (816711) 1000000))]

def bittt_node_rmmpppppmmEndFacts0 : List SFact := (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmmpppppmmEndSignData1 : List SignStep := (bittt_node_rmmpppppmmEnd.signs.drop 0).take 8
def bittt_node_rmmpppppmmEndFacts1 : List SFact := bittt_node_rmmpppppmmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppmmEndFacts0
theorem bittt_node_rmmpppppmmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmpppppmmEndInput bittt_node_rmmpppppmmEndFacts0 bittt_node_rmmpppppmmEndSignData1 = some bittt_node_rmmpppppmmEndFacts1 := by
  decide +kernel

def bittt_node_rmmpppppmmEndSignData2 : List SignStep := (bittt_node_rmmpppppmmEnd.signs.drop 8).take 8
def bittt_node_rmmpppppmmEndFacts2 : List SFact := bittt_node_rmmpppppmmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppmmEndFacts1
theorem bittt_node_rmmpppppmmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmpppppmmEndInput bittt_node_rmmpppppmmEndFacts1 bittt_node_rmmpppppmmEndSignData2 = some bittt_node_rmmpppppmmEndFacts2 := by
  decide +kernel

def bittt_node_rmmpppppmmEndSignData3 : List SignStep := (bittt_node_rmmpppppmmEnd.signs.drop 16).take 8
def bittt_node_rmmpppppmmEndFacts3 : List SFact := bittt_node_rmmpppppmmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppmmEndFacts2
theorem bittt_node_rmmpppppmmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmpppppmmEndInput bittt_node_rmmpppppmmEndFacts2 bittt_node_rmmpppppmmEndSignData3 = some bittt_node_rmmpppppmmEndFacts3 := by
  decide +kernel

def bittt_node_rmmpppppmmEndSignData4 : List SignStep := (bittt_node_rmmpppppmmEnd.signs.drop 24).take 8
def bittt_node_rmmpppppmmEndFacts4 : List SFact := bittt_node_rmmpppppmmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppmmEndFacts3
theorem bittt_node_rmmpppppmmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmpppppmmEndInput bittt_node_rmmpppppmmEndFacts3 bittt_node_rmmpppppmmEndSignData4 = some bittt_node_rmmpppppmmEndFacts4 := by
  decide +kernel

def bittt_node_rmmpppppmmEndSignData5 : List SignStep := (bittt_node_rmmpppppmmEnd.signs.drop 32).take 8
def bittt_node_rmmpppppmmEndFacts5 : List SFact := bittt_node_rmmpppppmmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppmmEndFacts4
theorem bittt_node_rmmpppppmmEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmpppppmmEndInput bittt_node_rmmpppppmmEndFacts4 bittt_node_rmmpppppmmEndSignData5 = some bittt_node_rmmpppppmmEndFacts5 := by
  decide +kernel

def bittt_node_rmmpppppmmEndSignData6 : List SignStep := (bittt_node_rmmpppppmmEnd.signs.drop 40).take 5
def bittt_node_rmmpppppmmEndFacts6 : List SFact := bittt_node_rmmpppppmmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppmmEndFacts5
theorem bittt_node_rmmpppppmmEndSigns6_checked :
    replaySigns .bittt bittt_node_rmmpppppmmEndInput bittt_node_rmmpppppmmEndFacts5 bittt_node_rmmpppppmmEndSignData6 = some bittt_node_rmmpppppmmEndFacts6 := by
  decide +kernel

theorem bittt_node_rmmpppppmmEndSigns_checked :
    replaySigns .bittt bittt_node_rmmpppppmmEndInput bittt_node_rmmpppppmmEndFacts0 bittt_node_rmmpppppmmEnd.signs = some bittt_node_rmmpppppmmEndFacts6 := by
  let chunks := bittt_node_rmmpppppmmEndSignData1 ++ (bittt_node_rmmpppppmmEndSignData2 ++ (bittt_node_rmmpppppmmEndSignData3 ++ (bittt_node_rmmpppppmmEndSignData4 ++ (bittt_node_rmmpppppmmEndSignData5 ++ (bittt_node_rmmpppppmmEndSignData6)))))
  have hSteps : chunks = bittt_node_rmmpppppmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmpppppmmEndInput bittt_node_rmmpppppmmEndFacts0 steps = some bittt_node_rmmpppppmmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmmpppppmmEndSigns1_checked (replaySigns_compose bittt_node_rmmpppppmmEndSigns2_checked (replaySigns_compose bittt_node_rmmpppppmmEndSigns3_checked (replaySigns_compose bittt_node_rmmpppppmmEndSigns4_checked (replaySigns_compose bittt_node_rmmpppppmmEndSigns5_checked (bittt_node_rmmpppppmmEndSigns6_checked))))))

theorem bittt_node_rmmpppppmmEndSeeds0_checked :
    (listSlice bittt_node_rmmpppppmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmmEndInput bittt_node_rmmpppppmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmmEndSeeds1_checked :
    (listSlice bittt_node_rmmpppppmmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmmEndInput bittt_node_rmmpppppmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmmEndSeeds2_checked :
    (listSlice bittt_node_rmmpppppmmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmmEndInput bittt_node_rmmpppppmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmmEndSeeds3_checked :
    (listSlice bittt_node_rmmpppppmmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmmEndInput bittt_node_rmmpppppmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmmEndSeeds4_checked :
    (listSlice bittt_node_rmmpppppmmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmmEndInput bittt_node_rmmpppppmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmmEndSeeds5_checked :
    (listSlice bittt_node_rmmpppppmmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmmEndInput bittt_node_rmmpppppmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmmEndSeeds6_checked :
    (listSlice bittt_node_rmmpppppmmEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmmEndInput bittt_node_rmmpppppmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmmEndSeeds7_checked :
    (listSlice bittt_node_rmmpppppmmEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmmEndInput bittt_node_rmmpppppmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmmEndSeeds8_checked :
    (listSlice bittt_node_rmmpppppmmEnd.area.seeds (64,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmmEndInput bittt_node_rmmpppppmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmmEndSeeds_checked : bittt_node_rmmpppppmmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmmEndInput bittt_node_rmmpppppmmEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppppmmEndSeeds0_checked, bittt_node_rmmpppppmmEndSeeds1_checked, bittt_node_rmmpppppmmEndSeeds2_checked, bittt_node_rmmpppppmmEndSeeds3_checked, bittt_node_rmmpppppmmEndSeeds4_checked, bittt_node_rmmpppppmmEndSeeds5_checked, bittt_node_rmmpppppmmEndSeeds6_checked, bittt_node_rmmpppppmmEndSeeds7_checked, bittt_node_rmmpppppmmEndSeeds8_checked]

def bittt_node_rmmpppppmmEndRecords : Array Endpoint := #[⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨18, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (11270363267) 12500000000))⟩,
    ⟨35, true, ((mkRat (26492652543) 62500000000))⟩,
    ⟨37, true, ((mkRat (288839) 1000000))⟩,
    ⟨39, true, ((mkRat (79823277137) 200000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨58, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (279) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨135, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (279) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (4953) 12500))⟩,
    ⟨15, false, ((mkRat (11337) 62500))⟩,
    ⟨17, false, (1)⟩,
    ⟨18, false, ((mkRat (218649) 250000))⟩,
    ⟨24, false, ((mkRat (909019) 1000000))⟩,
    ⟨34, false, ((mkRat (485731103) 500000000))⟩,
    ⟨35, false, ((mkRat (340928701) 500000000))⟩,
    ⟨37, false, ((mkRat (94694719583) 125000000000))⟩,
    ⟨38, false, ((mkRat (469836421173) 500000000000))⟩,
    ⟨45, false, ((mkRat (226185561) 1250000000))⟩,
    ⟨47, false, ((mkRat (8501491) 10000000))⟩,
    ⟨48, false, ((mkRat (166171053) 250000000))⟩,
    ⟨57, false, ((mkRat (6414197) 10000000))⟩,
    ⟨58, false, ((mkRat (13367471013) 25000000000))⟩,
    ⟨78, false, ((mkRat (6832243281) 10000000000))⟩,
    ⟨134, false, ((mkRat (6685021411) 12500000000))⟩,
    ⟨138, false, ((mkRat (205583821463) 250000000000))⟩,
    ⟨345, false, ((mkRat (1852720853) 3125000000))⟩,
    ⟨357, false, ((mkRat (10509409) 15625000))⟩,
    ⟨358, false, ((mkRat (192062463721) 250000000000))⟩,
    ⟨457, false, ((mkRat (93802337) 200000000))⟩,
    ⟨38, true, ((mkRat (146279) 250000))⟩,
    ⟨39, false, ((mkRat (753673) 1000000))⟩,
    ⟨368, false, ((mkRat (2329) 4000))⟩,
    ⟨359, false, ((mkRat (2329) 4000))⟩,
    ⟨459, false, ((mkRat (70753) 250000))⟩,
    ⟨49, true, ((mkRat (65419) 200000))⟩,
    ⟨69, true, ((mkRat (103463) 1000000))⟩,
    ⟨234, true, ((mkRat (144937) 1000000))⟩,
    ⟨134, true, ((mkRat (121631) 500000))⟩,
    ⟨48, true, ((mkRat (302341) 1000000))⟩,
    ⟨158, true, ((mkRat (132709) 1000000))⟩,
    ⟨56, true, ((mkRat (28067) 250000))⟩,
    ⟨568, true, ((mkRat (26907) 200000))⟩,
    ⟨178, true, ((mkRat (68069) 500000))⟩,
    ⟨189, true, ((mkRat (112997) 1000000))⟩,
    ⟨78, true, ((mkRat (295227) 1000000))⟩,
    ⟨458, true, ((mkRat (123511) 1000000))⟩,
    ⟨589, true, ((mkRat (132337) 1000000))⟩,
    ⟨379, true, ((mkRat (61121) 500000))⟩,
    ⟨367, true, ((mkRat (50411) 250000))⟩,
    ⟨135, true, ((mkRat (58293) 500000))⟩,
    ⟨157, true, ((mkRat (137647) 1000000))⟩,
    ⟨459, true, ((mkRat (119911) 1000000))⟩,
    ⟨168, true, ((mkRat (120969) 500000))⟩,
    ⟨169, true, ((mkRat (163279) 1000000))⟩,
    ⟨468, true, ((mkRat (124741) 1000000))⟩,
    ⟨469, true, ((mkRat (105913) 1000000))⟩,
    ⟨368, true, ((mkRat (73759) 200000))⟩,
    ⟨369, true, ((mkRat (168569) 1000000))⟩,
    ⟨79, true, ((mkRat (2271) 10000))⟩,
    ⟨16, true, ((mkRat (74567) 250000))⟩,
    ⟨16, false, ((mkRat (269829) 500000))⟩,
    ⟨37, true, ((mkRat (330479) 1000000))⟩,
    ⟨59, true, ((mkRat (308731) 1000000))⟩,
    ⟨347, true, ((mkRat (154121) 500000))⟩,
    ⟨357, true, ((mkRat (96911) 250000))⟩,
    ⟨457, true, ((mkRat (305911) 1000000))⟩,
    ⟨578, true, ((mkRat (318337) 1000000))⟩,
    ⟨49, true, ((mkRat (53149) 125000))⟩,
    ⟨159, true, ((mkRat (18467) 125000))⟩,
    ⟨69, true, ((mkRat (13189) 125000))⟩,
    ⟨149, true, ((mkRat (3157) 25000))⟩,
    ⟨59, false, ((mkRat (56031) 125000))⟩,
    ⟨79, false, ((mkRat (165979) 500000))⟩,
    ⟨359, false, ((mkRat (531357) 1000000))⟩,
    ⟨459, true, ((mkRat (163171) 1000000))⟩,
    ⟨146, true, ((mkRat (5597) 40000))⟩,
    ⟨169, true, ((mkRat (89381) 500000))⟩,
    ⟨367, true, ((mkRat (113959) 500000))⟩,
    ⟨568, true, ((mkRat (69987) 500000))⟩,
    ⟨368, false, ((mkRat (133819) 250000))⟩,
    ⟨56, true, ((mkRat (4007) 31250))⟩,
    ⟨568, true, ((mkRat (36157) 250000))⟩,
    ⟨149, true, ((mkRat (127259) 1000000))⟩,
    ⟨589, true, ((mkRat (29141) 200000))⟩,
    ⟨19, false, ((mkRat (17949) 25000))⟩,
    ⟨49, false, ((mkRat (247279) 500000))⟩,
    ⟨59, false, ((mkRat (422927) 1000000))⟩,
    ⟨359, false, ((mkRat (523423) 1000000))⟩,
    ⟨379, true, ((mkRat (68993) 500000))⟩,
    ⟨16, true, ((mkRat (19639) 62500))⟩,
    ⟨16, false, ((mkRat (216843) 500000))⟩,
    ⟨59, true, ((mkRat (20421) 62500))⟩,
    ⟨347, true, ((mkRat (161993) 500000))⟩,
    ⟨368, false, ((mkRat (265311) 500000))⟩,
    ⟨69, true, ((mkRat (107209) 1000000))⟩,
    ⟨159, true, ((mkRat (37431) 200000))⟩,
    ⟨134, true, ((mkRat (284471) 1000000))⟩,
    ⟨56, true, ((mkRat (133367) 1000000))⟩,
    ⟨568, true, ((mkRat (29839) 200000))⟩,
    ⟨589, true, ((mkRat (147783) 1000000))⟩,
    ⟨169, true, ((mkRat (4001) 20000))⟩,
    ⟨459, true, ((mkRat (210657) 1000000))⟩,
    ⟨79, true, ((mkRat (247089) 1000000))⟩,
    ⟨469, true, ((mkRat (29831) 200000))⟩,
    ⟨168, true, ((mkRat (12257) 40000))⟩,
    ⟨369, true, ((mkRat (197469) 1000000))⟩,
    ⟨14, true, ((mkRat (326701) 1000000))⟩,
    ⟨16, true, ((mkRat (319367) 1000000))⟩,
    ⟨16, false, ((mkRat (410701) 1000000))⟩,
    ⟨39, true, ((mkRat (500071) 1000000))⟩,
    ⟨38, true, ((mkRat (686071) 1000000))⟩,
    ⟨59, true, ((mkRat (41697) 125000))⟩,
    ⟨368, false, ((mkRat (105211) 200000))⟩,
    ⟨359, true, ((mkRat (383469) 1000000))⟩,
    ⟨159, true, ((mkRat (4049) 20000))⟩,
    ⟨69, true, ((mkRat (26939) 250000))⟩,
    ⟨45, false, ((mkRat (89053) 500000))⟩,
    ⟨57, false, ((mkRat (631487) 1000000))⟩,
    ⟨58, false, ((mkRat (251321) 500000))⟩,
    ⟨59, false, ((mkRat (42251) 100000))⟩,
    ⟨145, true, ((mkRat (108607) 1000000))⟩,
    ⟨19, false, ((mkRat (71513) 100000))⟩,
    ⟨146, true, ((mkRat (33051) 200000))⟩,
    ⟨169, true, ((mkRat (20439) 100000))⟩,
    ⟨369, true, ((mkRat (207871) 1000000))⟩,
    ⟨56, true, ((mkRat (67291) 500000))⟩,
    ⟨568, true, ((mkRat (29913) 200000))⟩,
    ⟨149, true, ((mkRat (139623) 1000000))⟩,
    ⟨589, true, ((mkRat (149131) 1000000))⟩,
    ⟨59, false, ((mkRat (41637) 100000))⟩,
    ⟨16, true, ((mkRat (160291) 500000))⟩,
    ⟨169, false, ((mkRat (35849) 125000))⟩,
    ⟨16, false, ((mkRat (50373) 125000))⟩,
    ⟨59, true, ((mkRat (167669) 500000))⟩,
    ⟨359, true, ((mkRat (393871) 1000000))⟩,
    ⟨69, true, ((mkRat (21577) 200000))⟩,
    ⟨159, true, ((mkRat (207329) 1000000))⟩,
    ⟨134, true, ((mkRat (315981) 1000000))⟩,
    ⟨568, true, ((mkRat (37451) 250000))⟩,
    ⟨56, true, ((mkRat (138941) 1000000))⟩,
    ⟨169, true, ((mkRat (208731) 1000000))⟩,
    ⟨459, true, ((mkRat (106533) 500000))⟩,
    ⟨79, true, ((mkRat (62479) 250000))⟩,
    ⟨369, true, ((mkRat (10851) 50000))⟩,
    ⟨69, true, ((mkRat (441) 4000))⟩,
    ⟨14, true, ((mkRat (67813) 200000))⟩,
    ⟨49, true, ((mkRat (437383) 1000000))⟩,
    ⟨16, false, ((mkRat (396149) 1000000))⟩,
    ⟨79, false, ((mkRat (319767) 1000000))⟩,
    ⟨59, true, ((mkRat (342191) 1000000))⟩,
    ⟨368, false, ((mkRat (262723) 500000))⟩,
    ⟨359, true, ((mkRat (20151) 50000))⟩,
    ⟨457, true, ((mkRat (199533) 500000))⟩,
    ⟨159, true, ((mkRat (8477) 40000))⟩,
    ⟨45, false, ((mkRat (170407) 1000000))⟩,
    ⟨57, false, ((mkRat (307597) 500000))⟩,
    ⟨59, false, ((mkRat (82041) 200000))⟩,
    ⟨145, true, ((mkRat (118637) 1000000))⟩,
    ⟨19, false, ((mkRat (356561) 500000))⟩,
    ⟨459, true, ((mkRat (53871) 250000))⟩,
    ⟨146, true, ((mkRat (175719) 1000000))⟩,
    ⟨169, true, ((mkRat (214299) 1000000))⟩,
    ⟨369, true, ((mkRat (55423) 250000))⟩,
    ⟨149, true, ((mkRat (73553) 500000))⟩,
    ⟨59, false, ((mkRat (101253) 250000))⟩,
    ⟨159, false, ((mkRat (277931) 1000000))⟩,
    ⟨16, false, ((mkRat (388573) 1000000))⟩,
    ⟨359, true, ((mkRat (101923) 250000))⟩,
    ⟨159, true, ((mkRat (217389) 1000000))⟩,
    ⟨56, true, ((mkRat (145621) 1000000))⟩,
    ⟨169, true, ((mkRat (109267) 500000))⟩,
    ⟨79, true, ((mkRat (128087) 500000))⟩,
    ⟨69, true, ((mkRat (111923) 1000000))⟩,
    ⟨49, true, ((mkRat (222433) 500000))⟩,
    ⟨16, true, ((mkRat (331621) 1000000))⟩,
    ⟨168, false, ((mkRat (17999) 40000))⟩,
    ⟨16, false, ((mkRat (76533) 200000))⟩,
    ⟨59, true, ((mkRat (21909) 62500))⟩,
    ⟨159, true, ((mkRat (8871) 40000))⟩,
    ⟨59, false, ((mkRat (398347) 1000000))⟩,
    ⟨19, false, ((mkRat (354339) 500000))⟩,
    ⟨169, true, ((mkRat (14021) 62500))⟩,
    ⟨159, false, ((mkRat (132567) 500000))⟩,
    ⟨59, false, ((mkRat (393903) 1000000))⟩,
    ⟨16, false, ((mkRat (372419) 1000000))⟩,
    ⟨159, true, ((mkRat (9173) 40000))⟩,
    ⟨56, true, ((mkRat (7779) 50000))⟩,
    ⟨69, true, ((mkRat (14363) 125000))⟩,
    ⟨169, true, ((mkRat (57687) 250000))⟩,
    ⟨16, false, ((mkRat (181513) 500000))⟩,
    ⟨59, true, ((mkRat (90871) 250000))⟩,
    ⟨159, true, ((mkRat (236901) 1000000))⟩,
    ⟨59, false, ((mkRat (378777) 1000000))⟩,
    ⟨159, false, ((mkRat (126097) 500000))⟩,
    ⟨156, false, ((mkRat (11367) 125000))⟩]
theorem bittt_node_rmmpppppmmEndRecords_eq : bittt_node_rmmpppppmmEndRecords = bittt_node_rmmpppppmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmpppppmmEndArea0_checked :
    bittt_node_rmmpppppmmEnd.area.checkSlice .bittt bittt_node_rmmpppppmmEndInput bittt_node_rmmpppppmmEndFacts6 bittt_node_rmmpppppmmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmmEndArea1_checked :
    bittt_node_rmmpppppmmEnd.area.checkSlice .bittt bittt_node_rmmpppppmmEndInput bittt_node_rmmpppppmmEndFacts6 bittt_node_rmmpppppmmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmmEndArea2_checked :
    bittt_node_rmmpppppmmEnd.area.checkSlice .bittt bittt_node_rmmpppppmmEndInput bittt_node_rmmpppppmmEndFacts6 bittt_node_rmmpppppmmEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmmEndArea3_checked :
    bittt_node_rmmpppppmmEnd.area.checkSlice .bittt bittt_node_rmmpppppmmEndInput bittt_node_rmmpppppmmEndFacts6 bittt_node_rmmpppppmmEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmmEndArea4_checked :
    bittt_node_rmmpppppmmEnd.area.checkSlice .bittt bittt_node_rmmpppppmmEndInput bittt_node_rmmpppppmmEndFacts6 bittt_node_rmmpppppmmEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmmEndArea5_checked :
    bittt_node_rmmpppppmmEnd.area.checkSlice .bittt bittt_node_rmmpppppmmEndInput bittt_node_rmmpppppmmEndFacts6 bittt_node_rmmpppppmmEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmmEndArea6_checked :
    bittt_node_rmmpppppmmEnd.area.checkSlice .bittt bittt_node_rmmpppppmmEndInput bittt_node_rmmpppppmmEndFacts6 bittt_node_rmmpppppmmEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmmEndArea7_checked :
    bittt_node_rmmpppppmmEnd.area.checkSlice .bittt bittt_node_rmmpppppmmEndInput bittt_node_rmmpppppmmEndFacts6 bittt_node_rmmpppppmmEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmmEndArea8_checked :
    bittt_node_rmmpppppmmEnd.area.checkSlice .bittt bittt_node_rmmpppppmmEndInput bittt_node_rmmpppppmmEndFacts6 bittt_node_rmmpppppmmEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmmEndArea9_checked :
    bittt_node_rmmpppppmmEnd.area.checkSlice .bittt bittt_node_rmmpppppmmEndInput bittt_node_rmmpppppmmEndFacts6 bittt_node_rmmpppppmmEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmmEndArea10_checked :
    bittt_node_rmmpppppmmEnd.area.checkSlice .bittt bittt_node_rmmpppppmmEndInput bittt_node_rmmpppppmmEndFacts6 bittt_node_rmmpppppmmEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmmEndArea11_checked :
    bittt_node_rmmpppppmmEnd.area.checkSlice .bittt bittt_node_rmmpppppmmEndInput bittt_node_rmmpppppmmEndFacts6 bittt_node_rmmpppppmmEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmmEndArea12_checked :
    bittt_node_rmmpppppmmEnd.area.checkSlice .bittt bittt_node_rmmpppppmmEndInput bittt_node_rmmpppppmmEndFacts6 bittt_node_rmmpppppmmEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmmEndArea13_checked :
    bittt_node_rmmpppppmmEnd.area.checkSlice .bittt bittt_node_rmmpppppmmEndInput bittt_node_rmmpppppmmEndFacts6 bittt_node_rmmpppppmmEndRecords (156,10) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmmEndArea_checked :
    bittt_node_rmmpppppmmEnd.area.check .bittt bittt_node_rmmpppppmmEndInput bittt_node_rmmpppppmmEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmpppppmmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 10)] bittt_node_rmmpppppmmEndRecords_eq (by decide +kernel) bittt_node_rmmpppppmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppppmmEndArea0_checked, bittt_node_rmmpppppmmEndArea1_checked, bittt_node_rmmpppppmmEndArea2_checked, bittt_node_rmmpppppmmEndArea3_checked, bittt_node_rmmpppppmmEndArea4_checked, bittt_node_rmmpppppmmEndArea5_checked, bittt_node_rmmpppppmmEndArea6_checked, bittt_node_rmmpppppmmEndArea7_checked, bittt_node_rmmpppppmmEndArea8_checked, bittt_node_rmmpppppmmEndArea9_checked, bittt_node_rmmpppppmmEndArea10_checked, bittt_node_rmmpppppmmEndArea11_checked, bittt_node_rmmpppppmmEndArea12_checked, bittt_node_rmmpppppmmEndArea13_checked]

theorem bittt_node_rmmpppppmmEnd_checked : bittt_node_rmmpppppmmEnd.check .bittt bittt_node_rmmpppppmmEndInput (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmmpppppmmEndSigns_checked bittt_node_rmmpppppmmEndArea_checked
  rw [← bittt_node_rmmpppppmmEndRecords_eq]
  decide +kernel

def bittt_node_rmmpppppmm : Branch :=
  .area bittt_node_rmmpppppmmEnd

theorem bittt_node_rmmpppppmm_checked : bittt_node_rmmpppppmm.check .bittt [((mkRat (703373) 1000000), 1), ((mkRat (74921) 200000), (mkRat (909019) 1000000)), ((mkRat (51143) 500000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (4953) 12500)), ((mkRat (93) 1000), (mkRat (11337) 62500)), ((mkRat (93783) 200000), (mkRat (69137) 100000)), ((mkRat (4541) 15625), (mkRat (14733) 20000)), ((mkRat (310159) 1000000), (mkRat (153823) 250000)), ((mkRat (210919) 250000), 1), ((mkRat (5371) 10000), (mkRat (421927) 500000)), ((mkRat (589789) 1000000), (mkRat (218649) 250000)), ((mkRat (188093) 250000), 1), ((mkRat (26487) 50000), (mkRat (165283) 200000)), ((mkRat (604283) 1000000), (mkRat (816711) 1000000))] (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  change bittt_node_rmmpppppmmEnd.check .bittt bittt_node_rmmpppppmmEndInput (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true
  rw [bittt_node_rmmpppppmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
