module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpppmmpmp of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rpppmmpmpEnd : AreaLeaf :=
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
    .support ⟨(0, 1, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .support ⟨(6, 7, 9), [], 2, ((2, 6, 9), true)⟩ 0 2 true,
    .support ⟨(6, 7, 9), [], 1, ((1, 6, 9), true)⟩ 4 1 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 1, ((1, 8, 9), true)⟩ 4 1 true,
    .line ⟨1, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .capacity ⟨(2, 3, 7), [6], 8, ((2, 7, 8), true)⟩ true ((mkRat (13607553367) 25000000000)),
    .plucker ⟨2, 0, 6, 7, 8⟩ ((2, 6, 8), true),
    .plucker ⟨7, 0, 2, 6, 8⟩ ((6, 7, 8), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), true)],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (166876335021) 1000000000000))),
    (.floor (0, 1, 3) false, ((mkRat (408507) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (14277728157) 40000000000))),
    (.floor (0, 1, 9) false, ((mkRat (78383097639) 500000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (408503) 1000000))),
    (.floor (0, 2, 8) true, ((mkRat (110221053951) 500000000000))),
    (.floor (0, 3, 4) true, ((mkRat (23704284493) 25000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.floor (0, 4, 7) false, ((mkRat (646117) 1000000))),
    (.cost (0, 6, 7) true [8], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (547006577729) 1000000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 7) true, ((mkRat (1118256607) 2000000000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 8) true [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (2, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (4, 6, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (573) 625))),
    (.cap (0, 1, 4) false .box, ((mkRat (65224017) 312500000))),
    (.cap (0, 1, 7) false .box, ((mkRat (573) 625))),
    (.cap (0, 3, 4) true .box, ((mkRat (197942228729) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (7290949063) 8000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (78225091301) 100000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (36454815217) 40000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (420883652239) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (10334381209) 15625000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (136074867739) 250000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (3307022781) 5000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (13607553367) 25000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (898567) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (161484171271) 200000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (139471128653) 250000000000)))], #[⟨.relation (.fan (0, 2, 7) 8), [26, 7, 13], ⟨areaIndex (0, 2, 7), true, ((mkRat (203221) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [42, 27, 9], ⟨areaIndex (0, 4, 6), false, ((mkRat (12558) 15625))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 8), [43, 31, 13], ⟨areaIndex (0, 3, 8), false, ((mkRat (725369) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [49, 21, 27], ⟨areaIndex (2, 4, 6), false, ((mkRat (95081) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 8), [51, 26, 35], ⟨areaIndex (2, 4, 8), false, ((mkRat (712567) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [43, 55, 9, 11, 8], ⟨areaIndex (0, 6, 7), false, ((mkRat (709143) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 7⟩), [16, 2, 17, 1, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (90517) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 4, 6, 7⟩), [20, 25, 21, 24, 50], ⟨areaIndex (2, 4, 6), true, ((mkRat (166247) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [60, 9, 15, 8, 39], ⟨areaIndex (3, 4, 6), true, ((mkRat (57273) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [23, 8, 29, 5, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (400467) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [23, 8, 29, 5, 49], ⟨areaIndex (0, 3, 8), true, ((mkRat (109799) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [28, 2, 17, 8, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (90271) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [29, 2, 18, 8, 47], ⟨areaIndex (0, 4, 8), true, ((mkRat (439199) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 7⟩), [61, 11, 33, 6, 51], ⟨areaIndex (0, 4, 6), true, ((mkRat (435043) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [30, 66, 36, 8, 53], ⟨areaIndex (0, 4, 9), true, ((mkRat (57819) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [35, 68, 36, 11, 46], ⟨areaIndex (4, 7, 9), true, ((mkRat (19387) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [30, 18, 36, 65, 53], ⟨areaIndex (1, 4, 9), true, ((mkRat (53351) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 3, 7, 9⟩), [63, 69, 24, 30, 52], ⟨areaIndex (2, 4, 9), true, ((mkRat (64007) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 7, 8, 9⟩), [24, 36, 71, 35, 58], ⟨areaIndex (4, 7, 9), true, ((mkRat (26821) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 6, 7, 9⟩), [30, 33, 62, 72, 52], ⟨areaIndex (4, 6, 9), true, ((mkRat (23789) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 3, 4, 7⟩), [21, 33, 25, 62, 57], ⟨areaIndex (3, 6, 7), true, ((mkRat (158169) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 6⟩), [33, 3, 17, 12, 45], ⟨areaIndex (1, 6, 7), true, ((mkRat (357219) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 6, 8⟩), [75, 13, 3, 37, 59], ⟨areaIndex (1, 7, 8), true, ((mkRat (46829) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 6⟩), [25, 11, 33, 54, 51], ⟨areaIndex (0, 6, 7), true, ((mkRat (380783) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 6, 8⟩), [33, 13, 11, 37, 59], ⟨areaIndex (4, 7, 8), true, ((mkRat (43937) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 6⟩), [25, 17, 33, 14, 51], ⟨areaIndex (1, 6, 7), true, ((mkRat (451351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 4, 8⟩), [22, 78, 26, 28, 51], ⟨areaIndex (3, 7, 8), true, ((mkRat (31599) 250000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 7), [33, 5, 25, 8, 24, 9, 43], ⟨areaIndex (2, 4, 6), true, ((mkRat (238393) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 8), [63, 13, 29, 54, 23, 11, 43], ⟨areaIndex (2, 4, 8), true, ((mkRat (22693) 62500))⟩⟩,
    ⟨.relation (.six 1 7 2 4 8 9), [82, 19, 36, 14, 71, 76, 48], ⟨areaIndex (2, 8, 9), true, ((mkRat (177527) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [29, 19, 36, 16, 30, 76, 48], ⟨areaIndex (3, 8, 9), true, ((mkRat (79603) 500000))⟩⟩,
    ⟨.relation (.six 1 7 4 6 8 9), [34, 19, 36, 79, 73, 76, 48], ⟨areaIndex (6, 8, 9), true, ((mkRat (70581) 500000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [8, 19, 28, 4, 10, 70, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (297383) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 7 8), [80, 4, 13, 86, 64, 19, 43], ⟨areaIndex (1, 8, 9), true, ((mkRat (19381) 200000))⟩⟩,
    ⟨.relation (.six 2 7 0 1 3 6), [1, 25, 15, 54, 9, 14, 50], ⟨areaIndex (0, 1, 6), true, ((mkRat (46541) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 7 8), [54, 29, 26, 8, 13, 63, 52], ⟨areaIndex (0, 2, 8), true, ((mkRat (147891) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [77, 29, 37, 8, 13, 62, 52], ⟨areaIndex (0, 6, 8), true, ((mkRat (253983) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 2 3 8), [5, 36, 23, 68, 89, 30, 56], ⟨areaIndex (2, 4, 9), true, ((mkRat (69401) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [10, 36, 80, 68, 13, 30, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (141201) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 92, 8, 19, 2, 32, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (64941) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 36, 8, 87, 2, 84, 47], ⟨areaIndex (0, 8, 9), true, ((mkRat (218747) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [65, 42, 40], ⟨areaIndex (0, 1, 3), false, ((mkRat (26167) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [15, 9, 88], ⟨areaIndex (0, 1, 3), true, ((mkRat (83741) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [28, 8, 43], ⟨areaIndex (0, 4, 7), true, ((mkRat (365401) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [28, 8, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (1827) 2500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [30, 8, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (6473) 25000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [36, 99, 94], ⟨areaIndex (0, 4, 8), true, ((mkRat (570667) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [36, 70, 87], ⟨areaIndex (1, 4, 8), true, ((mkRat (296607) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 7)), [21, 25, 74], ⟨areaIndex (2, 3, 7), true, ((mkRat (344169) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [91, 83, 36], ⟨areaIndex (2, 4, 8), true, ((mkRat (409329) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 84, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (172603) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [95, 15, 9, 88, 8, 65], ⟨areaIndex (3, 4, 6), true, ((mkRat (145413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [95, 15, 9, 88, 100, 101, 104], ⟨areaIndex (4, 6, 8), true, ((mkRat (340551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [95, 15, 9, 88, 99, 70, 30], ⟨areaIndex (4, 6, 9), true, ((mkRat (112949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 7, false⟩, [42, 105, 67, 9, 43, 97], ⟨areaIndex (0, 6, 7), false, ((mkRat (623157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 8, 3, 4, false⟩, [108, 37, 13, 90, 8, 105, 52], ⟨areaIndex (3, 4, 8), false, ((mkRat (25201) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 8, 4, 7, true⟩, [108, 37, 13, 90, 97, 33], ⟨areaIndex (4, 7, 8), true, ((mkRat (212637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 3, 7, false⟩, [49, 105, 81, 21, 102, 28], ⟨areaIndex (3, 6, 7), true, ((mkRat (693) 4000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 1, true⟩, [50, 111, 25, 21, 0, 96, 3], ⟨areaIndex (0, 1, 6), true, ((mkRat (242379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 4, 7, false⟩, [50, 111, 25, 21, 51, 52], ⟨areaIndex (4, 6, 7), false, ((mkRat (91183) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 8, 3, 7, false⟩, [51, 110, 26, 103, 102, 28], ⟨areaIndex (3, 7, 8), true, ((mkRat (153271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 8, 6, 7, false⟩, [51, 110, 26, 103, 25, 33], ⟨areaIndex (6, 7, 8), true, ((mkRat (18767) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 6, 7, true⟩, [52, 110, 114, 104, 111, 113], ⟨areaIndex (6, 7, 8), false, ((mkRat (11241) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [109, 36, 84, 30, 8, 100], ⟨areaIndex (0, 4, 9), true, ((mkRat (350313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 7, true⟩, [109, 36, 84, 30, 98, 45, 13], ⟨areaIndex (0, 7, 9), false, ((mkRat (150479) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 6, 7, true⟩, [109, 36, 84, 30, 111, 113, 116], ⟨areaIndex (6, 7, 9), false, ((mkRat (394493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 8, 0, 3, false⟩, [113, 115, 110, 106, 8, 9, 98], ⟨areaIndex (0, 3, 8), true, ((mkRat (500763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 8, 4, 6, true⟩, [113, 115, 110, 106, 113], ⟨areaIndex (4, 6, 8), false, ((mkRat (26437) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 4, 7, true⟩, [121, 85, 36, 107, 33, 110], ⟨areaIndex (4, 7, 9), true, ((mkRat (209363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 9), 8, 4, 7, true⟩, [119, 38, 85, 115, 33, 122], ⟨areaIndex (4, 7, 8), true, ((mkRat (213407) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [15, 9, 112], ⟨areaIndex (0, 1, 3), true, ((mkRat (428379) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 8), [114, 120, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (373517) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [122, 117, 93], ⟨areaIndex (0, 4, 7), true, ((mkRat (10243) 12500))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [104, 114, 123], ⟨areaIndex (3, 4, 7), true, ((mkRat (177971) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [125, 2, 126, 124, 42], ⟨areaIndex (0, 1, 7), true, ((mkRat (106219) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [127, 36, 30, 123, 109], ⟨areaIndex (4, 7, 9), true, ((mkRat (106707) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [129, 128, 19, 126, 118], ⟨areaIndex (1, 4, 7), true, ((mkRat (554503) 1000000))⟩⟩]⟩, .interval 130 48⟩

def mmmm_node_rpppmmpmpEndInput : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205047) 1000000), (mkRat (834421) 1000000)), ((mkRat (1778) 15625), (mkRat (582673) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (825791) 1000000)), ((mkRat (191877) 500000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821177) 1000000))]

def mmmm_node_rpppmmpmpEndFacts0 : List SFact := (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))))))))

def mmmm_node_rpppmmpmpEndSignData1 : List SignStep := (mmmm_node_rpppmmpmpEnd.signs.drop 0).take 8
def mmmm_node_rpppmmpmpEndFacts1 : List SFact := mmmm_node_rpppmmpmpEndSignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmpmpEndFacts0
theorem mmmm_node_rpppmmpmpEndSigns1_checked :
    replaySigns .mmmm mmmm_node_rpppmmpmpEndInput mmmm_node_rpppmmpmpEndFacts0 mmmm_node_rpppmmpmpEndSignData1 = some mmmm_node_rpppmmpmpEndFacts1 := by
  decide +kernel

def mmmm_node_rpppmmpmpEndSignData2 : List SignStep := (mmmm_node_rpppmmpmpEnd.signs.drop 8).take 8
def mmmm_node_rpppmmpmpEndFacts2 : List SFact := mmmm_node_rpppmmpmpEndSignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmpmpEndFacts1
theorem mmmm_node_rpppmmpmpEndSigns2_checked :
    replaySigns .mmmm mmmm_node_rpppmmpmpEndInput mmmm_node_rpppmmpmpEndFacts1 mmmm_node_rpppmmpmpEndSignData2 = some mmmm_node_rpppmmpmpEndFacts2 := by
  decide +kernel

def mmmm_node_rpppmmpmpEndSignData3 : List SignStep := (mmmm_node_rpppmmpmpEnd.signs.drop 16).take 8
def mmmm_node_rpppmmpmpEndFacts3 : List SFact := mmmm_node_rpppmmpmpEndSignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmpmpEndFacts2
theorem mmmm_node_rpppmmpmpEndSigns3_checked :
    replaySigns .mmmm mmmm_node_rpppmmpmpEndInput mmmm_node_rpppmmpmpEndFacts2 mmmm_node_rpppmmpmpEndSignData3 = some mmmm_node_rpppmmpmpEndFacts3 := by
  decide +kernel

def mmmm_node_rpppmmpmpEndSignData4 : List SignStep := (mmmm_node_rpppmmpmpEnd.signs.drop 24).take 7
def mmmm_node_rpppmmpmpEndFacts4 : List SFact := mmmm_node_rpppmmpmpEndSignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmpmpEndFacts3
theorem mmmm_node_rpppmmpmpEndSigns4_checked :
    replaySigns .mmmm mmmm_node_rpppmmpmpEndInput mmmm_node_rpppmmpmpEndFacts3 mmmm_node_rpppmmpmpEndSignData4 = some mmmm_node_rpppmmpmpEndFacts4 := by
  decide +kernel

theorem mmmm_node_rpppmmpmpEndSigns_checked :
    replaySigns .mmmm mmmm_node_rpppmmpmpEndInput mmmm_node_rpppmmpmpEndFacts0 mmmm_node_rpppmmpmpEnd.signs = some mmmm_node_rpppmmpmpEndFacts4 := by
  change replaySigns .mmmm mmmm_node_rpppmmpmpEndInput mmmm_node_rpppmmpmpEndFacts0 (mmmm_node_rpppmmpmpEndSignData1 ++ (mmmm_node_rpppmmpmpEndSignData2 ++ (mmmm_node_rpppmmpmpEndSignData3 ++ (mmmm_node_rpppmmpmpEndSignData4)))) = some mmmm_node_rpppmmpmpEndFacts4
  simp only [replaySigns_append, mmmm_node_rpppmmpmpEndSigns1_checked, mmmm_node_rpppmmpmpEndSigns2_checked, mmmm_node_rpppmmpmpEndSigns3_checked, mmmm_node_rpppmmpmpEndSigns4_checked, Option.bind_some]

theorem mmmm_node_rpppmmpmpEndSeeds0_checked :
    (listSlice mmmm_node_rpppmmpmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmpmpEndInput mmmm_node_rpppmmpmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmpEndSeeds1_checked :
    (listSlice mmmm_node_rpppmmpmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmpmpEndInput mmmm_node_rpppmmpmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmpEndSeeds2_checked :
    (listSlice mmmm_node_rpppmmpmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmpmpEndInput mmmm_node_rpppmmpmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmpEndSeeds3_checked :
    (listSlice mmmm_node_rpppmmpmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmpmpEndInput mmmm_node_rpppmmpmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmpEndSeeds4_checked :
    (listSlice mmmm_node_rpppmmpmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmpmpEndInput mmmm_node_rpppmmpmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmpEndSeeds5_checked :
    (listSlice mmmm_node_rpppmmpmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmpmpEndInput mmmm_node_rpppmmpmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmpEndSeeds6_checked :
    (listSlice mmmm_node_rpppmmpmpEnd.area.seeds (48,6)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmpmpEndInput mmmm_node_rpppmmpmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmpEndSeeds_checked : mmmm_node_rpppmmpmpEnd.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmpmpEndInput mmmm_node_rpppmmpmpEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmpmpEndSeeds0_checked, mmmm_node_rpppmmpmpEndSeeds1_checked, mmmm_node_rpppmmpmpEndSeeds2_checked, mmmm_node_rpppmmpmpEndSeeds3_checked, mmmm_node_rpppmmpmpEndSeeds4_checked, mmmm_node_rpppmmpmpEndSeeds5_checked, mmmm_node_rpppmmpmpEndSeeds6_checked]

def mmmm_node_rpppmmpmpEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (166876335021) 1000000000000))⟩,
    ⟨13, true, ((mkRat (408507) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (14277728157) 40000000000))⟩,
    ⟨19, true, ((mkRat (78383097639) 500000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (408503) 1000000))⟩,
    ⟨28, true, ((mkRat (110221053951) 500000000000))⟩,
    ⟨34, true, ((mkRat (23704284493) 25000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (646117) 1000000))⟩,
    ⟨67, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (547006577729) 1000000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (1118256607) 2000000000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (279) 1000))⟩,
    ⟨238, true, ((mkRat (279) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (347) 500))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (573) 625))⟩,
    ⟨14, false, ((mkRat (65224017) 312500000))⟩,
    ⟨17, false, ((mkRat (573) 625))⟩,
    ⟨34, false, ((mkRat (197942228729) 200000000000))⟩,
    ⟨37, false, ((mkRat (7290949063) 8000000000))⟩,
    ⟨39, false, ((mkRat (78225091301) 100000000000))⟩,
    ⟨47, false, ((mkRat (36454815217) 40000000000))⟩,
    ⟨48, false, ((mkRat (420883652239) 500000000000))⟩,
    ⟨134, false, ((mkRat (10334381209) 15625000000))⟩,
    ⟨147, false, ((mkRat (136074867739) 250000000000))⟩,
    ⟨234, false, ((mkRat (3307022781) 5000000000))⟩,
    ⟨237, false, ((mkRat (13607553367) 25000000000))⟩,
    ⟨247, false, ((mkRat (898567) 1000000))⟩,
    ⟨347, false, ((mkRat (161484171271) 200000000000))⟩,
    ⟨348, false, ((mkRat (139471128653) 250000000000))⟩,
    ⟨27, true, ((mkRat (203221) 500000))⟩,
    ⟨46, false, ((mkRat (12558) 15625))⟩,
    ⟨38, false, ((mkRat (725369) 1000000))⟩,
    ⟨246, false, ((mkRat (95081) 200000))⟩,
    ⟨248, false, ((mkRat (712567) 1000000))⟩,
    ⟨67, false, ((mkRat (709143) 1000000))⟩,
    ⟨134, true, ((mkRat (90517) 500000))⟩,
    ⟨246, true, ((mkRat (166247) 1000000))⟩,
    ⟨346, true, ((mkRat (57273) 500000))⟩,
    ⟨234, true, ((mkRat (400467) 1000000))⟩,
    ⟨38, true, ((mkRat (109799) 250000))⟩,
    ⟨134, true, ((mkRat (90271) 250000))⟩,
    ⟨48, true, ((mkRat (439199) 1000000))⟩,
    ⟨46, true, ((mkRat (435043) 1000000))⟩,
    ⟨49, true, ((mkRat (57819) 250000))⟩,
    ⟨479, true, ((mkRat (19387) 200000))⟩,
    ⟨149, true, ((mkRat (53351) 500000))⟩,
    ⟨249, true, ((mkRat (64007) 500000))⟩,
    ⟨479, true, ((mkRat (26821) 250000))⟩,
    ⟨469, true, ((mkRat (23789) 250000))⟩,
    ⟨367, true, ((mkRat (158169) 1000000))⟩,
    ⟨167, true, ((mkRat (357219) 1000000))⟩,
    ⟨178, true, ((mkRat (46829) 500000))⟩,
    ⟨67, true, ((mkRat (380783) 1000000))⟩,
    ⟨478, true, ((mkRat (43937) 250000))⟩,
    ⟨167, true, ((mkRat (451351) 1000000))⟩,
    ⟨378, true, ((mkRat (31599) 250000))⟩,
    ⟨246, true, ((mkRat (238393) 1000000))⟩,
    ⟨248, true, ((mkRat (22693) 62500))⟩,
    ⟨289, true, ((mkRat (177527) 1000000))⟩,
    ⟨389, true, ((mkRat (79603) 500000))⟩,
    ⟨689, true, ((mkRat (70581) 500000))⟩,
    ⟨139, true, ((mkRat (297383) 1000000))⟩,
    ⟨189, true, ((mkRat (19381) 200000))⟩,
    ⟨16, true, ((mkRat (46541) 200000))⟩,
    ⟨28, true, ((mkRat (147891) 500000))⟩,
    ⟨68, true, ((mkRat (253983) 1000000))⟩,
    ⟨249, true, ((mkRat (69401) 500000))⟩,
    ⟨479, true, ((mkRat (141201) 1000000))⟩,
    ⟨79, true, ((mkRat (64941) 250000))⟩,
    ⟨89, true, ((mkRat (218747) 1000000))⟩,
    ⟨13, false, ((mkRat (26167) 31250))⟩,
    ⟨13, true, ((mkRat (83741) 200000))⟩,
    ⟨47, true, ((mkRat (365401) 500000))⟩,
    ⟨37, true, ((mkRat (1827) 2500))⟩,
    ⟨49, true, ((mkRat (6473) 25000))⟩,
    ⟨48, true, ((mkRat (570667) 1000000))⟩,
    ⟨148, true, ((mkRat (296607) 1000000))⟩,
    ⟨237, true, ((mkRat (344169) 1000000))⟩,
    ⟨248, true, ((mkRat (409329) 1000000))⟩,
    ⟨348, true, ((mkRat (172603) 500000))⟩,
    ⟨346, true, ((mkRat (145413) 1000000))⟩,
    ⟨468, true, ((mkRat (340551) 1000000))⟩,
    ⟨469, true, ((mkRat (112949) 1000000))⟩,
    ⟨67, false, ((mkRat (623157) 1000000))⟩,
    ⟨348, false, ((mkRat (25201) 62500))⟩,
    ⟨478, true, ((mkRat (212637) 1000000))⟩,
    ⟨367, true, ((mkRat (693) 4000))⟩,
    ⟨16, true, ((mkRat (242379) 1000000))⟩,
    ⟨467, false, ((mkRat (91183) 125000))⟩,
    ⟨378, true, ((mkRat (153271) 1000000))⟩,
    ⟨678, true, ((mkRat (18767) 200000))⟩,
    ⟨678, false, ((mkRat (11241) 62500))⟩,
    ⟨49, true, ((mkRat (350313) 1000000))⟩,
    ⟨79, false, ((mkRat (150479) 500000))⟩,
    ⟨679, false, ((mkRat (394493) 1000000))⟩,
    ⟨38, true, ((mkRat (500763) 1000000))⟩,
    ⟨468, false, ((mkRat (26437) 62500))⟩,
    ⟨479, true, ((mkRat (209363) 1000000))⟩,
    ⟨478, true, ((mkRat (213407) 1000000))⟩,
    ⟨13, true, ((mkRat (428379) 1000000))⟩,
    ⟨37, true, ((mkRat (373517) 500000))⟩,
    ⟨47, true, ((mkRat (10243) 12500))⟩,
    ⟨347, true, ((mkRat (177971) 250000))⟩,
    ⟨17, true, ((mkRat (106219) 250000))⟩,
    ⟨479, true, ((mkRat (106707) 500000))⟩,
    ⟨147, true, ((mkRat (554503) 1000000))⟩]
theorem mmmm_node_rpppmmpmpEndRecords_eq : mmmm_node_rpppmmpmpEndRecords = mmmm_node_rpppmmpmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rpppmmpmpEndArea0_checked :
    mmmm_node_rpppmmpmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmpmpEndInput mmmm_node_rpppmmpmpEndFacts4 mmmm_node_rpppmmpmpEndRecords (0,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmpEndArea1_checked :
    mmmm_node_rpppmmpmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmpmpEndInput mmmm_node_rpppmmpmpEndFacts4 mmmm_node_rpppmmpmpEndRecords (12,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmpEndArea2_checked :
    mmmm_node_rpppmmpmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmpmpEndInput mmmm_node_rpppmmpmpEndFacts4 mmmm_node_rpppmmpmpEndRecords (24,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmpEndArea3_checked :
    mmmm_node_rpppmmpmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmpmpEndInput mmmm_node_rpppmmpmpEndFacts4 mmmm_node_rpppmmpmpEndRecords (36,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmpEndArea4_checked :
    mmmm_node_rpppmmpmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmpmpEndInput mmmm_node_rpppmmpmpEndFacts4 mmmm_node_rpppmmpmpEndRecords (48,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmpEndArea5_checked :
    mmmm_node_rpppmmpmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmpmpEndInput mmmm_node_rpppmmpmpEndFacts4 mmmm_node_rpppmmpmpEndRecords (60,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmpEndArea6_checked :
    mmmm_node_rpppmmpmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmpmpEndInput mmmm_node_rpppmmpmpEndFacts4 mmmm_node_rpppmmpmpEndRecords (72,5) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmpEndArea_checked :
    mmmm_node_rpppmmpmpEnd.area.check .mmmm mmmm_node_rpppmmpmpEndInput mmmm_node_rpppmmpmpEndFacts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rpppmmpmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 5)] mmmm_node_rpppmmpmpEndRecords_eq (by decide +kernel) mmmm_node_rpppmmpmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmpmpEndArea0_checked, mmmm_node_rpppmmpmpEndArea1_checked, mmmm_node_rpppmmpmpEndArea2_checked, mmmm_node_rpppmmpmpEndArea3_checked, mmmm_node_rpppmmpmpEndArea4_checked, mmmm_node_rpppmmpmpEndArea5_checked, mmmm_node_rpppmmpmpEndArea6_checked]

theorem mmmm_node_rpppmmpmpEnd_checked : mmmm_node_rpppmmpmpEnd.check .mmmm mmmm_node_rpppmmpmpEndInput (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))) = true := by
  apply AreaLeaf.check_of_parts mmmm_node_rpppmmpmpEndSigns_checked mmmm_node_rpppmmpmpEndArea_checked
  rw [← mmmm_node_rpppmmpmpEndRecords_eq]
  decide +kernel

def mmmm_node_rpppmmpmp : Branch :=
  .area mmmm_node_rpppmmpmpEnd

theorem mmmm_node_rpppmmpmp_checked : mmmm_node_rpppmmpmp.check .mmmm [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205047) 1000000), (mkRat (834421) 1000000)), ((mkRat (1778) 15625), (mkRat (582673) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (825791) 1000000)), ((mkRat (191877) 500000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821177) 1000000))] (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))) = true := by
  change mmmm_node_rpppmmpmpEnd.check .mmmm mmmm_node_rpppmmpmpEndInput (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))) = true
  rw [mmmm_node_rpppmmpmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
