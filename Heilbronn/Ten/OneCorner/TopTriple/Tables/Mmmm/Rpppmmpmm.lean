module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpppmmpmm of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rpppmmpmmStage0 : Stage :=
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
    .support ⟨(6, 7, 9), [], 1, ((1, 6, 9), true)⟩ 4 1 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 1, ((1, 8, 9), true)⟩ 4 1 true,
    .line ⟨1, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (166876335021) 1000000000000))),
    (.floor (0, 1, 3) false, ((mkRat (408507) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (14277728157) 40000000000))),
    (.floor (0, 1, 9) false, ((mkRat (78383097639) 500000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (408503) 1000000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (23704284493) 25000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 7) true, ((mkRat (1118256607) 2000000000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (65224017) 312500000))),
    (.cap (0, 2, 3) true .box, ((mkRat (10435923017) 50000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (197942228729) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (7290949063) 8000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (78225091301) 100000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (36454815217) 40000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (420883652239) 500000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (31764212129) 50000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (10334381209) 15625000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (136074867739) 250000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (3307022781) 5000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (898567) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (161484171271) 200000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (139471128653) 250000000000)))], #[⟨.relation (.fan (0, 3, 7) 8), [35, 27, 11], ⟨areaIndex (0, 3, 8), false, ((mkRat (725369) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [24, 2, 16, 8, 37], ⟨areaIndex (1, 3, 4), true, ((mkRat (90271) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [25, 2, 17, 8, 40], ⟨areaIndex (0, 4, 8), true, ((mkRat (439199) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [26, 48, 30, 8, 45], ⟨areaIndex (0, 4, 9), true, ((mkRat (57819) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [26, 17, 30, 47, 45], ⟨areaIndex (1, 4, 9), true, ((mkRat (53351) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [24, 30, 26, 29, 45], ⟨areaIndex (4, 7, 9), true, ((mkRat (131193) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [27, 3, 15, 11, 35], ⟨areaIndex (1, 7, 8), true, ((mkRat (93479) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [25, 18, 30, 15, 26, 52, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (19897) 125000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [8, 18, 24, 4, 10, 50, 37], ⟨areaIndex (1, 3, 9), true, ((mkRat (297383) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [8, 31, 26, 11, 49, 27, 36], ⟨areaIndex (4, 7, 8), true, ((mkRat (75639) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 51, 8, 18, 2, 28, 40], ⟨areaIndex (0, 7, 9), true, ((mkRat (253583) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [24, 8, 35], ⟨areaIndex (0, 4, 7), true, ((mkRat (365401) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [24, 8, 37], ⟨areaIndex (0, 3, 7), true, ((mkRat (1827) 2500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [25, 8, 38], ⟨areaIndex (0, 3, 8), true, ((mkRat (96351) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [26, 8, 36], ⟨areaIndex (0, 4, 9), true, ((mkRat (6473) 25000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [51, 50, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (66179) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [30, 50, 19], ⟨areaIndex (1, 4, 8), true, ((mkRat (146351) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 53, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (43147) 125000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 53, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (43147) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 9, true⟩, [35, 27, 11, 59, 4, 54, 18], ⟨areaIndex (1, 8, 9), true, ((mkRat (120363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 2, 4, false⟩, [35, 27, 11, 59, 6, 42, 43], ⟨areaIndex (2, 4, 8), false, ((mkRat (740987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 3, 4, false⟩, [35, 27, 11, 59, 8, 44], ⟨areaIndex (3, 4, 8), false, ((mkRat (13647) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 7, true⟩, [39, 20, 14, 13, 61, 22, 24], ⟨areaIndex (4, 6, 7), true, ((mkRat (87441) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [43, 68, 23, 21, 0, 2, 3], ⟨areaIndex (0, 1, 6), true, ((mkRat (78131) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 1, true⟩, [44, 55, 27, 63, 1, 2, 3], ⟨areaIndex (0, 1, 8), true, ((mkRat (5299) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [67, 30, 53, 26, 1, 2, 70], ⟨areaIndex (0, 1, 9), true, ((mkRat (88023) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, true⟩, [67, 30, 53, 26, 34, 46], ⟨areaIndex (0, 3, 9), false, ((mkRat (388031) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [67, 30, 53, 26, 47, 62], ⟨areaIndex (1, 4, 9), true, ((mkRat (111383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [67, 30, 53, 26, 24, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (144007) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [74, 73, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (34839) 100000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [30, 73, 65], ⟨areaIndex (1, 4, 8), true, ((mkRat (162373) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [58, 2, 57, 1, 34], ⟨areaIndex (0, 1, 7), true, ((mkRat (46289) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [24, 2, 75, 8, 37], ⟨areaIndex (1, 3, 4), true, ((mkRat (108319) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [26, 76, 30, 78, 67], ⟨areaIndex (1, 4, 9), true, ((mkRat (64571) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [63, 56, 30, 58, 26, 11, 37], ⟨areaIndex (3, 8, 9), true, ((mkRat (90053) 500000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [8, 18, 24, 71, 58, 79, 37], ⟨areaIndex (1, 3, 9), true, ((mkRat (334367) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [8, 31, 26, 11, 60, 27, 72], ⟨areaIndex (4, 7, 8), true, ((mkRat (155797) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 74, 8, 18, 2, 64, 40], ⟨areaIndex (0, 7, 9), true, ((mkRat (135401) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 30, 8, 65, 2, 80, 40], ⟨areaIndex (0, 8, 9), true, ((mkRat (51063) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [78, 34, 32], ⟨areaIndex (0, 1, 3), false, ((mkRat (23911) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [63, 8, 38], ⟨areaIndex (0, 3, 8), true, ((mkRat (22579) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [26, 8, 72], ⟨areaIndex (0, 4, 9), true, ((mkRat (265109) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [30, 87, 84], ⟨areaIndex (0, 4, 8), true, ((mkRat (38339) 62500))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [74, 79, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (366149) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [30, 79, 65], ⟨areaIndex (1, 4, 8), true, ((mkRat (68501) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 80, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (183053) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 80, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (183053) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [85, 14, 9, 69, 57, 89, 24], ⟨areaIndex (4, 6, 7), true, ((mkRat (19097) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 9, true⟩, [35, 27, 11, 86, 71, 81, 18], ⟨areaIndex (1, 8, 9), true, ((mkRat (15763) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [43, 93, 23, 21, 0, 2, 77], ⟨areaIndex (0, 1, 6), true, ((mkRat (160953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [44, 82, 27, 91, 34, 37], ⟨areaIndex (0, 4, 8), false, ((mkRat (840193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [44, 74, 92, 26, 1, 2, 77], ⟨areaIndex (0, 1, 9), true, ((mkRat (181213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [67, 30, 80, 26, 8, 88], ⟨areaIndex (0, 4, 9), true, ((mkRat (66511) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [67, 30, 80, 26, 78, 90], ⟨areaIndex (1, 4, 9), true, ((mkRat (132167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [67, 30, 80, 26, 24, 82], ⟨areaIndex (4, 7, 9), true, ((mkRat (144777) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [30, 98, 84], ⟨areaIndex (0, 4, 8), true, ((mkRat (614359) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [100, 99, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (46243) 125000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [30, 99, 94], ⟨areaIndex (1, 4, 8), true, ((mkRat (351271) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [24, 2, 102, 8, 37], ⟨areaIndex (1, 3, 4), true, ((mkRat (4557) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [26, 101, 30, 8, 67], ⟨areaIndex (0, 4, 9), true, ((mkRat (266203) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [26, 103, 30, 104, 67], ⟨areaIndex (1, 4, 9), true, ((mkRat (137481) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [91, 83, 30, 58, 26, 11, 37], ⟨areaIndex (3, 8, 9), true, ((mkRat (192847) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [8, 18, 24, 97, 58, 106, 37], ⟨areaIndex (1, 3, 9), true, ((mkRat (344989) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [8, 31, 26, 11, 105, 27, 72], ⟨areaIndex (4, 7, 8), true, ((mkRat (15667) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 100, 8, 18, 2, 92, 40], ⟨areaIndex (0, 7, 9), true, ((mkRat (274221) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 30, 8, 94, 2, 107, 40], ⟨areaIndex (0, 8, 9), true, ((mkRat (265337) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [104, 34, 32], ⟨areaIndex (0, 1, 3), false, ((mkRat (92841) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [91, 8, 96], ⟨areaIndex (0, 3, 8), true, ((mkRat (118521) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [30, 105, 111], ⟨areaIndex (0, 4, 8), true, ((mkRat (31227) 50000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [100, 106, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (187629) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [30, 106, 94], ⟨areaIndex (1, 4, 8), true, ((mkRat (71317) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 107, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (378847) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 107, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (378847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [112, 14, 9, 95, 57, 115, 24], ⟨areaIndex (4, 6, 7), true, ((mkRat (9777) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 9, true⟩, [35, 27, 11, 113, 97, 108, 18], ⟨areaIndex (1, 8, 9), true, ((mkRat (25543) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [43, 119, 23, 21, 0, 2, 77], ⟨areaIndex (0, 1, 6), true, ((mkRat (40473) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [44, 109, 27, 117, 34, 37], ⟨areaIndex (0, 4, 8), false, ((mkRat (838957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [44, 100, 118, 26, 1, 2, 77], ⟨areaIndex (0, 1, 9), true, ((mkRat (90757) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [67, 30, 107, 26, 8, 114], ⟨areaIndex (0, 4, 9), true, ((mkRat (133969) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [67, 30, 107, 26, 104, 116], ⟨areaIndex (1, 4, 9), true, ((mkRat (69193) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [67, 30, 107, 26, 24, 109], ⟨areaIndex (4, 7, 9), true, ((mkRat (72463) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [30, 124, 111], ⟨areaIndex (0, 4, 8), true, ((mkRat (25051) 40000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [126, 125, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (47039) 125000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [30, 125, 120], ⟨areaIndex (1, 4, 8), true, ((mkRat (359101) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [113, 2, 127, 1, 34], ⟨areaIndex (0, 1, 8), true, ((mkRat (60609) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [24, 2, 128, 8, 37], ⟨areaIndex (1, 3, 4), true, ((mkRat (231163) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [26, 127, 30, 8, 67], ⟨areaIndex (0, 4, 9), true, ((mkRat (268233) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [26, 129, 30, 131, 67], ⟨areaIndex (1, 4, 9), true, ((mkRat (17493) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [117, 110, 30, 58, 26, 11, 37], ⟨areaIndex (3, 8, 9), true, ((mkRat (99027) 500000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [8, 18, 24, 123, 58, 133, 37], ⟨areaIndex (1, 3, 9), true, ((mkRat (347193) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [8, 31, 26, 11, 132, 27, 72], ⟨areaIndex (4, 7, 8), true, ((mkRat (156913) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 126, 8, 18, 2, 118, 40], ⟨areaIndex (0, 7, 9), true, ((mkRat (55221) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 30, 8, 120, 2, 134, 40], ⟨areaIndex (0, 8, 9), true, ((mkRat (134189) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [131, 34, 32], ⟨areaIndex (0, 1, 3), false, ((mkRat (368051) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [117, 8, 122], ⟨areaIndex (0, 3, 8), true, ((mkRat (488061) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [30, 132, 138], ⟨areaIndex (0, 4, 8), true, ((mkRat (629611) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [126, 133, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (37787) 100000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [30, 133, 120], ⟨areaIndex (1, 4, 8), true, ((mkRat (360659) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 134, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (192027) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 134, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (192027) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [139, 14, 9, 121, 57, 142, 24], ⟨areaIndex (4, 6, 7), true, ((mkRat (245993) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 9, true⟩, [35, 27, 11, 140, 123, 135, 18], ⟨areaIndex (1, 8, 9), true, ((mkRat (127971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [43, 146, 23, 21, 0, 2, 77], ⟨areaIndex (0, 1, 6), true, ((mkRat (3243) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [44, 136, 27, 144, 34, 37], ⟨areaIndex (0, 4, 8), false, ((mkRat (209613) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [67, 30, 134, 26, 1, 2, 130], ⟨areaIndex (0, 1, 9), true, ((mkRat (22817) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [67, 30, 134, 26, 8, 141], ⟨areaIndex (0, 4, 9), true, ((mkRat (134401) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [67, 30, 134, 26, 131, 143], ⟨areaIndex (1, 4, 9), true, ((mkRat (140209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [67, 30, 134, 26, 24, 136], ⟨areaIndex (4, 7, 9), true, ((mkRat (144967) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [30, 151, 138], ⟨areaIndex (0, 4, 8), true, ((mkRat (31509) 50000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [153, 152, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (5909) 15625))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [30, 152, 147], ⟨areaIndex (1, 4, 8), true, ((mkRat (18059) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [140, 2, 154, 1, 34], ⟨areaIndex (0, 1, 8), true, ((mkRat (30597) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [24, 2, 155, 8, 37], ⟨areaIndex (1, 3, 4), true, ((mkRat (92853) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [26, 154, 30, 8, 67], ⟨areaIndex (0, 4, 9), true, ((mkRat (268899) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [26, 156, 30, 158, 67], ⟨areaIndex (1, 4, 9), true, ((mkRat (35157) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [144, 137, 30, 58, 26, 11, 37], ⟨areaIndex (3, 8, 9), true, ((mkRat (40083) 200000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [8, 18, 24, 150, 58, 160, 37], ⟨areaIndex (1, 3, 9), true, ((mkRat (8713) 25000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [8, 31, 26, 11, 159, 27, 72], ⟨areaIndex (4, 7, 8), true, ((mkRat (156993) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 153, 8, 18, 2, 145, 40], ⟨areaIndex (0, 7, 9), true, ((mkRat (138431) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 30, 8, 147, 2, 161, 40], ⟨areaIndex (0, 8, 9), true, ((mkRat (269077) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [158, 34, 32], ⟨areaIndex (0, 1, 3), false, ((mkRat (734163) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [144, 8, 149], ⟨areaIndex (0, 3, 8), true, ((mkRat (493773) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [30, 159, 165], ⟨areaIndex (0, 4, 8), true, ((mkRat (9859) 15625))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [153, 160, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (75719) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [30, 160, 147], ⟨areaIndex (1, 4, 8), true, ((mkRat (361599) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 161, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (77283) 200000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 161, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (77283) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [166, 14, 9, 148, 57, 169, 24], ⟨areaIndex (4, 6, 7), true, ((mkRat (61609) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 9, true⟩, [35, 27, 11, 167, 150, 162, 18], ⟨areaIndex (1, 8, 9), true, ((mkRat (128211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [43, 173, 23, 21, 0, 2, 77], ⟨areaIndex (0, 1, 6), true, ((mkRat (162223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [44, 163, 27, 171, 34, 37], ⟨areaIndex (0, 4, 8), false, ((mkRat (838223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [67, 30, 161, 26, 1, 2, 157], ⟨areaIndex (0, 1, 9), true, ((mkRat (36607) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [67, 30, 161, 26, 8, 168], ⟨areaIndex (0, 4, 9), true, ((mkRat (134517) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [67, 30, 161, 26, 158, 170], ⟨areaIndex (1, 4, 9), true, ((mkRat (1407) 10000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [67, 30, 161, 26, 24, 163], ⟨areaIndex (4, 7, 9), true, ((mkRat (144981) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [30, 178, 165], ⟨areaIndex (0, 4, 8), true, ((mkRat (631111) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [180, 179, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (378681) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [30, 179, 174], ⟨areaIndex (1, 4, 8), true, ((mkRat (361911) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [167, 2, 181, 1, 34], ⟨areaIndex (0, 1, 8), true, ((mkRat (306891) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [24, 2, 182, 8, 37], ⟨areaIndex (1, 3, 4), true, ((mkRat (46479) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [26, 181, 30, 8, 67], ⟨areaIndex (0, 4, 9), true, ((mkRat (269057) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [26, 183, 30, 185, 67], ⟨areaIndex (1, 4, 9), true, ((mkRat (70421) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [171, 164, 30, 58, 26, 11, 37], ⟨areaIndex (3, 8, 9), true, ((mkRat (201451) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [8, 18, 24, 177, 58, 187, 37], ⟨areaIndex (1, 3, 9), true, ((mkRat (349071) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [8, 31, 26, 11, 186, 27, 72], ⟨areaIndex (4, 7, 8), true, ((mkRat (39253) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 180, 8, 18, 2, 172, 40], ⟨areaIndex (0, 7, 9), true, ((mkRat (277203) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 30, 8, 174, 2, 188, 40], ⟨areaIndex (0, 8, 9), true, ((mkRat (269567) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [185, 34, 32], ⟨areaIndex (0, 1, 3), false, ((mkRat (366819) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [171, 8, 176], ⟨areaIndex (0, 3, 8), true, ((mkRat (496363) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [30, 186, 192], ⟨areaIndex (0, 4, 8), true, ((mkRat (78953) 125000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [180, 187, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (378823) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [30, 187, 174], ⟨areaIndex (1, 4, 8), true, ((mkRat (362053) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 188, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (387451) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 188, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (387451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [193, 14, 9, 175, 57, 196, 24], ⟨areaIndex (4, 6, 7), true, ((mkRat (246567) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 9, true⟩, [35, 27, 11, 194, 177, 189, 18], ⟨areaIndex (1, 8, 9), true, ((mkRat (64159) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [43, 200, 23, 21, 0, 2, 77], ⟨areaIndex (0, 1, 6), true, ((mkRat (40561) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [44, 190, 27, 198, 34, 37], ⟨areaIndex (0, 4, 8), false, ((mkRat (419061) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [67, 30, 188, 26, 1, 2, 184], ⟨areaIndex (0, 1, 9), true, ((mkRat (22899) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [67, 30, 188, 26, 8, 195], ⟨areaIndex (0, 4, 9), true, ((mkRat (53829) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [67, 30, 188, 26, 185, 197], ⟨areaIndex (1, 4, 9), true, ((mkRat (70433) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [67, 30, 188, 26, 24, 190], ⟨areaIndex (4, 7, 9), true, ((mkRat (18123) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [30, 205, 192], ⟨areaIndex (0, 4, 8), true, ((mkRat (19741) 31250))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [207, 206, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (7577) 20000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [30, 206, 201], ⟨areaIndex (1, 4, 8), true, ((mkRat (45273) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [194, 2, 208, 1, 34], ⟨areaIndex (0, 1, 8), true, ((mkRat (307383) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [24, 2, 209, 8, 37], ⟨areaIndex (1, 3, 4), true, ((mkRat (232483) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [26, 208, 30, 8, 67], ⟨areaIndex (0, 4, 9), true, ((mkRat (6729) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [26, 210, 30, 212, 67], ⟨areaIndex (1, 4, 9), true, ((mkRat (140919) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [198, 191, 30, 58, 26, 11, 37], ⟨areaIndex (3, 8, 9), true, ((mkRat (201911) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [8, 18, 24, 204, 58, 214, 37], ⟨areaIndex (1, 3, 9), true, ((mkRat (87313) 250000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [8, 31, 26, 11, 213, 27, 72], ⟨areaIndex (4, 7, 8), true, ((mkRat (4907) 31250))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 207, 8, 18, 2, 199, 40], ⟨areaIndex (0, 7, 9), true, ((mkRat (5547) 20000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 30, 8, 201, 2, 215, 40], ⟨areaIndex (0, 8, 9), true, ((mkRat (53957) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [212, 34, 32], ⟨areaIndex (0, 1, 3), false, ((mkRat (366731) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [198, 8, 203], ⟨areaIndex (0, 3, 8), true, ((mkRat (199) 400))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [30, 213, 219], ⟨areaIndex (0, 4, 8), true, ((mkRat (126389) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [207, 214, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (378903) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [30, 214, 201], ⟨areaIndex (1, 4, 8), true, ((mkRat (362237) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 215, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (387911) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 215, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (387911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [220, 14, 9, 202, 57, 223, 24], ⟨areaIndex (4, 6, 7), true, ((mkRat (246611) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 9, true⟩, [35, 27, 11, 221, 204, 216, 18], ⟨areaIndex (1, 8, 9), true, ((mkRat (4011) 31250))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [43, 227, 23, 21, 0, 2, 77], ⟨areaIndex (0, 1, 6), true, ((mkRat (162251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [44, 217, 27, 225, 34, 37], ⟨areaIndex (0, 4, 8), false, ((mkRat (419039) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [67, 30, 215, 26, 1, 2, 211], ⟨areaIndex (0, 1, 9), true, ((mkRat (7331) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [67, 30, 215, 26, 8, 222], ⟨areaIndex (0, 4, 9), true, ((mkRat (269199) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [67, 30, 215, 26, 212, 224], ⟨areaIndex (1, 4, 9), true, ((mkRat (2202) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [67, 30, 215, 26, 24, 217], ⟨areaIndex (4, 7, 9), true, ((mkRat (72493) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [30, 232, 219], ⟨areaIndex (0, 4, 8), true, ((mkRat (39499) 62500))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [234, 233, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (189457) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [30, 233, 228], ⟨areaIndex (1, 4, 8), true, ((mkRat (9057) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [221, 2, 235, 1, 34], ⟨areaIndex (0, 1, 8), true, ((mkRat (153801) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [24, 2, 236, 8, 37], ⟨areaIndex (1, 3, 4), true, ((mkRat (465033) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [26, 235, 30, 8, 67], ⟨areaIndex (0, 4, 9), true, ((mkRat (134603) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [26, 237, 30, 239, 67], ⟨areaIndex (1, 4, 9), true, ((mkRat (70473) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [225, 218, 30, 58, 26, 11, 37], ⟨areaIndex (3, 8, 9), true, ((mkRat (202113) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [8, 18, 24, 231, 58, 241, 37], ⟨areaIndex (1, 3, 9), true, ((mkRat (349337) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [8, 31, 26, 11, 240, 27, 72], ⟨areaIndex (4, 7, 8), true, ((mkRat (15703) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 234, 8, 18, 2, 226, 40], ⟨areaIndex (0, 7, 9), true, ((mkRat (34677) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 30, 8, 228, 2, 242, 40], ⟨areaIndex (0, 8, 9), true, ((mkRat (134931) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [239, 34, 32], ⟨areaIndex (0, 1, 3), false, ((mkRat (146679) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [225, 8, 230], ⟨areaIndex (0, 3, 8), true, ((mkRat (124501) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [30, 240, 246], ⟨areaIndex (0, 4, 8), true, ((mkRat (158017) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [234, 241, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (94733) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [30, 241, 228], ⟨areaIndex (1, 4, 8), true, ((mkRat (181149) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 242, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (388113) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 242, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (388113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [247, 14, 9, 229, 57, 250, 24], ⟨areaIndex (4, 6, 7), true, ((mkRat (98651) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 9, true⟩, [35, 27, 11, 248, 231, 243, 18], ⟨areaIndex (1, 8, 9), true, ((mkRat (128369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [43, 254, 23, 21, 0, 2, 77], ⟨areaIndex (0, 1, 6), true, ((mkRat (81127) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [44, 244, 27, 252, 34, 37], ⟨areaIndex (0, 4, 8), false, ((mkRat (419029) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [67, 30, 242, 26, 1, 2, 238], ⟨areaIndex (0, 1, 9), true, ((mkRat (183313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [67, 30, 242, 26, 8, 249], ⟨areaIndex (0, 4, 9), true, ((mkRat (13461) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [67, 30, 242, 26, 239, 251], ⟨areaIndex (1, 4, 9), true, ((mkRat (140949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [67, 30, 242, 26, 24, 244], ⟨areaIndex (4, 7, 9), true, ((mkRat (144987) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [30, 259, 246], ⟨areaIndex (0, 4, 8), true, ((mkRat (316041) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [261, 260, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (47367) 125000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [30, 260, 255], ⟨areaIndex (1, 4, 8), true, ((mkRat (181159) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [24, 2, 263, 8, 37], ⟨areaIndex (1, 3, 4), true, ((mkRat (14533) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [26, 262, 30, 8, 67], ⟨areaIndex (0, 4, 9), true, ((mkRat (269223) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [26, 264, 30, 265, 67], ⟨areaIndex (1, 4, 9), true, ((mkRat (140957) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [252, 245, 30, 58, 26, 11, 37], ⟨areaIndex (3, 8, 9), true, ((mkRat (202203) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [8, 18, 24, 258, 58, 267, 37], ⟨areaIndex (1, 3, 9), true, ((mkRat (559) 1600))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 261, 8, 18, 2, 253, 40], ⟨areaIndex (0, 7, 9), true, ((mkRat (55489) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 30, 8, 255, 2, 268, 40], ⟨areaIndex (0, 8, 9), true, ((mkRat (269899) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [265, 34, 32], ⟨areaIndex (0, 1, 3), false, ((mkRat (183343) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [252, 8, 257], ⟨areaIndex (0, 3, 8), true, ((mkRat (249113) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [30, 266, 271], ⟨areaIndex (0, 4, 8), true, ((mkRat (316061) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [261, 267, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (5921) 15625))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [30, 267, 255], ⟨areaIndex (1, 4, 8), true, ((mkRat (181163) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 268, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (388203) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 268, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (388203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [272, 14, 9, 256, 8, 265], ⟨areaIndex (3, 4, 6), true, ((mkRat (179213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [272, 14, 9, 256, 57, 275, 24], ⟨areaIndex (4, 6, 7), true, ((mkRat (493267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [272, 14, 9, 256, 274, 276, 277], ⟨areaIndex (4, 6, 8), true, ((mkRat (50283) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 9, true⟩, [35, 27, 11, 273, 258, 269, 18], ⟨areaIndex (1, 8, 9), true, ((mkRat (128377) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [43, 280, 23, 21, 0, 2, 77], ⟨areaIndex (0, 1, 6), true, ((mkRat (32451) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [67, 30, 268, 26, 8, 274], ⟨areaIndex (0, 4, 9), true, ((mkRat (26923) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [67, 30, 268, 26, 265, 276], ⟨areaIndex (1, 4, 9), true, ((mkRat (70479) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [30, 284, 271], ⟨areaIndex (0, 4, 8), true, ((mkRat (632129) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [261, 285, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (75789) 200000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [30, 285, 282], ⟨areaIndex (1, 4, 8), true, ((mkRat (72467) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [20, 21, 279], ⟨areaIndex (2, 3, 4), true, ((mkRat (365213) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [24, 2, 287, 8, 37], ⟨areaIndex (1, 3, 4), true, ((mkRat (93013) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 8⟩), [21, 286, 281, 6, 66], ⟨areaIndex (0, 4, 6), true, ((mkRat (301103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [26, 286, 30, 8, 67], ⟨areaIndex (0, 4, 9), true, ((mkRat (269231) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [26, 288, 30, 290, 67], ⟨areaIndex (1, 4, 9), true, ((mkRat (140961) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [277, 270, 30, 58, 26, 11, 37], ⟨areaIndex (3, 8, 9), true, ((mkRat (202243) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [8, 31, 26, 11, 292, 27, 72], ⟨areaIndex (4, 7, 8), true, ((mkRat (157033) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 261, 8, 18, 2, 278, 40], ⟨areaIndex (0, 7, 9), true, ((mkRat (138729) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [290, 34, 32], ⟨areaIndex (0, 1, 3), false, ((mkRat (733363) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [289, 33, 34], ⟨areaIndex (0, 2, 4), false, ((mkRat (833217) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [261, 293, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (94737) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 294, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (388243) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 294, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (388243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [297, 14, 9, 283, 8, 290], ⟨areaIndex (3, 4, 6), true, ((mkRat (11201) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [297, 14, 9, 283, 57, 299, 24], ⟨areaIndex (4, 6, 7), true, ((mkRat (61659) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [34, 302, 291, 9, 58, 24], ⟨areaIndex (3, 6, 7), true, ((mkRat (39509) 200000))⟩⟩]⟩,
   ⟨[⟨.endpoint 298 (0, 2, 4) true, [((mkRat (833217) 1000000), []), (-1, [1])]⟩,
    ⟨.endpoint 297 (0, 1, 3) false, [((mkRat (733363) 1000000), []), (-1, [0])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 289 (2, 3, 4) true, [((mkRat (634787) 1000000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 24 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 290 (1, 3, 4) true, [((mkRat (106987) 200000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 299 (1, 4, 7) false, [((mkRat (-94737) 250000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 7 (0, 2, 6) true, [((mkRat (-93) 1000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 304 (3, 6, 7) false, [((mkRat (-39509) 200000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 303 (4, 6, 7) true, [((mkRat (-61659) 125000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 283 (0, 1, 6) false, [((mkRat (-32451) 200000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 295 (4, 7, 8) false, [((mkRat (-157033) 1000000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 300 (3, 4, 8) false, [((mkRat (-1388243) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 301 (3, 7, 9) true, [((mkRat (-388243) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 26 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 30 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 31 (7, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [8, 11]), (1, [8, 13]), (1, [9, 10]), (-1, [9, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 14 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 18 (1, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [0, 8]), (1, [0, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 21 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 23 (2, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 9]), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 9 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 27 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 296 (0, 7, 9) true, [((mkRat (-138729) 500000), []), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 12 (1, 2, 3) true, [((mkRat (-279) 1000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 20 (2, 3, 6) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 7]), (-1, [2, 6]), (1, [7])]⟩],
    [⟨0, 1, false, ((mkRat (833217) 1000000))⟩,
    ⟨1, 0, false, ((mkRat (733363) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (126813) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (784521) 1000000))⟩,
    ⟨4, 2, false, ((mkRat (205211) 1000000))⟩,
    ⟨4, 8, true, ((mkRat (179831) 200000))⟩,
    ⟨4, 9, true, ((mkRat (28007) 31250))⟩,
    ⟨5, 0, false, ((mkRat (132543) 200000))⟩,
    ⟨6, 0, false, ((mkRat (581089) 1000000))⟩,
    ⟨7, 7, true, ((mkRat (118543) 1000000))⟩,
    ⟨8, 6, false, ((mkRat (195039) 250000))⟩,
    ⟨9, 7, false, ((mkRat (435091) 1000000))⟩,
    ⟨10, 6, true, ((mkRat (11169) 40000))⟩,
    ⟨11, 11, false, ((mkRat (410081) 500000))⟩,
    ⟨12, 10, true, ((mkRat (733641) 1000000))⟩,
    ⟨12, 11, true, ((mkRat (326283) 500000))⟩,
    ⟨13, 12, false, ((mkRat (56793) 100000))⟩,
    ⟨14, 12, true, ((mkRat (404083) 1000000))⟩,
    ⟨14, 13, true, ((mkRat (81571) 125000))⟩,
    ⟨15, 13, false, ((mkRat (814389) 1000000))⟩,
    ⟨16, 11, false, ((mkRat (405851) 500000))⟩,
    ⟨17, 7, false, ((mkRat (76627) 200000))⟩,
    ⟨18, 13, true, ((mkRat (139717) 200000))⟩,
    ⟨19, 6, true, ((mkRat (393577) 1000000))⟩,
    ⟨20, 6, false, ((mkRat (774079) 1000000))⟩,
    ⟨21, 7, true, ((mkRat (66461) 500000))⟩,
    ⟨22, 1, true, ((mkRat (56649) 125000))⟩,
    ⟨22, 2, true, ((mkRat (118543) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (40011) 250000))⟩,
    ⟨3, 1, false, ((mkRat (189341) 250000))⟩,
    ⟨4, 2, false, ((mkRat (173767) 1000000))⟩,
    ⟨4, 3, false, ((mkRat (53167) 250000))⟩,
    ⟨4, 8, true, ((mkRat (59211) 62500))⟩,
    ⟨4, 9, true, ((mkRat (118097) 125000))⟩,
    ⟨6, 0, false, ((mkRat (559371) 1000000))⟩,
    ⟨23, 10, false, ((mkRat (894493) 1000000))⟩,
    ⟨12, 10, true, ((mkRat (194983) 250000))⟩,
    ⟨12, 11, true, ((mkRat (691481) 1000000))⟩,
    ⟨13, 12, false, ((mkRat (111909) 200000))⟩,
    ⟨14, 12, true, ((mkRat (442423) 1000000))⟩,
    ⟨15, 13, false, ((mkRat (800979) 1000000))⟩,
    ⟨16, 11, false, ((mkRat (198887) 250000))⟩,
    ⟨17, 7, false, ((mkRat (314607) 1000000))⟩,
    ⟨18, 0, false, ((mkRat (520087) 1000000))⟩,
    ⟨18, 12, false, ((mkRat (558437) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (184691) 250000))⟩,
    ⟨19, 6, true, ((mkRat (90793) 200000))⟩,
    ⟨20, 6, false, ((mkRat (740699) 1000000))⟩,
    ⟨21, 7, true, ((mkRat (73407) 500000))⟩,
    ⟨24, 12, false, ((mkRat (277061) 500000))⟩,
    ⟨22, 1, true, ((mkRat (535199) 1000000))⟩,
    ⟨22, 2, true, ((mkRat (61397) 500000))⟩,
    ⟨2, 0, true, ((mkRat (437301) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (2794) 15625))⟩,
    ⟨3, 1, false, ((mkRat (182671) 250000))⟩,
    ⟨25, 1, false, ((mkRat (34807) 50000))⟩,
    ⟨4, 2, false, ((mkRat (154879) 1000000))⟩,
    ⟨4, 3, false, ((mkRat (52213) 250000))⟩,
    ⟨4, 8, true, ((mkRat (242491) 250000))⟩,
    ⟨4, 9, true, ((mkRat (193583) 200000))⟩,
    ⟨26, 7, true, ((mkRat (173017) 1000000))⟩,
    ⟨23, 10, false, ((mkRat (446991) 500000))⟩,
    ⟨12, 10, true, ((mkRat (812801) 1000000))⟩,
    ⟨12, 11, true, ((mkRat (708829) 1000000))⟩,
    ⟨14, 12, true, ((mkRat (94229) 200000))⟩,
    ⟨15, 13, false, ((mkRat (78639) 100000))⟩,
    ⟨16, 11, false, ((mkRat (781327) 1000000))⟩,
    ⟨17, 6, false, ((mkRat (347843) 500000))⟩,
    ⟨17, 7, false, ((mkRat (16331) 62500))⟩,
    ⟨18, 0, false, ((mkRat (224411) 500000))⟩,
    ⟨18, 8, true, ((mkRat (491273) 500000))⟩,
    ⟨18, 9, false, ((mkRat (61303) 62500))⟩,
    ⟨18, 12, false, ((mkRat (120657) 250000))⟩,
    ⟨18, 13, true, ((mkRat (780297) 1000000))⟩,
    ⟨19, 6, true, ((mkRat (535077) 1000000))⟩,
    ⟨20, 6, false, ((mkRat (21321) 31250))⟩],
    [((mkRat (437301) 1000000), (mkRat (224411) 500000)), ((mkRat (535199) 1000000), (mkRat (34807) 50000)), ((mkRat (61397) 500000), (mkRat (154879) 1000000)), ((mkRat (2794) 15625), (mkRat (52213) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (535077) 1000000), (mkRat (21321) 31250)), ((mkRat (173017) 1000000), (mkRat (16331) 62500)), ((mkRat (491273) 500000), 1), ((mkRat (193583) 200000), (mkRat (61303) 62500)), ((mkRat (812801) 1000000), (mkRat (446991) 500000)), ((mkRat (708829) 1000000), (mkRat (781327) 1000000)), ((mkRat (94229) 200000), (mkRat (120657) 250000)), ((mkRat (780297) 1000000), (mkRat (78639) 100000))]⟩⟩

def mmmm_node_rpppmmpmmEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-2104606091) 31250000000)),
    .box (0, 3, 8) true ((mkRat (-285184980911) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-176387014497) 250000000000)),
    .box (0, 4, 6) false ((mkRat (-3753943811) 7812500000)),
    .box (0, 4, 8) false ((mkRat (-162404823349) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-7672646893) 25000000000)),
    .box (0, 7, 9) true ((mkRat (-146646493809) 500000000000)),
    .box (0, 8, 9) true ((mkRat (-257135894541) 1000000000000)),
    .box (1, 2, 8) true ((mkRat (-500760204173) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-77773065943) 200000000000)),
    .box (1, 3, 8) true ((mkRat (-498924164343) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-93992954947) 200000000000)),
    .box (1, 6, 7) true ((mkRat (-57106544501) 125000000000)),
    .box (1, 6, 8) true ((mkRat (-288345427661) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (-53143317169) 200000000000)),
    .box (1, 7, 8) false ((mkRat (-43628794907) 500000000000)),
    .box (1, 8, 9) true ((mkRat (-21789397667) 200000000000)),
    .box (2, 4, 8) false ((mkRat (-57758108219) 125000000000)),
    .box (2, 4, 9) false ((mkRat (-19404295567) 125000000000)),
    .box (2, 6, 8) false ((mkRat (66882240637) 1000000000000)),
    .box (2, 6, 9) true ((mkRat (44858563433) 500000000000)),
    .box (2, 7, 8) true ((mkRat (34819061321) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (-99986945381) 250000000000)),
    .box (2, 8, 9) true ((mkRat (-48474745153) 200000000000)),
    .box (3, 6, 8) false ((mkRat (-156084269617) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (-67829818987) 500000000000)),
    .box (4, 6, 8) true ((mkRat (-77073341819) 250000000000)),
    .box (4, 6, 9) true ((mkRat (-22436273503) 250000000000))],
   .unsigned (6, 7, 8) ((mkRat (44759939319) 500000000000)) ((mkRat (57993666583) 1000000000000))⟩

def mmmm_node_rpppmmpmmStage0Input : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205047) 1000000), (mkRat (834421) 1000000)), ((mkRat (1778) 15625), (mkRat (582673) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (825791) 1000000)), ((mkRat (191877) 500000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821177) 1000000))]

def mmmm_node_rpppmmpmmStage0Facts0 : List SFact := (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))))))))

def mmmm_node_rpppmmpmmStage0SignData1 : List SignStep := (mmmm_node_rpppmmpmmStage0.signs.drop 0).take 8
def mmmm_node_rpppmmpmmStage0Facts1 : List SFact := mmmm_node_rpppmmpmmStage0SignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmpmmStage0Facts0
theorem mmmm_node_rpppmmpmmStage0Signs1_checked :
    replaySigns .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts0 mmmm_node_rpppmmpmmStage0SignData1 = some mmmm_node_rpppmmpmmStage0Facts1 := by
  decide +kernel

def mmmm_node_rpppmmpmmStage0SignData2 : List SignStep := (mmmm_node_rpppmmpmmStage0.signs.drop 8).take 8
def mmmm_node_rpppmmpmmStage0Facts2 : List SFact := mmmm_node_rpppmmpmmStage0SignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmpmmStage0Facts1
theorem mmmm_node_rpppmmpmmStage0Signs2_checked :
    replaySigns .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts1 mmmm_node_rpppmmpmmStage0SignData2 = some mmmm_node_rpppmmpmmStage0Facts2 := by
  decide +kernel

def mmmm_node_rpppmmpmmStage0SignData3 : List SignStep := (mmmm_node_rpppmmpmmStage0.signs.drop 16).take 8
def mmmm_node_rpppmmpmmStage0Facts3 : List SFact := mmmm_node_rpppmmpmmStage0SignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmpmmStage0Facts2
theorem mmmm_node_rpppmmpmmStage0Signs3_checked :
    replaySigns .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts2 mmmm_node_rpppmmpmmStage0SignData3 = some mmmm_node_rpppmmpmmStage0Facts3 := by
  decide +kernel

def mmmm_node_rpppmmpmmStage0SignData4 : List SignStep := (mmmm_node_rpppmmpmmStage0.signs.drop 24).take 3
def mmmm_node_rpppmmpmmStage0Facts4 : List SFact := mmmm_node_rpppmmpmmStage0SignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmpmmStage0Facts3
theorem mmmm_node_rpppmmpmmStage0Signs4_checked :
    replaySigns .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts3 mmmm_node_rpppmmpmmStage0SignData4 = some mmmm_node_rpppmmpmmStage0Facts4 := by
  decide +kernel

theorem mmmm_node_rpppmmpmmStage0Signs_checked :
    replaySigns .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts0 mmmm_node_rpppmmpmmStage0.signs = some mmmm_node_rpppmmpmmStage0Facts4 := by
  change replaySigns .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts0 (mmmm_node_rpppmmpmmStage0SignData1 ++ (mmmm_node_rpppmmpmmStage0SignData2 ++ (mmmm_node_rpppmmpmmStage0SignData3 ++ (mmmm_node_rpppmmpmmStage0SignData4)))) = some mmmm_node_rpppmmpmmStage0Facts4
  simp only [replaySigns_append, mmmm_node_rpppmmpmmStage0Signs1_checked, mmmm_node_rpppmmpmmStage0Signs2_checked, mmmm_node_rpppmmpmmStage0Signs3_checked, mmmm_node_rpppmmpmmStage0Signs4_checked, Option.bind_some]

theorem mmmm_node_rpppmmpmmStage0Seeds0_checked :
    (listSlice mmmm_node_rpppmmpmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmmStage0Seeds1_checked :
    (listSlice mmmm_node_rpppmmpmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmmStage0Seeds2_checked :
    (listSlice mmmm_node_rpppmmpmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmmStage0Seeds3_checked :
    (listSlice mmmm_node_rpppmmpmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmmStage0Seeds4_checked :
    (listSlice mmmm_node_rpppmmpmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmmStage0Seeds5_checked :
    (listSlice mmmm_node_rpppmmpmmStage0.area.seeds (40,6)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmmStage0Seeds_checked : mmmm_node_rpppmmpmmStage0.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmpmmStage0Seeds0_checked, mmmm_node_rpppmmpmmStage0Seeds1_checked, mmmm_node_rpppmmpmmStage0Seeds2_checked, mmmm_node_rpppmmpmmStage0Seeds3_checked, mmmm_node_rpppmmpmmStage0Seeds4_checked, mmmm_node_rpppmmpmmStage0Seeds5_checked]

def mmmm_node_rpppmmpmmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (166876335021) 1000000000000))⟩,
    ⟨13, true, ((mkRat (408507) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (14277728157) 40000000000))⟩,
    ⟨19, true, ((mkRat (78383097639) 500000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (408503) 1000000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (23704284493) 25000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (1118256607) 2000000000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (65224017) 312500000))⟩,
    ⟨23, false, ((mkRat (10435923017) 50000000000))⟩,
    ⟨34, false, ((mkRat (197942228729) 200000000000))⟩,
    ⟨37, false, ((mkRat (7290949063) 8000000000))⟩,
    ⟨39, false, ((mkRat (78225091301) 100000000000))⟩,
    ⟨47, false, ((mkRat (36454815217) 40000000000))⟩,
    ⟨48, false, ((mkRat (420883652239) 500000000000))⟩,
    ⟨123, false, ((mkRat (31764212129) 50000000000))⟩,
    ⟨134, false, ((mkRat (10334381209) 15625000000))⟩,
    ⟨147, false, ((mkRat (136074867739) 250000000000))⟩,
    ⟨234, false, ((mkRat (3307022781) 5000000000))⟩,
    ⟨247, false, ((mkRat (898567) 1000000))⟩,
    ⟨347, false, ((mkRat (161484171271) 200000000000))⟩,
    ⟨348, false, ((mkRat (139471128653) 250000000000))⟩,
    ⟨38, false, ((mkRat (725369) 1000000))⟩,
    ⟨134, true, ((mkRat (90271) 250000))⟩,
    ⟨48, true, ((mkRat (439199) 1000000))⟩,
    ⟨49, true, ((mkRat (57819) 250000))⟩,
    ⟨149, true, ((mkRat (53351) 500000))⟩,
    ⟨479, true, ((mkRat (131193) 1000000))⟩,
    ⟨178, true, ((mkRat (93479) 1000000))⟩,
    ⟨389, true, ((mkRat (19897) 125000))⟩,
    ⟨139, true, ((mkRat (297383) 1000000))⟩,
    ⟨478, true, ((mkRat (75639) 500000))⟩,
    ⟨79, true, ((mkRat (253583) 1000000))⟩,
    ⟨47, true, ((mkRat (365401) 500000))⟩,
    ⟨37, true, ((mkRat (1827) 2500))⟩,
    ⟨38, true, ((mkRat (96351) 250000))⟩,
    ⟨49, true, ((mkRat (6473) 25000))⟩,
    ⟨147, true, ((mkRat (66179) 200000))⟩,
    ⟨148, true, ((mkRat (146351) 500000))⟩,
    ⟨348, true, ((mkRat (43147) 125000))⟩,
    ⟨379, true, ((mkRat (43147) 125000))⟩,
    ⟨189, true, ((mkRat (120363) 1000000))⟩,
    ⟨248, false, ((mkRat (740987) 1000000))⟩,
    ⟨348, false, ((mkRat (13647) 25000))⟩,
    ⟨467, true, ((mkRat (87441) 200000))⟩,
    ⟨16, true, ((mkRat (78131) 500000))⟩,
    ⟨18, true, ((mkRat (5299) 20000))⟩,
    ⟨19, true, ((mkRat (88023) 500000))⟩,
    ⟨39, false, ((mkRat (388031) 500000))⟩,
    ⟨149, true, ((mkRat (111383) 1000000))⟩,
    ⟨479, true, ((mkRat (144007) 1000000))⟩,
    ⟨147, true, ((mkRat (34839) 100000))⟩,
    ⟨148, true, ((mkRat (162373) 500000))⟩,
    ⟨17, true, ((mkRat (46289) 125000))⟩,
    ⟨134, true, ((mkRat (108319) 250000))⟩,
    ⟨149, true, ((mkRat (64571) 500000))⟩,
    ⟨389, true, ((mkRat (90053) 500000))⟩,
    ⟨139, true, ((mkRat (334367) 1000000))⟩,
    ⟨478, true, ((mkRat (155797) 1000000))⟩,
    ⟨79, true, ((mkRat (135401) 500000))⟩,
    ⟨89, true, ((mkRat (51063) 200000))⟩,
    ⟨13, false, ((mkRat (23911) 31250))⟩,
    ⟨38, true, ((mkRat (22579) 50000))⟩,
    ⟨49, true, ((mkRat (265109) 1000000))⟩,
    ⟨48, true, ((mkRat (38339) 62500))⟩,
    ⟨147, true, ((mkRat (366149) 1000000))⟩,
    ⟨148, true, ((mkRat (68501) 200000))⟩,
    ⟨348, true, ((mkRat (183053) 500000))⟩,
    ⟨379, true, ((mkRat (183053) 500000))⟩,
    ⟨467, true, ((mkRat (19097) 40000))⟩,
    ⟨189, true, ((mkRat (15763) 125000))⟩,
    ⟨16, true, ((mkRat (160953) 1000000))⟩,
    ⟨48, false, ((mkRat (840193) 1000000))⟩,
    ⟨19, true, ((mkRat (181213) 1000000))⟩,
    ⟨49, true, ((mkRat (66511) 250000))⟩,
    ⟨149, true, ((mkRat (132167) 1000000))⟩,
    ⟨479, true, ((mkRat (144777) 1000000))⟩,
    ⟨48, true, ((mkRat (614359) 1000000))⟩,
    ⟨147, true, ((mkRat (46243) 125000))⟩,
    ⟨148, true, ((mkRat (351271) 1000000))⟩,
    ⟨134, true, ((mkRat (4557) 10000))⟩,
    ⟨49, true, ((mkRat (266203) 1000000))⟩,
    ⟨149, true, ((mkRat (137481) 1000000))⟩,
    ⟨389, true, ((mkRat (192847) 1000000))⟩,
    ⟨139, true, ((mkRat (344989) 1000000))⟩,
    ⟨478, true, ((mkRat (15667) 100000))⟩,
    ⟨79, true, ((mkRat (274221) 1000000))⟩,
    ⟨89, true, ((mkRat (265337) 1000000))⟩,
    ⟨13, false, ((mkRat (92841) 125000))⟩,
    ⟨38, true, ((mkRat (118521) 250000))⟩,
    ⟨48, true, ((mkRat (31227) 50000))⟩,
    ⟨147, true, ((mkRat (187629) 500000))⟩,
    ⟨148, true, ((mkRat (71317) 200000))⟩,
    ⟨348, true, ((mkRat (378847) 1000000))⟩,
    ⟨379, true, ((mkRat (378847) 1000000))⟩,
    ⟨467, true, ((mkRat (9777) 20000))⟩,
    ⟨189, true, ((mkRat (25543) 200000))⟩,
    ⟨16, true, ((mkRat (40473) 250000))⟩,
    ⟨48, false, ((mkRat (838957) 1000000))⟩,
    ⟨19, true, ((mkRat (90757) 500000))⟩,
    ⟨49, true, ((mkRat (133969) 500000))⟩,
    ⟨149, true, ((mkRat (69193) 500000))⟩,
    ⟨479, true, ((mkRat (72463) 500000))⟩,
    ⟨48, true, ((mkRat (25051) 40000))⟩,
    ⟨147, true, ((mkRat (47039) 125000))⟩,
    ⟨148, true, ((mkRat (359101) 1000000))⟩,
    ⟨18, true, ((mkRat (60609) 200000))⟩,
    ⟨134, true, ((mkRat (231163) 500000))⟩,
    ⟨49, true, ((mkRat (268233) 1000000))⟩,
    ⟨149, true, ((mkRat (17493) 125000))⟩,
    ⟨389, true, ((mkRat (99027) 500000))⟩,
    ⟨139, true, ((mkRat (347193) 1000000))⟩,
    ⟨478, true, ((mkRat (156913) 1000000))⟩,
    ⟨79, true, ((mkRat (55221) 200000))⟩,
    ⟨89, true, ((mkRat (134189) 500000))⟩,
    ⟨13, false, ((mkRat (368051) 500000))⟩,
    ⟨38, true, ((mkRat (488061) 1000000))⟩,
    ⟨48, true, ((mkRat (629611) 1000000))⟩,
    ⟨147, true, ((mkRat (37787) 100000))⟩,
    ⟨148, true, ((mkRat (360659) 1000000))⟩,
    ⟨348, true, ((mkRat (192027) 500000))⟩,
    ⟨379, true, ((mkRat (192027) 500000))⟩,
    ⟨467, true, ((mkRat (245993) 500000))⟩,
    ⟨189, true, ((mkRat (127971) 1000000))⟩,
    ⟨16, true, ((mkRat (3243) 20000))⟩,
    ⟨48, false, ((mkRat (209613) 250000))⟩,
    ⟨19, true, ((mkRat (22817) 125000))⟩,
    ⟨49, true, ((mkRat (134401) 500000))⟩,
    ⟨149, true, ((mkRat (140209) 1000000))⟩,
    ⟨479, true, ((mkRat (144967) 1000000))⟩,
    ⟨48, true, ((mkRat (31509) 50000))⟩,
    ⟨147, true, ((mkRat (5909) 15625))⟩,
    ⟨148, true, ((mkRat (18059) 50000))⟩,
    ⟨18, true, ((mkRat (30597) 100000))⟩,
    ⟨134, true, ((mkRat (92853) 200000))⟩,
    ⟨49, true, ((mkRat (268899) 1000000))⟩,
    ⟨149, true, ((mkRat (35157) 250000))⟩,
    ⟨389, true, ((mkRat (40083) 200000))⟩,
    ⟨139, true, ((mkRat (8713) 25000))⟩,
    ⟨478, true, ((mkRat (156993) 1000000))⟩,
    ⟨79, true, ((mkRat (138431) 500000))⟩,
    ⟨89, true, ((mkRat (269077) 1000000))⟩,
    ⟨13, false, ((mkRat (734163) 1000000))⟩,
    ⟨38, true, ((mkRat (493773) 1000000))⟩,
    ⟨48, true, ((mkRat (9859) 15625))⟩,
    ⟨147, true, ((mkRat (75719) 200000))⟩,
    ⟨148, true, ((mkRat (361599) 1000000))⟩,
    ⟨348, true, ((mkRat (77283) 200000))⟩,
    ⟨379, true, ((mkRat (77283) 200000))⟩,
    ⟨467, true, ((mkRat (61609) 125000))⟩,
    ⟨189, true, ((mkRat (128211) 1000000))⟩,
    ⟨16, true, ((mkRat (162223) 1000000))⟩,
    ⟨48, false, ((mkRat (838223) 1000000))⟩,
    ⟨19, true, ((mkRat (36607) 200000))⟩,
    ⟨49, true, ((mkRat (134517) 500000))⟩,
    ⟨149, true, ((mkRat (1407) 10000))⟩,
    ⟨479, true, ((mkRat (144981) 1000000))⟩,
    ⟨48, true, ((mkRat (631111) 1000000))⟩,
    ⟨147, true, ((mkRat (378681) 1000000))⟩,
    ⟨148, true, ((mkRat (361911) 1000000))⟩,
    ⟨18, true, ((mkRat (306891) 1000000))⟩,
    ⟨134, true, ((mkRat (46479) 100000))⟩,
    ⟨49, true, ((mkRat (269057) 1000000))⟩,
    ⟨149, true, ((mkRat (70421) 500000))⟩,
    ⟨389, true, ((mkRat (201451) 1000000))⟩,
    ⟨139, true, ((mkRat (349071) 1000000))⟩,
    ⟨478, true, ((mkRat (39253) 250000))⟩,
    ⟨79, true, ((mkRat (277203) 1000000))⟩,
    ⟨89, true, ((mkRat (269567) 1000000))⟩,
    ⟨13, false, ((mkRat (366819) 500000))⟩,
    ⟨38, true, ((mkRat (496363) 1000000))⟩,
    ⟨48, true, ((mkRat (78953) 125000))⟩,
    ⟨147, true, ((mkRat (378823) 1000000))⟩,
    ⟨148, true, ((mkRat (362053) 1000000))⟩,
    ⟨348, true, ((mkRat (387451) 1000000))⟩,
    ⟨379, true, ((mkRat (387451) 1000000))⟩,
    ⟨467, true, ((mkRat (246567) 500000))⟩,
    ⟨189, true, ((mkRat (64159) 500000))⟩,
    ⟨16, true, ((mkRat (40561) 250000))⟩,
    ⟨48, false, ((mkRat (419061) 500000))⟩,
    ⟨19, true, ((mkRat (22899) 125000))⟩,
    ⟨49, true, ((mkRat (53829) 200000))⟩,
    ⟨149, true, ((mkRat (70433) 500000))⟩,
    ⟨479, true, ((mkRat (18123) 125000))⟩,
    ⟨48, true, ((mkRat (19741) 31250))⟩,
    ⟨147, true, ((mkRat (7577) 20000))⟩,
    ⟨148, true, ((mkRat (45273) 125000))⟩,
    ⟨18, true, ((mkRat (307383) 1000000))⟩,
    ⟨134, true, ((mkRat (232483) 500000))⟩,
    ⟨49, true, ((mkRat (6729) 25000))⟩,
    ⟨149, true, ((mkRat (140919) 1000000))⟩,
    ⟨389, true, ((mkRat (201911) 1000000))⟩,
    ⟨139, true, ((mkRat (87313) 250000))⟩,
    ⟨478, true, ((mkRat (4907) 31250))⟩,
    ⟨79, true, ((mkRat (5547) 20000))⟩,
    ⟨89, true, ((mkRat (53957) 200000))⟩,
    ⟨13, false, ((mkRat (366731) 500000))⟩,
    ⟨38, true, ((mkRat (199) 400))⟩,
    ⟨48, true, ((mkRat (126389) 200000))⟩,
    ⟨147, true, ((mkRat (378903) 1000000))⟩,
    ⟨148, true, ((mkRat (362237) 1000000))⟩,
    ⟨348, true, ((mkRat (387911) 1000000))⟩,
    ⟨379, true, ((mkRat (387911) 1000000))⟩,
    ⟨467, true, ((mkRat (246611) 500000))⟩,
    ⟨189, true, ((mkRat (4011) 31250))⟩,
    ⟨16, true, ((mkRat (162251) 1000000))⟩,
    ⟨48, false, ((mkRat (419039) 500000))⟩,
    ⟨19, true, ((mkRat (7331) 40000))⟩,
    ⟨49, true, ((mkRat (269199) 1000000))⟩,
    ⟨149, true, ((mkRat (2202) 15625))⟩,
    ⟨479, true, ((mkRat (72493) 500000))⟩,
    ⟨48, true, ((mkRat (39499) 62500))⟩,
    ⟨147, true, ((mkRat (189457) 500000))⟩,
    ⟨148, true, ((mkRat (9057) 25000))⟩,
    ⟨18, true, ((mkRat (153801) 500000))⟩,
    ⟨134, true, ((mkRat (465033) 1000000))⟩,
    ⟨49, true, ((mkRat (134603) 500000))⟩,
    ⟨149, true, ((mkRat (70473) 500000))⟩,
    ⟨389, true, ((mkRat (202113) 1000000))⟩,
    ⟨139, true, ((mkRat (349337) 1000000))⟩,
    ⟨478, true, ((mkRat (15703) 100000))⟩,
    ⟨79, true, ((mkRat (34677) 125000))⟩,
    ⟨89, true, ((mkRat (134931) 500000))⟩,
    ⟨13, false, ((mkRat (146679) 200000))⟩,
    ⟨38, true, ((mkRat (124501) 250000))⟩,
    ⟨48, true, ((mkRat (158017) 250000))⟩,
    ⟨147, true, ((mkRat (94733) 250000))⟩,
    ⟨148, true, ((mkRat (181149) 500000))⟩,
    ⟨348, true, ((mkRat (388113) 1000000))⟩,
    ⟨379, true, ((mkRat (388113) 1000000))⟩,
    ⟨467, true, ((mkRat (98651) 200000))⟩,
    ⟨189, true, ((mkRat (128369) 1000000))⟩,
    ⟨16, true, ((mkRat (81127) 500000))⟩,
    ⟨48, false, ((mkRat (419029) 500000))⟩,
    ⟨19, true, ((mkRat (183313) 1000000))⟩,
    ⟨49, true, ((mkRat (13461) 50000))⟩,
    ⟨149, true, ((mkRat (140949) 1000000))⟩,
    ⟨479, true, ((mkRat (144987) 1000000))⟩,
    ⟨48, true, ((mkRat (316041) 500000))⟩,
    ⟨147, true, ((mkRat (47367) 125000))⟩,
    ⟨148, true, ((mkRat (181159) 500000))⟩,
    ⟨134, true, ((mkRat (14533) 31250))⟩,
    ⟨49, true, ((mkRat (269223) 1000000))⟩,
    ⟨149, true, ((mkRat (140957) 1000000))⟩,
    ⟨389, true, ((mkRat (202203) 1000000))⟩,
    ⟨139, true, ((mkRat (559) 1600))⟩,
    ⟨79, true, ((mkRat (55489) 200000))⟩,
    ⟨89, true, ((mkRat (269899) 1000000))⟩,
    ⟨13, false, ((mkRat (183343) 250000))⟩,
    ⟨38, true, ((mkRat (249113) 500000))⟩,
    ⟨48, true, ((mkRat (316061) 500000))⟩,
    ⟨147, true, ((mkRat (5921) 15625))⟩,
    ⟨148, true, ((mkRat (181163) 500000))⟩,
    ⟨348, true, ((mkRat (388203) 1000000))⟩,
    ⟨379, true, ((mkRat (388203) 1000000))⟩,
    ⟨346, true, ((mkRat (179213) 1000000))⟩,
    ⟨467, true, ((mkRat (493267) 1000000))⟩,
    ⟨468, true, ((mkRat (50283) 125000))⟩,
    ⟨189, true, ((mkRat (128377) 1000000))⟩,
    ⟨16, true, ((mkRat (32451) 200000))⟩,
    ⟨49, true, ((mkRat (26923) 100000))⟩,
    ⟨149, true, ((mkRat (70479) 500000))⟩,
    ⟨48, true, ((mkRat (632129) 1000000))⟩,
    ⟨147, true, ((mkRat (75789) 200000))⟩,
    ⟨148, true, ((mkRat (72467) 200000))⟩,
    ⟨234, true, ((mkRat (365213) 1000000))⟩,
    ⟨134, true, ((mkRat (93013) 200000))⟩,
    ⟨46, true, ((mkRat (301103) 1000000))⟩,
    ⟨49, true, ((mkRat (269231) 1000000))⟩,
    ⟨149, true, ((mkRat (140961) 1000000))⟩,
    ⟨389, true, ((mkRat (202243) 1000000))⟩,
    ⟨478, true, ((mkRat (157033) 1000000))⟩,
    ⟨79, true, ((mkRat (138729) 500000))⟩,
    ⟨13, false, ((mkRat (733363) 1000000))⟩,
    ⟨24, false, ((mkRat (833217) 1000000))⟩,
    ⟨147, true, ((mkRat (94737) 250000))⟩,
    ⟨348, true, ((mkRat (388243) 1000000))⟩,
    ⟨379, true, ((mkRat (388243) 1000000))⟩,
    ⟨346, true, ((mkRat (11201) 62500))⟩,
    ⟨467, true, ((mkRat (61659) 125000))⟩,
    ⟨367, true, ((mkRat (39509) 200000))⟩]
theorem mmmm_node_rpppmmpmmStage0Records_eq : mmmm_node_rpppmmpmmStage0Records = mmmm_node_rpppmmpmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rpppmmpmmStage0Area0_checked :
    mmmm_node_rpppmmpmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 mmmm_node_rpppmmpmmStage0Records (0,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmmStage0Area1_checked :
    mmmm_node_rpppmmpmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 mmmm_node_rpppmmpmmStage0Records (12,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmmStage0Area2_checked :
    mmmm_node_rpppmmpmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 mmmm_node_rpppmmpmmStage0Records (24,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmmStage0Area3_checked :
    mmmm_node_rpppmmpmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 mmmm_node_rpppmmpmmStage0Records (36,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmmStage0Area4_checked :
    mmmm_node_rpppmmpmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 mmmm_node_rpppmmpmmStage0Records (48,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmmStage0Area5_checked :
    mmmm_node_rpppmmpmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 mmmm_node_rpppmmpmmStage0Records (60,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmmStage0Area6_checked :
    mmmm_node_rpppmmpmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 mmmm_node_rpppmmpmmStage0Records (72,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmmStage0Area7_checked :
    mmmm_node_rpppmmpmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 mmmm_node_rpppmmpmmStage0Records (84,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmmStage0Area8_checked :
    mmmm_node_rpppmmpmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 mmmm_node_rpppmmpmmStage0Records (96,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmmStage0Area9_checked :
    mmmm_node_rpppmmpmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 mmmm_node_rpppmmpmmStage0Records (108,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmmStage0Area10_checked :
    mmmm_node_rpppmmpmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 mmmm_node_rpppmmpmmStage0Records (120,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmmStage0Area11_checked :
    mmmm_node_rpppmmpmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 mmmm_node_rpppmmpmmStage0Records (132,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmmStage0Area12_checked :
    mmmm_node_rpppmmpmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 mmmm_node_rpppmmpmmStage0Records (144,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmmStage0Area13_checked :
    mmmm_node_rpppmmpmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 mmmm_node_rpppmmpmmStage0Records (156,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmmStage0Area14_checked :
    mmmm_node_rpppmmpmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 mmmm_node_rpppmmpmmStage0Records (168,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmmStage0Area15_checked :
    mmmm_node_rpppmmpmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 mmmm_node_rpppmmpmmStage0Records (180,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmmStage0Area16_checked :
    mmmm_node_rpppmmpmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 mmmm_node_rpppmmpmmStage0Records (192,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmmStage0Area17_checked :
    mmmm_node_rpppmmpmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 mmmm_node_rpppmmpmmStage0Records (204,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmmStage0Area18_checked :
    mmmm_node_rpppmmpmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 mmmm_node_rpppmmpmmStage0Records (216,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmmStage0Area19_checked :
    mmmm_node_rpppmmpmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 mmmm_node_rpppmmpmmStage0Records (228,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmmStage0Area20_checked :
    mmmm_node_rpppmmpmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 mmmm_node_rpppmmpmmStage0Records (240,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmmStage0Area21_checked :
    mmmm_node_rpppmmpmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 mmmm_node_rpppmmpmmStage0Records (252,7) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmmStage0Area_checked :
    mmmm_node_rpppmmpmmStage0.area.check .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rpppmmpmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 7)] mmmm_node_rpppmmpmmStage0Records_eq (by decide +kernel) mmmm_node_rpppmmpmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmpmmStage0Area0_checked, mmmm_node_rpppmmpmmStage0Area1_checked, mmmm_node_rpppmmpmmStage0Area2_checked, mmmm_node_rpppmmpmmStage0Area3_checked, mmmm_node_rpppmmpmmStage0Area4_checked, mmmm_node_rpppmmpmmStage0Area5_checked, mmmm_node_rpppmmpmmStage0Area6_checked, mmmm_node_rpppmmpmmStage0Area7_checked, mmmm_node_rpppmmpmmStage0Area8_checked, mmmm_node_rpppmmpmmStage0Area9_checked, mmmm_node_rpppmmpmmStage0Area10_checked, mmmm_node_rpppmmpmmStage0Area11_checked, mmmm_node_rpppmmpmmStage0Area12_checked, mmmm_node_rpppmmpmmStage0Area13_checked, mmmm_node_rpppmmpmmStage0Area14_checked, mmmm_node_rpppmmpmmStage0Area15_checked, mmmm_node_rpppmmpmmStage0Area16_checked, mmmm_node_rpppmmpmmStage0Area17_checked, mmmm_node_rpppmmpmmStage0Area18_checked, mmmm_node_rpppmmpmmStage0Area19_checked, mmmm_node_rpppmmpmmStage0Area20_checked, mmmm_node_rpppmmpmmStage0Area21_checked]

theorem mmmm_node_rpppmmpmmStage0Factors0_checked :
    (listSlice mmmm_node_rpppmmpmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 mmmm_node_rpppmmpmmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmmStage0Factors1_checked :
    (listSlice mmmm_node_rpppmmpmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 mmmm_node_rpppmmpmmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmmStage0Factors2_checked :
    (listSlice mmmm_node_rpppmmpmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 mmmm_node_rpppmmpmmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmmStage0Factors3_checked :
    (listSlice mmmm_node_rpppmmpmmStage0.coordinate.factors (24,3)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 mmmm_node_rpppmmpmmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpmmStage0Factors_checked : mmmm_node_rpppmmpmmStage0.coordinate.factors.all (CoordinateFactor.check .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 mmmm_node_rpppmmpmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmpmmStage0Factors0_checked, mmmm_node_rpppmmpmmStage0Factors1_checked, mmmm_node_rpppmmpmmStage0Factors2_checked, mmmm_node_rpppmmpmmStage0Factors3_checked]

def mmmm_node_rpppmmpmmStage0CutData1 : List Cut := (mmmm_node_rpppmmpmmStage0.coordinate.updates.drop 0).take 5
def mmmm_node_rpppmmpmmStage0CutBox1 : Box := [((mkRat (408507) 1000000), (mkRat (733363) 1000000)), ((mkRat (408503) 1000000), (mkRat (784521) 1000000)), ((mkRat (20287) 200000), (mkRat (205211) 1000000)), ((mkRat (126813) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205047) 1000000), (mkRat (834421) 1000000)), ((mkRat (1778) 15625), (mkRat (582673) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (825791) 1000000)), ((mkRat (191877) 500000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821177) 1000000))]
theorem mmmm_node_rpppmmpmmStage0Cut1_checked : fastRefineBox (mmmm_node_rpppmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0CutData1 = some mmmm_node_rpppmmpmmStage0CutBox1 := by
  decide +kernel

def mmmm_node_rpppmmpmmStage0CutData2 : List Cut := (mmmm_node_rpppmmpmmStage0.coordinate.updates.drop 5).take 5
def mmmm_node_rpppmmpmmStage0CutBox2 : Box := [((mkRat (408507) 1000000), (mkRat (581089) 1000000)), ((mkRat (408503) 1000000), (mkRat (784521) 1000000)), ((mkRat (20287) 200000), (mkRat (205211) 1000000)), ((mkRat (126813) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205047) 1000000), (mkRat (834421) 1000000)), ((mkRat (118543) 1000000), (mkRat (582673) 1000000)), ((mkRat (179831) 200000), 1), ((mkRat (28007) 31250), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (825791) 1000000)), ((mkRat (191877) 500000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821177) 1000000))]
theorem mmmm_node_rpppmmpmmStage0Cut2_checked : fastRefineBox (mmmm_node_rpppmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmpmmStage0CutBox1 mmmm_node_rpppmmpmmStage0CutData2 = some mmmm_node_rpppmmpmmStage0CutBox2 := by
  decide +kernel

def mmmm_node_rpppmmpmmStage0CutData3 : List Cut := (mmmm_node_rpppmmpmmStage0.coordinate.updates.drop 10).take 5
def mmmm_node_rpppmmpmmStage0CutBox3 : Box := [((mkRat (408507) 1000000), (mkRat (581089) 1000000)), ((mkRat (408503) 1000000), (mkRat (784521) 1000000)), ((mkRat (20287) 200000), (mkRat (205211) 1000000)), ((mkRat (126813) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (11169) 40000), (mkRat (195039) 250000)), ((mkRat (118543) 1000000), (mkRat (435091) 1000000)), ((mkRat (179831) 200000), 1), ((mkRat (28007) 31250), 1), ((mkRat (733641) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (410081) 500000)), ((mkRat (191877) 500000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821177) 1000000))]
theorem mmmm_node_rpppmmpmmStage0Cut3_checked : fastRefineBox (mmmm_node_rpppmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmpmmStage0CutBox2 mmmm_node_rpppmmpmmStage0CutData3 = some mmmm_node_rpppmmpmmStage0CutBox3 := by
  decide +kernel

def mmmm_node_rpppmmpmmStage0CutData4 : List Cut := (mmmm_node_rpppmmpmmStage0.coordinate.updates.drop 15).take 5
def mmmm_node_rpppmmpmmStage0CutBox4 : Box := [((mkRat (408507) 1000000), (mkRat (581089) 1000000)), ((mkRat (408503) 1000000), (mkRat (784521) 1000000)), ((mkRat (20287) 200000), (mkRat (205211) 1000000)), ((mkRat (126813) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (11169) 40000), (mkRat (195039) 250000)), ((mkRat (118543) 1000000), (mkRat (435091) 1000000)), ((mkRat (179831) 200000), 1), ((mkRat (28007) 31250), 1), ((mkRat (733641) 1000000), (mkRat (112063) 125000)), ((mkRat (326283) 500000), (mkRat (410081) 500000)), ((mkRat (404083) 1000000), (mkRat (56793) 100000)), ((mkRat (81571) 125000), (mkRat (814389) 1000000))]
theorem mmmm_node_rpppmmpmmStage0Cut4_checked : fastRefineBox (mmmm_node_rpppmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmpmmStage0CutBox3 mmmm_node_rpppmmpmmStage0CutData4 = some mmmm_node_rpppmmpmmStage0CutBox4 := by
  decide +kernel

def mmmm_node_rpppmmpmmStage0CutData5 : List Cut := (mmmm_node_rpppmmpmmStage0.coordinate.updates.drop 20).take 5
def mmmm_node_rpppmmpmmStage0CutBox5 : Box := [((mkRat (408507) 1000000), (mkRat (581089) 1000000)), ((mkRat (408503) 1000000), (mkRat (784521) 1000000)), ((mkRat (20287) 200000), (mkRat (205211) 1000000)), ((mkRat (126813) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (393577) 1000000), (mkRat (774079) 1000000)), ((mkRat (118543) 1000000), (mkRat (76627) 200000)), ((mkRat (179831) 200000), 1), ((mkRat (28007) 31250), 1), ((mkRat (733641) 1000000), (mkRat (112063) 125000)), ((mkRat (326283) 500000), (mkRat (405851) 500000)), ((mkRat (404083) 1000000), (mkRat (56793) 100000)), ((mkRat (139717) 200000), (mkRat (814389) 1000000))]
theorem mmmm_node_rpppmmpmmStage0Cut5_checked : fastRefineBox (mmmm_node_rpppmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmpmmStage0CutBox4 mmmm_node_rpppmmpmmStage0CutData5 = some mmmm_node_rpppmmpmmStage0CutBox5 := by
  decide +kernel

def mmmm_node_rpppmmpmmStage0CutData6 : List Cut := (mmmm_node_rpppmmpmmStage0.coordinate.updates.drop 25).take 5
def mmmm_node_rpppmmpmmStage0CutBox6 : Box := [((mkRat (408507) 1000000), (mkRat (581089) 1000000)), ((mkRat (56649) 125000), (mkRat (189341) 250000)), ((mkRat (118543) 1000000), (mkRat (205211) 1000000)), ((mkRat (40011) 250000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (393577) 1000000), (mkRat (774079) 1000000)), ((mkRat (66461) 500000), (mkRat (76627) 200000)), ((mkRat (179831) 200000), 1), ((mkRat (28007) 31250), 1), ((mkRat (733641) 1000000), (mkRat (112063) 125000)), ((mkRat (326283) 500000), (mkRat (405851) 500000)), ((mkRat (404083) 1000000), (mkRat (56793) 100000)), ((mkRat (139717) 200000), (mkRat (814389) 1000000))]
theorem mmmm_node_rpppmmpmmStage0Cut6_checked : fastRefineBox (mmmm_node_rpppmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmpmmStage0CutBox5 mmmm_node_rpppmmpmmStage0CutData6 = some mmmm_node_rpppmmpmmStage0CutBox6 := by
  decide +kernel

def mmmm_node_rpppmmpmmStage0CutData7 : List Cut := (mmmm_node_rpppmmpmmStage0.coordinate.updates.drop 30).take 5
def mmmm_node_rpppmmpmmStage0CutBox7 : Box := [((mkRat (408507) 1000000), (mkRat (559371) 1000000)), ((mkRat (56649) 125000), (mkRat (189341) 250000)), ((mkRat (118543) 1000000), (mkRat (173767) 1000000)), ((mkRat (40011) 250000), (mkRat (53167) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (393577) 1000000), (mkRat (774079) 1000000)), ((mkRat (66461) 500000), (mkRat (76627) 200000)), ((mkRat (59211) 62500), 1), ((mkRat (118097) 125000), 1), ((mkRat (733641) 1000000), (mkRat (112063) 125000)), ((mkRat (326283) 500000), (mkRat (405851) 500000)), ((mkRat (404083) 1000000), (mkRat (56793) 100000)), ((mkRat (139717) 200000), (mkRat (814389) 1000000))]
theorem mmmm_node_rpppmmpmmStage0Cut7_checked : fastRefineBox (mmmm_node_rpppmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmpmmStage0CutBox6 mmmm_node_rpppmmpmmStage0CutData7 = some mmmm_node_rpppmmpmmStage0CutBox7 := by
  decide +kernel

def mmmm_node_rpppmmpmmStage0CutData8 : List Cut := (mmmm_node_rpppmmpmmStage0.coordinate.updates.drop 35).take 5
def mmmm_node_rpppmmpmmStage0CutBox8 : Box := [((mkRat (408507) 1000000), (mkRat (559371) 1000000)), ((mkRat (56649) 125000), (mkRat (189341) 250000)), ((mkRat (118543) 1000000), (mkRat (173767) 1000000)), ((mkRat (40011) 250000), (mkRat (53167) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (393577) 1000000), (mkRat (774079) 1000000)), ((mkRat (66461) 500000), (mkRat (76627) 200000)), ((mkRat (59211) 62500), 1), ((mkRat (118097) 125000), 1), ((mkRat (194983) 250000), (mkRat (894493) 1000000)), ((mkRat (691481) 1000000), (mkRat (405851) 500000)), ((mkRat (442423) 1000000), (mkRat (111909) 200000)), ((mkRat (139717) 200000), (mkRat (814389) 1000000))]
theorem mmmm_node_rpppmmpmmStage0Cut8_checked : fastRefineBox (mmmm_node_rpppmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmpmmStage0CutBox7 mmmm_node_rpppmmpmmStage0CutData8 = some mmmm_node_rpppmmpmmStage0CutBox8 := by
  decide +kernel

def mmmm_node_rpppmmpmmStage0CutData9 : List Cut := (mmmm_node_rpppmmpmmStage0.coordinate.updates.drop 40).take 5
def mmmm_node_rpppmmpmmStage0CutBox9 : Box := [((mkRat (408507) 1000000), (mkRat (520087) 1000000)), ((mkRat (56649) 125000), (mkRat (189341) 250000)), ((mkRat (118543) 1000000), (mkRat (173767) 1000000)), ((mkRat (40011) 250000), (mkRat (53167) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (393577) 1000000), (mkRat (774079) 1000000)), ((mkRat (66461) 500000), (mkRat (314607) 1000000)), ((mkRat (59211) 62500), 1), ((mkRat (118097) 125000), 1), ((mkRat (194983) 250000), (mkRat (894493) 1000000)), ((mkRat (691481) 1000000), (mkRat (198887) 250000)), ((mkRat (442423) 1000000), (mkRat (558437) 1000000)), ((mkRat (139717) 200000), (mkRat (800979) 1000000))]
theorem mmmm_node_rpppmmpmmStage0Cut9_checked : fastRefineBox (mmmm_node_rpppmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmpmmStage0CutBox8 mmmm_node_rpppmmpmmStage0CutData9 = some mmmm_node_rpppmmpmmStage0CutBox9 := by
  decide +kernel

def mmmm_node_rpppmmpmmStage0CutData10 : List Cut := (mmmm_node_rpppmmpmmStage0.coordinate.updates.drop 45).take 5
def mmmm_node_rpppmmpmmStage0CutBox10 : Box := [((mkRat (408507) 1000000), (mkRat (520087) 1000000)), ((mkRat (56649) 125000), (mkRat (189341) 250000)), ((mkRat (118543) 1000000), (mkRat (173767) 1000000)), ((mkRat (40011) 250000), (mkRat (53167) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (90793) 200000), (mkRat (740699) 1000000)), ((mkRat (73407) 500000), (mkRat (314607) 1000000)), ((mkRat (59211) 62500), 1), ((mkRat (118097) 125000), 1), ((mkRat (194983) 250000), (mkRat (894493) 1000000)), ((mkRat (691481) 1000000), (mkRat (198887) 250000)), ((mkRat (442423) 1000000), (mkRat (277061) 500000)), ((mkRat (184691) 250000), (mkRat (800979) 1000000))]
theorem mmmm_node_rpppmmpmmStage0Cut10_checked : fastRefineBox (mmmm_node_rpppmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmpmmStage0CutBox9 mmmm_node_rpppmmpmmStage0CutData10 = some mmmm_node_rpppmmpmmStage0CutBox10 := by
  decide +kernel

def mmmm_node_rpppmmpmmStage0CutData11 : List Cut := (mmmm_node_rpppmmpmmStage0.coordinate.updates.drop 50).take 5
def mmmm_node_rpppmmpmmStage0CutBox11 : Box := [((mkRat (437301) 1000000), (mkRat (520087) 1000000)), ((mkRat (535199) 1000000), (mkRat (182671) 250000)), ((mkRat (61397) 500000), (mkRat (173767) 1000000)), ((mkRat (2794) 15625), (mkRat (53167) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (90793) 200000), (mkRat (740699) 1000000)), ((mkRat (73407) 500000), (mkRat (314607) 1000000)), ((mkRat (59211) 62500), 1), ((mkRat (118097) 125000), 1), ((mkRat (194983) 250000), (mkRat (894493) 1000000)), ((mkRat (691481) 1000000), (mkRat (198887) 250000)), ((mkRat (442423) 1000000), (mkRat (277061) 500000)), ((mkRat (184691) 250000), (mkRat (800979) 1000000))]
theorem mmmm_node_rpppmmpmmStage0Cut11_checked : fastRefineBox (mmmm_node_rpppmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmpmmStage0CutBox10 mmmm_node_rpppmmpmmStage0CutData11 = some mmmm_node_rpppmmpmmStage0CutBox11 := by
  decide +kernel

def mmmm_node_rpppmmpmmStage0CutData12 : List Cut := (mmmm_node_rpppmmpmmStage0.coordinate.updates.drop 55).take 5
def mmmm_node_rpppmmpmmStage0CutBox12 : Box := [((mkRat (437301) 1000000), (mkRat (520087) 1000000)), ((mkRat (535199) 1000000), (mkRat (34807) 50000)), ((mkRat (61397) 500000), (mkRat (154879) 1000000)), ((mkRat (2794) 15625), (mkRat (52213) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (90793) 200000), (mkRat (740699) 1000000)), ((mkRat (73407) 500000), (mkRat (314607) 1000000)), ((mkRat (242491) 250000), 1), ((mkRat (193583) 200000), 1), ((mkRat (194983) 250000), (mkRat (894493) 1000000)), ((mkRat (691481) 1000000), (mkRat (198887) 250000)), ((mkRat (442423) 1000000), (mkRat (277061) 500000)), ((mkRat (184691) 250000), (mkRat (800979) 1000000))]
theorem mmmm_node_rpppmmpmmStage0Cut12_checked : fastRefineBox (mmmm_node_rpppmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmpmmStage0CutBox11 mmmm_node_rpppmmpmmStage0CutData12 = some mmmm_node_rpppmmpmmStage0CutBox12 := by
  decide +kernel

def mmmm_node_rpppmmpmmStage0CutData13 : List Cut := (mmmm_node_rpppmmpmmStage0.coordinate.updates.drop 60).take 5
def mmmm_node_rpppmmpmmStage0CutBox13 : Box := [((mkRat (437301) 1000000), (mkRat (520087) 1000000)), ((mkRat (535199) 1000000), (mkRat (34807) 50000)), ((mkRat (61397) 500000), (mkRat (154879) 1000000)), ((mkRat (2794) 15625), (mkRat (52213) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (90793) 200000), (mkRat (740699) 1000000)), ((mkRat (173017) 1000000), (mkRat (314607) 1000000)), ((mkRat (242491) 250000), 1), ((mkRat (193583) 200000), 1), ((mkRat (812801) 1000000), (mkRat (446991) 500000)), ((mkRat (708829) 1000000), (mkRat (198887) 250000)), ((mkRat (94229) 200000), (mkRat (277061) 500000)), ((mkRat (184691) 250000), (mkRat (800979) 1000000))]
theorem mmmm_node_rpppmmpmmStage0Cut13_checked : fastRefineBox (mmmm_node_rpppmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmpmmStage0CutBox12 mmmm_node_rpppmmpmmStage0CutData13 = some mmmm_node_rpppmmpmmStage0CutBox13 := by
  decide +kernel

def mmmm_node_rpppmmpmmStage0CutData14 : List Cut := (mmmm_node_rpppmmpmmStage0.coordinate.updates.drop 65).take 5
def mmmm_node_rpppmmpmmStage0CutBox14 : Box := [((mkRat (437301) 1000000), (mkRat (224411) 500000)), ((mkRat (535199) 1000000), (mkRat (34807) 50000)), ((mkRat (61397) 500000), (mkRat (154879) 1000000)), ((mkRat (2794) 15625), (mkRat (52213) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (90793) 200000), (mkRat (347843) 500000)), ((mkRat (173017) 1000000), (mkRat (16331) 62500)), ((mkRat (242491) 250000), 1), ((mkRat (193583) 200000), 1), ((mkRat (812801) 1000000), (mkRat (446991) 500000)), ((mkRat (708829) 1000000), (mkRat (781327) 1000000)), ((mkRat (94229) 200000), (mkRat (277061) 500000)), ((mkRat (184691) 250000), (mkRat (78639) 100000))]
theorem mmmm_node_rpppmmpmmStage0Cut14_checked : fastRefineBox (mmmm_node_rpppmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmpmmStage0CutBox13 mmmm_node_rpppmmpmmStage0CutData14 = some mmmm_node_rpppmmpmmStage0CutBox14 := by
  decide +kernel

def mmmm_node_rpppmmpmmStage0CutData15 : List Cut := (mmmm_node_rpppmmpmmStage0.coordinate.updates.drop 70).take 5
def mmmm_node_rpppmmpmmStage0CutBox15 : Box := [((mkRat (437301) 1000000), (mkRat (224411) 500000)), ((mkRat (535199) 1000000), (mkRat (34807) 50000)), ((mkRat (61397) 500000), (mkRat (154879) 1000000)), ((mkRat (2794) 15625), (mkRat (52213) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (535077) 1000000), (mkRat (347843) 500000)), ((mkRat (173017) 1000000), (mkRat (16331) 62500)), ((mkRat (491273) 500000), 1), ((mkRat (193583) 200000), (mkRat (61303) 62500)), ((mkRat (812801) 1000000), (mkRat (446991) 500000)), ((mkRat (708829) 1000000), (mkRat (781327) 1000000)), ((mkRat (94229) 200000), (mkRat (120657) 250000)), ((mkRat (780297) 1000000), (mkRat (78639) 100000))]
theorem mmmm_node_rpppmmpmmStage0Cut15_checked : fastRefineBox (mmmm_node_rpppmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmpmmStage0CutBox14 mmmm_node_rpppmmpmmStage0CutData15 = some mmmm_node_rpppmmpmmStage0CutBox15 := by
  decide +kernel

def mmmm_node_rpppmmpmmStage0CutData16 : List Cut := (mmmm_node_rpppmmpmmStage0.coordinate.updates.drop 75).take 1
def mmmm_node_rpppmmpmmStage0CutBox16 : Box := [((mkRat (437301) 1000000), (mkRat (224411) 500000)), ((mkRat (535199) 1000000), (mkRat (34807) 50000)), ((mkRat (61397) 500000), (mkRat (154879) 1000000)), ((mkRat (2794) 15625), (mkRat (52213) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (535077) 1000000), (mkRat (21321) 31250)), ((mkRat (173017) 1000000), (mkRat (16331) 62500)), ((mkRat (491273) 500000), 1), ((mkRat (193583) 200000), (mkRat (61303) 62500)), ((mkRat (812801) 1000000), (mkRat (446991) 500000)), ((mkRat (708829) 1000000), (mkRat (781327) 1000000)), ((mkRat (94229) 200000), (mkRat (120657) 250000)), ((mkRat (780297) 1000000), (mkRat (78639) 100000))]
theorem mmmm_node_rpppmmpmmStage0Cut16_checked : fastRefineBox (mmmm_node_rpppmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmpmmStage0CutBox15 mmmm_node_rpppmmpmmStage0CutData16 = some mmmm_node_rpppmmpmmStage0CutBox16 := by
  decide +kernel

theorem mmmm_node_rpppmmpmmStage0Cuts_checked :
    fastRefineBox (mmmm_node_rpppmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0.coordinate.updates = some mmmm_node_rpppmmpmmStage0.coordinate.final := by
  let chunks := (mmmm_node_rpppmmpmmStage0CutData1 ++ (mmmm_node_rpppmmpmmStage0CutData2 ++ (mmmm_node_rpppmmpmmStage0CutData3 ++ (mmmm_node_rpppmmpmmStage0CutData4 ++ (mmmm_node_rpppmmpmmStage0CutData5 ++ (mmmm_node_rpppmmpmmStage0CutData6 ++ (mmmm_node_rpppmmpmmStage0CutData7 ++ (mmmm_node_rpppmmpmmStage0CutData8 ++ (mmmm_node_rpppmmpmmStage0CutData9 ++ (mmmm_node_rpppmmpmmStage0CutData10 ++ (mmmm_node_rpppmmpmmStage0CutData11 ++ (mmmm_node_rpppmmpmmStage0CutData12 ++ (mmmm_node_rpppmmpmmStage0CutData13 ++ (mmmm_node_rpppmmpmmStage0CutData14 ++ (mmmm_node_rpppmmpmmStage0CutData15 ++ (mmmm_node_rpppmmpmmStage0CutData16))))))))))))))))
  have hUpdates : chunks = mmmm_node_rpppmmpmmStage0.coordinate.updates := by rfl
  have hFinal : mmmm_node_rpppmmpmmStage0CutBox16 = mmmm_node_rpppmmpmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmmm_node_rpppmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmpmmStage0Input updates = some mmmm_node_rpppmmpmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmmm_node_rpppmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmpmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmmm_node_rpppmmpmmStage0Cut1_checked (fastRefineBox_compose mmmm_node_rpppmmpmmStage0Cut2_checked (fastRefineBox_compose mmmm_node_rpppmmpmmStage0Cut3_checked (fastRefineBox_compose mmmm_node_rpppmmpmmStage0Cut4_checked (fastRefineBox_compose mmmm_node_rpppmmpmmStage0Cut5_checked (fastRefineBox_compose mmmm_node_rpppmmpmmStage0Cut6_checked (fastRefineBox_compose mmmm_node_rpppmmpmmStage0Cut7_checked (fastRefineBox_compose mmmm_node_rpppmmpmmStage0Cut8_checked (fastRefineBox_compose mmmm_node_rpppmmpmmStage0Cut9_checked (fastRefineBox_compose mmmm_node_rpppmmpmmStage0Cut10_checked (fastRefineBox_compose mmmm_node_rpppmmpmmStage0Cut11_checked (fastRefineBox_compose mmmm_node_rpppmmpmmStage0Cut12_checked (fastRefineBox_compose mmmm_node_rpppmmpmmStage0Cut13_checked (fastRefineBox_compose mmmm_node_rpppmmpmmStage0Cut14_checked (fastRefineBox_compose mmmm_node_rpppmmpmmStage0Cut15_checked (mmmm_node_rpppmmpmmStage0Cut16_checked)))))))))))))))))

theorem mmmm_node_rpppmmpmmStage0Coordinate_checked :
    mmmm_node_rpppmmpmmStage0.coordinate.check .mmmm mmmm_node_rpppmmpmmStage0Input mmmm_node_rpppmmpmmStage0Facts4 mmmm_node_rpppmmpmmStage0Records = true := by
  exact CoordinateStage.check_of_parts mmmm_node_rpppmmpmmStage0Factors_checked mmmm_node_rpppmmpmmStage0Cuts_checked

theorem mmmm_node_rpppmmpmmStage0_checked : mmmm_node_rpppmmpmmStage0.check .mmmm mmmm_node_rpppmmpmmStage0Input (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))) = true := by
  exact Stage.check_of_parts mmmm_node_rpppmmpmmStage0Signs_checked mmmm_node_rpppmmpmmStage0Area_checked (mmmm_node_rpppmmpmmStage0Records_eq ▸ mmmm_node_rpppmmpmmStage0Coordinate_checked)

def mmmm_node_rpppmmpmmEndInput : Box := [((mkRat (437301) 1000000), (mkRat (224411) 500000)), ((mkRat (535199) 1000000), (mkRat (34807) 50000)), ((mkRat (61397) 500000), (mkRat (154879) 1000000)), ((mkRat (2794) 15625), (mkRat (52213) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (535077) 1000000), (mkRat (21321) 31250)), ((mkRat (173017) 1000000), (mkRat (16331) 62500)), ((mkRat (491273) 500000), 1), ((mkRat (193583) 200000), (mkRat (61303) 62500)), ((mkRat (812801) 1000000), (mkRat (446991) 500000)), ((mkRat (708829) 1000000), (mkRat (781327) 1000000)), ((mkRat (94229) 200000), (mkRat (120657) 250000)), ((mkRat (780297) 1000000), (mkRat (78639) 100000))]

def mmmm_node_rpppmmpmmEndFacts0 : List SFact := (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))))))))

def mmmm_node_rpppmmpmmEndSignData1 : List SignStep := (mmmm_node_rpppmmpmmEnd.signs.drop 0).take 8
def mmmm_node_rpppmmpmmEndFacts1 : List SFact := mmmm_node_rpppmmpmmEndSignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmpmmEndFacts0
theorem mmmm_node_rpppmmpmmEndSigns1_checked :
    replaySigns .mmmm mmmm_node_rpppmmpmmEndInput mmmm_node_rpppmmpmmEndFacts0 mmmm_node_rpppmmpmmEndSignData1 = some mmmm_node_rpppmmpmmEndFacts1 := by
  decide +kernel

def mmmm_node_rpppmmpmmEndSignData2 : List SignStep := (mmmm_node_rpppmmpmmEnd.signs.drop 8).take 8
def mmmm_node_rpppmmpmmEndFacts2 : List SFact := mmmm_node_rpppmmpmmEndSignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmpmmEndFacts1
theorem mmmm_node_rpppmmpmmEndSigns2_checked :
    replaySigns .mmmm mmmm_node_rpppmmpmmEndInput mmmm_node_rpppmmpmmEndFacts1 mmmm_node_rpppmmpmmEndSignData2 = some mmmm_node_rpppmmpmmEndFacts2 := by
  decide +kernel

def mmmm_node_rpppmmpmmEndSignData3 : List SignStep := (mmmm_node_rpppmmpmmEnd.signs.drop 16).take 8
def mmmm_node_rpppmmpmmEndFacts3 : List SFact := mmmm_node_rpppmmpmmEndSignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmpmmEndFacts2
theorem mmmm_node_rpppmmpmmEndSigns3_checked :
    replaySigns .mmmm mmmm_node_rpppmmpmmEndInput mmmm_node_rpppmmpmmEndFacts2 mmmm_node_rpppmmpmmEndSignData3 = some mmmm_node_rpppmmpmmEndFacts3 := by
  decide +kernel

def mmmm_node_rpppmmpmmEndSignData4 : List SignStep := (mmmm_node_rpppmmpmmEnd.signs.drop 24).take 4
def mmmm_node_rpppmmpmmEndFacts4 : List SFact := mmmm_node_rpppmmpmmEndSignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmpmmEndFacts3
theorem mmmm_node_rpppmmpmmEndSigns4_checked :
    replaySigns .mmmm mmmm_node_rpppmmpmmEndInput mmmm_node_rpppmmpmmEndFacts3 mmmm_node_rpppmmpmmEndSignData4 = some mmmm_node_rpppmmpmmEndFacts4 := by
  decide +kernel

theorem mmmm_node_rpppmmpmmEndSigns_checked :
    replaySigns .mmmm mmmm_node_rpppmmpmmEndInput mmmm_node_rpppmmpmmEndFacts0 mmmm_node_rpppmmpmmEnd.signs = some mmmm_node_rpppmmpmmEndFacts4 := by
  change replaySigns .mmmm mmmm_node_rpppmmpmmEndInput mmmm_node_rpppmmpmmEndFacts0 (mmmm_node_rpppmmpmmEndSignData1 ++ (mmmm_node_rpppmmpmmEndSignData2 ++ (mmmm_node_rpppmmpmmEndSignData3 ++ (mmmm_node_rpppmmpmmEndSignData4)))) = some mmmm_node_rpppmmpmmEndFacts4
  simp only [replaySigns_append, mmmm_node_rpppmmpmmEndSigns1_checked, mmmm_node_rpppmmpmmEndSigns2_checked, mmmm_node_rpppmmpmmEndSigns3_checked, mmmm_node_rpppmmpmmEndSigns4_checked, Option.bind_some]

theorem mmmm_node_rpppmmpmmEnd_checked : mmmm_node_rpppmmpmmEnd.check .mmmm mmmm_node_rpppmmpmmEndInput (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))) = true := by
  apply GeometricLeaf.check_of_parts mmmm_node_rpppmmpmmEndSigns_checked
  decide +kernel

def mmmm_node_rpppmmpmm : Branch :=
  .refine mmmm_node_rpppmmpmmStage0 (.geometry mmmm_node_rpppmmpmmEnd)

theorem mmmm_node_rpppmmpmm_checked : mmmm_node_rpppmmpmm.check .mmmm [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205047) 1000000), (mkRat (834421) 1000000)), ((mkRat (1778) 15625), (mkRat (582673) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (825791) 1000000)), ((mkRat (191877) 500000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821177) 1000000))] (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))) = true := by
  change mmmm_node_rpppmmpmmStage0.check .mmmm mmmm_node_rpppmmpmmStage0Input (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))) && (mmmm_node_rpppmmpmmEnd.check .mmmm mmmm_node_rpppmmpmmEndInput (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))))))))) = true
  rw [mmmm_node_rpppmmpmmStage0_checked, mmmm_node_rpppmmpmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
