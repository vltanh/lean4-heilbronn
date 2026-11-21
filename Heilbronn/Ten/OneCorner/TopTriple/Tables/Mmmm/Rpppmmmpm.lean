module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpppmmmpm of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rpppmmmpmStage0 : Stage :=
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
    .line ⟨1, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨1, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .quadrilateral ⟨(0, 2, 3, 7), [6, 8], 9, ((0, 7, 9), true), ((mkRat (3155608887) 3125000000))⟩,
    .plucker ⟨0, 1, 7, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (166876335021) 1000000000000))),
    (.floor (0, 1, 3) false, ((mkRat (408507) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (408503) 1000000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (23704284493) 25000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (7655076881) 50000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 8) false [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (65224017) 312500000))),
    (.cap (0, 2, 3) true .box, ((mkRat (10435923017) 50000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (197942228729) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (7290949063) 8000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (78225091301) 100000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (36454815217) 40000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (420883652239) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (10334381209) 15625000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (179713) 200000))),
    (.cap (1, 4, 8) false .box, ((mkRat (516975235481) 1000000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (3307022781) 5000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (898567) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (161484171271) 200000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (139471128653) 250000000000)))], #[⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [23, 14, 25, 12, 39], ⟨areaIndex (1, 3, 8), true, ((mkRat (128721) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [21, 2, 15, 4, 33], ⟨areaIndex (1, 2, 4), true, ((mkRat (8311) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [23, 2, 15, 6, 33], ⟨areaIndex (1, 3, 4), true, ((mkRat (345091) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [24, 15, 26, 43, 40], ⟨areaIndex (1, 4, 9), true, ((mkRat (26009) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [23, 11, 26, 8, 24, 10, 32], ⟨areaIndex (3, 8, 9), true, ((mkRat (108779) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [1, 20, 13, 4, 7, 42, 37], ⟨areaIndex (0, 1, 6), true, ((mkRat (138251) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 26, 6, 18, 2, 45, 34], ⟨areaIndex (0, 8, 9), true, ((mkRat (206059) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [43, 29, 27], ⟨areaIndex (0, 1, 3), false, ((mkRat (853337) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [22, 6, 32], ⟨areaIndex (0, 3, 7), true, ((mkRat (1827) 2500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [23, 6, 33], ⟨areaIndex (0, 3, 8), true, ((mkRat (96351) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [24, 6, 31], ⟨areaIndex (0, 4, 9), true, ((mkRat (6473) 25000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [26, 44, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (72509) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 45, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (294779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [48, 13, 7, 46, 6, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (8809) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [33, 26, 47, 51, 50, 53], ⟨areaIndex (3, 8, 9), true, ((mkRat (5737) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, false⟩, [35, 25, 16, 41, 43, 39], ⟨areaIndex (3, 4, 8), false, ((mkRat (218719) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 3, false⟩, [36, 26, 18, 44, 1, 6, 50], ⟨areaIndex (0, 3, 9), true, ((mkRat (490797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 4, false⟩, [36, 26, 18, 44, 2, 33], ⟨areaIndex (0, 4, 9), false, ((mkRat (261091) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [37, 54, 20, 19, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (76553) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [56, 26, 55, 24, 43, 52], ⟨areaIndex (1, 4, 9), true, ((mkRat (33757) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [26, 60, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (80257) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 55, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (15037) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [62, 14, 25, 43, 39], ⟨areaIndex (1, 3, 8), true, ((mkRat (149121) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [62, 2, 61, 6, 33], ⟨areaIndex (1, 3, 4), true, ((mkRat (197417) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [24, 61, 26, 64, 56], ⟨areaIndex (1, 4, 9), true, ((mkRat (152193) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [24, 47, 26, 57, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (124109) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 26, 6, 18, 2, 66, 34], ⟨areaIndex (0, 8, 9), true, ((mkRat (104107) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [64, 29, 27], ⟨areaIndex (0, 1, 3), false, ((mkRat (401797) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [24, 6, 58], ⟨areaIndex (0, 3, 9), true, ((mkRat (518989) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [22, 64, 35], ⟨areaIndex (1, 4, 7), true, ((mkRat (190269) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [26, 65, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (338193) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 66, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (310109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [68, 13, 7, 59, 6, 64], ⟨areaIndex (3, 4, 6), true, ((mkRat (77713) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, false⟩, [35, 25, 16, 63, 64, 39], ⟨areaIndex (3, 4, 8), false, ((mkRat (43229) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, true⟩, [35, 25, 16, 63, 70, 22], ⟨areaIndex (4, 7, 8), true, ((mkRat (29397) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [37, 73, 20, 19, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (154723) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, false⟩, [39, 75, 25, 72, 64, 14], ⟨areaIndex (1, 3, 8), true, ((mkRat (39003) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [74, 26, 66, 24, 64, 71], ⟨areaIndex (1, 4, 9), true, ((mkRat (78849) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [26, 78, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (171849) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [72, 2, 79, 6, 33], ⟨areaIndex (1, 3, 4), true, ((mkRat (105351) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [24, 79, 26, 80, 74], ⟨areaIndex (1, 4, 9), true, ((mkRat (82299) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [24, 67, 26, 69, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (129513) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 26, 6, 18, 2, 82, 34], ⟨areaIndex (0, 8, 9), true, ((mkRat (104487) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [80, 29, 27], ⟨areaIndex (0, 1, 3), false, ((mkRat (12141) 15625))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [22, 80, 35], ⟨areaIndex (1, 4, 7), true, ((mkRat (216839) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [26, 81, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (175299) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 82, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (315513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [84, 13, 7, 76, 6, 80], ⟨areaIndex (3, 4, 6), true, ((mkRat (2049) 12500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, false⟩, [35, 25, 16, 77, 80, 39], ⟨areaIndex (3, 4, 8), false, ((mkRat (21477) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, true⟩, [35, 25, 16, 77, 85, 22], ⟨areaIndex (4, 7, 8), true, ((mkRat (118963) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [37, 88, 20, 19, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (19459) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, false⟩, [39, 90, 25, 87, 80, 14], ⟨areaIndex (1, 3, 8), true, ((mkRat (319729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [89, 26, 82, 24, 80, 86], ⟨areaIndex (1, 4, 9), true, ((mkRat (83573) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [26, 93, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (176573) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [87, 2, 94, 6, 33], ⟨areaIndex (1, 3, 4), true, ((mkRat (108161) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [24, 94, 26, 95, 89], ⟨areaIndex (1, 4, 9), true, ((mkRat (170131) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [24, 83, 26, 69, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (129649) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 26, 6, 18, 2, 97, 34], ⟨areaIndex (0, 8, 9), true, ((mkRat (208993) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [95, 29, 27], ⟨areaIndex (0, 1, 3), false, ((mkRat (95723) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [22, 95, 35], ⟨areaIndex (1, 4, 7), true, ((mkRat (228079) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [26, 96, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (356131) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 97, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (315649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [99, 13, 7, 91, 6, 95], ⟨areaIndex (3, 4, 6), true, ((mkRat (167691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, false⟩, [35, 25, 16, 92, 95, 39], ⟨areaIndex (3, 4, 8), false, ((mkRat (53547) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, true⟩, [35, 25, 16, 92, 100, 22], ⟨areaIndex (4, 7, 8), true, ((mkRat (239089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 7, 8, true⟩, [36, 26, 18, 96, 16, 105], ⟨areaIndex (7, 8, 9), true, ((mkRat (233) 2500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [37, 103, 20, 19, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (156093) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, false⟩, [39, 105, 25, 102, 95, 14], ⟨areaIndex (1, 3, 8), true, ((mkRat (321141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [104, 26, 97, 24, 95, 101], ⟨areaIndex (1, 4, 9), true, ((mkRat (85621) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [26, 109, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (178621) 500000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [17, 18, 106], ⟨areaIndex (1, 7, 8), true, ((mkRat (349) 1250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [102, 2, 110, 6, 33], ⟨areaIndex (1, 3, 4), true, ((mkRat (54659) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [24, 110, 26, 112, 104], ⟨areaIndex (1, 4, 9), true, ((mkRat (21561) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [22, 111, 25, 100, 35], ⟨areaIndex (4, 7, 8), true, ((mkRat (239243) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 7, 9⟩), [114, 18, 26, 111, 36], ⟨areaIndex (7, 8, 9), true, ((mkRat (5829) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [24, 98, 26, 69, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (32413) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 26, 6, 18, 2, 116, 34], ⟨areaIndex (0, 8, 9), true, ((mkRat (104497) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [112, 29, 27], ⟨areaIndex (0, 1, 3), false, ((mkRat (190289) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [22, 112, 35], ⟨areaIndex (1, 4, 7), true, ((mkRat (232707) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [26, 113, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (44811) 125000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [17, 18, 115], ⟨areaIndex (1, 7, 8), true, ((mkRat (8727) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 116, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (78913) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [118, 13, 7, 107, 6, 112], ⟨areaIndex (3, 4, 6), true, ((mkRat (169277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, true⟩, [35, 25, 121, 108, 118, 30], ⟨areaIndex (0, 3, 8), false, ((mkRat (612579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, false⟩, [35, 25, 121, 108, 112, 39], ⟨areaIndex (3, 4, 8), false, ((mkRat (21383) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, true⟩, [35, 25, 121, 108, 119, 22], ⟨areaIndex (4, 7, 8), true, ((mkRat (59943) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 7, 8, true⟩, [36, 26, 18, 113, 121, 126], ⟨areaIndex (7, 8, 9), true, ((mkRat (9337) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [37, 123, 20, 19, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (15627) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, false⟩, [39, 126, 25, 122, 112, 14], ⟨areaIndex (1, 3, 8), true, ((mkRat (321677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, true⟩, [125, 26, 116, 24, 29, 124], ⟨areaIndex (0, 3, 9), false, ((mkRat (27699) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [125, 26, 116, 24, 112, 120], ⟨areaIndex (1, 4, 9), true, ((mkRat (173047) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [26, 131, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (359047) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [17, 18, 127], ⟨areaIndex (1, 7, 8), true, ((mkRat (27937) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [122, 2, 132, 6, 33], ⟨areaIndex (1, 3, 4), true, ((mkRat (219653) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [24, 132, 26, 134, 125], ⟨areaIndex (1, 4, 9), true, ((mkRat (173611) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [22, 133, 25, 119, 35], ⟨areaIndex (4, 7, 8), true, ((mkRat (119927) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 7, 9⟩), [136, 18, 26, 133, 36], ⟨areaIndex (7, 8, 9), true, ((mkRat (23351) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [134, 29, 27], ⟨areaIndex (0, 1, 3), false, ((mkRat (379561) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [122, 6, 33], ⟨areaIndex (0, 3, 8), true, ((mkRat (52757) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [24, 6, 130], ⟨areaIndex (0, 4, 9), true, ((mkRat (43587) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [22, 134, 35], ⟨areaIndex (1, 4, 7), true, ((mkRat (234741) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 8)), [25, 129, 133], ⟨areaIndex (1, 3, 7), true, ((mkRat (694047) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [26, 135, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (359611) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [17, 18, 137], ⟨areaIndex (1, 7, 8), true, ((mkRat (69851) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [138, 13, 7, 128, 6, 134], ⟨areaIndex (3, 4, 6), true, ((mkRat (169979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, true⟩, [35, 25, 144, 129, 138, 30], ⟨areaIndex (0, 3, 8), false, ((mkRat (612227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, false⟩, [35, 25, 144, 129, 134, 39], ⟨areaIndex (3, 4, 8), false, ((mkRat (106831) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, true⟩, [35, 25, 144, 129, 141, 22], ⟨areaIndex (4, 7, 8), true, ((mkRat (24009) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 7, 8, true⟩, [36, 26, 18, 135, 144, 148], ⟨areaIndex (7, 8, 9), true, ((mkRat (93453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [37, 145, 20, 19, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (156349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, false⟩, [39, 148, 25, 122, 134, 142], ⟨areaIndex (1, 3, 8), true, ((mkRat (321929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, true⟩, [147, 26, 116, 24, 29, 146], ⟨areaIndex (0, 3, 9), false, ((mkRat (173041) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [147, 26, 116, 24, 134, 143], ⟨areaIndex (1, 4, 9), true, ((mkRat (173871) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 8), [25, 151, 144], ⟨areaIndex (1, 3, 7), true, ((mkRat (694333) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [26, 153, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (359871) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [17, 18, 149], ⟨areaIndex (1, 7, 8), true, ((mkRat (279453) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [19, 20, 145], ⟨areaIndex (2, 3, 4), true, ((mkRat (355979) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [122, 154, 25, 134, 39], ⟨areaIndex (1, 3, 8), true, ((mkRat (322041) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [122, 2, 155, 6, 33], ⟨areaIndex (1, 3, 4), true, ((mkRat (220117) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [157, 140, 24, 4, 29], ⟨areaIndex (2, 4, 9), true, ((mkRat (40951) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [24, 155, 26, 159, 147], ⟨areaIndex (1, 4, 9), true, ((mkRat (174129) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [22, 156, 25, 141, 35], ⟨areaIndex (4, 7, 8), true, ((mkRat (3752) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 7, 9⟩), [162, 18, 26, 156, 36], ⟨areaIndex (7, 8, 9), true, ((mkRat (23367) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [3, 26, 157, 117, 4, 116, 29], ⟨areaIndex (2, 8, 9), true, ((mkRat (137423) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [159, 29, 27], ⟨areaIndex (0, 1, 3), false, ((mkRat (379097) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [24, 6, 152], ⟨areaIndex (0, 4, 9), true, ((mkRat (349007) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [22, 159, 35], ⟨areaIndex (1, 4, 7), true, ((mkRat (235669) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 8)), [25, 158, 156], ⟨areaIndex (1, 3, 7), true, ((mkRat (347247) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [26, 161, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (360129) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [17, 18, 163], ⟨areaIndex (1, 7, 8), true, ((mkRat (69867) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [160, 164, 26], ⟨areaIndex (2, 4, 8), true, ((mkRat (394227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [165, 13, 7, 150, 6, 159], ⟨areaIndex (3, 4, 6), true, ((mkRat (170301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, true⟩, [35, 25, 170, 158, 165, 30], ⟨areaIndex (0, 3, 8), false, ((mkRat (306033) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, false⟩, [35, 25, 170, 158, 159, 39], ⟨areaIndex (3, 4, 8), false, ((mkRat (42717) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, true⟩, [35, 25, 170, 158, 167, 22], ⟨areaIndex (4, 7, 8), true, ((mkRat (60059) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 7, 8, true⟩, [36, 26, 18, 161, 170, 175], ⟨areaIndex (7, 8, 9), true, ((mkRat (9349) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [37, 172, 20, 19, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (31277) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, false⟩, [39, 175, 25, 122, 159, 168], ⟨areaIndex (1, 3, 8), true, ((mkRat (322211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [174, 26, 116, 24, 159, 169], ⟨areaIndex (1, 4, 9), true, ((mkRat (21781) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 8), [25, 178, 170], ⟨areaIndex (1, 3, 7), true, ((mkRat (694679) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [26, 179, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (45031) 125000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [17, 18, 176], ⟨areaIndex (1, 7, 8), true, ((mkRat (27949) 100000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [19, 20, 172], ⟨areaIndex (2, 3, 4), true, ((mkRat (356301) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [122, 180, 25, 159, 39], ⟨areaIndex (1, 3, 8), true, ((mkRat (322283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [171, 2, 181, 4, 33], ⟨areaIndex (1, 2, 4), true, ((mkRat (10919) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [122, 2, 181, 6, 33], ⟨areaIndex (1, 3, 4), true, ((mkRat (440659) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [183, 166, 24, 4, 29], ⟨areaIndex (2, 4, 9), true, ((mkRat (16403) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [24, 181, 26, 186, 174], ⟨areaIndex (1, 4, 9), true, ((mkRat (87183) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [22, 182, 25, 167, 35], ⟨areaIndex (4, 7, 8), true, ((mkRat (240253) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 7, 9⟩), [189, 18, 26, 182, 36], ⟨areaIndex (7, 8, 9), true, ((mkRat (93497) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [3, 26, 183, 117, 4, 116, 29], ⟨areaIndex (2, 8, 9), true, ((mkRat (137491) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [186, 29, 27], ⟨areaIndex (0, 1, 3), false, ((mkRat (757769) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [122, 6, 173], ⟨areaIndex (0, 4, 8), true, ((mkRat (651757) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [22, 186, 35], ⟨areaIndex (1, 4, 7), true, ((mkRat (118047) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 8)), [25, 184, 182], ⟨areaIndex (1, 3, 7), true, ((mkRat (694773) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [26, 188, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (180183) 500000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [17, 18, 190], ⟨areaIndex (1, 7, 8), true, ((mkRat (279497) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [187, 191, 26], ⟨areaIndex (2, 4, 8), true, ((mkRat (394521) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [192, 13, 7, 177, 6, 186], ⟨areaIndex (3, 4, 6), true, ((mkRat (170449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [192, 13, 7, 177, 193, 196, 122], ⟨areaIndex (4, 6, 8), true, ((mkRat (362389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, true⟩, [35, 25, 197, 184, 192, 30], ⟨areaIndex (0, 3, 8), false, ((mkRat (76499) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 2, 4, false⟩, [35, 25, 197, 184, 185, 37, 38], ⟨areaIndex (2, 4, 8), false, ((mkRat (177299) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, false⟩, [35, 25, 197, 184, 186, 39], ⟨areaIndex (3, 4, 8), false, ((mkRat (4271) 10000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, true⟩, [35, 25, 197, 184, 194, 22], ⟨areaIndex (4, 7, 8), true, ((mkRat (120151) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 7, 8, true⟩, [36, 26, 18, 188, 197, 204], ⟨areaIndex (7, 8, 9), true, ((mkRat (93507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [37, 199, 20, 19, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (156401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, false⟩, [39, 204, 25, 122, 186, 195], ⟨areaIndex (1, 3, 8), true, ((mkRat (322369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, true⟩, [203, 26, 116, 24, 29, 201], ⟨areaIndex (0, 3, 9), false, ((mkRat (691957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [203, 26, 116, 24, 186, 196], ⟨areaIndex (1, 4, 9), true, ((mkRat (174421) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 8), [25, 207, 197], ⟨areaIndex (1, 3, 7), true, ((mkRat (347433) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [26, 209, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (360421) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [17, 18, 205], ⟨areaIndex (1, 7, 8), true, ((mkRat (279507) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [122, 210, 25, 186, 39], ⟨areaIndex (1, 3, 8), true, ((mkRat (64481) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [198, 2, 211, 4, 33], ⟨areaIndex (1, 2, 4), true, ((mkRat (3414) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [122, 2, 211, 6, 33], ⟨areaIndex (1, 3, 4), true, ((mkRat (220427) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 8⟩), [20, 193, 200, 4, 202], ⟨areaIndex (0, 4, 6), true, ((mkRat (147103) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [24, 211, 26, 215, 203], ⟨areaIndex (1, 4, 9), true, ((mkRat (6979) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [22, 212, 25, 194, 35], ⟨areaIndex (4, 7, 8), true, ((mkRat (24031) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 7, 9⟩), [218, 18, 26, 212, 36], ⟨areaIndex (7, 8, 9), true, ((mkRat (93511) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [215, 29, 27], ⟨areaIndex (0, 1, 3), false, ((mkRat (378787) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [122, 6, 201], ⟨areaIndex (0, 4, 8), true, ((mkRat (651831) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [24, 6, 208], ⟨areaIndex (0, 4, 9), true, ((mkRat (174607) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [22, 215, 35], ⟨areaIndex (1, 4, 7), true, ((mkRat (236289) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 8)), [25, 213, 212], ⟨areaIndex (1, 3, 7), true, ((mkRat (10858) 15625))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [26, 217, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (14419) 40000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [17, 18, 219], ⟨areaIndex (1, 7, 8), true, ((mkRat (279511) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [25, 116, 219], ⟨areaIndex (3, 7, 9), true, ((mkRat (316163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [220, 13, 7, 206, 6, 215], ⟨areaIndex (3, 4, 6), true, ((mkRat (170517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [220, 13, 7, 206, 221, 225, 122], ⟨areaIndex (4, 6, 8), true, ((mkRat (362423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [220, 13, 7, 206, 222, 217, 24], ⟨areaIndex (4, 6, 9), true, ((mkRat (67227) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [29, 228, 216, 7, 139, 122], ⟨areaIndex (3, 6, 8), true, ((mkRat (12797) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [201, 231, 9, 7, 11, 227, 219], ⟨areaIndex (6, 7, 9), true, ((mkRat (12699) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, true⟩, [35, 25, 226, 213, 220, 30], ⟨areaIndex (0, 3, 8), false, ((mkRat (305979) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 2, 4, false⟩, [35, 25, 226, 213, 214, 37, 38], ⟨areaIndex (2, 4, 8), false, ((mkRat (709181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, false⟩, [35, 25, 226, 213, 215, 39], ⟨areaIndex (3, 4, 8), false, ((mkRat (106767) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, true⟩, [35, 25, 226, 213, 223, 22], ⟨areaIndex (4, 7, 8), true, ((mkRat (240333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 7, 8, true⟩, [36, 26, 18, 217, 226, 236], ⟨areaIndex (7, 8, 9), true, ((mkRat (23379) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [37, 228, 20, 19, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (156409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, false⟩, [39, 236, 25, 122, 215, 224], ⟨areaIndex (1, 3, 8), true, ((mkRat (161223) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [235, 26, 116, 24, 215, 225], ⟨areaIndex (1, 4, 9), true, ((mkRat (349) 2000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [235, 26, 116, 24, 22, 236], ⟨areaIndex (4, 7, 9), true, ((mkRat (25433) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 8), [25, 239, 226], ⟨areaIndex (1, 3, 7), true, ((mkRat (694957) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [26, 240, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (721) 2000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [17, 18, 237], ⟨areaIndex (1, 7, 8), true, ((mkRat (69879) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [19, 20, 228], ⟨areaIndex (2, 3, 4), true, ((mkRat (356517) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [241, 230, 232], ⟨areaIndex (4, 6, 7), true, ((mkRat (116227) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [49, 9, 7, 10, 233], ⟨areaIndex (0, 6, 7), true, ((mkRat (125193) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [122, 242, 25, 215, 39], ⟨areaIndex (1, 3, 8), true, ((mkRat (322463) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [122, 2, 243, 6, 33], ⟨areaIndex (1, 3, 4), true, ((mkRat (440943) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 8⟩), [20, 221, 229, 4, 234], ⟨areaIndex (0, 4, 6), true, ((mkRat (147121) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [24, 243, 26, 249, 235], ⟨areaIndex (1, 4, 9), true, ((mkRat (6981) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [22, 244, 25, 223, 35], ⟨areaIndex (4, 7, 8), true, ((mkRat (240337) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 7, 9⟩), [252, 18, 26, 244, 36], ⟨areaIndex (7, 8, 9), true, ((mkRat (93517) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [249, 29, 27], ⟨areaIndex (0, 1, 3), false, ((mkRat (151497) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [245, 28, 29], ⟨areaIndex (0, 2, 4), false, ((mkRat (841913) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [22, 249, 35], ⟨areaIndex (1, 4, 7), true, ((mkRat (118189) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [26, 251, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (14421) 40000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [17, 18, 253], ⟨areaIndex (1, 7, 8), true, ((mkRat (279517) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [25, 116, 253], ⟨areaIndex (3, 7, 9), true, ((mkRat (316169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [254, 13, 7, 238, 6, 249], ⟨areaIndex (3, 4, 6), true, ((mkRat (42637) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [29, 260, 250, 7, 49, 22], ⟨areaIndex (3, 6, 7), true, ((mkRat (38229) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, false⟩, [35, 25, 258, 248, 249, 39], ⟨areaIndex (3, 4, 8), false, ((mkRat (427053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, true⟩, [35, 25, 258, 248, 256, 22], ⟨areaIndex (4, 7, 8), true, ((mkRat (240347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 6, false⟩, [36, 26, 18, 251, 238, 250, 9], ⟨areaIndex (0, 6, 9), true, ((mkRat (2197) 15625))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [37, 260, 20, 19, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (39103) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [262, 26, 116, 24, 22, 263], ⟨areaIndex (4, 7, 9), true, ((mkRat (101737) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 255 (0, 2, 4) true, [((mkRat (841913) 1000000), []), (-1, [1])]⟩,
    ⟨.endpoint 254 (0, 1, 3) false, [((mkRat (151497) 200000), []), (-1, [0])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 245 (2, 3, 4) true, [((mkRat (643483) 1000000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 22 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 249 (1, 3, 4) true, [((mkRat (559057) 1000000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 5 (0, 2, 6) true, [((mkRat (-93) 1000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 261 (3, 6, 7) false, [((mkRat (-38229) 200000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 246 (4, 6, 7) true, [((mkRat (-116227) 250000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 265 (0, 1, 6) false, [((mkRat (-39103) 250000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 263 (4, 7, 8) false, [((mkRat (-240347) 1000000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 122 (3, 4, 8) false, [((mkRat (-328913) 250000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 257 (1, 4, 8) false, [((mkRat (-14421) 40000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 259 (3, 7, 9) true, [((mkRat (-316169) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 266 (4, 7, 9) false, [((mkRat (-101737) 500000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 24 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 247 (0, 6, 7) true, [((mkRat (-125193) 1000000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 9 (0, 6, 8) true, [((mkRat (-93) 1000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 264 (0, 6, 9) true, [((mkRat (-2197) 15625), []), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.endpoint 13 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 18 (1, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [0, 10]), (1, [0, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 20 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 7 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 258 (1, 7, 8) false, [((mkRat (-279517) 1000000), []), (1, [0, 8]), (-1, [0, 10]), (-1, [8, 11]), (1, [9, 10])]⟩,
    ⟨.relation (.quad (2, 3, 8, 4) [6, 9] false), [((mkRat (-93) 125), []), (-1, [1]), (1, [1, 2]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 25 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 26 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 19 (2, 3, 6) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 7]), (-1, [2, 6]), (1, [7])]⟩],
    [⟨0, 1, false, ((mkRat (841913) 1000000))⟩,
    ⟨1, 0, false, ((mkRat (151497) 200000))⟩,
    ⟨2, 3, true, ((mkRat (61387) 500000))⟩,
    ⟨3, 1, false, ((mkRat (796971) 1000000))⟩,
    ⟨4, 2, false, ((mkRat (20887) 100000))⟩,
    ⟨4, 8, true, ((mkRat (223779) 250000))⟩,
    ⟨4, 9, true, ((mkRat (178513) 200000))⟩,
    ⟨5, 0, false, ((mkRat (173487) 250000))⟩,
    ⟨6, 7, true, ((mkRat (116691) 1000000))⟩,
    ⟨7, 6, false, ((mkRat (393639) 500000))⟩,
    ⟨8, 7, false, ((mkRat (18801) 40000))⟩,
    ⟨9, 6, true, ((mkRat (112697) 500000))⟩,
    ⟨10, 11, false, ((mkRat (145203) 200000))⟩,
    ⟨11, 10, true, ((mkRat (23173) 31250))⟩,
    ⟨11, 11, true, ((mkRat (283639) 500000))⟩,
    ⟨12, 0, false, ((mkRat (608263) 1000000))⟩,
    ⟨13, 12, false, ((mkRat (648141) 1000000))⟩,
    ⟨14, 13, false, ((mkRat (768049) 1000000))⟩,
    ⟨15, 12, true, ((mkRat (90543) 200000))⟩,
    ⟨15, 13, true, ((mkRat (567869) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (57411) 250000))⟩,
    ⟨17, 6, true, ((mkRat (123641) 500000))⟩,
    ⟨18, 6, true, ((mkRat (251853) 1000000))⟩,
    ⟨19, 7, false, ((mkRat (16587) 40000))⟩,
    ⟨20, 13, true, ((mkRat (592419) 1000000))⟩,
    ⟨21, 6, true, ((mkRat (191509) 500000))⟩,
    ⟨22, 7, true, ((mkRat (131851) 1000000))⟩,
    ⟨23, 11, false, ((mkRat (688649) 1000000))⟩,
    ⟨24, 1, false, ((mkRat (740813) 1000000))⟩,
    ⟨25, 1, true, ((mkRat (445253) 1000000))⟩,
    ⟨25, 2, true, ((mkRat (125537) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (76447) 500000))⟩,
    ⟨4, 2, false, ((mkRat (180741) 1000000))⟩,
    ⟨4, 3, false, ((mkRat (206371) 1000000))⟩,
    ⟨4, 8, true, ((mkRat (946523) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (236199) 250000))⟩,
    ⟨7, 6, false, ((mkRat (156283) 200000))⟩,
    ⟨26, 10, false, ((mkRat (17873) 20000))⟩,
    ⟨11, 10, true, ((mkRat (815471) 1000000))⟩,
    ⟨11, 11, true, ((mkRat (121589) 200000))⟩,
    ⟨12, 0, false, ((mkRat (594223) 1000000))⟩,
    ⟨13, 12, false, ((mkRat (638443) 1000000))⟩,
    ⟨14, 13, false, ((mkRat (379901) 500000))⟩,
    ⟨15, 12, true, ((mkRat (61491) 125000))⟩,
    ⟨15, 13, true, ((mkRat (121711) 200000))⟩,
    ⟨27, 13, false, ((mkRat (735321) 1000000))⟩,
    ⟨19, 7, false, ((mkRat (85713) 250000))⟩,
    ⟨20, 13, true, ((mkRat (622359) 1000000))⟩,
    ⟨21, 6, true, ((mkRat (438017) 1000000))⟩,
    ⟨22, 7, true, ((mkRat (147987) 1000000))⟩,
    ⟨23, 11, false, ((mkRat (85253) 125000))⟩,
    ⟨24, 1, false, ((mkRat (70353) 100000))⟩,
    ⟨25, 1, true, ((mkRat (128637) 250000))⟩,
    ⟨25, 2, true, ((mkRat (13219) 100000))⟩,
    ⟨2, 0, true, ((mkRat (112661) 250000))⟩,
    ⟨2, 3, true, ((mkRat (78253) 500000))⟩,
    ⟨4, 2, false, ((mkRat (11077) 62500))⟩,
    ⟨4, 3, false, ((mkRat (100143) 500000))⟩,
    ⟨4, 8, true, ((mkRat (47811) 50000))⟩,
    ⟨4, 9, true, ((mkRat (477479) 500000))⟩,
    ⟨28, 7, true, ((mkRat (30993) 200000))⟩,
    ⟨7, 6, false, ((mkRat (779739) 1000000))⟩,
    ⟨26, 10, false, ((mkRat (446417) 500000))⟩,
    ⟨11, 10, true, ((mkRat (414653) 500000))⟩,
    ⟨11, 11, true, ((mkRat (77083) 125000))⟩,
    ⟨12, 0, false, ((mkRat (591853) 1000000))⟩,
    ⟨13, 12, false, ((mkRat (635671) 1000000))⟩,
    ⟨15, 12, true, ((mkRat (104187) 200000))⟩,
    ⟨27, 13, false, ((mkRat (718491) 1000000))⟩,
    ⟨19, 7, false, ((mkRat (158621) 500000))⟩,
    ⟨20, 13, true, ((mkRat (651673) 1000000))⟩,
    ⟨21, 6, true, ((mkRat (246981) 500000))⟩,
    ⟨22, 7, true, ((mkRat (19787) 125000))⟩,
    ⟨23, 11, false, ((mkRat (680631) 1000000))⟩,
    ⟨24, 1, false, ((mkRat (87133) 125000))⟩],
    [((mkRat (112661) 250000), (mkRat (591853) 1000000)), ((mkRat (128637) 250000), (mkRat (87133) 125000)), ((mkRat (13219) 100000), (mkRat (11077) 62500)), ((mkRat (78253) 500000), (mkRat (100143) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (246981) 500000), (mkRat (779739) 1000000)), ((mkRat (19787) 125000), (mkRat (158621) 500000)), ((mkRat (47811) 50000), 1), ((mkRat (477479) 500000), 1), ((mkRat (414653) 500000), (mkRat (446417) 500000)), ((mkRat (77083) 125000), (mkRat (680631) 1000000)), ((mkRat (104187) 200000), (mkRat (635671) 1000000)), ((mkRat (651673) 1000000), (mkRat (718491) 1000000))]⟩⟩

def mmmm_node_rpppmmmpmEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-1256331097) 62500000000)),
    .box (0, 3, 8) true ((mkRat (-14325788891) 31250000000)),
    .box (0, 3, 9) true ((mkRat (-33688234833) 62500000000)),
    .box (0, 4, 6) false ((mkRat (-107605717197) 250000000000)),
    .box (0, 4, 8) false ((mkRat (-346492569767) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-188515655787) 500000000000)),
    .box (0, 7, 9) true ((mkRat (626412197) 50000000000)),
    .box (0, 8, 9) true ((mkRat (-107778940537) 1000000000000)),
    .box (1, 2, 8) true ((mkRat (-57393379003) 125000000000)),
    .box (1, 2, 9) true ((mkRat (-21137206377) 62500000000)),
    .box (1, 3, 8) true ((mkRat (-184329341513) 500000000000)),
    .box (1, 3, 9) true ((mkRat (-55162118127) 200000000000)),
    .box (1, 6, 7) true ((mkRat (-94168403127) 250000000000)),
    .box (1, 6, 8) true ((mkRat (-48159662563) 250000000000)),
    .box (1, 6, 9) true ((mkRat (-21099307221) 125000000000)),
    .box (1, 7, 8) false ((mkRat (-47060906521) 250000000000)),
    .box (2, 4, 8) false ((mkRat (-27411694287) 62500000000)),
    .box (2, 4, 9) false ((mkRat (-73803904797) 500000000000)),
    .box (2, 7, 8) false ((mkRat (3995103839) 50000000000)),
    .box (2, 7, 9) true ((mkRat (-20837839657) 125000000000)),
    .box (2, 8, 9) true ((mkRat (-122679221521) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-18222716203) 250000000000)),
    .box (3, 6, 9) false ((mkRat (-25769908683) 1000000000000)),
    .box (4, 6, 8) true ((mkRat (-6479476311) 31250000000)),
    .box (4, 6, 9) true ((mkRat (-17086544811) 1000000000000)),
    .box (6, 7, 8) false ((mkRat (75561884081) 1000000000000)),
    .box (6, 7, 9) true ((mkRat (-903757059) 15625000000)),
    .box (6, 8, 9) true ((mkRat (-59713870073) 1000000000000)),
    .capacity ⟨(2, 3, 7), [8], 6, ((2, 6, 7), false)⟩ true ((mkRat (5338342229) 12500000000)),
    .capacity ⟨(2, 4, 8), [9], 6, ((2, 6, 8), true)⟩ false ((mkRat (310990242251) 500000000000)),
    .capacity ⟨(6, 8, 9), [], 2, ((2, 6, 9), true)⟩ true ((mkRat (26385317497) 125000000000))],
   .plucker ⟨2, 0, 6, 7, 8⟩⟩

def mmmm_node_rpppmmmpmStage0Input : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205047) 1000000), (mkRat (834421) 1000000)), ((mkRat (1778) 15625), (mkRat (582673) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (825791) 1000000)), ((mkRat (191877) 500000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821177) 1000000))]

def mmmm_node_rpppmmmpmStage0Facts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))))))))

def mmmm_node_rpppmmmpmStage0SignData1 : List SignStep := (mmmm_node_rpppmmmpmStage0.signs.drop 0).take 8
def mmmm_node_rpppmmmpmStage0Facts1 : List SFact := mmmm_node_rpppmmmpmStage0SignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmpmStage0Facts0
theorem mmmm_node_rpppmmmpmStage0Signs1_checked :
    replaySigns .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts0 mmmm_node_rpppmmmpmStage0SignData1 = some mmmm_node_rpppmmmpmStage0Facts1 := by
  decide +kernel

def mmmm_node_rpppmmmpmStage0SignData2 : List SignStep := (mmmm_node_rpppmmmpmStage0.signs.drop 8).take 8
def mmmm_node_rpppmmmpmStage0Facts2 : List SFact := mmmm_node_rpppmmmpmStage0SignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmpmStage0Facts1
theorem mmmm_node_rpppmmmpmStage0Signs2_checked :
    replaySigns .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts1 mmmm_node_rpppmmmpmStage0SignData2 = some mmmm_node_rpppmmmpmStage0Facts2 := by
  decide +kernel

def mmmm_node_rpppmmmpmStage0SignData3 : List SignStep := (mmmm_node_rpppmmmpmStage0.signs.drop 16).take 8
def mmmm_node_rpppmmmpmStage0Facts3 : List SFact := mmmm_node_rpppmmmpmStage0SignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmpmStage0Facts2
theorem mmmm_node_rpppmmmpmStage0Signs3_checked :
    replaySigns .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts2 mmmm_node_rpppmmmpmStage0SignData3 = some mmmm_node_rpppmmmpmStage0Facts3 := by
  decide +kernel

def mmmm_node_rpppmmmpmStage0SignData4 : List SignStep := (mmmm_node_rpppmmmpmStage0.signs.drop 24).take 2
def mmmm_node_rpppmmmpmStage0Facts4 : List SFact := mmmm_node_rpppmmmpmStage0SignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmpmStage0Facts3
theorem mmmm_node_rpppmmmpmStage0Signs4_checked :
    replaySigns .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts3 mmmm_node_rpppmmmpmStage0SignData4 = some mmmm_node_rpppmmmpmStage0Facts4 := by
  decide +kernel

theorem mmmm_node_rpppmmmpmStage0Signs_checked :
    replaySigns .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts0 mmmm_node_rpppmmmpmStage0.signs = some mmmm_node_rpppmmmpmStage0Facts4 := by
  change replaySigns .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts0 (mmmm_node_rpppmmmpmStage0SignData1 ++ (mmmm_node_rpppmmmpmStage0SignData2 ++ (mmmm_node_rpppmmmpmStage0SignData3 ++ (mmmm_node_rpppmmmpmStage0SignData4)))) = some mmmm_node_rpppmmmpmStage0Facts4
  simp only [replaySigns_append, mmmm_node_rpppmmmpmStage0Signs1_checked, mmmm_node_rpppmmmpmStage0Signs2_checked, mmmm_node_rpppmmmpmStage0Signs3_checked, mmmm_node_rpppmmmpmStage0Signs4_checked, Option.bind_some]

theorem mmmm_node_rpppmmmpmStage0Seeds0_checked :
    (listSlice mmmm_node_rpppmmmpmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmpmStage0Seeds1_checked :
    (listSlice mmmm_node_rpppmmmpmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmpmStage0Seeds2_checked :
    (listSlice mmmm_node_rpppmmmpmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmpmStage0Seeds3_checked :
    (listSlice mmmm_node_rpppmmmpmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmpmStage0Seeds4_checked :
    (listSlice mmmm_node_rpppmmmpmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmpmStage0Seeds5_checked :
    (listSlice mmmm_node_rpppmmmpmStage0.area.seeds (40,1)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmpmStage0Seeds_checked : mmmm_node_rpppmmmpmStage0.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmmpmStage0Seeds0_checked, mmmm_node_rpppmmmpmStage0Seeds1_checked, mmmm_node_rpppmmmpmStage0Seeds2_checked, mmmm_node_rpppmmmpmStage0Seeds3_checked, mmmm_node_rpppmmmpmStage0Seeds4_checked, mmmm_node_rpppmmmpmStage0Seeds5_checked]

def mmmm_node_rpppmmmpmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (166876335021) 1000000000000))⟩,
    ⟨13, true, ((mkRat (408507) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (408503) 1000000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (23704284493) 25000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (7655076881) 50000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨148, true, ((mkRat (279) 1000))⟩,
    ⟨178, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨248, true, ((mkRat (279) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (65224017) 312500000))⟩,
    ⟨23, false, ((mkRat (10435923017) 50000000000))⟩,
    ⟨34, false, ((mkRat (197942228729) 200000000000))⟩,
    ⟨37, false, ((mkRat (7290949063) 8000000000))⟩,
    ⟨39, false, ((mkRat (78225091301) 100000000000))⟩,
    ⟨47, false, ((mkRat (36454815217) 40000000000))⟩,
    ⟨48, false, ((mkRat (420883652239) 500000000000))⟩,
    ⟨134, false, ((mkRat (10334381209) 15625000000))⟩,
    ⟨137, false, ((mkRat (179713) 200000))⟩,
    ⟨148, false, ((mkRat (516975235481) 1000000000000))⟩,
    ⟨234, false, ((mkRat (3307022781) 5000000000))⟩,
    ⟨247, false, ((mkRat (898567) 1000000))⟩,
    ⟨347, false, ((mkRat (161484171271) 200000000000))⟩,
    ⟨348, false, ((mkRat (139471128653) 250000000000))⟩,
    ⟨138, true, ((mkRat (128721) 500000))⟩,
    ⟨124, true, ((mkRat (8311) 50000))⟩,
    ⟨134, true, ((mkRat (345091) 1000000))⟩,
    ⟨149, true, ((mkRat (26009) 250000))⟩,
    ⟨389, true, ((mkRat (108779) 1000000))⟩,
    ⟨16, true, ((mkRat (138251) 1000000))⟩,
    ⟨89, true, ((mkRat (206059) 1000000))⟩,
    ⟨13, false, ((mkRat (853337) 1000000))⟩,
    ⟨37, true, ((mkRat (1827) 2500))⟩,
    ⟨38, true, ((mkRat (96351) 250000))⟩,
    ⟨49, true, ((mkRat (6473) 25000))⟩,
    ⟨148, true, ((mkRat (72509) 250000))⟩,
    ⟨348, true, ((mkRat (294779) 1000000))⟩,
    ⟨346, true, ((mkRat (8809) 62500))⟩,
    ⟨389, true, ((mkRat (5737) 50000))⟩,
    ⟨348, false, ((mkRat (218719) 500000))⟩,
    ⟨39, true, ((mkRat (490797) 1000000))⟩,
    ⟨49, false, ((mkRat (261091) 500000))⟩,
    ⟨16, true, ((mkRat (76553) 500000))⟩,
    ⟨149, true, ((mkRat (33757) 250000))⟩,
    ⟨148, true, ((mkRat (80257) 250000))⟩,
    ⟨348, true, ((mkRat (15037) 50000))⟩,
    ⟨138, true, ((mkRat (149121) 500000))⟩,
    ⟨134, true, ((mkRat (197417) 500000))⟩,
    ⟨149, true, ((mkRat (152193) 1000000))⟩,
    ⟨389, true, ((mkRat (124109) 1000000))⟩,
    ⟨89, true, ((mkRat (104107) 500000))⟩,
    ⟨13, false, ((mkRat (401797) 500000))⟩,
    ⟨39, true, ((mkRat (518989) 1000000))⟩,
    ⟨147, true, ((mkRat (190269) 1000000))⟩,
    ⟨148, true, ((mkRat (338193) 1000000))⟩,
    ⟨348, true, ((mkRat (310109) 1000000))⟩,
    ⟨346, true, ((mkRat (77713) 500000))⟩,
    ⟨348, false, ((mkRat (43229) 100000))⟩,
    ⟨478, true, ((mkRat (29397) 125000))⟩,
    ⟨16, true, ((mkRat (154723) 1000000))⟩,
    ⟨138, true, ((mkRat (39003) 125000))⟩,
    ⟨149, true, ((mkRat (78849) 500000))⟩,
    ⟨148, true, ((mkRat (171849) 500000))⟩,
    ⟨134, true, ((mkRat (105351) 250000))⟩,
    ⟨149, true, ((mkRat (82299) 500000))⟩,
    ⟨389, true, ((mkRat (129513) 1000000))⟩,
    ⟨89, true, ((mkRat (104487) 500000))⟩,
    ⟨13, false, ((mkRat (12141) 15625))⟩,
    ⟨147, true, ((mkRat (216839) 1000000))⟩,
    ⟨148, true, ((mkRat (175299) 500000))⟩,
    ⟨348, true, ((mkRat (315513) 1000000))⟩,
    ⟨346, true, ((mkRat (2049) 12500))⟩,
    ⟨348, false, ((mkRat (21477) 50000))⟩,
    ⟨478, true, ((mkRat (118963) 500000))⟩,
    ⟨16, true, ((mkRat (19459) 125000))⟩,
    ⟨138, true, ((mkRat (319729) 1000000))⟩,
    ⟨149, true, ((mkRat (83573) 500000))⟩,
    ⟨148, true, ((mkRat (176573) 500000))⟩,
    ⟨134, true, ((mkRat (108161) 250000))⟩,
    ⟨149, true, ((mkRat (170131) 1000000))⟩,
    ⟨389, true, ((mkRat (129649) 1000000))⟩,
    ⟨89, true, ((mkRat (208993) 1000000))⟩,
    ⟨13, false, ((mkRat (95723) 125000))⟩,
    ⟨147, true, ((mkRat (228079) 1000000))⟩,
    ⟨148, true, ((mkRat (356131) 1000000))⟩,
    ⟨348, true, ((mkRat (315649) 1000000))⟩,
    ⟨346, true, ((mkRat (167691) 1000000))⟩,
    ⟨348, false, ((mkRat (53547) 125000))⟩,
    ⟨478, true, ((mkRat (239089) 1000000))⟩,
    ⟨789, true, ((mkRat (233) 2500))⟩,
    ⟨16, true, ((mkRat (156093) 1000000))⟩,
    ⟨138, true, ((mkRat (321141) 1000000))⟩,
    ⟨149, true, ((mkRat (85621) 500000))⟩,
    ⟨148, true, ((mkRat (178621) 500000))⟩,
    ⟨178, true, ((mkRat (349) 1250))⟩,
    ⟨134, true, ((mkRat (54659) 125000))⟩,
    ⟨149, true, ((mkRat (21561) 125000))⟩,
    ⟨478, true, ((mkRat (239243) 1000000))⟩,
    ⟨789, true, ((mkRat (5829) 62500))⟩,
    ⟨389, true, ((mkRat (32413) 250000))⟩,
    ⟨89, true, ((mkRat (104497) 500000))⟩,
    ⟨13, false, ((mkRat (190289) 250000))⟩,
    ⟨147, true, ((mkRat (232707) 1000000))⟩,
    ⟨148, true, ((mkRat (44811) 125000))⟩,
    ⟨178, true, ((mkRat (8727) 31250))⟩,
    ⟨348, true, ((mkRat (78913) 250000))⟩,
    ⟨346, true, ((mkRat (169277) 1000000))⟩,
    ⟨38, false, ((mkRat (612579) 1000000))⟩,
    ⟨348, false, ((mkRat (21383) 50000))⟩,
    ⟨478, true, ((mkRat (59943) 250000))⟩,
    ⟨789, true, ((mkRat (9337) 100000))⟩,
    ⟨16, true, ((mkRat (15627) 100000))⟩,
    ⟨138, true, ((mkRat (321677) 1000000))⟩,
    ⟨39, false, ((mkRat (27699) 40000))⟩,
    ⟨149, true, ((mkRat (173047) 1000000))⟩,
    ⟨148, true, ((mkRat (359047) 1000000))⟩,
    ⟨178, true, ((mkRat (27937) 100000))⟩,
    ⟨134, true, ((mkRat (219653) 500000))⟩,
    ⟨149, true, ((mkRat (173611) 1000000))⟩,
    ⟨478, true, ((mkRat (119927) 500000))⟩,
    ⟨789, true, ((mkRat (23351) 250000))⟩,
    ⟨13, false, ((mkRat (379561) 500000))⟩,
    ⟨38, true, ((mkRat (52757) 125000))⟩,
    ⟨49, true, ((mkRat (43587) 125000))⟩,
    ⟨147, true, ((mkRat (234741) 1000000))⟩,
    ⟨137, true, ((mkRat (694047) 1000000))⟩,
    ⟨148, true, ((mkRat (359611) 1000000))⟩,
    ⟨178, true, ((mkRat (69851) 250000))⟩,
    ⟨346, true, ((mkRat (169979) 1000000))⟩,
    ⟨38, false, ((mkRat (612227) 1000000))⟩,
    ⟨348, false, ((mkRat (106831) 250000))⟩,
    ⟨478, true, ((mkRat (24009) 100000))⟩,
    ⟨789, true, ((mkRat (93453) 1000000))⟩,
    ⟨16, true, ((mkRat (156349) 1000000))⟩,
    ⟨138, true, ((mkRat (321929) 1000000))⟩,
    ⟨39, false, ((mkRat (173041) 250000))⟩,
    ⟨149, true, ((mkRat (173871) 1000000))⟩,
    ⟨137, true, ((mkRat (694333) 1000000))⟩,
    ⟨148, true, ((mkRat (359871) 1000000))⟩,
    ⟨178, true, ((mkRat (279453) 1000000))⟩,
    ⟨234, true, ((mkRat (355979) 1000000))⟩,
    ⟨138, true, ((mkRat (322041) 1000000))⟩,
    ⟨134, true, ((mkRat (220117) 500000))⟩,
    ⟨249, true, ((mkRat (40951) 250000))⟩,
    ⟨149, true, ((mkRat (174129) 1000000))⟩,
    ⟨478, true, ((mkRat (3752) 15625))⟩,
    ⟨789, true, ((mkRat (23367) 250000))⟩,
    ⟨289, true, ((mkRat (137423) 1000000))⟩,
    ⟨13, false, ((mkRat (379097) 500000))⟩,
    ⟨49, true, ((mkRat (349007) 1000000))⟩,
    ⟨147, true, ((mkRat (235669) 1000000))⟩,
    ⟨137, true, ((mkRat (347247) 500000))⟩,
    ⟨148, true, ((mkRat (360129) 1000000))⟩,
    ⟨178, true, ((mkRat (69867) 250000))⟩,
    ⟨248, true, ((mkRat (394227) 1000000))⟩,
    ⟨346, true, ((mkRat (170301) 1000000))⟩,
    ⟨38, false, ((mkRat (306033) 500000))⟩,
    ⟨348, false, ((mkRat (42717) 100000))⟩,
    ⟨478, true, ((mkRat (60059) 250000))⟩,
    ⟨789, true, ((mkRat (9349) 100000))⟩,
    ⟨16, true, ((mkRat (31277) 200000))⟩,
    ⟨138, true, ((mkRat (322211) 1000000))⟩,
    ⟨149, true, ((mkRat (21781) 125000))⟩,
    ⟨137, true, ((mkRat (694679) 1000000))⟩,
    ⟨148, true, ((mkRat (45031) 125000))⟩,
    ⟨178, true, ((mkRat (27949) 100000))⟩,
    ⟨234, true, ((mkRat (356301) 1000000))⟩,
    ⟨138, true, ((mkRat (322283) 1000000))⟩,
    ⟨124, true, ((mkRat (10919) 50000))⟩,
    ⟨134, true, ((mkRat (440659) 1000000))⟩,
    ⟨249, true, ((mkRat (16403) 100000))⟩,
    ⟨149, true, ((mkRat (87183) 500000))⟩,
    ⟨478, true, ((mkRat (240253) 1000000))⟩,
    ⟨789, true, ((mkRat (93497) 1000000))⟩,
    ⟨289, true, ((mkRat (137491) 1000000))⟩,
    ⟨13, false, ((mkRat (757769) 1000000))⟩,
    ⟨48, true, ((mkRat (651757) 1000000))⟩,
    ⟨147, true, ((mkRat (118047) 500000))⟩,
    ⟨137, true, ((mkRat (694773) 1000000))⟩,
    ⟨148, true, ((mkRat (180183) 500000))⟩,
    ⟨178, true, ((mkRat (279497) 1000000))⟩,
    ⟨248, true, ((mkRat (394521) 1000000))⟩,
    ⟨346, true, ((mkRat (170449) 1000000))⟩,
    ⟨468, true, ((mkRat (362389) 1000000))⟩,
    ⟨38, false, ((mkRat (76499) 125000))⟩,
    ⟨248, false, ((mkRat (177299) 250000))⟩,
    ⟨348, false, ((mkRat (4271) 10000))⟩,
    ⟨478, true, ((mkRat (120151) 500000))⟩,
    ⟨789, true, ((mkRat (93507) 1000000))⟩,
    ⟨16, true, ((mkRat (156401) 1000000))⟩,
    ⟨138, true, ((mkRat (322369) 1000000))⟩,
    ⟨39, false, ((mkRat (691957) 1000000))⟩,
    ⟨149, true, ((mkRat (174421) 1000000))⟩,
    ⟨137, true, ((mkRat (347433) 500000))⟩,
    ⟨148, true, ((mkRat (360421) 1000000))⟩,
    ⟨178, true, ((mkRat (279507) 1000000))⟩,
    ⟨138, true, ((mkRat (64481) 200000))⟩,
    ⟨124, true, ((mkRat (3414) 15625))⟩,
    ⟨134, true, ((mkRat (220427) 500000))⟩,
    ⟨46, true, ((mkRat (147103) 500000))⟩,
    ⟨149, true, ((mkRat (6979) 40000))⟩,
    ⟨478, true, ((mkRat (24031) 100000))⟩,
    ⟨789, true, ((mkRat (93511) 1000000))⟩,
    ⟨13, false, ((mkRat (378787) 500000))⟩,
    ⟨48, true, ((mkRat (651831) 1000000))⟩,
    ⟨49, true, ((mkRat (174607) 500000))⟩,
    ⟨147, true, ((mkRat (236289) 1000000))⟩,
    ⟨137, true, ((mkRat (10858) 15625))⟩,
    ⟨148, true, ((mkRat (14419) 40000))⟩,
    ⟨178, true, ((mkRat (279511) 1000000))⟩,
    ⟨379, true, ((mkRat (316163) 1000000))⟩,
    ⟨346, true, ((mkRat (170517) 1000000))⟩,
    ⟨468, true, ((mkRat (362423) 1000000))⟩,
    ⟨469, true, ((mkRat (67227) 500000))⟩,
    ⟨368, true, ((mkRat (12797) 125000))⟩,
    ⟨679, true, ((mkRat (12699) 100000))⟩,
    ⟨38, false, ((mkRat (305979) 500000))⟩,
    ⟨248, false, ((mkRat (709181) 1000000))⟩,
    ⟨348, false, ((mkRat (106767) 250000))⟩,
    ⟨478, true, ((mkRat (240333) 1000000))⟩,
    ⟨789, true, ((mkRat (23379) 250000))⟩,
    ⟨16, true, ((mkRat (156409) 1000000))⟩,
    ⟨138, true, ((mkRat (161223) 500000))⟩,
    ⟨149, true, ((mkRat (349) 2000))⟩,
    ⟨479, true, ((mkRat (25433) 125000))⟩,
    ⟨137, true, ((mkRat (694957) 1000000))⟩,
    ⟨148, true, ((mkRat (721) 2000))⟩,
    ⟨178, true, ((mkRat (69879) 250000))⟩,
    ⟨234, true, ((mkRat (356517) 1000000))⟩,
    ⟨467, true, ((mkRat (116227) 250000))⟩,
    ⟨67, true, ((mkRat (125193) 1000000))⟩,
    ⟨138, true, ((mkRat (322463) 1000000))⟩,
    ⟨134, true, ((mkRat (440943) 1000000))⟩,
    ⟨46, true, ((mkRat (147121) 500000))⟩,
    ⟨149, true, ((mkRat (6981) 40000))⟩,
    ⟨478, true, ((mkRat (240337) 1000000))⟩,
    ⟨789, true, ((mkRat (93517) 1000000))⟩,
    ⟨13, false, ((mkRat (151497) 200000))⟩,
    ⟨24, false, ((mkRat (841913) 1000000))⟩,
    ⟨147, true, ((mkRat (118189) 500000))⟩,
    ⟨148, true, ((mkRat (14421) 40000))⟩,
    ⟨178, true, ((mkRat (279517) 1000000))⟩,
    ⟨379, true, ((mkRat (316169) 1000000))⟩,
    ⟨346, true, ((mkRat (42637) 250000))⟩,
    ⟨367, true, ((mkRat (38229) 200000))⟩,
    ⟨348, false, ((mkRat (427053) 1000000))⟩,
    ⟨478, true, ((mkRat (240347) 1000000))⟩,
    ⟨69, true, ((mkRat (2197) 15625))⟩,
    ⟨16, true, ((mkRat (39103) 250000))⟩,
    ⟨479, true, ((mkRat (101737) 500000))⟩]
theorem mmmm_node_rpppmmmpmStage0Records_eq : mmmm_node_rpppmmmpmStage0Records = mmmm_node_rpppmmmpmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rpppmmmpmStage0Area0_checked :
    mmmm_node_rpppmmmpmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts4 mmmm_node_rpppmmmpmStage0Records (0,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmpmStage0Area1_checked :
    mmmm_node_rpppmmmpmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts4 mmmm_node_rpppmmmpmStage0Records (12,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmpmStage0Area2_checked :
    mmmm_node_rpppmmmpmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts4 mmmm_node_rpppmmmpmStage0Records (24,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmpmStage0Area3_checked :
    mmmm_node_rpppmmmpmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts4 mmmm_node_rpppmmmpmStage0Records (36,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmpmStage0Area4_checked :
    mmmm_node_rpppmmmpmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts4 mmmm_node_rpppmmmpmStage0Records (48,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmpmStage0Area5_checked :
    mmmm_node_rpppmmmpmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts4 mmmm_node_rpppmmmpmStage0Records (60,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmpmStage0Area6_checked :
    mmmm_node_rpppmmmpmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts4 mmmm_node_rpppmmmpmStage0Records (72,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmpmStage0Area7_checked :
    mmmm_node_rpppmmmpmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts4 mmmm_node_rpppmmmpmStage0Records (84,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmpmStage0Area8_checked :
    mmmm_node_rpppmmmpmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts4 mmmm_node_rpppmmmpmStage0Records (96,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmpmStage0Area9_checked :
    mmmm_node_rpppmmmpmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts4 mmmm_node_rpppmmmpmStage0Records (108,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmpmStage0Area10_checked :
    mmmm_node_rpppmmmpmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts4 mmmm_node_rpppmmmpmStage0Records (120,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmpmStage0Area11_checked :
    mmmm_node_rpppmmmpmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts4 mmmm_node_rpppmmmpmStage0Records (132,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmpmStage0Area12_checked :
    mmmm_node_rpppmmmpmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts4 mmmm_node_rpppmmmpmStage0Records (144,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmpmStage0Area13_checked :
    mmmm_node_rpppmmmpmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts4 mmmm_node_rpppmmmpmStage0Records (156,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmpmStage0Area14_checked :
    mmmm_node_rpppmmmpmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts4 mmmm_node_rpppmmmpmStage0Records (168,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmpmStage0Area15_checked :
    mmmm_node_rpppmmmpmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts4 mmmm_node_rpppmmmpmStage0Records (180,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmpmStage0Area16_checked :
    mmmm_node_rpppmmmpmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts4 mmmm_node_rpppmmmpmStage0Records (192,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmpmStage0Area17_checked :
    mmmm_node_rpppmmmpmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts4 mmmm_node_rpppmmmpmStage0Records (204,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmpmStage0Area18_checked :
    mmmm_node_rpppmmmpmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts4 mmmm_node_rpppmmmpmStage0Records (216,10) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmpmStage0Area_checked :
    mmmm_node_rpppmmmpmStage0.area.check .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rpppmmmpmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 10)] mmmm_node_rpppmmmpmStage0Records_eq (by decide +kernel) mmmm_node_rpppmmmpmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmmpmStage0Area0_checked, mmmm_node_rpppmmmpmStage0Area1_checked, mmmm_node_rpppmmmpmStage0Area2_checked, mmmm_node_rpppmmmpmStage0Area3_checked, mmmm_node_rpppmmmpmStage0Area4_checked, mmmm_node_rpppmmmpmStage0Area5_checked, mmmm_node_rpppmmmpmStage0Area6_checked, mmmm_node_rpppmmmpmStage0Area7_checked, mmmm_node_rpppmmmpmStage0Area8_checked, mmmm_node_rpppmmmpmStage0Area9_checked, mmmm_node_rpppmmmpmStage0Area10_checked, mmmm_node_rpppmmmpmStage0Area11_checked, mmmm_node_rpppmmmpmStage0Area12_checked, mmmm_node_rpppmmmpmStage0Area13_checked, mmmm_node_rpppmmmpmStage0Area14_checked, mmmm_node_rpppmmmpmStage0Area15_checked, mmmm_node_rpppmmmpmStage0Area16_checked, mmmm_node_rpppmmmpmStage0Area17_checked, mmmm_node_rpppmmmpmStage0Area18_checked]

theorem mmmm_node_rpppmmmpmStage0Factors0_checked :
    (listSlice mmmm_node_rpppmmmpmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts4 mmmm_node_rpppmmmpmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmpmStage0Factors1_checked :
    (listSlice mmmm_node_rpppmmmpmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts4 mmmm_node_rpppmmmpmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmpmStage0Factors2_checked :
    (listSlice mmmm_node_rpppmmmpmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts4 mmmm_node_rpppmmmpmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmpmStage0Factors3_checked :
    (listSlice mmmm_node_rpppmmmpmStage0.coordinate.factors (24,5)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts4 mmmm_node_rpppmmmpmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmpmStage0Factors_checked : mmmm_node_rpppmmmpmStage0.coordinate.factors.all (CoordinateFactor.check .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts4 mmmm_node_rpppmmmpmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmmpmStage0Factors0_checked, mmmm_node_rpppmmmpmStage0Factors1_checked, mmmm_node_rpppmmmpmStage0Factors2_checked, mmmm_node_rpppmmmpmStage0Factors3_checked]

def mmmm_node_rpppmmmpmStage0CutData1 : List Cut := (mmmm_node_rpppmmmpmStage0.coordinate.updates.drop 0).take 5
def mmmm_node_rpppmmmpmStage0CutBox1 : Box := [((mkRat (408507) 1000000), (mkRat (151497) 200000)), ((mkRat (408503) 1000000), (mkRat (796971) 1000000)), ((mkRat (20287) 200000), (mkRat (20887) 100000)), ((mkRat (61387) 500000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205047) 1000000), (mkRat (834421) 1000000)), ((mkRat (1778) 15625), (mkRat (582673) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (825791) 1000000)), ((mkRat (191877) 500000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821177) 1000000))]
theorem mmmm_node_rpppmmmpmStage0Cut1_checked : fastRefineBox (mmmm_node_rpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0CutData1 = some mmmm_node_rpppmmmpmStage0CutBox1 := by
  decide +kernel

def mmmm_node_rpppmmmpmStage0CutData2 : List Cut := (mmmm_node_rpppmmmpmStage0.coordinate.updates.drop 5).take 5
def mmmm_node_rpppmmmpmStage0CutBox2 : Box := [((mkRat (408507) 1000000), (mkRat (173487) 250000)), ((mkRat (408503) 1000000), (mkRat (796971) 1000000)), ((mkRat (20287) 200000), (mkRat (20887) 100000)), ((mkRat (61387) 500000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205047) 1000000), (mkRat (393639) 500000)), ((mkRat (116691) 1000000), (mkRat (582673) 1000000)), ((mkRat (223779) 250000), 1), ((mkRat (178513) 200000), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (825791) 1000000)), ((mkRat (191877) 500000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821177) 1000000))]
theorem mmmm_node_rpppmmmpmStage0Cut2_checked : fastRefineBox (mmmm_node_rpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmpmStage0CutBox1 mmmm_node_rpppmmmpmStage0CutData2 = some mmmm_node_rpppmmmpmStage0CutBox2 := by
  decide +kernel

def mmmm_node_rpppmmmpmStage0CutData3 : List Cut := (mmmm_node_rpppmmmpmStage0.coordinate.updates.drop 10).take 5
def mmmm_node_rpppmmmpmStage0CutBox3 : Box := [((mkRat (408507) 1000000), (mkRat (173487) 250000)), ((mkRat (408503) 1000000), (mkRat (796971) 1000000)), ((mkRat (20287) 200000), (mkRat (20887) 100000)), ((mkRat (61387) 500000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (112697) 500000), (mkRat (393639) 500000)), ((mkRat (116691) 1000000), (mkRat (18801) 40000)), ((mkRat (223779) 250000), 1), ((mkRat (178513) 200000), 1), ((mkRat (23173) 31250), (mkRat (112063) 125000)), ((mkRat (283639) 500000), (mkRat (145203) 200000)), ((mkRat (191877) 500000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821177) 1000000))]
theorem mmmm_node_rpppmmmpmStage0Cut3_checked : fastRefineBox (mmmm_node_rpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmpmStage0CutBox2 mmmm_node_rpppmmmpmStage0CutData3 = some mmmm_node_rpppmmmpmStage0CutBox3 := by
  decide +kernel

def mmmm_node_rpppmmmpmStage0CutData4 : List Cut := (mmmm_node_rpppmmmpmStage0.coordinate.updates.drop 15).take 5
def mmmm_node_rpppmmmpmStage0CutBox4 : Box := [((mkRat (408507) 1000000), (mkRat (608263) 1000000)), ((mkRat (408503) 1000000), (mkRat (796971) 1000000)), ((mkRat (20287) 200000), (mkRat (20887) 100000)), ((mkRat (61387) 500000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (112697) 500000), (mkRat (393639) 500000)), ((mkRat (116691) 1000000), (mkRat (18801) 40000)), ((mkRat (223779) 250000), 1), ((mkRat (178513) 200000), 1), ((mkRat (23173) 31250), (mkRat (112063) 125000)), ((mkRat (283639) 500000), (mkRat (145203) 200000)), ((mkRat (90543) 200000), (mkRat (648141) 1000000)), ((mkRat (567869) 1000000), (mkRat (768049) 1000000))]
theorem mmmm_node_rpppmmmpmStage0Cut4_checked : fastRefineBox (mmmm_node_rpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmpmStage0CutBox3 mmmm_node_rpppmmmpmStage0CutData4 = some mmmm_node_rpppmmmpmStage0CutBox4 := by
  decide +kernel

def mmmm_node_rpppmmmpmStage0CutData5 : List Cut := (mmmm_node_rpppmmmpmStage0.coordinate.updates.drop 20).take 5
def mmmm_node_rpppmmmpmStage0CutBox5 : Box := [((mkRat (408507) 1000000), (mkRat (608263) 1000000)), ((mkRat (408503) 1000000), (mkRat (796971) 1000000)), ((mkRat (20287) 200000), (mkRat (20887) 100000)), ((mkRat (61387) 500000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (251853) 1000000), (mkRat (393639) 500000)), ((mkRat (116691) 1000000), (mkRat (16587) 40000)), ((mkRat (223779) 250000), 1), ((mkRat (178513) 200000), 1), ((mkRat (23173) 31250), (mkRat (112063) 125000)), ((mkRat (283639) 500000), (mkRat (145203) 200000)), ((mkRat (90543) 200000), (mkRat (648141) 1000000)), ((mkRat (592419) 1000000), (mkRat (768049) 1000000))]
theorem mmmm_node_rpppmmmpmStage0Cut5_checked : fastRefineBox (mmmm_node_rpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmpmStage0CutBox4 mmmm_node_rpppmmmpmStage0CutData5 = some mmmm_node_rpppmmmpmStage0CutBox5 := by
  decide +kernel

def mmmm_node_rpppmmmpmStage0CutData6 : List Cut := (mmmm_node_rpppmmmpmStage0.coordinate.updates.drop 25).take 5
def mmmm_node_rpppmmmpmStage0CutBox6 : Box := [((mkRat (408507) 1000000), (mkRat (608263) 1000000)), ((mkRat (445253) 1000000), (mkRat (740813) 1000000)), ((mkRat (20287) 200000), (mkRat (20887) 100000)), ((mkRat (61387) 500000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (191509) 500000), (mkRat (393639) 500000)), ((mkRat (131851) 1000000), (mkRat (16587) 40000)), ((mkRat (223779) 250000), 1), ((mkRat (178513) 200000), 1), ((mkRat (23173) 31250), (mkRat (112063) 125000)), ((mkRat (283639) 500000), (mkRat (688649) 1000000)), ((mkRat (90543) 200000), (mkRat (648141) 1000000)), ((mkRat (592419) 1000000), (mkRat (768049) 1000000))]
theorem mmmm_node_rpppmmmpmStage0Cut6_checked : fastRefineBox (mmmm_node_rpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmpmStage0CutBox5 mmmm_node_rpppmmmpmStage0CutData6 = some mmmm_node_rpppmmmpmStage0CutBox6 := by
  decide +kernel

def mmmm_node_rpppmmmpmStage0CutData7 : List Cut := (mmmm_node_rpppmmmpmStage0.coordinate.updates.drop 30).take 5
def mmmm_node_rpppmmmpmStage0CutBox7 : Box := [((mkRat (408507) 1000000), (mkRat (608263) 1000000)), ((mkRat (445253) 1000000), (mkRat (740813) 1000000)), ((mkRat (125537) 1000000), (mkRat (180741) 1000000)), ((mkRat (76447) 500000), (mkRat (206371) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (191509) 500000), (mkRat (393639) 500000)), ((mkRat (131851) 1000000), (mkRat (16587) 40000)), ((mkRat (946523) 1000000), 1), ((mkRat (178513) 200000), 1), ((mkRat (23173) 31250), (mkRat (112063) 125000)), ((mkRat (283639) 500000), (mkRat (688649) 1000000)), ((mkRat (90543) 200000), (mkRat (648141) 1000000)), ((mkRat (592419) 1000000), (mkRat (768049) 1000000))]
theorem mmmm_node_rpppmmmpmStage0Cut7_checked : fastRefineBox (mmmm_node_rpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmpmStage0CutBox6 mmmm_node_rpppmmmpmStage0CutData7 = some mmmm_node_rpppmmmpmStage0CutBox7 := by
  decide +kernel

def mmmm_node_rpppmmmpmStage0CutData8 : List Cut := (mmmm_node_rpppmmmpmStage0.coordinate.updates.drop 35).take 5
def mmmm_node_rpppmmmpmStage0CutBox8 : Box := [((mkRat (408507) 1000000), (mkRat (608263) 1000000)), ((mkRat (445253) 1000000), (mkRat (740813) 1000000)), ((mkRat (125537) 1000000), (mkRat (180741) 1000000)), ((mkRat (76447) 500000), (mkRat (206371) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (191509) 500000), (mkRat (156283) 200000)), ((mkRat (131851) 1000000), (mkRat (16587) 40000)), ((mkRat (946523) 1000000), 1), ((mkRat (236199) 250000), 1), ((mkRat (815471) 1000000), (mkRat (17873) 20000)), ((mkRat (121589) 200000), (mkRat (688649) 1000000)), ((mkRat (90543) 200000), (mkRat (648141) 1000000)), ((mkRat (592419) 1000000), (mkRat (768049) 1000000))]
theorem mmmm_node_rpppmmmpmStage0Cut8_checked : fastRefineBox (mmmm_node_rpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmpmStage0CutBox7 mmmm_node_rpppmmmpmStage0CutData8 = some mmmm_node_rpppmmmpmStage0CutBox8 := by
  decide +kernel

def mmmm_node_rpppmmmpmStage0CutData9 : List Cut := (mmmm_node_rpppmmmpmStage0.coordinate.updates.drop 40).take 5
def mmmm_node_rpppmmmpmStage0CutBox9 : Box := [((mkRat (408507) 1000000), (mkRat (594223) 1000000)), ((mkRat (445253) 1000000), (mkRat (740813) 1000000)), ((mkRat (125537) 1000000), (mkRat (180741) 1000000)), ((mkRat (76447) 500000), (mkRat (206371) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (191509) 500000), (mkRat (156283) 200000)), ((mkRat (131851) 1000000), (mkRat (16587) 40000)), ((mkRat (946523) 1000000), 1), ((mkRat (236199) 250000), 1), ((mkRat (815471) 1000000), (mkRat (17873) 20000)), ((mkRat (121589) 200000), (mkRat (688649) 1000000)), ((mkRat (61491) 125000), (mkRat (638443) 1000000)), ((mkRat (121711) 200000), (mkRat (379901) 500000))]
theorem mmmm_node_rpppmmmpmStage0Cut9_checked : fastRefineBox (mmmm_node_rpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmpmStage0CutBox8 mmmm_node_rpppmmmpmStage0CutData9 = some mmmm_node_rpppmmmpmStage0CutBox9 := by
  decide +kernel

def mmmm_node_rpppmmmpmStage0CutData10 : List Cut := (mmmm_node_rpppmmmpmStage0.coordinate.updates.drop 45).take 5
def mmmm_node_rpppmmmpmStage0CutBox10 : Box := [((mkRat (408507) 1000000), (mkRat (594223) 1000000)), ((mkRat (445253) 1000000), (mkRat (740813) 1000000)), ((mkRat (125537) 1000000), (mkRat (180741) 1000000)), ((mkRat (76447) 500000), (mkRat (206371) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (438017) 1000000), (mkRat (156283) 200000)), ((mkRat (147987) 1000000), (mkRat (85713) 250000)), ((mkRat (946523) 1000000), 1), ((mkRat (236199) 250000), 1), ((mkRat (815471) 1000000), (mkRat (17873) 20000)), ((mkRat (121589) 200000), (mkRat (688649) 1000000)), ((mkRat (61491) 125000), (mkRat (638443) 1000000)), ((mkRat (622359) 1000000), (mkRat (735321) 1000000))]
theorem mmmm_node_rpppmmmpmStage0Cut10_checked : fastRefineBox (mmmm_node_rpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmpmStage0CutBox9 mmmm_node_rpppmmmpmStage0CutData10 = some mmmm_node_rpppmmmpmStage0CutBox10 := by
  decide +kernel

def mmmm_node_rpppmmmpmStage0CutData11 : List Cut := (mmmm_node_rpppmmmpmStage0.coordinate.updates.drop 50).take 5
def mmmm_node_rpppmmmpmStage0CutBox11 : Box := [((mkRat (112661) 250000), (mkRat (594223) 1000000)), ((mkRat (128637) 250000), (mkRat (70353) 100000)), ((mkRat (13219) 100000), (mkRat (180741) 1000000)), ((mkRat (76447) 500000), (mkRat (206371) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (438017) 1000000), (mkRat (156283) 200000)), ((mkRat (147987) 1000000), (mkRat (85713) 250000)), ((mkRat (946523) 1000000), 1), ((mkRat (236199) 250000), 1), ((mkRat (815471) 1000000), (mkRat (17873) 20000)), ((mkRat (121589) 200000), (mkRat (85253) 125000)), ((mkRat (61491) 125000), (mkRat (638443) 1000000)), ((mkRat (622359) 1000000), (mkRat (735321) 1000000))]
theorem mmmm_node_rpppmmmpmStage0Cut11_checked : fastRefineBox (mmmm_node_rpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmpmStage0CutBox10 mmmm_node_rpppmmmpmStage0CutData11 = some mmmm_node_rpppmmmpmStage0CutBox11 := by
  decide +kernel

def mmmm_node_rpppmmmpmStage0CutData12 : List Cut := (mmmm_node_rpppmmmpmStage0.coordinate.updates.drop 55).take 5
def mmmm_node_rpppmmmpmStage0CutBox12 : Box := [((mkRat (112661) 250000), (mkRat (594223) 1000000)), ((mkRat (128637) 250000), (mkRat (70353) 100000)), ((mkRat (13219) 100000), (mkRat (11077) 62500)), ((mkRat (78253) 500000), (mkRat (100143) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (438017) 1000000), (mkRat (156283) 200000)), ((mkRat (147987) 1000000), (mkRat (85713) 250000)), ((mkRat (47811) 50000), 1), ((mkRat (477479) 500000), 1), ((mkRat (815471) 1000000), (mkRat (17873) 20000)), ((mkRat (121589) 200000), (mkRat (85253) 125000)), ((mkRat (61491) 125000), (mkRat (638443) 1000000)), ((mkRat (622359) 1000000), (mkRat (735321) 1000000))]
theorem mmmm_node_rpppmmmpmStage0Cut12_checked : fastRefineBox (mmmm_node_rpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmpmStage0CutBox11 mmmm_node_rpppmmmpmStage0CutData12 = some mmmm_node_rpppmmmpmStage0CutBox12 := by
  decide +kernel

def mmmm_node_rpppmmmpmStage0CutData13 : List Cut := (mmmm_node_rpppmmmpmStage0.coordinate.updates.drop 60).take 5
def mmmm_node_rpppmmmpmStage0CutBox13 : Box := [((mkRat (112661) 250000), (mkRat (594223) 1000000)), ((mkRat (128637) 250000), (mkRat (70353) 100000)), ((mkRat (13219) 100000), (mkRat (11077) 62500)), ((mkRat (78253) 500000), (mkRat (100143) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (438017) 1000000), (mkRat (779739) 1000000)), ((mkRat (30993) 200000), (mkRat (85713) 250000)), ((mkRat (47811) 50000), 1), ((mkRat (477479) 500000), 1), ((mkRat (414653) 500000), (mkRat (446417) 500000)), ((mkRat (77083) 125000), (mkRat (85253) 125000)), ((mkRat (61491) 125000), (mkRat (638443) 1000000)), ((mkRat (622359) 1000000), (mkRat (735321) 1000000))]
theorem mmmm_node_rpppmmmpmStage0Cut13_checked : fastRefineBox (mmmm_node_rpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmpmStage0CutBox12 mmmm_node_rpppmmmpmStage0CutData13 = some mmmm_node_rpppmmmpmStage0CutBox13 := by
  decide +kernel

def mmmm_node_rpppmmmpmStage0CutData14 : List Cut := (mmmm_node_rpppmmmpmStage0.coordinate.updates.drop 65).take 5
def mmmm_node_rpppmmmpmStage0CutBox14 : Box := [((mkRat (112661) 250000), (mkRat (591853) 1000000)), ((mkRat (128637) 250000), (mkRat (70353) 100000)), ((mkRat (13219) 100000), (mkRat (11077) 62500)), ((mkRat (78253) 500000), (mkRat (100143) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (438017) 1000000), (mkRat (779739) 1000000)), ((mkRat (30993) 200000), (mkRat (158621) 500000)), ((mkRat (47811) 50000), 1), ((mkRat (477479) 500000), 1), ((mkRat (414653) 500000), (mkRat (446417) 500000)), ((mkRat (77083) 125000), (mkRat (85253) 125000)), ((mkRat (104187) 200000), (mkRat (635671) 1000000)), ((mkRat (622359) 1000000), (mkRat (718491) 1000000))]
theorem mmmm_node_rpppmmmpmStage0Cut14_checked : fastRefineBox (mmmm_node_rpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmpmStage0CutBox13 mmmm_node_rpppmmmpmStage0CutData14 = some mmmm_node_rpppmmmpmStage0CutBox14 := by
  decide +kernel

def mmmm_node_rpppmmmpmStage0CutData15 : List Cut := (mmmm_node_rpppmmmpmStage0.coordinate.updates.drop 70).take 5
def mmmm_node_rpppmmmpmStage0CutBox15 : Box := [((mkRat (112661) 250000), (mkRat (591853) 1000000)), ((mkRat (128637) 250000), (mkRat (87133) 125000)), ((mkRat (13219) 100000), (mkRat (11077) 62500)), ((mkRat (78253) 500000), (mkRat (100143) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (246981) 500000), (mkRat (779739) 1000000)), ((mkRat (19787) 125000), (mkRat (158621) 500000)), ((mkRat (47811) 50000), 1), ((mkRat (477479) 500000), 1), ((mkRat (414653) 500000), (mkRat (446417) 500000)), ((mkRat (77083) 125000), (mkRat (680631) 1000000)), ((mkRat (104187) 200000), (mkRat (635671) 1000000)), ((mkRat (651673) 1000000), (mkRat (718491) 1000000))]
theorem mmmm_node_rpppmmmpmStage0Cut15_checked : fastRefineBox (mmmm_node_rpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmpmStage0CutBox14 mmmm_node_rpppmmmpmStage0CutData15 = some mmmm_node_rpppmmmpmStage0CutBox15 := by
  decide +kernel

theorem mmmm_node_rpppmmmpmStage0Cuts_checked :
    fastRefineBox (mmmm_node_rpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0.coordinate.updates = some mmmm_node_rpppmmmpmStage0.coordinate.final := by
  let chunks := (mmmm_node_rpppmmmpmStage0CutData1 ++ (mmmm_node_rpppmmmpmStage0CutData2 ++ (mmmm_node_rpppmmmpmStage0CutData3 ++ (mmmm_node_rpppmmmpmStage0CutData4 ++ (mmmm_node_rpppmmmpmStage0CutData5 ++ (mmmm_node_rpppmmmpmStage0CutData6 ++ (mmmm_node_rpppmmmpmStage0CutData7 ++ (mmmm_node_rpppmmmpmStage0CutData8 ++ (mmmm_node_rpppmmmpmStage0CutData9 ++ (mmmm_node_rpppmmmpmStage0CutData10 ++ (mmmm_node_rpppmmmpmStage0CutData11 ++ (mmmm_node_rpppmmmpmStage0CutData12 ++ (mmmm_node_rpppmmmpmStage0CutData13 ++ (mmmm_node_rpppmmmpmStage0CutData14 ++ (mmmm_node_rpppmmmpmStage0CutData15)))))))))))))))
  have hUpdates : chunks = mmmm_node_rpppmmmpmStage0.coordinate.updates := by rfl
  have hFinal : mmmm_node_rpppmmmpmStage0CutBox15 = mmmm_node_rpppmmmpmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmmm_node_rpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmpmStage0Input updates = some mmmm_node_rpppmmmpmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmmm_node_rpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmpmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmmm_node_rpppmmmpmStage0Cut1_checked (fastRefineBox_compose mmmm_node_rpppmmmpmStage0Cut2_checked (fastRefineBox_compose mmmm_node_rpppmmmpmStage0Cut3_checked (fastRefineBox_compose mmmm_node_rpppmmmpmStage0Cut4_checked (fastRefineBox_compose mmmm_node_rpppmmmpmStage0Cut5_checked (fastRefineBox_compose mmmm_node_rpppmmmpmStage0Cut6_checked (fastRefineBox_compose mmmm_node_rpppmmmpmStage0Cut7_checked (fastRefineBox_compose mmmm_node_rpppmmmpmStage0Cut8_checked (fastRefineBox_compose mmmm_node_rpppmmmpmStage0Cut9_checked (fastRefineBox_compose mmmm_node_rpppmmmpmStage0Cut10_checked (fastRefineBox_compose mmmm_node_rpppmmmpmStage0Cut11_checked (fastRefineBox_compose mmmm_node_rpppmmmpmStage0Cut12_checked (fastRefineBox_compose mmmm_node_rpppmmmpmStage0Cut13_checked (fastRefineBox_compose mmmm_node_rpppmmmpmStage0Cut14_checked (mmmm_node_rpppmmmpmStage0Cut15_checked))))))))))))))))

theorem mmmm_node_rpppmmmpmStage0Coordinate_checked :
    mmmm_node_rpppmmmpmStage0.coordinate.check .mmmm mmmm_node_rpppmmmpmStage0Input mmmm_node_rpppmmmpmStage0Facts4 mmmm_node_rpppmmmpmStage0Records = true := by
  exact CoordinateStage.check_of_parts mmmm_node_rpppmmmpmStage0Factors_checked mmmm_node_rpppmmmpmStage0Cuts_checked

theorem mmmm_node_rpppmmmpmStage0_checked : mmmm_node_rpppmmmpmStage0.check .mmmm mmmm_node_rpppmmmpmStage0Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))) = true := by
  exact Stage.check_of_parts mmmm_node_rpppmmmpmStage0Signs_checked mmmm_node_rpppmmmpmStage0Area_checked (mmmm_node_rpppmmmpmStage0Records_eq ▸ mmmm_node_rpppmmmpmStage0Coordinate_checked)

def mmmm_node_rpppmmmpmEndInput : Box := [((mkRat (112661) 250000), (mkRat (591853) 1000000)), ((mkRat (128637) 250000), (mkRat (87133) 125000)), ((mkRat (13219) 100000), (mkRat (11077) 62500)), ((mkRat (78253) 500000), (mkRat (100143) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (246981) 500000), (mkRat (779739) 1000000)), ((mkRat (19787) 125000), (mkRat (158621) 500000)), ((mkRat (47811) 50000), 1), ((mkRat (477479) 500000), 1), ((mkRat (414653) 500000), (mkRat (446417) 500000)), ((mkRat (77083) 125000), (mkRat (680631) 1000000)), ((mkRat (104187) 200000), (mkRat (635671) 1000000)), ((mkRat (651673) 1000000), (mkRat (718491) 1000000))]

def mmmm_node_rpppmmmpmEndFacts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))))))))

def mmmm_node_rpppmmmpmEndSignData1 : List SignStep := (mmmm_node_rpppmmmpmEnd.signs.drop 0).take 8
def mmmm_node_rpppmmmpmEndFacts1 : List SFact := mmmm_node_rpppmmmpmEndSignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmpmEndFacts0
theorem mmmm_node_rpppmmmpmEndSigns1_checked :
    replaySigns .mmmm mmmm_node_rpppmmmpmEndInput mmmm_node_rpppmmmpmEndFacts0 mmmm_node_rpppmmmpmEndSignData1 = some mmmm_node_rpppmmmpmEndFacts1 := by
  decide +kernel

def mmmm_node_rpppmmmpmEndSignData2 : List SignStep := (mmmm_node_rpppmmmpmEnd.signs.drop 8).take 8
def mmmm_node_rpppmmmpmEndFacts2 : List SFact := mmmm_node_rpppmmmpmEndSignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmpmEndFacts1
theorem mmmm_node_rpppmmmpmEndSigns2_checked :
    replaySigns .mmmm mmmm_node_rpppmmmpmEndInput mmmm_node_rpppmmmpmEndFacts1 mmmm_node_rpppmmmpmEndSignData2 = some mmmm_node_rpppmmmpmEndFacts2 := by
  decide +kernel

def mmmm_node_rpppmmmpmEndSignData3 : List SignStep := (mmmm_node_rpppmmmpmEnd.signs.drop 16).take 8
def mmmm_node_rpppmmmpmEndFacts3 : List SFact := mmmm_node_rpppmmmpmEndSignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmpmEndFacts2
theorem mmmm_node_rpppmmmpmEndSigns3_checked :
    replaySigns .mmmm mmmm_node_rpppmmmpmEndInput mmmm_node_rpppmmmpmEndFacts2 mmmm_node_rpppmmmpmEndSignData3 = some mmmm_node_rpppmmmpmEndFacts3 := by
  decide +kernel

def mmmm_node_rpppmmmpmEndSignData4 : List SignStep := (mmmm_node_rpppmmmpmEnd.signs.drop 24).take 7
def mmmm_node_rpppmmmpmEndFacts4 : List SFact := mmmm_node_rpppmmmpmEndSignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmpmEndFacts3
theorem mmmm_node_rpppmmmpmEndSigns4_checked :
    replaySigns .mmmm mmmm_node_rpppmmmpmEndInput mmmm_node_rpppmmmpmEndFacts3 mmmm_node_rpppmmmpmEndSignData4 = some mmmm_node_rpppmmmpmEndFacts4 := by
  decide +kernel

theorem mmmm_node_rpppmmmpmEndSigns_checked :
    replaySigns .mmmm mmmm_node_rpppmmmpmEndInput mmmm_node_rpppmmmpmEndFacts0 mmmm_node_rpppmmmpmEnd.signs = some mmmm_node_rpppmmmpmEndFacts4 := by
  change replaySigns .mmmm mmmm_node_rpppmmmpmEndInput mmmm_node_rpppmmmpmEndFacts0 (mmmm_node_rpppmmmpmEndSignData1 ++ (mmmm_node_rpppmmmpmEndSignData2 ++ (mmmm_node_rpppmmmpmEndSignData3 ++ (mmmm_node_rpppmmmpmEndSignData4)))) = some mmmm_node_rpppmmmpmEndFacts4
  simp only [replaySigns_append, mmmm_node_rpppmmmpmEndSigns1_checked, mmmm_node_rpppmmmpmEndSigns2_checked, mmmm_node_rpppmmmpmEndSigns3_checked, mmmm_node_rpppmmmpmEndSigns4_checked, Option.bind_some]

theorem mmmm_node_rpppmmmpmEnd_checked : mmmm_node_rpppmmmpmEnd.check .mmmm mmmm_node_rpppmmmpmEndInput (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))) = true := by
  apply GeometricLeaf.check_of_parts mmmm_node_rpppmmmpmEndSigns_checked
  decide +kernel

def mmmm_node_rpppmmmpm : Branch :=
  .refine mmmm_node_rpppmmmpmStage0 (.geometry mmmm_node_rpppmmmpmEnd)

theorem mmmm_node_rpppmmmpm_checked : mmmm_node_rpppmmmpm.check .mmmm [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205047) 1000000), (mkRat (834421) 1000000)), ((mkRat (1778) 15625), (mkRat (582673) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (825791) 1000000)), ((mkRat (191877) 500000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821177) 1000000))] (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))) = true := by
  change mmmm_node_rpppmmmpmStage0.check .mmmm mmmm_node_rpppmmmpmStage0Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))) && (mmmm_node_rpppmmmpmEnd.check .mmmm mmmm_node_rpppmmmpmEndInput (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))))))))) = true
  rw [mmmm_node_rpppmmmpmStage0_checked, mmmm_node_rpppmmmpmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
