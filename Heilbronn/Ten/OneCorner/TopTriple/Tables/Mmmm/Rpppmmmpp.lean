module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpppmmmpp of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rpppmmmppStage0 : Stage :=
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
    .capacity ⟨(1, 2, 9), [6], 8, ((2, 8, 9), true)⟩ true ((mkRat (325056758201) 500000000000)),
    .quadrilateral ⟨(0, 2, 3, 7), [6, 8], 9, ((0, 7, 9), true), ((mkRat (3155608887) 3125000000))⟩,
    .plucker ⟨0, 1, 7, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 2, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (408507) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (23704284493) 25000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.floor (0, 4, 8) false, ((mkRat (211174536261) 500000000000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 8) false [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (65224017) 312500000))),
    (.cap (0, 2, 3) true .box, ((mkRat (10435923017) 50000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (916799) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (197942228729) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (7290949063) 8000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (78225091301) 100000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (36454815217) 40000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (420883652239) 500000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (635280077513) 1000000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (155168387) 156250000))),
    (.cap (1, 3, 4) true .box, ((mkRat (10334381209) 15625000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (179713) 200000))),
    (.cap (1, 4, 8) false .box, ((mkRat (516975235481) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (161484171271) 200000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (139471128653) 250000000000)))], #[⟨.relation (.fan (0, 3, 7) 8), [34, 28, 9], ⟨areaIndex (0, 3, 8), false, ((mkRat (725369) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [4, 8, 5, 7, 45], ⟨areaIndex (0, 4, 6), true, ((mkRat (35143) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 7⟩), [11, 16, 12, 15, 39], ⟨areaIndex (1, 3, 4), true, ((mkRat (221103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [26, 15, 28, 47, 43], ⟨areaIndex (1, 3, 8), true, ((mkRat (10611) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [26, 1, 17, 4, 37], ⟨areaIndex (1, 3, 4), true, ((mkRat (345091) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [27, 17, 29, 49, 44], ⟨areaIndex (1, 4, 9), true, ((mkRat (26009) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [26, 10, 29, 6, 27, 9, 36], ⟨areaIndex (3, 8, 9), true, ((mkRat (108779) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 29, 4, 20, 1, 51, 40], ⟨areaIndex (0, 8, 9), true, ((mkRat (206059) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [49, 33, 30], ⟨areaIndex (0, 1, 3), false, ((mkRat (853337) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [25, 4, 36], ⟨areaIndex (0, 3, 7), true, ((mkRat (1827) 2500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [26, 4, 37], ⟨areaIndex (0, 3, 8), true, ((mkRat (96351) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [27, 4, 35], ⟨areaIndex (0, 4, 9), true, ((mkRat (6473) 25000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [29, 50, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (72509) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 51, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (294779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [32, 24, 46, 3, 55, 23, 58], ⟨areaIndex (3, 6, 8), true, ((mkRat (143129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [45, 59, 8, 5, 1, 49, 57], ⟨areaIndex (1, 4, 6), true, ((mkRat (75291) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [37, 29, 52, 56, 55, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (5737) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 8, false⟩, [38, 24, 60, 13, 48, 23, 58], ⟨areaIndex (3, 6, 8), true, ((mkRat (73879) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, true⟩, [41, 28, 18, 48, 53, 34], ⟨areaIndex (0, 3, 8), false, ((mkRat (622387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, false⟩, [41, 28, 18, 48, 49, 43], ⟨areaIndex (3, 4, 8), false, ((mkRat (218719) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 3, false⟩, [42, 29, 20, 50, 0, 4, 55], ⟨areaIndex (0, 3, 9), true, ((mkRat (490797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 4, false⟩, [42, 29, 20, 50, 1, 37], ⟨areaIndex (0, 4, 9), false, ((mkRat (261091) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [64, 29, 61, 27, 49, 57], ⟨areaIndex (1, 4, 9), true, ((mkRat (33757) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [29, 67, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (80257) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [27, 61, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (15037) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [69, 15, 28, 49, 43], ⟨areaIndex (1, 3, 8), true, ((mkRat (149121) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [69, 1, 68, 4, 37], ⟨areaIndex (1, 3, 4), true, ((mkRat (197417) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [27, 68, 29, 71, 64], ⟨areaIndex (1, 4, 9), true, ((mkRat (152193) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [27, 52, 29, 65, 66], ⟨areaIndex (3, 8, 9), true, ((mkRat (124109) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 29, 4, 20, 1, 73, 40], ⟨areaIndex (0, 8, 9), true, ((mkRat (104107) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [71, 33, 30], ⟨areaIndex (0, 1, 3), false, ((mkRat (401797) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [27, 4, 66], ⟨areaIndex (0, 3, 9), true, ((mkRat (518989) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [25, 71, 41], ⟨areaIndex (1, 4, 7), true, ((mkRat (190269) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [29, 72, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (338193) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 73, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (310109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [63, 62, 8, 5, 1, 71, 78], ⟨areaIndex (1, 4, 6), true, ((mkRat (174739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 8, false⟩, [38, 24, 80, 13, 70, 23, 79], ⟨areaIndex (3, 6, 8), true, ((mkRat (38707) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, true⟩, [41, 28, 18, 70, 75, 34], ⟨areaIndex (0, 3, 8), false, ((mkRat (617239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, false⟩, [41, 28, 18, 70, 71, 43], ⟨areaIndex (3, 4, 8), false, ((mkRat (43229) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, true⟩, [41, 28, 18, 70, 77, 25], ⟨areaIndex (4, 7, 8), true, ((mkRat (29397) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, false⟩, [43, 84, 28, 79, 71, 15], ⟨areaIndex (1, 3, 8), true, ((mkRat (39003) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [83, 29, 73, 27, 71, 78], ⟨areaIndex (1, 4, 9), true, ((mkRat (78849) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [29, 86, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (171849) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [79, 1, 87, 4, 37], ⟨areaIndex (1, 3, 4), true, ((mkRat (105351) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [27, 87, 29, 88, 83], ⟨areaIndex (1, 4, 9), true, ((mkRat (82299) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [27, 74, 29, 76, 66], ⟨areaIndex (3, 8, 9), true, ((mkRat (129513) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 29, 4, 20, 1, 90, 40], ⟨areaIndex (0, 8, 9), true, ((mkRat (104487) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [88, 33, 30], ⟨areaIndex (0, 1, 3), false, ((mkRat (12141) 15625))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [25, 88, 41], ⟨areaIndex (1, 4, 7), true, ((mkRat (216839) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [29, 89, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (175299) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 90, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (315513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [82, 81, 8, 5, 1, 88, 94], ⟨areaIndex (1, 4, 6), true, ((mkRat (181293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 8, false⟩, [38, 24, 96, 13, 85, 23, 95], ⟨areaIndex (3, 6, 8), true, ((mkRat (157637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, true⟩, [41, 28, 18, 85, 92, 34], ⟨areaIndex (0, 3, 8), false, ((mkRat (614489) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, false⟩, [41, 28, 18, 85, 88, 43], ⟨areaIndex (3, 4, 8), false, ((mkRat (21477) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, true⟩, [41, 28, 18, 85, 93, 25], ⟨areaIndex (4, 7, 8), true, ((mkRat (118963) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, false⟩, [43, 100, 28, 95, 88, 15], ⟨areaIndex (1, 3, 8), true, ((mkRat (319729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [99, 29, 90, 27, 88, 94], ⟨areaIndex (1, 4, 9), true, ((mkRat (83573) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [29, 102, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (176573) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [95, 1, 103, 4, 37], ⟨areaIndex (1, 3, 4), true, ((mkRat (108161) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [27, 103, 29, 104, 99], ⟨areaIndex (1, 4, 9), true, ((mkRat (170131) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [27, 91, 29, 76, 66], ⟨areaIndex (3, 8, 9), true, ((mkRat (129649) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 29, 4, 20, 1, 106, 40], ⟨areaIndex (0, 8, 9), true, ((mkRat (208993) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [104, 33, 30], ⟨areaIndex (0, 1, 3), false, ((mkRat (95723) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [25, 104, 41], ⟨areaIndex (1, 4, 7), true, ((mkRat (228079) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [29, 105, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (356131) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 106, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (315649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [98, 97, 8, 5, 1, 104, 110], ⟨areaIndex (1, 4, 6), true, ((mkRat (184227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 8, false⟩, [38, 24, 112, 13, 101, 23, 111], ⟨areaIndex (3, 6, 8), true, ((mkRat (31757) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, true⟩, [41, 28, 18, 101, 108, 34], ⟨areaIndex (0, 3, 8), false, ((mkRat (306663) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, false⟩, [41, 28, 18, 101, 104, 43], ⟨areaIndex (3, 4, 8), false, ((mkRat (53547) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, true⟩, [41, 28, 18, 101, 109, 25], ⟨areaIndex (4, 7, 8), true, ((mkRat (239089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 7, 8, true⟩, [42, 29, 20, 105, 18, 116], ⟨areaIndex (7, 8, 9), true, ((mkRat (233) 2500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, false⟩, [43, 116, 28, 111, 104, 15], ⟨areaIndex (1, 3, 8), true, ((mkRat (321141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [115, 29, 106, 27, 104, 110], ⟨areaIndex (1, 4, 9), true, ((mkRat (85621) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [29, 119, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (178621) 500000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [19, 20, 117], ⟨areaIndex (1, 7, 8), true, ((mkRat (349) 1250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [111, 1, 120, 4, 37], ⟨areaIndex (1, 3, 4), true, ((mkRat (54659) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [27, 120, 29, 122, 115], ⟨areaIndex (1, 4, 9), true, ((mkRat (21561) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [25, 121, 28, 109, 41], ⟨areaIndex (4, 7, 8), true, ((mkRat (239243) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 7, 9⟩), [124, 20, 29, 121, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (5829) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [27, 107, 29, 76, 66], ⟨areaIndex (3, 8, 9), true, ((mkRat (32413) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [122, 33, 30], ⟨areaIndex (0, 1, 3), false, ((mkRat (190289) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [25, 122, 41], ⟨areaIndex (1, 4, 7), true, ((mkRat (232707) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [29, 123, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (44811) 125000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [19, 20, 125], ⟨areaIndex (1, 7, 8), true, ((mkRat (8727) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 126, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (78913) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [114, 113, 8, 5, 1, 122, 129], ⟨areaIndex (1, 4, 6), true, ((mkRat (185459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 8, false⟩, [38, 24, 132, 13, 118, 23, 131], ⟨areaIndex (3, 6, 8), true, ((mkRat (9937) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, true⟩, [41, 28, 130, 118, 127, 34], ⟨areaIndex (0, 3, 8), false, ((mkRat (612579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, false⟩, [41, 28, 130, 118, 122, 43], ⟨areaIndex (3, 4, 8), false, ((mkRat (21383) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, true⟩, [41, 28, 130, 118, 128, 25], ⟨areaIndex (4, 7, 8), true, ((mkRat (59943) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 7, 8, true⟩, [42, 29, 20, 123, 130, 136], ⟨areaIndex (7, 8, 9), true, ((mkRat (9337) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, false⟩, [43, 136, 28, 131, 122, 15], ⟨areaIndex (1, 3, 8), true, ((mkRat (321677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [135, 29, 126, 27, 122, 129], ⟨areaIndex (1, 4, 9), true, ((mkRat (173047) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [29, 139, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (359047) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [19, 20, 137], ⟨areaIndex (1, 7, 8), true, ((mkRat (27937) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [131, 1, 140, 4, 37], ⟨areaIndex (1, 3, 4), true, ((mkRat (219653) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [27, 140, 29, 142, 135], ⟨areaIndex (1, 4, 9), true, ((mkRat (173611) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [25, 141, 28, 128, 41], ⟨areaIndex (4, 7, 8), true, ((mkRat (119927) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 7, 9⟩), [144, 20, 29, 141, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (23351) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [142, 33, 30], ⟨areaIndex (0, 1, 3), false, ((mkRat (379561) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [25, 142, 41], ⟨areaIndex (1, 4, 7), true, ((mkRat (234741) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 8)), [28, 138, 141], ⟨areaIndex (1, 3, 7), true, ((mkRat (694047) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [29, 143, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (359611) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [19, 20, 145], ⟨areaIndex (1, 7, 8), true, ((mkRat (69851) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [134, 133, 8, 5, 1, 142, 149], ⟨areaIndex (1, 4, 6), true, ((mkRat (186051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 8, false⟩, [38, 24, 151, 13, 138, 23, 131], ⟨areaIndex (3, 6, 8), true, ((mkRat (159071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, true⟩, [41, 28, 150, 138, 146, 34], ⟨areaIndex (0, 3, 8), false, ((mkRat (612227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, false⟩, [41, 28, 150, 138, 142, 43], ⟨areaIndex (3, 4, 8), false, ((mkRat (106831) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, true⟩, [41, 28, 150, 138, 147, 25], ⟨areaIndex (4, 7, 8), true, ((mkRat (24009) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 7, 8, true⟩, [42, 29, 20, 143, 150, 155], ⟨areaIndex (7, 8, 9), true, ((mkRat (93453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, false⟩, [43, 155, 28, 131, 142, 148], ⟨areaIndex (1, 3, 8), true, ((mkRat (321929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [154, 29, 126, 27, 142, 149], ⟨areaIndex (1, 4, 9), true, ((mkRat (173871) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 8), [28, 157, 150], ⟨areaIndex (1, 3, 7), true, ((mkRat (694333) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [29, 158, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (359871) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [19, 20, 156], ⟨areaIndex (1, 7, 8), true, ((mkRat (279453) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [131, 159, 28, 142, 43], ⟨areaIndex (1, 3, 8), true, ((mkRat (322041) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [131, 1, 160, 4, 37], ⟨areaIndex (1, 3, 4), true, ((mkRat (220117) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [27, 160, 29, 163, 154], ⟨areaIndex (1, 4, 9), true, ((mkRat (174129) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [25, 161, 28, 147, 41], ⟨areaIndex (4, 7, 8), true, ((mkRat (3752) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 7, 9⟩), [165, 20, 29, 161, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (23367) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [163, 33, 30], ⟨areaIndex (0, 1, 3), false, ((mkRat (379097) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [25, 163, 41], ⟨areaIndex (1, 4, 7), true, ((mkRat (235669) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 8)), [28, 162, 161], ⟨areaIndex (1, 3, 7), true, ((mkRat (347247) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [29, 164, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (360129) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [19, 20, 166], ⟨areaIndex (1, 7, 8), true, ((mkRat (69867) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [153, 152, 8, 5, 1, 163, 170], ⟨areaIndex (1, 4, 6), true, ((mkRat (46581) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 8, false⟩, [38, 24, 172, 13, 162, 23, 131], ⟨areaIndex (3, 6, 8), true, ((mkRat (39781) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, true⟩, [41, 28, 171, 162, 167, 34], ⟨areaIndex (0, 3, 8), false, ((mkRat (306033) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, false⟩, [41, 28, 171, 162, 163, 43], ⟨areaIndex (3, 4, 8), false, ((mkRat (42717) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, true⟩, [41, 28, 171, 162, 168, 25], ⟨areaIndex (4, 7, 8), true, ((mkRat (60059) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 7, 8, true⟩, [42, 29, 20, 164, 171, 176], ⟨areaIndex (7, 8, 9), true, ((mkRat (9349) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, false⟩, [43, 176, 28, 131, 163, 169], ⟨areaIndex (1, 3, 8), true, ((mkRat (322211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [175, 29, 126, 27, 163, 170], ⟨areaIndex (1, 4, 9), true, ((mkRat (21781) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [24, 13, 172], ⟨areaIndex (1, 2, 4), true, ((mkRat (93081) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 8), [28, 178, 171], ⟨areaIndex (1, 3, 7), true, ((mkRat (694679) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [29, 179, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (45031) 125000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [19, 20, 177], ⟨areaIndex (1, 7, 8), true, ((mkRat (27949) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [131, 181, 28, 163, 43], ⟨areaIndex (1, 3, 8), true, ((mkRat (322283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [131, 1, 182, 4, 37], ⟨areaIndex (1, 3, 4), true, ((mkRat (440659) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [27, 182, 29, 185, 175], ⟨areaIndex (1, 4, 9), true, ((mkRat (87183) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [25, 183, 28, 168, 41], ⟨areaIndex (4, 7, 8), true, ((mkRat (240253) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 7, 9⟩), [187, 20, 29, 183, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (93497) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [185, 33, 30], ⟨areaIndex (0, 1, 3), false, ((mkRat (757769) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [131, 4, 174], ⟨areaIndex (0, 4, 8), true, ((mkRat (651757) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [25, 185, 41], ⟨areaIndex (1, 4, 7), true, ((mkRat (118047) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 8)), [28, 184, 183], ⟨areaIndex (1, 3, 7), true, ((mkRat (694773) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [29, 186, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (180183) 500000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [19, 20, 188], ⟨areaIndex (1, 7, 8), true, ((mkRat (279497) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad true), [180], ⟨areaIndex (2, 3, 4), false, ((mkRat (156919) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [174, 173, 8, 5, 4, 190], ⟨areaIndex (0, 4, 6), true, ((mkRat (2431) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [174, 173, 8, 5, 1, 185, 193], ⟨areaIndex (1, 4, 6), true, ((mkRat (186449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 8, false⟩, [38, 24, 197, 13, 184, 23, 131], ⟨areaIndex (3, 6, 8), true, ((mkRat (159159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, true⟩, [41, 28, 194, 184, 189, 34], ⟨areaIndex (0, 3, 8), false, ((mkRat (76499) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, false⟩, [41, 28, 194, 184, 185, 43], ⟨areaIndex (3, 4, 8), false, ((mkRat (4271) 10000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, true⟩, [41, 28, 194, 184, 191, 25], ⟨areaIndex (4, 7, 8), true, ((mkRat (120151) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 7, 8, true⟩, [42, 29, 20, 186, 194, 201], ⟨areaIndex (7, 8, 9), true, ((mkRat (93507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, false⟩, [43, 201, 28, 131, 185, 192], ⟨areaIndex (1, 3, 8), true, ((mkRat (322369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, true⟩, [200, 29, 126, 27, 33, 199], ⟨areaIndex (0, 3, 9), false, ((mkRat (691957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [200, 29, 126, 27, 185, 193], ⟨areaIndex (1, 4, 9), true, ((mkRat (174421) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 8), [28, 203, 194], ⟨areaIndex (1, 3, 7), true, ((mkRat (347433) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [29, 205, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (360421) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [19, 20, 202], ⟨areaIndex (1, 7, 8), true, ((mkRat (279507) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 6⟩), [5, 1, 196, 0, 33], ⟨areaIndex (0, 1, 6), true, ((mkRat (109079) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [195, 199, 131, 2, 4], ⟨areaIndex (2, 3, 8), false, ((mkRat (37417) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [131, 206, 28, 185, 43], ⟨areaIndex (1, 3, 8), true, ((mkRat (64481) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [131, 1, 207, 4, 37], ⟨areaIndex (1, 3, 4), true, ((mkRat (220427) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [27, 207, 29, 212, 200], ⟨areaIndex (1, 4, 9), true, ((mkRat (6979) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [25, 208, 28, 191, 41], ⟨areaIndex (4, 7, 8), true, ((mkRat (24031) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 7, 9⟩), [214, 20, 29, 208, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (93511) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [25, 13, 191, 21, 206, 24, 40], ⟨areaIndex (2, 6, 7), true, ((mkRat (114243) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [212, 33, 30], ⟨areaIndex (0, 1, 3), false, ((mkRat (378787) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [27, 4, 204], ⟨areaIndex (0, 4, 9), true, ((mkRat (174607) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [25, 212, 41], ⟨areaIndex (1, 4, 7), true, ((mkRat (236289) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 8)), [28, 211, 208], ⟨areaIndex (1, 3, 7), true, ((mkRat (10858) 15625))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [29, 213, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (14419) 40000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [19, 20, 215], ⟨areaIndex (1, 7, 8), true, ((mkRat (279511) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [28, 126, 215], ⟨areaIndex (3, 7, 9), true, ((mkRat (316163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [217, 14, 5, 209, 218, 213, 27], ⟨areaIndex (4, 6, 9), true, ((mkRat (67227) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [199, 198, 8, 5, 1, 212, 221], ⟨areaIndex (1, 4, 6), true, ((mkRat (186507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 2, 3, true⟩, [199, 198, 8, 5, 31, 210], ⟨areaIndex (2, 3, 6), false, ((mkRat (137141) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [199, 198, 8, 5, 10, 223, 215], ⟨areaIndex (6, 7, 9), true, ((mkRat (12699) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 8, false⟩, [38, 24, 225, 13, 211, 23, 131], ⟨areaIndex (3, 6, 8), true, ((mkRat (159177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, true⟩, [41, 28, 222, 211, 217, 34], ⟨areaIndex (0, 3, 8), false, ((mkRat (305979) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, false⟩, [41, 28, 222, 211, 212, 43], ⟨areaIndex (3, 4, 8), false, ((mkRat (106767) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, true⟩, [41, 28, 222, 211, 219, 25], ⟨areaIndex (4, 7, 8), true, ((mkRat (240333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 7, 8, true⟩, [42, 29, 20, 213, 222, 231], ⟨areaIndex (7, 8, 9), true, ((mkRat (23379) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, false⟩, [43, 231, 28, 131, 212, 220], ⟨areaIndex (1, 3, 8), true, ((mkRat (161223) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 6, true⟩, [43, 231, 28, 131, 21, 24, 216], ⟨areaIndex (2, 6, 8), true, ((mkRat (72983) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [230, 29, 126, 27, 212, 221], ⟨areaIndex (1, 4, 9), true, ((mkRat (349) 2000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [230, 29, 126, 27, 25, 231], ⟨areaIndex (4, 7, 9), true, ((mkRat (25433) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [24, 13, 225], ⟨areaIndex (1, 2, 4), true, ((mkRat (372507) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 8), [28, 233, 222], ⟨areaIndex (1, 3, 7), true, ((mkRat (694957) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [29, 235, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (721) 2000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [19, 20, 232], ⟨areaIndex (1, 7, 8), true, ((mkRat (69879) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [236, 224, 227], ⟨areaIndex (4, 6, 7), true, ((mkRat (116227) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [54, 8, 5, 9, 229], ⟨areaIndex (0, 6, 7), true, ((mkRat (125193) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [22, 212, 25, 11, 41], ⟨areaIndex (2, 3, 4), true, ((mkRat (261111) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [131, 238, 28, 212, 43], ⟨areaIndex (1, 3, 8), true, ((mkRat (322463) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [131, 1, 239, 4, 37], ⟨areaIndex (1, 3, 4), true, ((mkRat (440943) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [27, 239, 29, 245, 230], ⟨areaIndex (1, 4, 9), true, ((mkRat (6981) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [25, 240, 28, 219, 41], ⟨areaIndex (4, 7, 8), true, ((mkRat (240337) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 7, 9⟩), [247, 20, 29, 240, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (93517) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [0, 24, 4, 13, 30, 226, 40], ⟨areaIndex (0, 2, 6), true, ((mkRat (6513) 62500))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [25, 13, 219, 21, 238, 24, 40], ⟨areaIndex (2, 6, 7), true, ((mkRat (228527) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [245, 33, 30], ⟨areaIndex (0, 1, 3), false, ((mkRat (151497) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [250, 249, 242], ⟨areaIndex (0, 2, 7), true, ((mkRat (57241) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [234, 249, 8], ⟨areaIndex (0, 2, 8), true, ((mkRat (171587) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [131, 4, 229], ⟨areaIndex (0, 4, 8), true, ((mkRat (130373) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [25, 245, 41], ⟨areaIndex (1, 4, 7), true, ((mkRat (118189) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 8)), [28, 244, 240], ⟨areaIndex (1, 3, 7), true, ((mkRat (694979) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [29, 246, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (14421) 40000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [19, 20, 248], ⟨areaIndex (1, 7, 8), true, ((mkRat (279517) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [28, 126, 248], ⟨areaIndex (3, 7, 9), true, ((mkRat (316169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [229, 228, 8, 5, 4, 254], ⟨areaIndex (0, 4, 6), true, ((mkRat (243159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [229, 228, 8, 5, 1, 245, 257], ⟨areaIndex (1, 4, 6), true, ((mkRat (186533) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [38, 24, 261, 13, 256, 22, 25], ⟨areaIndex (3, 6, 7), true, ((mkRat (134553) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, false⟩, [41, 28, 258, 244, 245, 43], ⟨areaIndex (3, 4, 8), false, ((mkRat (427053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, true⟩, [41, 28, 258, 244, 255, 25], ⟨areaIndex (4, 7, 8), true, ((mkRat (240347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 6, true⟩, [43, 264, 28, 131, 21, 24, 250], ⟨areaIndex (2, 6, 8), true, ((mkRat (72991) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [43, 236, 259, 27, 21, 24, 250], ⟨areaIndex (2, 6, 9), true, ((mkRat (10861) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [263, 29, 126, 27, 25, 264], ⟨areaIndex (4, 7, 9), true, ((mkRat (101737) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 252 (0, 2, 7) true, [((mkRat (-57241) 125000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 251 (0, 1, 3) false, [((mkRat (151497) 200000), []), (-1, [0])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 11 (1, 2, 3) true, [((mkRat (-279) 1000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 237 (1, 2, 4) true, [((mkRat (-372507) 1000000), []), (-1, [0, 1]), (1, [0, 3]), (1, [1])]⟩,
    ⟨.endpoint 25 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 245 (1, 3, 4) true, [((mkRat (559057) 1000000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 249 (0, 2, 6) true, [((mkRat (-6513) 62500), []), (1, [1, 7])]⟩,
    ⟨.endpoint 262 (3, 6, 7) false, [((mkRat (-134553) 500000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 241 (4, 6, 7) true, [((mkRat (-116227) 250000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 264 (4, 7, 8) false, [((mkRat (-240347) 1000000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 131 (3, 4, 8) false, [((mkRat (-328913) 250000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 253 (0, 2, 8) true, [((mkRat (-171587) 500000), []), (1, [1, 11])]⟩,
    ⟨.endpoint 257 (1, 4, 8) false, [((mkRat (-14421) 40000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 259 (3, 7, 9) true, [((mkRat (-316169) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 267 (4, 7, 9) false, [((mkRat (-101737) 500000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 27 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 242 (0, 6, 7) true, [((mkRat (-125193) 1000000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 8 (0, 6, 8) true, [((mkRat (-93) 1000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 14 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 20 (1, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [0, 10]), (1, [0, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 5 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 260 (0, 4, 6) false, [((mkRat (-243159) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 258 (1, 7, 8) false, [((mkRat (-279517) 1000000), []), (1, [0, 8]), (-1, [0, 10]), (-1, [8, 11]), (1, [9, 10])]⟩,
    ⟨.endpoint 265 (2, 6, 8) false, [((mkRat (-72991) 500000), []), (-1, [1, 7]), (1, [1, 11]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 243 (2, 3, 4) true, [((mkRat (738889) 1000000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 28 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 29 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 24 (2, 4, 6) true, [((mkRat (-93) 1000), []), (1, [1]), (-1, [1, 7]), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 266 (2, 6, 9) false, [((mkRat (-10861) 100000), []), (-1, [1, 7]), (1, [1, 13]), (-1, [6, 13]), (1, [7, 12])]⟩],
    [⟨0, 1, true, ((mkRat (57241) 125000))⟩,
    ⟨1, 0, false, ((mkRat (151497) 200000))⟩,
    ⟨2, 3, true, ((mkRat (61387) 500000))⟩,
    ⟨3, 1, false, ((mkRat (903101) 1000000))⟩,
    ⟨4, 1, true, ((mkRat (94509) 200000))⟩,
    ⟨5, 2, false, ((mkRat (20887) 100000))⟩,
    ⟨5, 8, true, ((mkRat (223779) 250000))⟩,
    ⟨5, 9, true, ((mkRat (178513) 200000))⟩,
    ⟨6, 0, false, ((mkRat (173487) 250000))⟩,
    ⟨7, 7, true, ((mkRat (115389) 1000000))⟩,
    ⟨8, 6, false, ((mkRat (175129) 250000))⟩,
    ⟨9, 7, false, ((mkRat (18801) 40000))⟩,
    ⟨10, 11, false, ((mkRat (145203) 200000))⟩,
    ⟨11, 10, true, ((mkRat (23173) 31250))⟩,
    ⟨11, 11, true, ((mkRat (283639) 500000))⟩,
    ⟨12, 1, true, ((mkRat (472681) 1000000))⟩,
    ⟨13, 0, false, ((mkRat (608263) 1000000))⟩,
    ⟨14, 12, false, ((mkRat (648141) 1000000))⟩,
    ⟨15, 13, false, ((mkRat (768049) 1000000))⟩,
    ⟨16, 12, true, ((mkRat (90543) 200000))⟩,
    ⟨16, 13, true, ((mkRat (567869) 1000000))⟩,
    ⟨17, 6, true, ((mkRat (228479) 1000000))⟩,
    ⟨18, 6, true, ((mkRat (3843) 15625))⟩,
    ⟨19, 7, false, ((mkRat (52129) 125000))⟩,
    ⟨20, 13, true, ((mkRat (592419) 1000000))⟩,
    ⟨21, 7, true, ((mkRat (29487) 250000))⟩,
    ⟨22, 6, true, ((mkRat (257639) 1000000))⟩,
    ⟨23, 11, false, ((mkRat (688649) 1000000))⟩,
    ⟨24, 6, false, ((mkRat (172497) 250000))⟩,
    ⟨25, 2, true, ((mkRat (51489) 500000))⟩,
    ⟨2, 3, true, ((mkRat (76447) 500000))⟩,
    ⟨26, 1, false, ((mkRat (893601) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (824409) 1000000))⟩,
    ⟨5, 2, false, ((mkRat (180741) 1000000))⟩,
    ⟨5, 3, false, ((mkRat (226329) 1000000))⟩,
    ⟨5, 8, true, ((mkRat (185313) 200000))⟩,
    ⟨5, 9, true, ((mkRat (922237) 1000000))⟩,
    ⟨7, 7, true, ((mkRat (126403) 1000000))⟩,
    ⟨27, 10, false, ((mkRat (224081) 250000))⟩,
    ⟨11, 10, true, ((mkRat (99851) 125000))⟩,
    ⟨11, 11, true, ((mkRat (585387) 1000000))⟩,
    ⟨12, 1, true, ((mkRat (498329) 1000000))⟩,
    ⟨13, 0, false, ((mkRat (601959) 1000000))⟩,
    ⟨14, 12, false, ((mkRat (129507) 200000))⟩,
    ⟨15, 13, false, ((mkRat (379901) 500000))⟩,
    ⟨16, 12, true, ((mkRat (241701) 500000))⟩,
    ⟨28, 13, false, ((mkRat (74173) 100000))⟩,
    ⟨18, 6, true, ((mkRat (281669) 1000000))⟩,
    ⟨19, 7, false, ((mkRat (78063) 200000))⟩,
    ⟨20, 13, true, ((mkRat (303829) 500000))⟩,
    ⟨29, 6, false, ((mkRat (65581) 100000))⟩,
    ⟨23, 11, false, ((mkRat (685339) 1000000))⟩,
    ⟨24, 6, false, ((mkRat (16309) 25000))⟩,
    ⟨30, 6, false, ((mkRat (647839) 1000000))⟩,
    ⟨25, 1, true, ((mkRat (128637) 250000))⟩,
    ⟨25, 2, true, ((mkRat (14101) 125000))⟩,
    ⟨2, 0, true, ((mkRat (205453) 500000))⟩,
    ⟨2, 3, true, ((mkRat (30899) 200000))⟩,
    ⟨3, 1, false, ((mkRat (766727) 1000000))⟩,
    ⟨5, 2, false, ((mkRat (179189) 1000000))⟩,
    ⟨5, 3, false, ((mkRat (217757) 1000000))⟩,
    ⟨5, 8, true, ((mkRat (468369) 500000))⟩,
    ⟨5, 9, true, ((mkRat (933619) 1000000))⟩,
    ⟨7, 7, true, ((mkRat (16989) 125000))⟩,
    ⟨27, 10, false, ((mkRat (35807) 40000))⟩,
    ⟨11, 10, true, ((mkRat (405079) 500000))⟩,
    ⟨11, 11, true, ((mkRat (59613) 100000))⟩,
    ⟨13, 0, false, ((mkRat (29881) 50000))⟩,
    ⟨14, 12, false, ((mkRat (64363) 100000))⟩,
    ⟨16, 12, true, ((mkRat (252727) 500000))⟩,
    ⟨28, 13, false, ((mkRat (729079) 1000000))⟩,
    ⟨18, 6, true, ((mkRat (74091) 250000))⟩,
    ⟨19, 7, false, ((mkRat (380613) 1000000))⟩,
    ⟨20, 13, true, ((mkRat (619381) 1000000))⟩,
    ⟨29, 6, false, ((mkRat (149779) 250000))⟩,
    ⟨23, 11, false, ((mkRat (683753) 1000000))⟩,
    ⟨30, 6, false, ((mkRat (594811) 1000000))⟩],
    [((mkRat (205453) 500000), (mkRat (29881) 50000)), ((mkRat (128637) 250000), (mkRat (766727) 1000000)), ((mkRat (14101) 125000), (mkRat (179189) 1000000)), ((mkRat (30899) 200000), (mkRat (217757) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (74091) 250000), (mkRat (594811) 1000000)), ((mkRat (16989) 125000), (mkRat (380613) 1000000)), ((mkRat (468369) 500000), 1), ((mkRat (933619) 1000000), 1), ((mkRat (405079) 500000), (mkRat (35807) 40000)), ((mkRat (59613) 100000), (mkRat (683753) 1000000)), ((mkRat (252727) 500000), (mkRat (64363) 100000)), ((mkRat (619381) 1000000), (mkRat (729079) 1000000))]⟩⟩

def mmmm_node_rpppmmmppEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-29328411721) 1000000000000)),
    .box (0, 3, 8) true ((mkRat (-17428979477) 40000000000)),
    .box (0, 3, 9) true ((mkRat (-50404958393) 100000000000)),
    .box (0, 4, 6) false ((mkRat (-213482854959) 1000000000000)),
    .box (0, 4, 8) false ((mkRat (-661265997979) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-346691944197) 1000000000000)),
    .box (0, 7, 9) true ((mkRat (31716140411) 500000000000)),
    .box (0, 8, 9) true ((mkRat (-7714066101) 125000000000)),
    .box (1, 2, 8) true ((mkRat (-4282054219) 10000000000)),
    .box (1, 2, 9) true ((mkRat (-78316624627) 250000000000)),
    .box (1, 3, 8) true ((mkRat (-168752611049) 500000000000)),
    .box (1, 3, 9) true ((mkRat (-116629311337) 500000000000)),
    .box (1, 6, 7) true ((mkRat (-91644959883) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-7943584183) 100000000000)),
    .box (1, 6, 9) true ((mkRat (-38548101461) 500000000000)),
    .box (1, 7, 8) false ((mkRat (-75316559327) 500000000000)),
    .box (2, 4, 8) false ((mkRat (-3706884861) 10000000000)),
    .box (2, 4, 9) false ((mkRat (-7874858757) 100000000000)),
    .box (2, 6, 7) false ((mkRat (286028909) 12500000000)),
    .box (2, 6, 8) false ((mkRat (14703120719) 1000000000000)),
    .box (2, 6, 9) false ((mkRat (61979362399) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (-13241446439) 100000000000)),
    .box (2, 8, 9) true ((mkRat (-11854376583) 125000000000)),
    .box (3, 6, 8) false ((mkRat (-130701171841) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (-72815915767) 1000000000000)),
    .box (4, 6, 8) true ((mkRat (-214644679207) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (-34681865313) 1000000000000)),
    .box (6, 7, 8) false ((mkRat (2509766881) 50000000000)),
    .box (6, 7, 9) true ((mkRat (6219122671) 100000000000)),
    .box (6, 8, 9) true ((mkRat (-2175918819) 125000000000))],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (205453) 500000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 8) false, ((mkRat (83224695787) 250000000000))),
    (.floor (0, 1, 9) false, ((mkRat (51923520331) 250000000000))),
    (.floor (0, 2, 4) true, ((mkRat (128637) 250000))),
    (.floor (0, 3, 4) true, ((mkRat (960980340927) 1000000000000))),
    (.floor (0, 3, 7) true, ((mkRat (75443) 100000))),
    (.floor (0, 3, 8) true, ((mkRat (17428979477) 40000000000))),
    (.floor (0, 4, 7) false, ((mkRat (718981) 1000000))),
    (.floor (0, 4, 8) false, ((mkRat (661265997979) 1000000000000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (93405099469) 200000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 7) true, ((mkRat (363979609039) 500000000000))),
    (.floor (1, 4, 6) false, ((mkRat (30555488557) 200000000000))),
    (.floor (1, 4, 7) false, ((mkRat (14465178739) 50000000000))),
    (.floor (1, 4, 9) false, ((mkRat (174758463057) 1000000000000))),
    (.cost (1, 7, 8) false [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (3690015097) 12500000000))),
    (.floor (2, 3, 7) true, ((mkRat (17598814939) 100000000000))),
    (.floor (2, 3, 8) true, ((mkRat (58022282409) 500000000000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.floor (2, 4, 7) false, ((mkRat (68253982243) 100000000000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (29881) 50000))),
    (.cap (0, 1, 4) false .box, ((mkRat (6506796917) 50000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (137389044403) 1000000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (766727) 1000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (524251886431) 1000000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (24564293201) 25000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (55895528731) 62500000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (37022543521) 62500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (171152106519) 200000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (16061517913) 20000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (95579291453) 250000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (27057596659) 50000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (45306780513) 50000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (601014980191) 1000000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (327003463093) 500000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (110899) 125000))),
    (.cap (1, 4, 7) false .box, ((mkRat (101667491013) 200000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (49872603957) 100000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (549969537017) 1000000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (5472819881) 12500000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (169101) 200000))),
    (.cap (3, 4, 7) false .box, ((mkRat (18753131799) 25000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (15589478033) 40000000000))),
    (.cap (4, 6, 8) true .box, ((mkRat (595147054197) 1000000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (6829482087) 20000000000))),
    (.cap (4, 7, 9) false .box, ((mkRat (64363053519) 200000000000)))], #[⟨.relation (.fan (0, 1, 7) 9), [21, 3, 11], ⟨areaIndex (0, 1, 7), true, ((mkRat (196847) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [44, 13, 15], ⟨areaIndex (2, 3, 6), false, ((mkRat (98159) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [26, 13, 17], ⟨areaIndex (1, 2, 4), true, ((mkRat (338777) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [45, 26, 13], ⟨areaIndex (1, 4, 6), false, ((mkRat (22197) 62500))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 8), [49, 31, 20], ⟨areaIndex (1, 3, 8), false, ((mkRat (64399) 125000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [32, 19, 22], ⟨areaIndex (1, 4, 8), true, ((mkRat (180379) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [51, 32, 22], ⟨areaIndex (1, 4, 9), false, ((mkRat (312727) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 4, 6⟩), [23, 13, 26, 12, 45], ⟨areaIndex (2, 3, 6), true, ((mkRat (98679) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [24, 14, 28, 12, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (310887) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [30, 9, 32, 5, 56], ⟨areaIndex (0, 4, 9), true, ((mkRat (12097) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [30, 65, 32, 14, 56], ⟨areaIndex (1, 4, 9), true, ((mkRat (197527) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [28, 20, 31, 18, 49], ⟨areaIndex (4, 7, 8), true, ((mkRat (62143) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 6, 7⟩), [71, 10, 9, 33, 57], ⟨areaIndex (0, 7, 8), true, ((mkRat (71087) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 7, 9⟩), [71, 22, 32, 20, 51], ⟨areaIndex (7, 8, 9), true, ((mkRat (98379) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [26, 0, 13, 5, 63, 36, 45], ⟨areaIndex (0, 3, 6), true, ((mkRat (145599) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 6), [15, 4, 13, 5, 61, 35, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (292103) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [29, 11, 32, 6, 30, 72, 42], ⟨areaIndex (3, 8, 9), true, ((mkRat (127759) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 6), [62, 10, 26, 2, 13, 9, 38], ⟨areaIndex (1, 4, 6), true, ((mkRat (118229) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [5, 13, 4, 15, 36, 63, 52], ⟨areaIndex (0, 1, 6), true, ((mkRat (16079) 100000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [28, 78, 8, 15, 6, 77, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (363173) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 3 4 7 8), [28, 22, 31, 70, 29, 21, 58], ⟨areaIndex (1, 3, 9), true, ((mkRat (318791) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [0, 26, 5, 13, 35, 61, 48], ⟨areaIndex (0, 2, 6), true, ((mkRat (78009) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [28, 81, 8, 67, 6, 26, 39], ⟨areaIndex (2, 6, 7), true, ((mkRat (25381) 100000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [29, 81, 9, 67, 7, 26, 39], ⟨areaIndex (2, 6, 8), true, ((mkRat (9497) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [60, 30, 21, 5, 11, 14, 55], ⟨areaIndex (0, 1, 9), true, ((mkRat (225853) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [16, 32, 31, 70, 20, 30, 59], ⟨areaIndex (1, 3, 8), true, ((mkRat (348079) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [16, 32, 31, 70, 20, 30, 64], ⟨areaIndex (4, 7, 9), true, ((mkRat (54357) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 32, 5, 22, 1, 76, 48], ⟨areaIndex (0, 8, 9), true, ((mkRat (853) 4000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [21, 84, 11], ⟨areaIndex (0, 1, 7), true, ((mkRat (411853) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [28, 5, 40], ⟨areaIndex (0, 4, 7), true, ((mkRat (760651) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [28, 5, 42], ⟨areaIndex (0, 3, 7), true, ((mkRat (799219) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [29, 5, 43], ⟨areaIndex (0, 3, 8), true, ((mkRat (54613) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [32, 69, 87], ⟨areaIndex (0, 4, 8), true, ((mkRat (346677) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [67, 13, 15], ⟨areaIndex (1, 2, 3), true, ((mkRat (284679) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [26, 13, 77], ⟨areaIndex (1, 2, 4), true, ((mkRat (211229) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [82, 13, 79], ⟨areaIndex (1, 2, 7), true, ((mkRat (709983) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [32, 70, 22], ⟨areaIndex (1, 4, 8), true, ((mkRat (383527) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [21, 22, 73], ⟨areaIndex (1, 7, 8), true, ((mkRat (284379) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 76, 32], ⟨areaIndex (3, 4, 8), true, ((mkRat (313759) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 76, 73], ⟨areaIndex (3, 7, 9), true, ((mkRat (159569) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [37, 26, 75, 81, 91, 25, 98], ⟨areaIndex (3, 6, 8), true, ((mkRat (39039) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 1, 4, true⟩, [38, 83, 10, 81, 1, 94, 96], ⟨areaIndex (1, 4, 6), true, ((mkRat (47581) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 1, 7, true⟩, [38, 83, 10, 81, 88, 95, 97], ⟨areaIndex (1, 6, 7), true, ((mkRat (396827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [41, 100, 10, 74, 5, 92], ⟨areaIndex (0, 4, 6), true, ((mkRat (64259) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [41, 100, 10, 74, 11, 99, 73], ⟨areaIndex (6, 7, 9), true, ((mkRat (5193) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [43, 32, 87, 69, 90, 28, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (334373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [43, 32, 87, 69, 91, 98], ⟨areaIndex (3, 8, 9), true, ((mkRat (133911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 4, false⟩, [45, 26, 101, 13, 1, 37], ⟨areaIndex (0, 4, 6), false, ((mkRat (121803) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [45, 26, 101, 13, 46, 18], ⟨areaIndex (1, 6, 7), false, ((mkRat (544969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 3, false⟩, [45, 26, 101, 13, 93, 68], ⟨areaIndex (2, 3, 6), true, ((mkRat (102351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, true⟩, [49, 31, 97, 85, 34, 40], ⟨areaIndex (0, 3, 8), false, ((mkRat (7207) 12500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 2, 3, true⟩, [49, 31, 97, 85, 44, 53], ⟨areaIndex (2, 3, 8), false, ((mkRat (72917) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, false⟩, [49, 31, 97, 85, 14, 55], ⟨areaIndex (3, 4, 8), false, ((mkRat (191047) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, true⟩, [49, 31, 97, 85, 18, 28], ⟨areaIndex (4, 7, 8), true, ((mkRat (252779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 4, false⟩, [51, 32, 22, 70, 1, 43], ⟨areaIndex (0, 4, 9), false, ((mkRat (486227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 1, 2, true⟩, [51, 32, 22, 70, 45, 47], ⟨areaIndex (1, 2, 9), false, ((mkRat (238889) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 7, 8, true⟩, [51, 32, 22, 70, 97, 113], ⟨areaIndex (7, 8, 9), true, ((mkRat (50083) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [55, 113, 31, 98, 5, 90], ⟨areaIndex (0, 3, 8), true, ((mkRat (90687) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, false⟩, [55, 86, 105, 30, 5, 90], ⟨areaIndex (0, 3, 9), true, ((mkRat (527449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [55, 86, 105, 30, 15, 101, 102], ⟨areaIndex (1, 6, 9), true, ((mkRat (9763) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [55, 86, 105, 30, 109, 26, 82], ⟨areaIndex (2, 6, 9), true, ((mkRat (115647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, true⟩, [112, 32, 106, 30, 39, 110], ⟨areaIndex (0, 3, 9), false, ((mkRat (644597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [112, 32, 106, 30, 5, 92], ⟨areaIndex (0, 4, 9), true, ((mkRat (402657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [112, 32, 106, 30, 14, 96], ⟨areaIndex (1, 4, 9), true, ((mkRat (10351) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [112, 32, 106, 30, 28, 113], ⟨areaIndex (4, 7, 9), true, ((mkRat (230441) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [26, 81, 103], ⟨areaIndex (0, 2, 4), true, ((mkRat (570313) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [32, 122, 87], ⟨areaIndex (0, 4, 8), true, ((mkRat (708907) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [109, 13, 15], ⟨areaIndex (1, 2, 3), true, ((mkRat (288351) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [26, 13, 101], ⟨areaIndex (1, 2, 4), true, ((mkRat (84781) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [82, 13, 102], ⟨areaIndex (1, 2, 7), true, ((mkRat (743637) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [105, 80, 21], ⟨areaIndex (1, 3, 7), true, ((mkRat (186541) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [32, 123, 22], ⟨areaIndex (1, 4, 8), true, ((mkRat (19651) 50000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [21, 119, 104], ⟨areaIndex (1, 6, 7), true, ((mkRat (83617) 200000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [21, 22, 116], ⟨areaIndex (1, 7, 8), true, ((mkRat (143083) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 106, 32], ⟨areaIndex (3, 4, 8), true, ((mkRat (319911) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [31, 100, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (76239) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [117, 1, 126, 0, 39], ⟨areaIndex (0, 1, 8), true, ((mkRat (169689) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [5, 10, 74, 126, 110], ⟨areaIndex (0, 4, 6), true, ((mkRat (83507) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 7⟩), [127, 90, 49, 36, 34], ⟨areaIndex (2, 3, 7), true, ((mkRat (90831) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [134, 90, 31, 5, 55], ⟨areaIndex (0, 3, 8), true, ((mkRat (459989) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [138, 14, 28, 127, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (321189) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [140, 31, 138, 134, 55], ⟨areaIndex (2, 3, 8), true, ((mkRat (23459) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [134, 1, 131, 5, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (31709) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [131, 89, 58, 35, 43], ⟨areaIndex (1, 4, 7), true, ((mkRat (158461) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [55, 114, 30, 89, 5], ⟨areaIndex (4, 7, 9), false, ((mkRat (38241) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [30, 131, 32, 142, 112], ⟨areaIndex (1, 4, 9), true, ((mkRat (27393) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 7⟩), [82, 15, 135, 13, 108], ⟨areaIndex (2, 3, 6), true, ((mkRat (27091) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [28, 133, 31, 143, 49], ⟨areaIndex (4, 7, 8), true, ((mkRat (16067) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 7, 9⟩), [147, 22, 32, 133, 51], ⟨areaIndex (7, 8, 9), true, ((mkRat (1013) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 87, 32, 118, 114], ⟨areaIndex (3, 8, 9), true, ((mkRat (17709) 125000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 6), [128, 10, 26, 136, 13, 126, 38], ⟨areaIndex (1, 4, 6), true, ((mkRat (6529) 25000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [5, 13, 125, 15, 36, 63, 52], ⟨areaIndex (0, 1, 6), true, ((mkRat (8511) 50000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [134, 151, 126, 15, 139, 150, 39], ⟨areaIndex (1, 6, 8), true, ((mkRat (12239) 50000))⟩⟩,
    ⟨.relation (.six 1 6 2 3 4 7), [28, 13, 27, 15, 138, 150, 108], ⟨areaIndex (2, 3, 4), true, ((mkRat (64393) 200000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 9), [124, 15, 105, 150, 30, 132, 55], ⟨areaIndex (1, 6, 9), true, ((mkRat (196817) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 3 4 7 8), [28, 22, 31, 145, 134, 21, 58], ⟨areaIndex (1, 3, 9), true, ((mkRat (16791) 50000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [28, 81, 89, 146, 90, 26, 39], ⟨areaIndex (2, 6, 7), true, ((mkRat (67433) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [134, 81, 126, 146, 139, 26, 39], ⟨areaIndex (2, 6, 8), true, ((mkRat (172517) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [127, 124, 138, 145, 129, 30, 49], ⟨areaIndex (2, 4, 9), true, ((mkRat (4943) 25000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [130, 32, 31, 145, 133, 30, 144], ⟨areaIndex (1, 3, 8), true, ((mkRat (380439) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 32, 5, 22, 1, 149, 48], ⟨areaIndex (0, 8, 9), true, ((mkRat (53807) 250000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 3 4), [127, 32, 153, 22, 128, 149, 48], ⟨areaIndex (2, 8, 9), true, ((mkRat (89307) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 3)), [127, 36, 34], ⟨areaIndex (0, 1, 2), false, ((mkRat (446659) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [36, 125, 39], ⟨areaIndex (2, 3, 4), false, ((mkRat (34353) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [134, 5, 43], ⟨areaIndex (0, 3, 8), true, ((mkRat (95563) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [30, 5, 121], ⟨areaIndex (0, 4, 9), true, ((mkRat (409383) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [30, 5, 114], ⟨areaIndex (0, 3, 9), true, ((mkRat (567753) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [32, 165, 160], ⟨areaIndex (0, 4, 8), true, ((mkRat (717611) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [146, 13, 15], ⟨areaIndex (1, 2, 3), true, ((mkRat (73591) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [26, 13, 150], ⟨areaIndex (1, 2, 4), true, ((mkRat (11179) 25000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [157, 13, 152], ⟨areaIndex (1, 2, 8), true, ((mkRat (510297) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [105, 155, 21], ⟨areaIndex (1, 3, 7), true, ((mkRat (763193) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [32, 145, 22], ⟨areaIndex (1, 4, 8), true, ((mkRat (50643) 125000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [21, 154, 104], ⟨areaIndex (1, 6, 7), true, ((mkRat (209821) 500000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [21, 22, 148], ⟨areaIndex (1, 7, 8), true, ((mkRat (2873) 10000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [158, 161, 32], ⟨areaIndex (2, 4, 8), true, ((mkRat (234667) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 149, 32], ⟨areaIndex (3, 4, 8), true, ((mkRat (40959) 125000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 149, 148], ⟨areaIndex (3, 7, 9), true, ((mkRat (83993) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [34, 15, 74, 151, 167, 172, 176], ⟨areaIndex (4, 6, 8), true, ((mkRat (407227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [37, 26, 137, 81, 164, 141, 176], ⟨areaIndex (3, 6, 8), true, ((mkRat (25479) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 2, 3, true⟩, [38, 157, 10, 81, 36, 111], ⟨areaIndex (2, 3, 6), false, ((mkRat (189159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [110, 179, 10, 74, 5, 167], ⟨areaIndex (0, 4, 6), true, ((mkRat (168113) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [110, 179, 10, 74, 11, 177, 148], ⟨areaIndex (6, 7, 9), true, ((mkRat (134287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [43, 32, 160, 165, 164, 176], ⟨areaIndex (3, 8, 9), true, ((mkRat (2863) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 1, false⟩, [45, 26, 150, 13, 162, 35], ⟨areaIndex (0, 1, 6), false, ((mkRat (157751) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [45, 26, 150, 13, 46, 143], ⟨areaIndex (1, 6, 7), false, ((mkRat (270111) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 1, 8, false⟩, [115, 120, 154, 13, 47, 22], ⟨areaIndex (1, 6, 8), false, ((mkRat (5007) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, true⟩, [49, 31, 174, 159, 34, 40], ⟨areaIndex (0, 3, 8), false, ((mkRat (114723) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 1, 3, true⟩, [49, 31, 174, 159, 49], ⟨areaIndex (1, 3, 8), false, ((mkRat (126723) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, false⟩, [49, 31, 174, 159, 142, 55], ⟨areaIndex (3, 4, 8), false, ((mkRat (187699) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, true⟩, [49, 31, 174, 159, 143, 28], ⟨areaIndex (4, 7, 8), true, ((mkRat (257959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 2, 8, false⟩, [51, 32, 22, 145, 170, 175], ⟨areaIndex (2, 8, 9), true, ((mkRat (45669) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 7, 8, true⟩, [51, 32, 22, 145, 174, 190], ⟨areaIndex (7, 8, 9), true, ((mkRat (101677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, false⟩, [55, 190, 31, 176, 142, 171], ⟨areaIndex (1, 3, 8), true, ((mkRat (9907) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 6, true⟩, [55, 190, 31, 176, 146, 26, 156], ⟨areaIndex (2, 6, 8), true, ((mkRat (43871) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 4, 7, false⟩, [55, 190, 31, 176, 55], ⟨areaIndex (4, 7, 8), false, ((mkRat (164727) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [55, 124, 177, 30, 15, 150, 173], ⟨areaIndex (1, 6, 9), true, ((mkRat (208813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [55, 124, 177, 30, 146, 26, 156], ⟨areaIndex (2, 6, 9), true, ((mkRat (11963) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [189, 32, 183, 30, 5, 167], ⟨areaIndex (0, 4, 9), true, ((mkRat (415849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [189, 32, 183, 30, 142, 172], ⟨areaIndex (1, 4, 9), true, ((mkRat (226057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [189, 32, 183, 30, 28, 190], ⟨areaIndex (4, 7, 9), true, ((mkRat (47167) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [26, 81, 181], ⟨areaIndex (0, 2, 4), true, ((mkRat (146311) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 6), [194, 81, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (212251) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [32, 198, 160], ⟨areaIndex (0, 4, 8), true, ((mkRat (724077) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [156, 13, 173], ⟨areaIndex (1, 2, 7), true, ((mkRat (391187) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 8), [31, 193, 174], ⟨areaIndex (1, 3, 7), true, ((mkRat (38829) 50000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [32, 199, 22], ⟨areaIndex (1, 4, 8), true, ((mkRat (412057) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [21, 196, 182], ⟨areaIndex (1, 6, 7), true, ((mkRat (4361) 10000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [21, 22, 192], ⟨areaIndex (1, 7, 8), true, ((mkRat (287677) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [158, 191, 32], ⟨areaIndex (2, 4, 8), true, ((mkRat (118349) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 183, 32], ⟨areaIndex (3, 4, 8), true, ((mkRat (6583) 20000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [31, 179, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (48729) 125000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [31, 183, 192], ⟨areaIndex (3, 7, 9), true, ((mkRat (337827) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [164, 1, 203, 0, 39], ⟨areaIndex (0, 1, 8), true, ((mkRat (348029) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [5, 10, 74, 203, 187], ⟨areaIndex (0, 4, 6), true, ((mkRat (339593) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 7⟩), [168, 90, 49, 36, 34], ⟨areaIndex (2, 3, 7), true, ((mkRat (189703) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [210, 1, 206, 5, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (265597) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [206, 89, 195, 35, 43], ⟨areaIndex (1, 4, 7), true, ((mkRat (336901) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [30, 203, 32, 5, 189], ⟨areaIndex (0, 4, 9), true, ((mkRat (417451) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [30, 206, 32, 216, 189], ⟨areaIndex (1, 4, 9), true, ((mkRat (116839) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 7⟩), [156, 15, 211, 13, 185], ⟨areaIndex (2, 3, 6), true, ((mkRat (14193) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 7⟩), [210, 208, 31, 206, 188], ⟨areaIndex (4, 7, 8), true, ((mkRat (262403) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 7, 9⟩), [221, 22, 32, 208, 51], ⟨areaIndex (7, 8, 9), true, ((mkRat (6411) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 6, 7⟩), [210, 33, 31, 178, 195], ⟨areaIndex (3, 6, 8), true, ((mkRat (51967) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 160, 32, 166, 114], ⟨areaIndex (3, 8, 9), true, ((mkRat (149759) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 6), [169, 10, 26, 213, 13, 203, 38], ⟨areaIndex (1, 4, 6), true, ((mkRat (269511) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [5, 13, 201, 15, 36, 63, 163], ⟨areaIndex (0, 1, 6), true, ((mkRat (86423) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 8), [164, 13, 202, 15, 36, 186, 184], ⟨areaIndex (2, 3, 8), true, ((mkRat (126431) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [30, 226, 218, 15, 166, 225, 39], ⟨areaIndex (1, 6, 9), true, ((mkRat (211601) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 2 3 4 8), [210, 13, 209, 15, 227, 225, 186], ⟨areaIndex (2, 3, 4), true, ((mkRat (339247) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 3 4 7 8), [28, 22, 31, 219, 210, 21, 195], ⟨areaIndex (1, 3, 9), true, ((mkRat (354783) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [0, 26, 5, 13, 35, 180, 48], ⟨areaIndex (0, 2, 6), true, ((mkRat (157443) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [28, 231, 89, 220, 90, 26, 39], ⟨areaIndex (2, 6, 7), true, ((mkRat (68687) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [210, 231, 203, 220, 164, 26, 39], ⟨areaIndex (2, 6, 8), true, ((mkRat (181639) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 1 2 4 7), [169, 31, 217, 227, 204, 210, 54], ⟨areaIndex (1, 3, 8), true, ((mkRat (50517) 125000))⟩⟩,
    ⟨.relation (.six 4 6 1 2 3 8), [168, 178, 227, 225, 234, 26, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (318681) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [168, 200, 215, 219, 204, 30, 49], ⟨areaIndex (2, 4, 9), true, ((mkRat (105113) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [205, 32, 31, 219, 208, 30, 188], ⟨areaIndex (4, 7, 9), true, ((mkRat (238133) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 32, 5, 22, 1, 224, 48], ⟨areaIndex (0, 8, 9), true, ((mkRat (108189) 500000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 3 4), [168, 32, 229, 22, 169, 224, 48], ⟨areaIndex (2, 8, 9), true, ((mkRat (192493) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [216, 39, 35], ⟨areaIndex (0, 1, 3), false, ((mkRat (290757) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [15, 74, 226], ⟨areaIndex (0, 1, 3), true, ((mkRat (82289) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [36, 201, 39], ⟨areaIndex (2, 3, 4), false, ((mkRat (534717) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 8)), [36, 202, 187], ⟨areaIndex (2, 3, 8), false, ((mkRat (286503) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [233, 231, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (216041) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [210, 5, 43], ⟨areaIndex (0, 3, 8), true, ((mkRat (243527) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [32, 218, 238], ⟨areaIndex (0, 4, 8), true, ((mkRat (726829) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [220, 13, 15], ⟨areaIndex (1, 2, 3), true, ((mkRat (37443) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [26, 13, 225], ⟨areaIndex (1, 2, 4), true, ((mkRat (455511) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [232, 13, 207], ⟨areaIndex (1, 2, 7), true, ((mkRat (100481) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [28, 216, 49], ⟨areaIndex (1, 4, 7), true, ((mkRat (169001) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [212, 230, 21], ⟨areaIndex (1, 3, 7), true, ((mkRat (78561) 100000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [32, 219, 22], ⟨areaIndex (1, 4, 8), true, ((mkRat (209839) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [21, 228, 182], ⟨areaIndex (1, 6, 7), true, ((mkRat (54861) 125000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [21, 22, 222], ⟨areaIndex (1, 7, 8), true, ((mkRat (4509) 15625))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [236, 239, 32], ⟨areaIndex (2, 4, 8), true, ((mkRat (495719) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 224, 32], ⟨areaIndex (3, 4, 8), true, ((mkRat (335759) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [31, 223, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (98467) 250000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 224, 222], ⟨areaIndex (3, 7, 9), true, ((mkRat (69067) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [240, 15, 74, 226, 246, 252, 256], ⟨areaIndex (4, 6, 8), true, ((mkRat (419313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [37, 26, 214, 231, 245, 227, 256], ⟨areaIndex (3, 6, 8), true, ((mkRat (213157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 2, 3, true⟩, [38, 233, 10, 231, 36, 243], ⟨areaIndex (2, 3, 6), false, ((mkRat (36803) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [187, 260, 10, 74, 5, 246], ⟨areaIndex (0, 4, 6), true, ((mkRat (85073) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [187, 260, 10, 74, 11, 258, 222], ⟨areaIndex (6, 7, 9), true, ((mkRat (136341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 3, false⟩, [45, 26, 225, 13, 241, 36, 5], ⟨areaIndex (0, 3, 6), true, ((mkRat (36423) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 1, 8, false⟩, [115, 197, 228, 13, 47, 22], ⟨areaIndex (1, 6, 8), false, ((mkRat (157719) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, true⟩, [49, 31, 254, 234, 240, 40], ⟨areaIndex (0, 3, 8), false, ((mkRat (570641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 1, 3, true⟩, [49, 31, 254, 234, 49], ⟨areaIndex (1, 3, 8), false, ((mkRat (31601) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, false⟩, [49, 31, 254, 234, 216, 55], ⟨areaIndex (3, 4, 8), false, ((mkRat (371819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 7, 8, true⟩, [51, 32, 22, 219, 254, 221], ⟨areaIndex (7, 8, 9), true, ((mkRat (102743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 2, false⟩, [55, 221, 31, 256, 247, 248, 249], ⟨areaIndex (1, 2, 8), true, ((mkRat (544609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, false⟩, [55, 221, 31, 256, 216, 251], ⟨areaIndex (1, 3, 8), true, ((mkRat (417499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 6, false⟩, [55, 221, 31, 256, 15, 225, 253], ⟨areaIndex (1, 6, 8), true, ((mkRat (33713) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 7, false⟩, [55, 221, 31, 256, 49, 250], ⟨areaIndex (1, 7, 8), false, ((mkRat (338183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 3, 6, true⟩, [55, 221, 31, 256, 235, 257], ⟨areaIndex (3, 6, 8), true, ((mkRat (107903) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 4, 7, false⟩, [55, 221, 31, 256, 55], ⟨areaIndex (4, 7, 8), false, ((mkRat (321367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [55, 237, 258, 30, 15, 225, 253], ⟨areaIndex (1, 6, 9), true, ((mkRat (217143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [55, 237, 258, 30, 220, 26, 232], ⟨areaIndex (2, 6, 9), true, ((mkRat (61027) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [268, 32, 224, 30, 5, 246], ⟨areaIndex (0, 4, 9), true, ((mkRat (422157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [268, 32, 224, 30, 216, 252], ⟨areaIndex (1, 4, 9), true, ((mkRat (237833) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [15, 264, 226], ⟨areaIndex (0, 1, 3), true, ((mkRat (205769) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [26, 231, 262], ⟨areaIndex (0, 2, 4), true, ((mkRat (118147) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [32, 278, 238], ⟨areaIndex (0, 4, 8), true, ((mkRat (146307) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [232, 13, 253], ⟨areaIndex (1, 2, 7), true, ((mkRat (201659) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 8), [31, 271, 254], ⟨areaIndex (1, 3, 7), true, ((mkRat (31963) 40000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [32, 279, 22], ⟨areaIndex (1, 4, 8), true, ((mkRat (423833) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [21, 276, 263], ⟨areaIndex (1, 6, 7), true, ((mkRat (111621) 250000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [21, 22, 269], ⟨areaIndex (1, 7, 8), true, ((mkRat (288743) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [31, 274, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (200903) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [281, 280, 36, 35, 39], ⟨areaIndex (0, 1, 2), true, ((mkRat (9169) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [245, 1, 282, 280, 39], ⟨areaIndex (0, 1, 8), true, ((mkRat (352493) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 6, 8⟩), [248, 272, 13, 285, 47], ⟨areaIndex (1, 4, 6), true, ((mkRat (33749) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 6, 7, 8⟩), [256, 288, 235, 31, 55], ⟨areaIndex (3, 6, 8), true, ((mkRat (219359) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [256, 1, 285, 5, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (546051) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [285, 89, 275, 35, 43], ⟨areaIndex (1, 4, 7), true, ((mkRat (174683) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [30, 282, 32, 5, 268], ⟨areaIndex (0, 4, 9), true, ((mkRat (211667) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [30, 285, 32, 293, 268], ⟨areaIndex (1, 4, 9), true, ((mkRat (242589) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 4, 8⟩), [265, 107, 291, 10, 259], ⟨areaIndex (0, 1, 6), false, ((mkRat (61327) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 8⟩), [233, 15, 292, 13, 265], ⟨areaIndex (2, 3, 6), true, ((mkRat (4729) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 7⟩), [256, 287, 31, 285, 267], ⟨areaIndex (4, 7, 8), true, ((mkRat (269699) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 7, 9⟩), [299, 22, 32, 287, 51], ⟨areaIndex (7, 8, 9), true, ((mkRat (20827) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 238, 32, 166, 114], ⟨areaIndex (3, 8, 9), true, ((mkRat (149979) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [26, 280, 13, 5, 63, 36, 45], ⟨areaIndex (0, 3, 6), true, ((mkRat (36427) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 6), [248, 10, 26, 290, 13, 282, 38], ⟨areaIndex (1, 4, 6), true, ((mkRat (273107) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 8), [259, 289, 10, 248, 282, 13, 47], ⟨areaIndex (0, 4, 6), true, ((mkRat (68721) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [5, 13, 281, 15, 36, 63, 242], ⟨areaIndex (0, 1, 6), true, ((mkRat (44657) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 8), [245, 13, 244, 15, 36, 265, 297], ⟨areaIndex (2, 3, 8), true, ((mkRat (137433) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 2 3 4 8), [256, 13, 255, 15, 306, 303, 265], ⟨areaIndex (2, 3, 4), true, ((mkRat (91033) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [280, 26, 5, 13, 35, 261, 48], ⟨areaIndex (0, 2, 6), true, ((mkRat (39639) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [28, 308, 89, 298, 90, 26, 39], ⟨areaIndex (2, 6, 7), true, ((mkRat (139579) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [256, 308, 282, 298, 245, 26, 39], ⟨areaIndex (2, 6, 8), true, ((mkRat (1883) 10000))⟩⟩,
    ⟨.relation (.six 3 8 1 2 4 7), [248, 31, 294, 306, 283, 256, 54], ⟨areaIndex (1, 3, 8), true, ((mkRat (213607) 500000))⟩⟩,
    ⟨.relation (.six 4 6 1 2 3 8), [247, 259, 306, 303, 311, 26, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (337541) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 8), [247, 32, 306, 296, 270, 30, 267], ⟨areaIndex (2, 4, 9), true, ((mkRat (221207) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [284, 32, 31, 296, 287, 30, 267], ⟨areaIndex (4, 7, 9), true, ((mkRat (244707) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [39, 265, 293, 10, 1, 292, 259], ⟨areaIndex (0, 1, 3), false, ((mkRat (284701) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [280, 32, 5, 22, 1, 301, 48], ⟨areaIndex (0, 8, 9), true, ((mkRat (216499) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 3 4), [247, 32, 307, 22, 248, 301, 48], ⟨areaIndex (2, 8, 9), true, ((mkRat (99417) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 3)), [247, 36, 315], ⟨areaIndex (0, 1, 2), false, ((mkRat (25453) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [293, 39, 35], ⟨areaIndex (0, 1, 3), false, ((mkRat (566657) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [15, 302, 305], ⟨areaIndex (0, 1, 3), true, ((mkRat (52167) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [307, 36, 39], ⟨areaIndex (0, 2, 4), false, ((mkRat (755829) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [36, 281, 39], ⟨areaIndex (2, 3, 4), false, ((mkRat (264613) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 8)), [36, 244, 266], ⟨areaIndex (2, 3, 8), false, ((mkRat (275949) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [310, 308, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (27491) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [256, 5, 43], ⟨areaIndex (0, 3, 8), true, ((mkRat (493663) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [32, 295, 316], ⟨areaIndex (0, 4, 8), true, ((mkRat (732833) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [298, 13, 15], ⟨areaIndex (1, 2, 3), true, ((mkRat (12169) 40000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [26, 13, 303], ⟨areaIndex (1, 2, 4), true, ((mkRat (459107) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [309, 13, 286], ⟨areaIndex (1, 2, 7), true, ((mkRat (409321) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 8)), [31, 311, 287], ⟨areaIndex (1, 3, 7), true, ((mkRat (808957) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 8)), [299, 285, 273], ⟨areaIndex (1, 4, 7), true, ((mkRat (355349) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [32, 296, 22], ⟨areaIndex (1, 4, 8), true, ((mkRat (428589) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [21, 22, 300], ⟨areaIndex (1, 7, 8), true, ((mkRat (58027) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [313, 317, 32], ⟨areaIndex (2, 4, 8), true, ((mkRat (513041) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 301, 32], ⟨areaIndex (3, 4, 8), true, ((mkRat (335979) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [31, 292, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (405359) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 301, 300], ⟨areaIndex (3, 7, 9), true, ((mkRat (173557) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [319, 15, 302, 305, 326, 332, 335], ⟨areaIndex (4, 6, 8), true, ((mkRat (106231) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [321, 26, 304, 308, 325, 306, 335], ⟨areaIndex (3, 6, 8), true, ((mkRat (44583) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [266, 339, 10, 302, 5, 326], ⟨areaIndex (0, 4, 6), true, ((mkRat (343737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 2, 3, true⟩, [266, 339, 10, 302, 36, 323], ⟨areaIndex (2, 3, 6), false, ((mkRat (3537) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [266, 339, 10, 302, 11, 337, 300], ⟨areaIndex (6, 7, 9), true, ((mkRat (137257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 1, false⟩, [45, 26, 303, 13, 318, 35], ⟨areaIndex (0, 1, 6), false, ((mkRat (289637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 3, false⟩, [45, 26, 303, 13, 320, 36, 5], ⟨areaIndex (0, 3, 6), true, ((mkRat (9169) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 1, 8, false⟩, [115, 277, 276, 13, 47, 22], ⟨areaIndex (1, 6, 8), false, ((mkRat (78097) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, true⟩, [49, 31, 333, 311, 319, 40], ⟨areaIndex (0, 3, 8), false, ((mkRat (70939) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 1, 3, true⟩, [49, 31, 333, 311, 49], ⟨areaIndex (1, 3, 8), false, ((mkRat (504057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, false⟩, [49, 31, 333, 311, 293, 55], ⟨areaIndex (3, 4, 8), false, ((mkRat (368943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 7, 8, true⟩, [51, 32, 22, 296, 333, 299], ⟨areaIndex (7, 8, 9), true, ((mkRat (20879) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, false⟩, [55, 299, 31, 335, 293, 330], ⟨areaIndex (1, 3, 8), true, ((mkRat (107507) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 6, false⟩, [55, 299, 31, 335, 15, 303, 286], ⟨areaIndex (1, 6, 8), true, ((mkRat (136827) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 7, false⟩, [55, 299, 31, 335, 49, 331], ⟨areaIndex (1, 7, 8), false, ((mkRat (83943) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 3, 6, true⟩, [55, 299, 31, 335, 312, 336], ⟨areaIndex (3, 6, 8), true, ((mkRat (223407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 4, 7, false⟩, [55, 299, 31, 335, 55], ⟨areaIndex (4, 7, 8), false, ((mkRat (321147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [55, 314, 337, 30, 15, 303, 286], ⟨areaIndex (1, 6, 9), true, ((mkRat (220167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [55, 314, 337, 30, 298, 26, 309], ⟨areaIndex (2, 6, 9), true, ((mkRat (31077) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [348, 32, 301, 30, 5, 326], ⟨areaIndex (0, 4, 9), true, ((mkRat (426961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [348, 32, 301, 30, 293, 332], ⟨areaIndex (1, 4, 9), true, ((mkRat (122839) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 6, false⟩, [348, 32, 301, 30, 312, 338], ⟨areaIndex (4, 6, 9), true, ((mkRat (38439) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [15, 344, 305], ⟨areaIndex (0, 1, 3), true, ((mkRat (104583) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [26, 308, 340], ⟨areaIndex (0, 2, 4), true, ((mkRat (595293) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [314, 357, 11], ⟨areaIndex (0, 4, 7), true, ((mkRat (191167) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [32, 357, 316], ⟨areaIndex (0, 4, 8), true, ((mkRat (36823) 50000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [310, 13, 351], ⟨areaIndex (1, 2, 8), true, ((mkRat (277477) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [47, 13, 351], ⟨areaIndex (2, 6, 8), false, ((mkRat (234361) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [115, 356, 13], ⟨areaIndex (1, 6, 9), false, ((mkRat (26047) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 8), [31, 350, 333], ⟨areaIndex (1, 3, 7), true, ((mkRat (813163) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [32, 358, 22], ⟨areaIndex (1, 4, 8), true, ((mkRat (215839) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [21, 355, 342], ⟨areaIndex (1, 6, 7), true, ((mkRat (56303) 125000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [21, 22, 349], ⟨areaIndex (1, 7, 8), true, ((mkRat (58079) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [335, 31, 299], ⟨areaIndex (3, 4, 7), true, ((mkRat (349339) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [31, 353, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (409407) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [314, 359, 342], ⟨areaIndex (4, 6, 7), true, ((mkRat (574159) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [361, 360, 36, 35, 39], ⟨areaIndex (0, 1, 2), true, ((mkRat (941) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 6, 7, 8⟩), [335, 372, 312, 31, 55], ⟨areaIndex (3, 6, 8), true, ((mkRat (11261) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [335, 1, 368, 5, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (69433) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [368, 362, 354, 35, 43], ⟨areaIndex (1, 4, 7), true, ((mkRat (358991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [30, 363, 32, 5, 348], ⟨areaIndex (0, 4, 9), true, ((mkRat (106969) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [30, 368, 32, 376, 348], ⟨areaIndex (1, 4, 9), true, ((mkRat (24883) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 8⟩), [310, 15, 375, 13, 345], ⟨areaIndex (2, 3, 6), true, ((mkRat (123107) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 4, 8⟩), [26, 351, 338, 13, 365], ⟨areaIndex (1, 4, 6), true, ((mkRat (69303) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 7⟩), [335, 370, 31, 368, 347], ⟨areaIndex (4, 7, 8), true, ((mkRat (34151) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 7, 9⟩), [382, 22, 32, 370, 51], ⟨areaIndex (7, 8, 9), true, ((mkRat (105097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 316, 32, 166, 114], ⟨areaIndex (3, 8, 9), true, ((mkRat (75001) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [26, 360, 13, 5, 63, 36, 45], ⟨areaIndex (0, 3, 6), true, ((mkRat (47) 320))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 8), [338, 374, 10, 328, 363, 13, 47], ⟨areaIndex (0, 4, 6), true, ((mkRat (87831) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [5, 13, 361, 15, 36, 63, 322], ⟨areaIndex (0, 1, 6), true, ((mkRat (90641) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 8), [325, 13, 324, 15, 36, 345, 343], ⟨areaIndex (2, 3, 8), true, ((mkRat (37891) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [39, 366, 30, 387, 378, 15, 166], ⟨areaIndex (1, 4, 6), false, ((mkRat (87749) 250000))⟩⟩,
    ⟨.relation (.six 1 6 2 3 4 8), [335, 13, 334, 15, 388, 381, 345], ⟨areaIndex (2, 3, 4), true, ((mkRat (48407) 125000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [360, 26, 5, 13, 35, 341, 48], ⟨areaIndex (0, 2, 6), true, ((mkRat (40237) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [371, 391, 362, 380, 90, 26, 39], ⟨areaIndex (2, 6, 7), true, ((mkRat (35737) 125000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [335, 391, 363, 380, 325, 26, 39], ⟨areaIndex (2, 6, 8), true, ((mkRat (19403) 100000))⟩⟩,
    ⟨.relation (.six 3 8 1 2 4 7), [328, 31, 377, 388, 329, 335, 54], ⟨areaIndex (1, 3, 8), true, ((mkRat (88031) 200000))⟩⟩,
    ⟨.relation (.six 3 8 2 4 6 7), [26, 31, 373, 388, 392, 335, 54], ⟨areaIndex (3, 6, 8), true, ((mkRat (226759) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 1 2 3 8), [327, 338, 388, 381, 394, 26, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (176553) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 8), [327, 32, 388, 379, 364, 30, 347], ⟨areaIndex (2, 4, 9), true, ((mkRat (233341) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [367, 32, 31, 379, 370, 30, 347], ⟨areaIndex (4, 7, 9), true, ((mkRat (249519) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [39, 345, 376, 10, 1, 395, 338], ⟨areaIndex (0, 1, 3), false, ((mkRat (551151) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [360, 32, 5, 22, 1, 384, 48], ⟨areaIndex (0, 8, 9), true, ((mkRat (217469) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 3 4), [327, 32, 390, 22, 328, 384, 48], ⟨areaIndex (2, 8, 9), true, ((mkRat (50907) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [15, 385, 387], ⟨areaIndex (0, 1, 3), true, ((mkRat (421157) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [390, 36, 39], ⟨areaIndex (0, 2, 4), false, ((mkRat (146541) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [36, 361, 39], ⟨areaIndex (2, 3, 4), false, ((mkRat (131167) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 8)), [36, 324, 346], ⟨areaIndex (2, 3, 8), false, ((mkRat (132523) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [26, 391, 386], ⟨areaIndex (0, 2, 4), true, ((mkRat (75659) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [393, 391, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (223989) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [371, 5, 42], ⟨areaIndex (0, 3, 7), true, ((mkRat (803897) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [335, 5, 43], ⟨areaIndex (0, 3, 8), true, ((mkRat (493883) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [32, 378, 400], ⟨areaIndex (0, 4, 8), true, ((mkRat (147669) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [380, 13, 15], ⟨areaIndex (1, 2, 3), true, ((mkRat (309107) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [26, 13, 381], ⟨areaIndex (1, 2, 4), true, ((mkRat (115803) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [392, 13, 369], ⟨areaIndex (1, 2, 7), true, ((mkRat (20733) 25000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 8)), [382, 368, 352], ⟨areaIndex (1, 4, 7), true, ((mkRat (184557) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [32, 379, 22], ⟨areaIndex (1, 4, 8), true, ((mkRat (43483) 100000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [21, 22, 383], ⟨areaIndex (1, 7, 8), true, ((mkRat (291097) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [397, 401, 32], ⟨areaIndex (2, 4, 8), true, ((mkRat (529969) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 384, 32], ⟨areaIndex (3, 4, 8), true, ((mkRat (168001) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 384, 383], ⟨areaIndex (3, 7, 9), true, ((mkRat (348099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [399, 15, 385, 387, 410, 415, 418], ⟨areaIndex (4, 6, 8), true, ((mkRat (107557) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [403, 26, 386, 391, 409, 388, 418], ⟨areaIndex (3, 6, 8), true, ((mkRat (235527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 2, 3, true⟩, [346, 421, 10, 385, 36, 405], ⟨areaIndex (2, 3, 6), false, ((mkRat (168633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [346, 421, 10, 385, 11, 419, 383], ⟨areaIndex (6, 7, 9), true, ((mkRat (68967) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 3, false⟩, [45, 26, 381, 13, 402, 36, 5], ⟨areaIndex (0, 3, 6), true, ((mkRat (147361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 4, false⟩, [45, 26, 381, 13, 1, 403], ⟨areaIndex (0, 4, 6), false, ((mkRat (116221) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 1, 4, true⟩, [47, 393, 351, 13, 412, 415], ⟨areaIndex (1, 4, 6), true, ((mkRat (139097) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 2, 3, false⟩, [47, 393, 351, 13, 411, 388], ⟨areaIndex (2, 3, 6), true, ((mkRat (123243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 1, 8, false⟩, [115, 356, 355, 13, 47, 22], ⟨areaIndex (1, 6, 8), false, ((mkRat (309553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, true⟩, [49, 31, 416, 394, 399, 40], ⟨areaIndex (0, 3, 8), false, ((mkRat (564917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 1, 3, true⟩, [49, 31, 416, 394, 49], ⟨areaIndex (1, 3, 8), false, ((mkRat (100619) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 2, 4, false⟩, [49, 31, 416, 394, 412, 404, 54], ⟨areaIndex (2, 4, 8), false, ((mkRat (603049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, false⟩, [49, 31, 416, 394, 376, 55], ⟨areaIndex (3, 4, 8), false, ((mkRat (367143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 7, 8, true⟩, [51, 32, 22, 379, 416, 382], ⟨areaIndex (7, 8, 9), true, ((mkRat (26307) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 6, false⟩, [55, 382, 31, 418, 15, 426, 369], ⟨areaIndex (1, 6, 8), true, ((mkRat (13803) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [55, 398, 419, 30, 15, 426, 369], ⟨areaIndex (1, 6, 9), true, ((mkRat (223253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [55, 398, 419, 30, 427, 26, 392], ⟨areaIndex (2, 6, 9), true, ((mkRat (5079) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [432, 32, 384, 30, 5, 410], ⟨areaIndex (0, 4, 9), true, ((mkRat (430451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [432, 32, 384, 30, 376, 415], ⟨areaIndex (1, 4, 9), true, ((mkRat (7839) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 6, false⟩, [432, 32, 384, 30, 396, 420], ⟨areaIndex (4, 6, 9), true, ((mkRat (24803) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [15, 424, 387], ⟨areaIndex (0, 1, 3), true, ((mkRat (421643) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [398, 437, 11], ⟨areaIndex (0, 4, 7), true, ((mkRat (77297) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [32, 437, 400], ⟨areaIndex (0, 4, 8), true, ((mkRat (18523) 25000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [427, 13, 15], ⟨areaIndex (1, 2, 3), true, ((mkRat (309243) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [26, 13, 426], ⟨areaIndex (1, 2, 4), true, ((mkRat (232097) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [393, 13, 434], ⟨areaIndex (1, 2, 8), true, ((mkRat (56309) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [47, 13, 434], ⟨areaIndex (2, 6, 8), false, ((mkRat (46391) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [115, 436, 13], ⟨areaIndex (1, 6, 9), false, ((mkRat (257803) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 8), [31, 394, 416], ⟨areaIndex (1, 3, 7), true, ((mkRat (206063) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [32, 438, 22], ⟨areaIndex (1, 4, 8), true, ((mkRat (27303) 62500))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [21, 435, 423], ⟨areaIndex (1, 6, 7), true, ((mkRat (454187) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [21, 22, 433], ⟨areaIndex (1, 7, 8), true, ((mkRat (72807) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [418, 31, 382], ⟨areaIndex (3, 4, 7), true, ((mkRat (70221) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [398, 439, 423], ⟨areaIndex (4, 6, 7), true, ((mkRat (585877) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [406, 440, 36, 35, 39], ⟨areaIndex (0, 1, 2), true, ((mkRat (241539) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [443, 449, 444, 394, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (564727) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 6, 8⟩), [444, 434, 13, 449, 47], ⟨areaIndex (1, 4, 6), true, ((mkRat (70203) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [30, 442, 32, 5, 432], ⟨areaIndex (0, 4, 9), true, ((mkRat (431103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [30, 449, 32, 455, 432], ⟨areaIndex (1, 4, 9), true, ((mkRat (126853) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 4, 8⟩), [428, 425, 456, 10, 420], ⟨areaIndex (0, 1, 6), false, ((mkRat (273787) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 8⟩), [393, 15, 421, 13, 428], ⟨areaIndex (2, 3, 6), true, ((mkRat (129053) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 4, 8⟩), [26, 434, 420, 13, 446], ⟨areaIndex (1, 4, 6), true, ((mkRat (141589) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 7⟩), [418, 451, 31, 449, 430], ⟨areaIndex (4, 7, 8), true, ((mkRat (34407) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 7, 9⟩), [462, 22, 32, 451, 51], ⟨areaIndex (7, 8, 9), true, ((mkRat (21127) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 400, 32, 166, 114], ⟨areaIndex (3, 8, 9), true, ((mkRat (37547) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 8), [420, 454, 10, 444, 442, 13, 47], ⟨areaIndex (0, 4, 6), true, ((mkRat (359379) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [5, 13, 406, 15, 36, 389, 404], ⟨areaIndex (0, 1, 6), true, ((mkRat (92857) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 8), [409, 13, 407, 15, 36, 428, 459], ⟨areaIndex (2, 3, 8), true, ((mkRat (82297) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [39, 447, 30, 466, 457, 15, 166], ⟨areaIndex (1, 4, 6), false, ((mkRat (172563) 500000))⟩⟩,
    ⟨.relation (.six 1 6 2 3 4 8), [418, 13, 417, 15, 467, 461, 428], ⟨areaIndex (2, 3, 4), true, ((mkRat (25671) 62500))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [440, 26, 5, 13, 35, 422, 48], ⟨areaIndex (0, 2, 6), true, ((mkRat (81527) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [452, 470, 441, 460, 408, 26, 39], ⟨areaIndex (2, 6, 7), true, ((mkRat (294141) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [418, 470, 442, 460, 409, 26, 39], ⟨areaIndex (2, 6, 8), true, ((mkRat (99909) 500000))⟩⟩,
    ⟨.relation (.six 3 8 1 2 4 7), [444, 31, 414, 467, 413, 418, 54], ⟨areaIndex (1, 3, 8), true, ((mkRat (452483) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 2 4 6 7), [26, 31, 453, 467, 471, 418, 54], ⟨areaIndex (3, 6, 8), true, ((mkRat (60293) 250000))⟩⟩,
    ⟨.relation (.six 4 6 1 2 3 8), [443, 420, 467, 461, 473, 26, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (184467) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 8), [443, 32, 467, 458, 445, 30, 430], ⟨areaIndex (2, 4, 9), true, ((mkRat (122129) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [448, 32, 31, 458, 451, 30, 430], ⟨areaIndex (4, 7, 9), true, ((mkRat (253101) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [39, 428, 455, 10, 1, 474, 420], ⟨areaIndex (0, 1, 3), false, ((mkRat (532763) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [440, 32, 5, 22, 1, 464, 48], ⟨areaIndex (0, 8, 9), true, ((mkRat (108983) 500000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 3 4), [443, 32, 469, 22, 444, 464, 48], ⟨areaIndex (2, 8, 9), true, ((mkRat (10449) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [469, 36, 39], ⟨areaIndex (0, 2, 4), false, ((mkRat (28369) 40000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [36, 406, 39], ⟨areaIndex (2, 3, 4), false, ((mkRat (514689) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 6)), [460, 36, 470], ⟨areaIndex (0, 3, 6), true, ((mkRat (154717) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 8)), [36, 407, 429], ⟨areaIndex (2, 3, 8), false, ((mkRat (254329) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [472, 470, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (7123) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [452, 5, 42], ⟨areaIndex (0, 3, 7), true, ((mkRat (807429) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [418, 5, 43], ⟨areaIndex (0, 3, 8), true, ((mkRat (246953) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [32, 457, 479], ⟨areaIndex (0, 4, 8), true, ((mkRat (742069) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [460, 13, 15], ⟨areaIndex (1, 2, 3), true, ((mkRat (315053) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 8)), [489, 47, 473], ⟨areaIndex (2, 3, 8), true, ((mkRat (166521) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [26, 13, 461], ⟨areaIndex (1, 2, 4), true, ((mkRat (234589) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [471, 13, 450], ⟨areaIndex (1, 2, 7), true, ((mkRat (52583) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [452, 455, 49], ⟨areaIndex (1, 4, 7), true, ((mkRat (75949) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [32, 458, 22], ⟨areaIndex (1, 4, 8), true, ((mkRat (219853) 500000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [21, 22, 463], ⟨areaIndex (1, 7, 8), true, ((mkRat (58327) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [476, 480, 32], ⟨areaIndex (2, 4, 8), true, ((mkRat (273119) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 464, 32], ⟨areaIndex (3, 4, 8), true, ((mkRat (84047) 250000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 464, 463], ⟨areaIndex (3, 7, 9), true, ((mkRat (348823) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [478, 15, 483, 466, 488, 494, 497], ⟨areaIndex (4, 6, 8), true, ((mkRat (437101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [481, 26, 465, 470, 487, 490, 497], ⟨areaIndex (3, 6, 8), true, ((mkRat (248457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [429, 500, 10, 483, 5, 488], ⟨areaIndex (0, 4, 6), true, ((mkRat (90359) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 2, 3, true⟩, [429, 500, 10, 483, 36, 484], ⟨areaIndex (2, 3, 6), false, ((mkRat (161029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [429, 500, 10, 483, 11, 498, 463], ⟨areaIndex (6, 7, 9), true, ((mkRat (5543) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 4, false⟩, [45, 26, 461, 13, 1, 481], ⟨areaIndex (0, 4, 6), false, ((mkRat (224737) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 1, 4, true⟩, [47, 472, 434, 13, 491, 494], ⟨areaIndex (1, 4, 6), true, ((mkRat (283543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 2, 3, false⟩, [47, 472, 434, 13, 489, 490], ⟨areaIndex (2, 3, 6), true, ((mkRat (8157) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 4, 8, false⟩, [47, 472, 434, 13, 51, 431], ⟨areaIndex (4, 6, 8), false, ((mkRat (475051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 1, 8, false⟩, [115, 436, 435, 13, 47, 22], ⟨areaIndex (1, 6, 8), false, ((mkRat (153099) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 1, 3, true⟩, [49, 31, 495, 473, 49], ⟨areaIndex (1, 3, 8), false, ((mkRat (502557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 2, 4, false⟩, [49, 31, 495, 473, 491, 482, 54], ⟨areaIndex (2, 4, 8), false, ((mkRat (598949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, false⟩, [49, 31, 495, 473, 455, 55], ⟨areaIndex (3, 4, 8), false, ((mkRat (365717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 2, 4, false⟩, [51, 32, 22, 458, 491, 510], ⟨areaIndex (2, 4, 9), false, ((mkRat (288081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 7, 8, true⟩, [51, 32, 22, 458, 495, 462], ⟨areaIndex (7, 8, 9), true, ((mkRat (105711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 6, false⟩, [55, 462, 31, 497, 15, 505, 450], ⟨areaIndex (1, 6, 8), true, ((mkRat (139249) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [511, 32, 464, 30, 5, 488], ⟨areaIndex (0, 4, 9), true, ((mkRat (108269) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [511, 32, 464, 30, 455, 494], ⟨areaIndex (1, 4, 9), true, ((mkRat (127711) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 6, false⟩, [511, 32, 464, 30, 475, 499], ⟨areaIndex (4, 6, 9), true, ((mkRat (20497) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [15, 483, 466], ⟨areaIndex (0, 1, 3), true, ((mkRat (433431) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [26, 470, 501], ⟨areaIndex (0, 2, 4), true, ((mkRat (61749) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [500, 483, 10], ⟨areaIndex (0, 3, 8), true, ((mkRat (248087) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [477, 515, 11], ⟨areaIndex (0, 4, 7), true, ((mkRat (779177) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [32, 515, 479], ⟨areaIndex (0, 4, 8), true, ((mkRat (372021) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [506, 13, 15], ⟨areaIndex (1, 2, 3), true, ((mkRat (9891) 31250))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [26, 13, 505], ⟨areaIndex (1, 2, 4), true, ((mkRat (469543) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [472, 13, 514], ⟨areaIndex (1, 2, 8), true, ((mkRat (142829) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [47, 13, 514], ⟨areaIndex (2, 6, 8), false, ((mkRat (229517) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 8), [31, 473, 495], ⟨areaIndex (1, 3, 7), true, ((mkRat (418559) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [32, 516, 22], ⟨areaIndex (1, 4, 8), true, ((mkRat (220711) 500000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [21, 22, 513], ⟨areaIndex (1, 7, 8), true, ((mkRat (291711) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [497, 31, 462], ⟨areaIndex (3, 4, 7), true, ((mkRat (176111) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [477, 517, 503], ⟨areaIndex (4, 6, 7), true, ((mkRat (298323) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [519, 518, 36, 35, 39], ⟨areaIndex (0, 1, 2), true, ((mkRat (25419) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [523, 528, 524, 473, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (36623) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 6, 8⟩), [524, 514, 13, 528, 47], ⟨areaIndex (1, 4, 6), true, ((mkRat (285881) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 7⟩), [54, 39, 530, 519, 521], ⟨areaIndex (2, 3, 4), false, ((mkRat (10159) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [30, 522, 32, 5, 511], ⟨areaIndex (0, 4, 9), true, ((mkRat (216789) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [30, 528, 32, 533, 511], ⟨areaIndex (1, 4, 9), true, ((mkRat (13063) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 4, 8⟩), [508, 504, 534, 10, 499], ⟨areaIndex (0, 1, 6), false, ((mkRat (6351) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 8⟩), [472, 15, 500, 13, 508], ⟨areaIndex (2, 3, 6), true, ((mkRat (17019) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 4, 8⟩), [26, 514, 499, 13, 526], ⟨areaIndex (1, 4, 6), true, ((mkRat (289959) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 7⟩), [497, 529, 31, 528, 509], ⟨areaIndex (4, 7, 8), true, ((mkRat (69207) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 7, 9⟩), [541, 22, 32, 529, 51], ⟨areaIndex (7, 8, 9), true, ((mkRat (53009) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 479, 32, 166, 114], ⟨areaIndex (3, 8, 9), true, ((mkRat (150283) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 8), [39, 47, 497, 532, 520, 524, 522], ⟨areaIndex (1, 2, 3), false, ((mkRat (365719) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 8), [499, 532, 10, 524, 522, 13, 47], ⟨areaIndex (0, 4, 6), true, ((mkRat (372653) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [5, 13, 519, 15, 36, 468, 535], ⟨areaIndex (0, 1, 6), true, ((mkRat (195651) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 8), [520, 13, 485, 15, 36, 508, 538], ⟨areaIndex (2, 3, 8), true, ((mkRat (182931) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [497, 546, 522, 15, 520, 540, 39], ⟨areaIndex (1, 6, 8), true, ((mkRat (283787) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [30, 546, 536, 15, 166, 540, 39], ⟨areaIndex (1, 6, 9), true, ((mkRat (227101) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 2 3 4 8), [497, 13, 496, 15, 547, 540, 508], ⟨areaIndex (2, 3, 4), true, ((mkRat (110311) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [518, 26, 5, 13, 35, 502, 48], ⟨areaIndex (0, 2, 6), true, ((mkRat (166243) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [530, 551, 521, 539, 486, 26, 39], ⟨areaIndex (2, 6, 7), true, ((mkRat (303577) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [497, 551, 522, 539, 520, 26, 39], ⟨areaIndex (2, 6, 8), true, ((mkRat (103471) 500000))⟩⟩,
    ⟨.relation (.six 3 8 1 2 4 7), [524, 31, 493, 547, 492, 497, 54], ⟨areaIndex (1, 3, 8), true, ((mkRat (234167) 500000))⟩⟩,
    ⟨.relation (.six 3 8 2 4 6 7), [26, 31, 531, 547, 552, 497, 54], ⟨areaIndex (3, 6, 8), true, ((mkRat (10401) 40000))⟩⟩,
    ⟨.relation (.six 4 6 1 2 3 8), [523, 499, 547, 540, 554, 26, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (195457) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 8), [509, 512, 523, 32, 525, 30, 537], ⟨areaIndex (2, 3, 8), false, ((mkRat (7441) 31250))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 8), [523, 32, 547, 537, 525, 30, 509], ⟨areaIndex (2, 4, 9), true, ((mkRat (129697) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [527, 32, 31, 537, 529, 30, 509], ⟨areaIndex (4, 7, 9), true, ((mkRat (257241) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [39, 508, 533, 10, 1, 555, 499], ⟨areaIndex (0, 1, 3), false, ((mkRat (254157) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [518, 32, 5, 22, 1, 543, 48], ⟨areaIndex (0, 8, 9), true, ((mkRat (27457) 125000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 3 4), [523, 32, 550, 22, 524, 543, 48], ⟨areaIndex (2, 8, 9), true, ((mkRat (6739) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 3)), [523, 36, 560], ⟨areaIndex (0, 1, 2), false, ((mkRat (41149) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [550, 36, 39], ⟨areaIndex (0, 2, 4), false, ((mkRat (678717) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 6)), [539, 36, 551], ⟨areaIndex (0, 3, 6), true, ((mkRat (33001) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [26, 564, 551], ⟨areaIndex (0, 4, 6), false, ((mkRat (209737) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [553, 551, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (93237) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [555, 565, 10], ⟨areaIndex (0, 3, 8), true, ((mkRat (51803) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [507, 566, 10], ⟨areaIndex (0, 4, 8), false, ((mkRat (32061) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [32, 536, 561], ⟨areaIndex (0, 4, 8), true, ((mkRat (373117) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [539, 13, 15], ⟨areaIndex (1, 2, 3), true, ((mkRat (40269) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 8)), [571, 47, 554], ⟨areaIndex (2, 3, 8), true, ((mkRat (189471) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [26, 13, 540], ⟨areaIndex (1, 2, 4), true, ((mkRat (475959) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 9)), [558, 115, 66], ⟨areaIndex (1, 2, 4), false, ((mkRat (531111) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [32, 537, 22], ⟨areaIndex (1, 4, 8), true, ((mkRat (22363) 50000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [21, 549, 503], ⟨areaIndex (1, 6, 7), true, ((mkRat (114669) 250000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [21, 22, 542], ⟨areaIndex (1, 7, 8), true, ((mkRat (146009) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [550, 54, 530], ⟨areaIndex (2, 3, 7), true, ((mkRat (300183) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 8)), [557, 510, 497], ⟨areaIndex (2, 3, 4), false, ((mkRat (500873) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [558, 562, 32], ⟨areaIndex (2, 4, 8), true, ((mkRat (284021) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 543, 32], ⟨areaIndex (3, 4, 8), true, ((mkRat (336283) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 543, 542], ⟨areaIndex (3, 7, 9), true, ((mkRat (349301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [560, 15, 565, 546, 570, 575, 581], ⟨areaIndex (4, 6, 8), true, ((mkRat (447311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [564, 26, 545, 551, 568, 572, 581], ⟨areaIndex (3, 6, 8), true, ((mkRat (5409) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [569, 32, 561, 536, 568, 581], ⟨areaIndex (3, 8, 9), true, ((mkRat (152263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 8, 9, false⟩, [544, 539, 15, 13, 22, 562, 585], ⟨areaIndex (6, 8, 9), true, ((mkRat (69629) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 4, 7, false⟩, [574, 26, 540, 13, 50, 54], ⟨areaIndex (4, 6, 7), false, ((mkRat (319207) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 1, 4, true⟩, [47, 553, 548, 13, 573, 575], ⟨areaIndex (1, 4, 6), true, ((mkRat (146973) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 2, 3, false⟩, [47, 553, 548, 13, 571, 572], ⟨areaIndex (2, 3, 6), true, ((mkRat (70121) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 3, 4, true⟩, [47, 553, 548, 13, 48, 579, 581], ⟨areaIndex (3, 4, 6), false, ((mkRat (85693) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 1, 3, true⟩, [49, 31, 577, 554, 49], ⟨areaIndex (1, 3, 8), false, ((mkRat (251087) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 2, 3, false⟩, [49, 31, 577, 554, 571, 578], ⟨areaIndex (2, 3, 8), true, ((mkRat (192231) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 2, 4, false⟩, [49, 31, 577, 554, 573, 579, 54], ⟨areaIndex (2, 4, 8), false, ((mkRat (148387) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, false⟩, [49, 31, 577, 554, 533, 55], ⟨areaIndex (3, 4, 8), false, ((mkRat (363167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 6, true⟩, [49, 31, 577, 554, 588, 590, 587], ⟨areaIndex (4, 6, 8), false, ((mkRat (18863) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 1, 3, true⟩, [593, 32, 562, 558, 571, 48, 591], ⟨areaIndex (1, 3, 9), false, ((mkRat (27169) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 1, 4, true⟩, [593, 32, 562, 558, 573, 575], ⟨areaIndex (1, 4, 9), true, ((mkRat (135019) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 8, false⟩, [593, 32, 562, 558, 592, 581], ⟨areaIndex (3, 8, 9), true, ((mkRat (76149) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [55, 559, 582, 30, 15, 588, 576], ⟨areaIndex (1, 6, 9), true, ((mkRat (57977) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [55, 559, 582, 30, 589, 26, 552], ⟨areaIndex (2, 6, 9), true, ((mkRat (135307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [594, 32, 598, 30, 5, 570], ⟨areaIndex (0, 4, 9), true, ((mkRat (6831) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 6, false⟩, [594, 32, 598, 30, 556, 583], ⟨areaIndex (4, 6, 9), true, ((mkRat (214653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 3, 8, false⟩, [595, 586, 32, 602, 581, 584], ⟨areaIndex (3, 8, 9), true, ((mkRat (152641) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [559, 601, 11], ⟨areaIndex (0, 4, 7), true, ((mkRat (31497) 40000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [589, 13, 15], ⟨areaIndex (1, 2, 3), true, ((mkRat (163121) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [26, 13, 588], ⟨areaIndex (1, 2, 4), true, ((mkRat (239973) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [600, 13, 599], ⟨areaIndex (1, 2, 9), true, ((mkRat (92043) 200000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [32, 597, 22], ⟨areaIndex (1, 4, 8), true, ((mkRat (228019) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [581, 31, 541], ⟨areaIndex (3, 4, 7), true, ((mkRat (706111) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 603, 32], ⟨areaIndex (3, 4, 8), true, ((mkRat (338641) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [605, 608, 606, 554, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (310769) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 8, 9⟩), [47, 596, 605, 22, 607], ⟨areaIndex (1, 3, 8), false, ((mkRat (501773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 3, 8⟩), [605, 567, 47, 36, 563], ⟨areaIndex (2, 3, 8), true, ((mkRat (52793) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 3, 8⟩), [605, 567, 47, 36, 557], ⟨areaIndex (0, 1, 2), true, ((mkRat (291947) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 8⟩), [580, 614, 606, 567, 47], ⟨areaIndex (0, 2, 4), true, ((mkRat (324103) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 8⟩), [613, 611, 610, 605, 612], ⟨areaIndex (2, 3, 4), true, ((mkRat (60219) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 7⟩), [616, 604, 609, 615, 39], ⟨areaIndex (2, 4, 7), true, ((mkRat (106487) 125000))⟩⟩]⟩, .interval 617 54⟩

def mmmm_node_rpppmmmppStage0Input : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205047) 1000000), (mkRat (834421) 1000000)), ((mkRat (1778) 15625), (mkRat (582673) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (825791) 1000000)), ((mkRat (191877) 500000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821177) 1000000))]

def mmmm_node_rpppmmmppStage0Facts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))))))))

def mmmm_node_rpppmmmppStage0SignData1 : List SignStep := (mmmm_node_rpppmmmppStage0.signs.drop 0).take 8
def mmmm_node_rpppmmmppStage0Facts1 : List SFact := mmmm_node_rpppmmmppStage0SignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmppStage0Facts0
theorem mmmm_node_rpppmmmppStage0Signs1_checked :
    replaySigns .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts0 mmmm_node_rpppmmmppStage0SignData1 = some mmmm_node_rpppmmmppStage0Facts1 := by
  decide +kernel

def mmmm_node_rpppmmmppStage0SignData2 : List SignStep := (mmmm_node_rpppmmmppStage0.signs.drop 8).take 8
def mmmm_node_rpppmmmppStage0Facts2 : List SFact := mmmm_node_rpppmmmppStage0SignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmppStage0Facts1
theorem mmmm_node_rpppmmmppStage0Signs2_checked :
    replaySigns .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts1 mmmm_node_rpppmmmppStage0SignData2 = some mmmm_node_rpppmmmppStage0Facts2 := by
  decide +kernel

def mmmm_node_rpppmmmppStage0SignData3 : List SignStep := (mmmm_node_rpppmmmppStage0.signs.drop 16).take 8
def mmmm_node_rpppmmmppStage0Facts3 : List SFact := mmmm_node_rpppmmmppStage0SignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmppStage0Facts2
theorem mmmm_node_rpppmmmppStage0Signs3_checked :
    replaySigns .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts2 mmmm_node_rpppmmmppStage0SignData3 = some mmmm_node_rpppmmmppStage0Facts3 := by
  decide +kernel

def mmmm_node_rpppmmmppStage0SignData4 : List SignStep := (mmmm_node_rpppmmmppStage0.signs.drop 24).take 5
def mmmm_node_rpppmmmppStage0Facts4 : List SFact := mmmm_node_rpppmmmppStage0SignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmppStage0Facts3
theorem mmmm_node_rpppmmmppStage0Signs4_checked :
    replaySigns .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts3 mmmm_node_rpppmmmppStage0SignData4 = some mmmm_node_rpppmmmppStage0Facts4 := by
  decide +kernel

theorem mmmm_node_rpppmmmppStage0Signs_checked :
    replaySigns .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts0 mmmm_node_rpppmmmppStage0.signs = some mmmm_node_rpppmmmppStage0Facts4 := by
  change replaySigns .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts0 (mmmm_node_rpppmmmppStage0SignData1 ++ (mmmm_node_rpppmmmppStage0SignData2 ++ (mmmm_node_rpppmmmppStage0SignData3 ++ (mmmm_node_rpppmmmppStage0SignData4)))) = some mmmm_node_rpppmmmppStage0Facts4
  simp only [replaySigns_append, mmmm_node_rpppmmmppStage0Signs1_checked, mmmm_node_rpppmmmppStage0Signs2_checked, mmmm_node_rpppmmmppStage0Signs3_checked, mmmm_node_rpppmmmppStage0Signs4_checked, Option.bind_some]

theorem mmmm_node_rpppmmmppStage0Seeds0_checked :
    (listSlice mmmm_node_rpppmmmppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppStage0Seeds1_checked :
    (listSlice mmmm_node_rpppmmmppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppStage0Seeds2_checked :
    (listSlice mmmm_node_rpppmmmppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppStage0Seeds3_checked :
    (listSlice mmmm_node_rpppmmmppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppStage0Seeds4_checked :
    (listSlice mmmm_node_rpppmmmppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppStage0Seeds5_checked :
    (listSlice mmmm_node_rpppmmmppStage0.area.seeds (40,5)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppStage0Seeds_checked : mmmm_node_rpppmmmppStage0.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmmppStage0Seeds0_checked, mmmm_node_rpppmmmppStage0Seeds1_checked, mmmm_node_rpppmmmppStage0Seeds2_checked, mmmm_node_rpppmmmppStage0Seeds3_checked, mmmm_node_rpppmmmppStage0Seeds4_checked, mmmm_node_rpppmmmppStage0Seeds5_checked]

def mmmm_node_rpppmmmppStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (408507) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (23704284493) 25000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (211174536261) 500000000000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (279) 1000))⟩,
    ⟨178, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (65224017) 312500000))⟩,
    ⟨23, false, ((mkRat (10435923017) 50000000000))⟩,
    ⟨24, false, ((mkRat (916799) 1000000))⟩,
    ⟨34, false, ((mkRat (197942228729) 200000000000))⟩,
    ⟨37, false, ((mkRat (7290949063) 8000000000))⟩,
    ⟨39, false, ((mkRat (78225091301) 100000000000))⟩,
    ⟨47, false, ((mkRat (36454815217) 40000000000))⟩,
    ⟨48, false, ((mkRat (420883652239) 500000000000))⟩,
    ⟨124, false, ((mkRat (635280077513) 1000000000000))⟩,
    ⟨127, false, ((mkRat (155168387) 156250000))⟩,
    ⟨134, false, ((mkRat (10334381209) 15625000000))⟩,
    ⟨137, false, ((mkRat (179713) 200000))⟩,
    ⟨148, false, ((mkRat (516975235481) 1000000000000))⟩,
    ⟨347, false, ((mkRat (161484171271) 200000000000))⟩,
    ⟨348, false, ((mkRat (139471128653) 250000000000))⟩,
    ⟨38, false, ((mkRat (725369) 1000000))⟩,
    ⟨46, true, ((mkRat (35143) 200000))⟩,
    ⟨134, true, ((mkRat (221103) 1000000))⟩,
    ⟨138, true, ((mkRat (10611) 40000))⟩,
    ⟨134, true, ((mkRat (345091) 1000000))⟩,
    ⟨149, true, ((mkRat (26009) 250000))⟩,
    ⟨389, true, ((mkRat (108779) 1000000))⟩,
    ⟨89, true, ((mkRat (206059) 1000000))⟩,
    ⟨13, false, ((mkRat (853337) 1000000))⟩,
    ⟨37, true, ((mkRat (1827) 2500))⟩,
    ⟨38, true, ((mkRat (96351) 250000))⟩,
    ⟨49, true, ((mkRat (6473) 25000))⟩,
    ⟨148, true, ((mkRat (72509) 250000))⟩,
    ⟨348, true, ((mkRat (294779) 1000000))⟩,
    ⟨368, true, ((mkRat (143129) 1000000))⟩,
    ⟨146, true, ((mkRat (75291) 500000))⟩,
    ⟨389, true, ((mkRat (5737) 50000))⟩,
    ⟨368, true, ((mkRat (73879) 500000))⟩,
    ⟨38, false, ((mkRat (622387) 1000000))⟩,
    ⟨348, false, ((mkRat (218719) 500000))⟩,
    ⟨39, true, ((mkRat (490797) 1000000))⟩,
    ⟨49, false, ((mkRat (261091) 500000))⟩,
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
    ⟨146, true, ((mkRat (174739) 1000000))⟩,
    ⟨368, true, ((mkRat (38707) 250000))⟩,
    ⟨38, false, ((mkRat (617239) 1000000))⟩,
    ⟨348, false, ((mkRat (43229) 100000))⟩,
    ⟨478, true, ((mkRat (29397) 125000))⟩,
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
    ⟨146, true, ((mkRat (181293) 1000000))⟩,
    ⟨368, true, ((mkRat (157637) 1000000))⟩,
    ⟨38, false, ((mkRat (614489) 1000000))⟩,
    ⟨348, false, ((mkRat (21477) 50000))⟩,
    ⟨478, true, ((mkRat (118963) 500000))⟩,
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
    ⟨146, true, ((mkRat (184227) 1000000))⟩,
    ⟨368, true, ((mkRat (31757) 200000))⟩,
    ⟨38, false, ((mkRat (306663) 500000))⟩,
    ⟨348, false, ((mkRat (53547) 125000))⟩,
    ⟨478, true, ((mkRat (239089) 1000000))⟩,
    ⟨789, true, ((mkRat (233) 2500))⟩,
    ⟨138, true, ((mkRat (321141) 1000000))⟩,
    ⟨149, true, ((mkRat (85621) 500000))⟩,
    ⟨148, true, ((mkRat (178621) 500000))⟩,
    ⟨178, true, ((mkRat (349) 1250))⟩,
    ⟨134, true, ((mkRat (54659) 125000))⟩,
    ⟨149, true, ((mkRat (21561) 125000))⟩,
    ⟨478, true, ((mkRat (239243) 1000000))⟩,
    ⟨789, true, ((mkRat (5829) 62500))⟩,
    ⟨389, true, ((mkRat (32413) 250000))⟩,
    ⟨13, false, ((mkRat (190289) 250000))⟩,
    ⟨147, true, ((mkRat (232707) 1000000))⟩,
    ⟨148, true, ((mkRat (44811) 125000))⟩,
    ⟨178, true, ((mkRat (8727) 31250))⟩,
    ⟨348, true, ((mkRat (78913) 250000))⟩,
    ⟨146, true, ((mkRat (185459) 1000000))⟩,
    ⟨368, true, ((mkRat (9937) 62500))⟩,
    ⟨38, false, ((mkRat (612579) 1000000))⟩,
    ⟨348, false, ((mkRat (21383) 50000))⟩,
    ⟨478, true, ((mkRat (59943) 250000))⟩,
    ⟨789, true, ((mkRat (9337) 100000))⟩,
    ⟨138, true, ((mkRat (321677) 1000000))⟩,
    ⟨149, true, ((mkRat (173047) 1000000))⟩,
    ⟨148, true, ((mkRat (359047) 1000000))⟩,
    ⟨178, true, ((mkRat (27937) 100000))⟩,
    ⟨134, true, ((mkRat (219653) 500000))⟩,
    ⟨149, true, ((mkRat (173611) 1000000))⟩,
    ⟨478, true, ((mkRat (119927) 500000))⟩,
    ⟨789, true, ((mkRat (23351) 250000))⟩,
    ⟨13, false, ((mkRat (379561) 500000))⟩,
    ⟨147, true, ((mkRat (234741) 1000000))⟩,
    ⟨137, true, ((mkRat (694047) 1000000))⟩,
    ⟨148, true, ((mkRat (359611) 1000000))⟩,
    ⟨178, true, ((mkRat (69851) 250000))⟩,
    ⟨146, true, ((mkRat (186051) 1000000))⟩,
    ⟨368, true, ((mkRat (159071) 1000000))⟩,
    ⟨38, false, ((mkRat (612227) 1000000))⟩,
    ⟨348, false, ((mkRat (106831) 250000))⟩,
    ⟨478, true, ((mkRat (24009) 100000))⟩,
    ⟨789, true, ((mkRat (93453) 1000000))⟩,
    ⟨138, true, ((mkRat (321929) 1000000))⟩,
    ⟨149, true, ((mkRat (173871) 1000000))⟩,
    ⟨137, true, ((mkRat (694333) 1000000))⟩,
    ⟨148, true, ((mkRat (359871) 1000000))⟩,
    ⟨178, true, ((mkRat (279453) 1000000))⟩,
    ⟨138, true, ((mkRat (322041) 1000000))⟩,
    ⟨134, true, ((mkRat (220117) 500000))⟩,
    ⟨149, true, ((mkRat (174129) 1000000))⟩,
    ⟨478, true, ((mkRat (3752) 15625))⟩,
    ⟨789, true, ((mkRat (23367) 250000))⟩,
    ⟨13, false, ((mkRat (379097) 500000))⟩,
    ⟨147, true, ((mkRat (235669) 1000000))⟩,
    ⟨137, true, ((mkRat (347247) 500000))⟩,
    ⟨148, true, ((mkRat (360129) 1000000))⟩,
    ⟨178, true, ((mkRat (69867) 250000))⟩,
    ⟨146, true, ((mkRat (46581) 250000))⟩,
    ⟨368, true, ((mkRat (39781) 250000))⟩,
    ⟨38, false, ((mkRat (306033) 500000))⟩,
    ⟨348, false, ((mkRat (42717) 100000))⟩,
    ⟨478, true, ((mkRat (60059) 250000))⟩,
    ⟨789, true, ((mkRat (9349) 100000))⟩,
    ⟨138, true, ((mkRat (322211) 1000000))⟩,
    ⟨149, true, ((mkRat (21781) 125000))⟩,
    ⟨124, true, ((mkRat (93081) 250000))⟩,
    ⟨137, true, ((mkRat (694679) 1000000))⟩,
    ⟨148, true, ((mkRat (45031) 125000))⟩,
    ⟨178, true, ((mkRat (27949) 100000))⟩,
    ⟨138, true, ((mkRat (322283) 1000000))⟩,
    ⟨134, true, ((mkRat (440659) 1000000))⟩,
    ⟨149, true, ((mkRat (87183) 500000))⟩,
    ⟨478, true, ((mkRat (240253) 1000000))⟩,
    ⟨789, true, ((mkRat (93497) 1000000))⟩,
    ⟨13, false, ((mkRat (757769) 1000000))⟩,
    ⟨48, true, ((mkRat (651757) 1000000))⟩,
    ⟨147, true, ((mkRat (118047) 500000))⟩,
    ⟨137, true, ((mkRat (694773) 1000000))⟩,
    ⟨148, true, ((mkRat (180183) 500000))⟩,
    ⟨178, true, ((mkRat (279497) 1000000))⟩,
    ⟨234, false, ((mkRat (156919) 250000))⟩,
    ⟨46, true, ((mkRat (2431) 10000))⟩,
    ⟨146, true, ((mkRat (186449) 1000000))⟩,
    ⟨368, true, ((mkRat (159159) 1000000))⟩,
    ⟨38, false, ((mkRat (76499) 125000))⟩,
    ⟨348, false, ((mkRat (4271) 10000))⟩,
    ⟨478, true, ((mkRat (120151) 500000))⟩,
    ⟨789, true, ((mkRat (93507) 1000000))⟩,
    ⟨138, true, ((mkRat (322369) 1000000))⟩,
    ⟨39, false, ((mkRat (691957) 1000000))⟩,
    ⟨149, true, ((mkRat (174421) 1000000))⟩,
    ⟨137, true, ((mkRat (347433) 500000))⟩,
    ⟨148, true, ((mkRat (360421) 1000000))⟩,
    ⟨178, true, ((mkRat (279507) 1000000))⟩,
    ⟨16, true, ((mkRat (109079) 1000000))⟩,
    ⟨238, false, ((mkRat (37417) 100000))⟩,
    ⟨138, true, ((mkRat (64481) 200000))⟩,
    ⟨134, true, ((mkRat (220427) 500000))⟩,
    ⟨149, true, ((mkRat (6979) 40000))⟩,
    ⟨478, true, ((mkRat (24031) 100000))⟩,
    ⟨789, true, ((mkRat (93511) 1000000))⟩,
    ⟨267, true, ((mkRat (114243) 500000))⟩,
    ⟨13, false, ((mkRat (378787) 500000))⟩,
    ⟨49, true, ((mkRat (174607) 500000))⟩,
    ⟨147, true, ((mkRat (236289) 1000000))⟩,
    ⟨137, true, ((mkRat (10858) 15625))⟩,
    ⟨148, true, ((mkRat (14419) 40000))⟩,
    ⟨178, true, ((mkRat (279511) 1000000))⟩,
    ⟨379, true, ((mkRat (316163) 1000000))⟩,
    ⟨469, true, ((mkRat (67227) 500000))⟩,
    ⟨146, true, ((mkRat (186507) 1000000))⟩,
    ⟨236, false, ((mkRat (137141) 500000))⟩,
    ⟨679, true, ((mkRat (12699) 100000))⟩,
    ⟨368, true, ((mkRat (159177) 1000000))⟩,
    ⟨38, false, ((mkRat (305979) 500000))⟩,
    ⟨348, false, ((mkRat (106767) 250000))⟩,
    ⟨478, true, ((mkRat (240333) 1000000))⟩,
    ⟨789, true, ((mkRat (23379) 250000))⟩,
    ⟨138, true, ((mkRat (161223) 500000))⟩,
    ⟨268, true, ((mkRat (72983) 500000))⟩,
    ⟨149, true, ((mkRat (349) 2000))⟩,
    ⟨479, true, ((mkRat (25433) 125000))⟩,
    ⟨124, true, ((mkRat (372507) 1000000))⟩,
    ⟨137, true, ((mkRat (694957) 1000000))⟩,
    ⟨148, true, ((mkRat (721) 2000))⟩,
    ⟨178, true, ((mkRat (69879) 250000))⟩,
    ⟨467, true, ((mkRat (116227) 250000))⟩,
    ⟨67, true, ((mkRat (125193) 1000000))⟩,
    ⟨234, true, ((mkRat (261111) 1000000))⟩,
    ⟨138, true, ((mkRat (322463) 1000000))⟩,
    ⟨134, true, ((mkRat (440943) 1000000))⟩,
    ⟨149, true, ((mkRat (6981) 40000))⟩,
    ⟨478, true, ((mkRat (240337) 1000000))⟩,
    ⟨789, true, ((mkRat (93517) 1000000))⟩,
    ⟨26, true, ((mkRat (6513) 62500))⟩,
    ⟨267, true, ((mkRat (228527) 1000000))⟩,
    ⟨13, false, ((mkRat (151497) 200000))⟩,
    ⟨27, true, ((mkRat (57241) 125000))⟩,
    ⟨28, true, ((mkRat (171587) 500000))⟩,
    ⟨48, true, ((mkRat (130373) 200000))⟩,
    ⟨147, true, ((mkRat (118189) 500000))⟩,
    ⟨137, true, ((mkRat (694979) 1000000))⟩,
    ⟨148, true, ((mkRat (14421) 40000))⟩,
    ⟨178, true, ((mkRat (279517) 1000000))⟩,
    ⟨379, true, ((mkRat (316169) 1000000))⟩,
    ⟨46, true, ((mkRat (243159) 1000000))⟩,
    ⟨146, true, ((mkRat (186533) 1000000))⟩,
    ⟨367, true, ((mkRat (134553) 500000))⟩,
    ⟨348, false, ((mkRat (427053) 1000000))⟩,
    ⟨478, true, ((mkRat (240347) 1000000))⟩,
    ⟨268, true, ((mkRat (72991) 500000))⟩,
    ⟨269, true, ((mkRat (10861) 100000))⟩,
    ⟨479, true, ((mkRat (101737) 500000))⟩]
theorem mmmm_node_rpppmmmppStage0Records_eq : mmmm_node_rpppmmmppStage0Records = mmmm_node_rpppmmmppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rpppmmmppStage0Area0_checked :
    mmmm_node_rpppmmmppStage0.area.checkSlice .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts4 mmmm_node_rpppmmmppStage0Records (0,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppStage0Area1_checked :
    mmmm_node_rpppmmmppStage0.area.checkSlice .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts4 mmmm_node_rpppmmmppStage0Records (12,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppStage0Area2_checked :
    mmmm_node_rpppmmmppStage0.area.checkSlice .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts4 mmmm_node_rpppmmmppStage0Records (24,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppStage0Area3_checked :
    mmmm_node_rpppmmmppStage0.area.checkSlice .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts4 mmmm_node_rpppmmmppStage0Records (36,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppStage0Area4_checked :
    mmmm_node_rpppmmmppStage0.area.checkSlice .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts4 mmmm_node_rpppmmmppStage0Records (48,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppStage0Area5_checked :
    mmmm_node_rpppmmmppStage0.area.checkSlice .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts4 mmmm_node_rpppmmmppStage0Records (60,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppStage0Area6_checked :
    mmmm_node_rpppmmmppStage0.area.checkSlice .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts4 mmmm_node_rpppmmmppStage0Records (72,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppStage0Area7_checked :
    mmmm_node_rpppmmmppStage0.area.checkSlice .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts4 mmmm_node_rpppmmmppStage0Records (84,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppStage0Area8_checked :
    mmmm_node_rpppmmmppStage0.area.checkSlice .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts4 mmmm_node_rpppmmmppStage0Records (96,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppStage0Area9_checked :
    mmmm_node_rpppmmmppStage0.area.checkSlice .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts4 mmmm_node_rpppmmmppStage0Records (108,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppStage0Area10_checked :
    mmmm_node_rpppmmmppStage0.area.checkSlice .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts4 mmmm_node_rpppmmmppStage0Records (120,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppStage0Area11_checked :
    mmmm_node_rpppmmmppStage0.area.checkSlice .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts4 mmmm_node_rpppmmmppStage0Records (132,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppStage0Area12_checked :
    mmmm_node_rpppmmmppStage0.area.checkSlice .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts4 mmmm_node_rpppmmmppStage0Records (144,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppStage0Area13_checked :
    mmmm_node_rpppmmmppStage0.area.checkSlice .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts4 mmmm_node_rpppmmmppStage0Records (156,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppStage0Area14_checked :
    mmmm_node_rpppmmmppStage0.area.checkSlice .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts4 mmmm_node_rpppmmmppStage0Records (168,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppStage0Area15_checked :
    mmmm_node_rpppmmmppStage0.area.checkSlice .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts4 mmmm_node_rpppmmmppStage0Records (180,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppStage0Area16_checked :
    mmmm_node_rpppmmmppStage0.area.checkSlice .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts4 mmmm_node_rpppmmmppStage0Records (192,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppStage0Area17_checked :
    mmmm_node_rpppmmmppStage0.area.checkSlice .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts4 mmmm_node_rpppmmmppStage0Records (204,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppStage0Area18_checked :
    mmmm_node_rpppmmmppStage0.area.checkSlice .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts4 mmmm_node_rpppmmmppStage0Records (216,7) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppStage0Area_checked :
    mmmm_node_rpppmmmppStage0.area.check .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rpppmmmppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 7)] mmmm_node_rpppmmmppStage0Records_eq (by decide +kernel) mmmm_node_rpppmmmppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmmppStage0Area0_checked, mmmm_node_rpppmmmppStage0Area1_checked, mmmm_node_rpppmmmppStage0Area2_checked, mmmm_node_rpppmmmppStage0Area3_checked, mmmm_node_rpppmmmppStage0Area4_checked, mmmm_node_rpppmmmppStage0Area5_checked, mmmm_node_rpppmmmppStage0Area6_checked, mmmm_node_rpppmmmppStage0Area7_checked, mmmm_node_rpppmmmppStage0Area8_checked, mmmm_node_rpppmmmppStage0Area9_checked, mmmm_node_rpppmmmppStage0Area10_checked, mmmm_node_rpppmmmppStage0Area11_checked, mmmm_node_rpppmmmppStage0Area12_checked, mmmm_node_rpppmmmppStage0Area13_checked, mmmm_node_rpppmmmppStage0Area14_checked, mmmm_node_rpppmmmppStage0Area15_checked, mmmm_node_rpppmmmppStage0Area16_checked, mmmm_node_rpppmmmppStage0Area17_checked, mmmm_node_rpppmmmppStage0Area18_checked]

theorem mmmm_node_rpppmmmppStage0Factors0_checked :
    (listSlice mmmm_node_rpppmmmppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts4 mmmm_node_rpppmmmppStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppStage0Factors1_checked :
    (listSlice mmmm_node_rpppmmmppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts4 mmmm_node_rpppmmmppStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppStage0Factors2_checked :
    (listSlice mmmm_node_rpppmmmppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts4 mmmm_node_rpppmmmppStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppStage0Factors3_checked :
    (listSlice mmmm_node_rpppmmmppStage0.coordinate.factors (24,7)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts4 mmmm_node_rpppmmmppStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppStage0Factors_checked : mmmm_node_rpppmmmppStage0.coordinate.factors.all (CoordinateFactor.check .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts4 mmmm_node_rpppmmmppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmmppStage0Factors0_checked, mmmm_node_rpppmmmppStage0Factors1_checked, mmmm_node_rpppmmmppStage0Factors2_checked, mmmm_node_rpppmmmppStage0Factors3_checked]

def mmmm_node_rpppmmmppStage0CutData1 : List Cut := (mmmm_node_rpppmmmppStage0.coordinate.updates.drop 0).take 5
def mmmm_node_rpppmmmppStage0CutBox1 : Box := [((mkRat (408507) 1000000), (mkRat (151497) 200000)), ((mkRat (94509) 200000), (mkRat (903101) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (61387) 500000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205047) 1000000), (mkRat (834421) 1000000)), ((mkRat (1778) 15625), (mkRat (582673) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (825791) 1000000)), ((mkRat (191877) 500000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821177) 1000000))]
theorem mmmm_node_rpppmmmppStage0Cut1_checked : fastRefineBox (mmmm_node_rpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0CutData1 = some mmmm_node_rpppmmmppStage0CutBox1 := by
  decide +kernel

def mmmm_node_rpppmmmppStage0CutData2 : List Cut := (mmmm_node_rpppmmmppStage0.coordinate.updates.drop 5).take 5
def mmmm_node_rpppmmmppStage0CutBox2 : Box := [((mkRat (408507) 1000000), (mkRat (173487) 250000)), ((mkRat (94509) 200000), (mkRat (903101) 1000000)), ((mkRat (20287) 200000), (mkRat (20887) 100000)), ((mkRat (61387) 500000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205047) 1000000), (mkRat (834421) 1000000)), ((mkRat (115389) 1000000), (mkRat (582673) 1000000)), ((mkRat (223779) 250000), 1), ((mkRat (178513) 200000), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (825791) 1000000)), ((mkRat (191877) 500000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821177) 1000000))]
theorem mmmm_node_rpppmmmppStage0Cut2_checked : fastRefineBox (mmmm_node_rpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmppStage0CutBox1 mmmm_node_rpppmmmppStage0CutData2 = some mmmm_node_rpppmmmppStage0CutBox2 := by
  decide +kernel

def mmmm_node_rpppmmmppStage0CutData3 : List Cut := (mmmm_node_rpppmmmppStage0.coordinate.updates.drop 10).take 5
def mmmm_node_rpppmmmppStage0CutBox3 : Box := [((mkRat (408507) 1000000), (mkRat (173487) 250000)), ((mkRat (94509) 200000), (mkRat (903101) 1000000)), ((mkRat (20287) 200000), (mkRat (20887) 100000)), ((mkRat (61387) 500000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205047) 1000000), (mkRat (175129) 250000)), ((mkRat (115389) 1000000), (mkRat (18801) 40000)), ((mkRat (223779) 250000), 1), ((mkRat (178513) 200000), 1), ((mkRat (23173) 31250), (mkRat (112063) 125000)), ((mkRat (283639) 500000), (mkRat (145203) 200000)), ((mkRat (191877) 500000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821177) 1000000))]
theorem mmmm_node_rpppmmmppStage0Cut3_checked : fastRefineBox (mmmm_node_rpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmppStage0CutBox2 mmmm_node_rpppmmmppStage0CutData3 = some mmmm_node_rpppmmmppStage0CutBox3 := by
  decide +kernel

def mmmm_node_rpppmmmppStage0CutData4 : List Cut := (mmmm_node_rpppmmmppStage0.coordinate.updates.drop 15).take 5
def mmmm_node_rpppmmmppStage0CutBox4 : Box := [((mkRat (408507) 1000000), (mkRat (608263) 1000000)), ((mkRat (472681) 1000000), (mkRat (903101) 1000000)), ((mkRat (20287) 200000), (mkRat (20887) 100000)), ((mkRat (61387) 500000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205047) 1000000), (mkRat (175129) 250000)), ((mkRat (115389) 1000000), (mkRat (18801) 40000)), ((mkRat (223779) 250000), 1), ((mkRat (178513) 200000), 1), ((mkRat (23173) 31250), (mkRat (112063) 125000)), ((mkRat (283639) 500000), (mkRat (145203) 200000)), ((mkRat (90543) 200000), (mkRat (648141) 1000000)), ((mkRat (134909) 250000), (mkRat (768049) 1000000))]
theorem mmmm_node_rpppmmmppStage0Cut4_checked : fastRefineBox (mmmm_node_rpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmppStage0CutBox3 mmmm_node_rpppmmmppStage0CutData4 = some mmmm_node_rpppmmmppStage0CutBox4 := by
  decide +kernel

def mmmm_node_rpppmmmppStage0CutData5 : List Cut := (mmmm_node_rpppmmmppStage0.coordinate.updates.drop 20).take 5
def mmmm_node_rpppmmmppStage0CutBox5 : Box := [((mkRat (408507) 1000000), (mkRat (608263) 1000000)), ((mkRat (472681) 1000000), (mkRat (903101) 1000000)), ((mkRat (20287) 200000), (mkRat (20887) 100000)), ((mkRat (61387) 500000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (3843) 15625), (mkRat (175129) 250000)), ((mkRat (115389) 1000000), (mkRat (52129) 125000)), ((mkRat (223779) 250000), 1), ((mkRat (178513) 200000), 1), ((mkRat (23173) 31250), (mkRat (112063) 125000)), ((mkRat (283639) 500000), (mkRat (145203) 200000)), ((mkRat (90543) 200000), (mkRat (648141) 1000000)), ((mkRat (592419) 1000000), (mkRat (768049) 1000000))]
theorem mmmm_node_rpppmmmppStage0Cut5_checked : fastRefineBox (mmmm_node_rpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmppStage0CutBox4 mmmm_node_rpppmmmppStage0CutData5 = some mmmm_node_rpppmmmppStage0CutBox5 := by
  decide +kernel

def mmmm_node_rpppmmmppStage0CutData6 : List Cut := (mmmm_node_rpppmmmppStage0.coordinate.updates.drop 25).take 5
def mmmm_node_rpppmmmppStage0CutBox6 : Box := [((mkRat (408507) 1000000), (mkRat (608263) 1000000)), ((mkRat (472681) 1000000), (mkRat (903101) 1000000)), ((mkRat (51489) 500000), (mkRat (20887) 100000)), ((mkRat (61387) 500000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (257639) 1000000), (mkRat (172497) 250000)), ((mkRat (29487) 250000), (mkRat (52129) 125000)), ((mkRat (223779) 250000), 1), ((mkRat (178513) 200000), 1), ((mkRat (23173) 31250), (mkRat (112063) 125000)), ((mkRat (283639) 500000), (mkRat (688649) 1000000)), ((mkRat (90543) 200000), (mkRat (648141) 1000000)), ((mkRat (592419) 1000000), (mkRat (768049) 1000000))]
theorem mmmm_node_rpppmmmppStage0Cut6_checked : fastRefineBox (mmmm_node_rpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmppStage0CutBox5 mmmm_node_rpppmmmppStage0CutData6 = some mmmm_node_rpppmmmppStage0CutBox6 := by
  decide +kernel

def mmmm_node_rpppmmmppStage0CutData7 : List Cut := (mmmm_node_rpppmmmppStage0.coordinate.updates.drop 30).take 5
def mmmm_node_rpppmmmppStage0CutBox7 : Box := [((mkRat (408507) 1000000), (mkRat (608263) 1000000)), ((mkRat (472681) 1000000), (mkRat (824409) 1000000)), ((mkRat (51489) 500000), (mkRat (180741) 1000000)), ((mkRat (76447) 500000), (mkRat (226329) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (257639) 1000000), (mkRat (172497) 250000)), ((mkRat (29487) 250000), (mkRat (52129) 125000)), ((mkRat (223779) 250000), 1), ((mkRat (178513) 200000), 1), ((mkRat (23173) 31250), (mkRat (112063) 125000)), ((mkRat (283639) 500000), (mkRat (688649) 1000000)), ((mkRat (90543) 200000), (mkRat (648141) 1000000)), ((mkRat (592419) 1000000), (mkRat (768049) 1000000))]
theorem mmmm_node_rpppmmmppStage0Cut7_checked : fastRefineBox (mmmm_node_rpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmppStage0CutBox6 mmmm_node_rpppmmmppStage0CutData7 = some mmmm_node_rpppmmmppStage0CutBox7 := by
  decide +kernel

def mmmm_node_rpppmmmppStage0CutData8 : List Cut := (mmmm_node_rpppmmmppStage0.coordinate.updates.drop 35).take 5
def mmmm_node_rpppmmmppStage0CutBox8 : Box := [((mkRat (408507) 1000000), (mkRat (608263) 1000000)), ((mkRat (472681) 1000000), (mkRat (824409) 1000000)), ((mkRat (51489) 500000), (mkRat (180741) 1000000)), ((mkRat (76447) 500000), (mkRat (226329) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (257639) 1000000), (mkRat (172497) 250000)), ((mkRat (126403) 1000000), (mkRat (52129) 125000)), ((mkRat (185313) 200000), 1), ((mkRat (922237) 1000000), 1), ((mkRat (99851) 125000), (mkRat (224081) 250000)), ((mkRat (283639) 500000), (mkRat (688649) 1000000)), ((mkRat (90543) 200000), (mkRat (648141) 1000000)), ((mkRat (592419) 1000000), (mkRat (768049) 1000000))]
theorem mmmm_node_rpppmmmppStage0Cut8_checked : fastRefineBox (mmmm_node_rpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmppStage0CutBox7 mmmm_node_rpppmmmppStage0CutData8 = some mmmm_node_rpppmmmppStage0CutBox8 := by
  decide +kernel

def mmmm_node_rpppmmmppStage0CutData9 : List Cut := (mmmm_node_rpppmmmppStage0.coordinate.updates.drop 40).take 5
def mmmm_node_rpppmmmppStage0CutBox9 : Box := [((mkRat (408507) 1000000), (mkRat (601959) 1000000)), ((mkRat (498329) 1000000), (mkRat (824409) 1000000)), ((mkRat (51489) 500000), (mkRat (180741) 1000000)), ((mkRat (76447) 500000), (mkRat (226329) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (257639) 1000000), (mkRat (172497) 250000)), ((mkRat (126403) 1000000), (mkRat (52129) 125000)), ((mkRat (185313) 200000), 1), ((mkRat (922237) 1000000), 1), ((mkRat (99851) 125000), (mkRat (224081) 250000)), ((mkRat (585387) 1000000), (mkRat (688649) 1000000)), ((mkRat (90543) 200000), (mkRat (129507) 200000)), ((mkRat (592419) 1000000), (mkRat (379901) 500000))]
theorem mmmm_node_rpppmmmppStage0Cut9_checked : fastRefineBox (mmmm_node_rpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmppStage0CutBox8 mmmm_node_rpppmmmppStage0CutData9 = some mmmm_node_rpppmmmppStage0CutBox9 := by
  decide +kernel

def mmmm_node_rpppmmmppStage0CutData10 : List Cut := (mmmm_node_rpppmmmppStage0.coordinate.updates.drop 45).take 5
def mmmm_node_rpppmmmppStage0CutBox10 : Box := [((mkRat (408507) 1000000), (mkRat (601959) 1000000)), ((mkRat (498329) 1000000), (mkRat (824409) 1000000)), ((mkRat (51489) 500000), (mkRat (180741) 1000000)), ((mkRat (76447) 500000), (mkRat (226329) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (281669) 1000000), (mkRat (172497) 250000)), ((mkRat (126403) 1000000), (mkRat (78063) 200000)), ((mkRat (185313) 200000), 1), ((mkRat (922237) 1000000), 1), ((mkRat (99851) 125000), (mkRat (224081) 250000)), ((mkRat (585387) 1000000), (mkRat (688649) 1000000)), ((mkRat (241701) 500000), (mkRat (129507) 200000)), ((mkRat (303829) 500000), (mkRat (74173) 100000))]
theorem mmmm_node_rpppmmmppStage0Cut10_checked : fastRefineBox (mmmm_node_rpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmppStage0CutBox9 mmmm_node_rpppmmmppStage0CutData10 = some mmmm_node_rpppmmmppStage0CutBox10 := by
  decide +kernel

def mmmm_node_rpppmmmppStage0CutData11 : List Cut := (mmmm_node_rpppmmmppStage0.coordinate.updates.drop 50).take 5
def mmmm_node_rpppmmmppStage0CutBox11 : Box := [((mkRat (408507) 1000000), (mkRat (601959) 1000000)), ((mkRat (128637) 250000), (mkRat (824409) 1000000)), ((mkRat (51489) 500000), (mkRat (180741) 1000000)), ((mkRat (76447) 500000), (mkRat (226329) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (281669) 1000000), (mkRat (647839) 1000000)), ((mkRat (126403) 1000000), (mkRat (78063) 200000)), ((mkRat (185313) 200000), 1), ((mkRat (922237) 1000000), 1), ((mkRat (99851) 125000), (mkRat (224081) 250000)), ((mkRat (585387) 1000000), (mkRat (685339) 1000000)), ((mkRat (241701) 500000), (mkRat (129507) 200000)), ((mkRat (303829) 500000), (mkRat (74173) 100000))]
theorem mmmm_node_rpppmmmppStage0Cut11_checked : fastRefineBox (mmmm_node_rpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmppStage0CutBox10 mmmm_node_rpppmmmppStage0CutData11 = some mmmm_node_rpppmmmppStage0CutBox11 := by
  decide +kernel

def mmmm_node_rpppmmmppStage0CutData12 : List Cut := (mmmm_node_rpppmmmppStage0.coordinate.updates.drop 55).take 5
def mmmm_node_rpppmmmppStage0CutBox12 : Box := [((mkRat (205453) 500000), (mkRat (601959) 1000000)), ((mkRat (128637) 250000), (mkRat (766727) 1000000)), ((mkRat (14101) 125000), (mkRat (179189) 1000000)), ((mkRat (30899) 200000), (mkRat (226329) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (281669) 1000000), (mkRat (647839) 1000000)), ((mkRat (126403) 1000000), (mkRat (78063) 200000)), ((mkRat (185313) 200000), 1), ((mkRat (922237) 1000000), 1), ((mkRat (99851) 125000), (mkRat (224081) 250000)), ((mkRat (585387) 1000000), (mkRat (685339) 1000000)), ((mkRat (241701) 500000), (mkRat (129507) 200000)), ((mkRat (303829) 500000), (mkRat (74173) 100000))]
theorem mmmm_node_rpppmmmppStage0Cut12_checked : fastRefineBox (mmmm_node_rpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmppStage0CutBox11 mmmm_node_rpppmmmppStage0CutData12 = some mmmm_node_rpppmmmppStage0CutBox12 := by
  decide +kernel

def mmmm_node_rpppmmmppStage0CutData13 : List Cut := (mmmm_node_rpppmmmppStage0.coordinate.updates.drop 60).take 5
def mmmm_node_rpppmmmppStage0CutBox13 : Box := [((mkRat (205453) 500000), (mkRat (601959) 1000000)), ((mkRat (128637) 250000), (mkRat (766727) 1000000)), ((mkRat (14101) 125000), (mkRat (179189) 1000000)), ((mkRat (30899) 200000), (mkRat (217757) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (281669) 1000000), (mkRat (647839) 1000000)), ((mkRat (16989) 125000), (mkRat (78063) 200000)), ((mkRat (468369) 500000), 1), ((mkRat (933619) 1000000), 1), ((mkRat (99851) 125000), (mkRat (35807) 40000)), ((mkRat (585387) 1000000), (mkRat (685339) 1000000)), ((mkRat (241701) 500000), (mkRat (129507) 200000)), ((mkRat (303829) 500000), (mkRat (74173) 100000))]
theorem mmmm_node_rpppmmmppStage0Cut13_checked : fastRefineBox (mmmm_node_rpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmppStage0CutBox12 mmmm_node_rpppmmmppStage0CutData13 = some mmmm_node_rpppmmmppStage0CutBox13 := by
  decide +kernel

def mmmm_node_rpppmmmppStage0CutData14 : List Cut := (mmmm_node_rpppmmmppStage0.coordinate.updates.drop 65).take 5
def mmmm_node_rpppmmmppStage0CutBox14 : Box := [((mkRat (205453) 500000), (mkRat (29881) 50000)), ((mkRat (128637) 250000), (mkRat (766727) 1000000)), ((mkRat (14101) 125000), (mkRat (179189) 1000000)), ((mkRat (30899) 200000), (mkRat (217757) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (281669) 1000000), (mkRat (647839) 1000000)), ((mkRat (16989) 125000), (mkRat (78063) 200000)), ((mkRat (468369) 500000), 1), ((mkRat (933619) 1000000), 1), ((mkRat (405079) 500000), (mkRat (35807) 40000)), ((mkRat (59613) 100000), (mkRat (685339) 1000000)), ((mkRat (252727) 500000), (mkRat (64363) 100000)), ((mkRat (303829) 500000), (mkRat (74173) 100000))]
theorem mmmm_node_rpppmmmppStage0Cut14_checked : fastRefineBox (mmmm_node_rpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmppStage0CutBox13 mmmm_node_rpppmmmppStage0CutData14 = some mmmm_node_rpppmmmppStage0CutBox14 := by
  decide +kernel

def mmmm_node_rpppmmmppStage0CutData15 : List Cut := (mmmm_node_rpppmmmppStage0.coordinate.updates.drop 70).take 5
def mmmm_node_rpppmmmppStage0CutBox15 : Box := [((mkRat (205453) 500000), (mkRat (29881) 50000)), ((mkRat (128637) 250000), (mkRat (766727) 1000000)), ((mkRat (14101) 125000), (mkRat (179189) 1000000)), ((mkRat (30899) 200000), (mkRat (217757) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (74091) 250000), (mkRat (149779) 250000)), ((mkRat (16989) 125000), (mkRat (380613) 1000000)), ((mkRat (468369) 500000), 1), ((mkRat (933619) 1000000), 1), ((mkRat (405079) 500000), (mkRat (35807) 40000)), ((mkRat (59613) 100000), (mkRat (685339) 1000000)), ((mkRat (252727) 500000), (mkRat (64363) 100000)), ((mkRat (619381) 1000000), (mkRat (729079) 1000000))]
theorem mmmm_node_rpppmmmppStage0Cut15_checked : fastRefineBox (mmmm_node_rpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmppStage0CutBox14 mmmm_node_rpppmmmppStage0CutData15 = some mmmm_node_rpppmmmppStage0CutBox15 := by
  decide +kernel

def mmmm_node_rpppmmmppStage0CutData16 : List Cut := (mmmm_node_rpppmmmppStage0.coordinate.updates.drop 75).take 2
def mmmm_node_rpppmmmppStage0CutBox16 : Box := [((mkRat (205453) 500000), (mkRat (29881) 50000)), ((mkRat (128637) 250000), (mkRat (766727) 1000000)), ((mkRat (14101) 125000), (mkRat (179189) 1000000)), ((mkRat (30899) 200000), (mkRat (217757) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (74091) 250000), (mkRat (594811) 1000000)), ((mkRat (16989) 125000), (mkRat (380613) 1000000)), ((mkRat (468369) 500000), 1), ((mkRat (933619) 1000000), 1), ((mkRat (405079) 500000), (mkRat (35807) 40000)), ((mkRat (59613) 100000), (mkRat (683753) 1000000)), ((mkRat (252727) 500000), (mkRat (64363) 100000)), ((mkRat (619381) 1000000), (mkRat (729079) 1000000))]
theorem mmmm_node_rpppmmmppStage0Cut16_checked : fastRefineBox (mmmm_node_rpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmppStage0CutBox15 mmmm_node_rpppmmmppStage0CutData16 = some mmmm_node_rpppmmmppStage0CutBox16 := by
  decide +kernel

theorem mmmm_node_rpppmmmppStage0Cuts_checked :
    fastRefineBox (mmmm_node_rpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0.coordinate.updates = some mmmm_node_rpppmmmppStage0.coordinate.final := by
  let chunks := (mmmm_node_rpppmmmppStage0CutData1 ++ (mmmm_node_rpppmmmppStage0CutData2 ++ (mmmm_node_rpppmmmppStage0CutData3 ++ (mmmm_node_rpppmmmppStage0CutData4 ++ (mmmm_node_rpppmmmppStage0CutData5 ++ (mmmm_node_rpppmmmppStage0CutData6 ++ (mmmm_node_rpppmmmppStage0CutData7 ++ (mmmm_node_rpppmmmppStage0CutData8 ++ (mmmm_node_rpppmmmppStage0CutData9 ++ (mmmm_node_rpppmmmppStage0CutData10 ++ (mmmm_node_rpppmmmppStage0CutData11 ++ (mmmm_node_rpppmmmppStage0CutData12 ++ (mmmm_node_rpppmmmppStage0CutData13 ++ (mmmm_node_rpppmmmppStage0CutData14 ++ (mmmm_node_rpppmmmppStage0CutData15 ++ (mmmm_node_rpppmmmppStage0CutData16))))))))))))))))
  have hUpdates : chunks = mmmm_node_rpppmmmppStage0.coordinate.updates := by rfl
  have hFinal : mmmm_node_rpppmmmppStage0CutBox16 = mmmm_node_rpppmmmppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmmm_node_rpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmppStage0Input updates = some mmmm_node_rpppmmmppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmmm_node_rpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmmm_node_rpppmmmppStage0Cut1_checked (fastRefineBox_compose mmmm_node_rpppmmmppStage0Cut2_checked (fastRefineBox_compose mmmm_node_rpppmmmppStage0Cut3_checked (fastRefineBox_compose mmmm_node_rpppmmmppStage0Cut4_checked (fastRefineBox_compose mmmm_node_rpppmmmppStage0Cut5_checked (fastRefineBox_compose mmmm_node_rpppmmmppStage0Cut6_checked (fastRefineBox_compose mmmm_node_rpppmmmppStage0Cut7_checked (fastRefineBox_compose mmmm_node_rpppmmmppStage0Cut8_checked (fastRefineBox_compose mmmm_node_rpppmmmppStage0Cut9_checked (fastRefineBox_compose mmmm_node_rpppmmmppStage0Cut10_checked (fastRefineBox_compose mmmm_node_rpppmmmppStage0Cut11_checked (fastRefineBox_compose mmmm_node_rpppmmmppStage0Cut12_checked (fastRefineBox_compose mmmm_node_rpppmmmppStage0Cut13_checked (fastRefineBox_compose mmmm_node_rpppmmmppStage0Cut14_checked (fastRefineBox_compose mmmm_node_rpppmmmppStage0Cut15_checked (mmmm_node_rpppmmmppStage0Cut16_checked)))))))))))))))))

theorem mmmm_node_rpppmmmppStage0Coordinate_checked :
    mmmm_node_rpppmmmppStage0.coordinate.check .mmmm mmmm_node_rpppmmmppStage0Input mmmm_node_rpppmmmppStage0Facts4 mmmm_node_rpppmmmppStage0Records = true := by
  exact CoordinateStage.check_of_parts mmmm_node_rpppmmmppStage0Factors_checked mmmm_node_rpppmmmppStage0Cuts_checked

theorem mmmm_node_rpppmmmppStage0_checked : mmmm_node_rpppmmmppStage0.check .mmmm mmmm_node_rpppmmmppStage0Input (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))) = true := by
  exact Stage.check_of_parts mmmm_node_rpppmmmppStage0Signs_checked mmmm_node_rpppmmmppStage0Area_checked (mmmm_node_rpppmmmppStage0Records_eq ▸ mmmm_node_rpppmmmppStage0Coordinate_checked)

def mmmm_node_rpppmmmppEndInput : Box := [((mkRat (205453) 500000), (mkRat (29881) 50000)), ((mkRat (128637) 250000), (mkRat (766727) 1000000)), ((mkRat (14101) 125000), (mkRat (179189) 1000000)), ((mkRat (30899) 200000), (mkRat (217757) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (74091) 250000), (mkRat (594811) 1000000)), ((mkRat (16989) 125000), (mkRat (380613) 1000000)), ((mkRat (468369) 500000), 1), ((mkRat (933619) 1000000), 1), ((mkRat (405079) 500000), (mkRat (35807) 40000)), ((mkRat (59613) 100000), (mkRat (683753) 1000000)), ((mkRat (252727) 500000), (mkRat (64363) 100000)), ((mkRat (619381) 1000000), (mkRat (729079) 1000000))]

def mmmm_node_rpppmmmppEndFacts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))))))))

def mmmm_node_rpppmmmppEndSignData1 : List SignStep := (mmmm_node_rpppmmmppEnd.signs.drop 0).take 8
def mmmm_node_rpppmmmppEndFacts1 : List SFact := mmmm_node_rpppmmmppEndSignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmppEndFacts0
theorem mmmm_node_rpppmmmppEndSigns1_checked :
    replaySigns .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts0 mmmm_node_rpppmmmppEndSignData1 = some mmmm_node_rpppmmmppEndFacts1 := by
  decide +kernel

def mmmm_node_rpppmmmppEndSignData2 : List SignStep := (mmmm_node_rpppmmmppEnd.signs.drop 8).take 8
def mmmm_node_rpppmmmppEndFacts2 : List SFact := mmmm_node_rpppmmmppEndSignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmppEndFacts1
theorem mmmm_node_rpppmmmppEndSigns2_checked :
    replaySigns .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts1 mmmm_node_rpppmmmppEndSignData2 = some mmmm_node_rpppmmmppEndFacts2 := by
  decide +kernel

def mmmm_node_rpppmmmppEndSignData3 : List SignStep := (mmmm_node_rpppmmmppEnd.signs.drop 16).take 8
def mmmm_node_rpppmmmppEndFacts3 : List SFact := mmmm_node_rpppmmmppEndSignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmppEndFacts2
theorem mmmm_node_rpppmmmppEndSigns3_checked :
    replaySigns .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts2 mmmm_node_rpppmmmppEndSignData3 = some mmmm_node_rpppmmmppEndFacts3 := by
  decide +kernel

def mmmm_node_rpppmmmppEndSignData4 : List SignStep := (mmmm_node_rpppmmmppEnd.signs.drop 24).take 6
def mmmm_node_rpppmmmppEndFacts4 : List SFact := mmmm_node_rpppmmmppEndSignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmppEndFacts3
theorem mmmm_node_rpppmmmppEndSigns4_checked :
    replaySigns .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts3 mmmm_node_rpppmmmppEndSignData4 = some mmmm_node_rpppmmmppEndFacts4 := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndSigns_checked :
    replaySigns .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts0 mmmm_node_rpppmmmppEnd.signs = some mmmm_node_rpppmmmppEndFacts4 := by
  change replaySigns .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts0 (mmmm_node_rpppmmmppEndSignData1 ++ (mmmm_node_rpppmmmppEndSignData2 ++ (mmmm_node_rpppmmmppEndSignData3 ++ (mmmm_node_rpppmmmppEndSignData4)))) = some mmmm_node_rpppmmmppEndFacts4
  simp only [replaySigns_append, mmmm_node_rpppmmmppEndSigns1_checked, mmmm_node_rpppmmmppEndSigns2_checked, mmmm_node_rpppmmmppEndSigns3_checked, mmmm_node_rpppmmmppEndSigns4_checked, Option.bind_some]

theorem mmmm_node_rpppmmmppEndSeeds0_checked :
    (listSlice mmmm_node_rpppmmmppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndSeeds1_checked :
    (listSlice mmmm_node_rpppmmmppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndSeeds2_checked :
    (listSlice mmmm_node_rpppmmmppEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndSeeds3_checked :
    (listSlice mmmm_node_rpppmmmppEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndSeeds4_checked :
    (listSlice mmmm_node_rpppmmmppEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndSeeds5_checked :
    (listSlice mmmm_node_rpppmmmppEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndSeeds6_checked :
    (listSlice mmmm_node_rpppmmmppEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndSeeds7_checked :
    (listSlice mmmm_node_rpppmmmppEnd.area.seeds (56,4)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndSeeds_checked : mmmm_node_rpppmmmppEnd.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmmppEndSeeds0_checked, mmmm_node_rpppmmmppEndSeeds1_checked, mmmm_node_rpppmmmppEndSeeds2_checked, mmmm_node_rpppmmmppEndSeeds3_checked, mmmm_node_rpppmmmppEndSeeds4_checked, mmmm_node_rpppmmmppEndSeeds5_checked, mmmm_node_rpppmmmppEndSeeds6_checked, mmmm_node_rpppmmmppEndSeeds7_checked]

def mmmm_node_rpppmmmppEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (205453) 500000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨18, true, ((mkRat (83224695787) 250000000000))⟩,
    ⟨19, true, ((mkRat (51923520331) 250000000000))⟩,
    ⟨24, true, ((mkRat (128637) 250000))⟩,
    ⟨34, true, ((mkRat (960980340927) 1000000000000))⟩,
    ⟨37, true, ((mkRat (75443) 100000))⟩,
    ⟨38, true, ((mkRat (17428979477) 40000000000))⟩,
    ⟨47, true, ((mkRat (718981) 1000000))⟩,
    ⟨48, true, ((mkRat (661265997979) 1000000000000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (93405099469) 200000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (363979609039) 500000000000))⟩,
    ⟨146, true, ((mkRat (30555488557) 200000000000))⟩,
    ⟨147, true, ((mkRat (14465178739) 50000000000))⟩,
    ⟨149, true, ((mkRat (174758463057) 1000000000000))⟩,
    ⟨178, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (3690015097) 12500000000))⟩,
    ⟨237, true, ((mkRat (17598814939) 100000000000))⟩,
    ⟨238, true, ((mkRat (58022282409) 500000000000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (68253982243) 100000000000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (29881) 50000))⟩,
    ⟨14, false, ((mkRat (6506796917) 50000000000))⟩,
    ⟨23, false, ((mkRat (137389044403) 1000000000000))⟩,
    ⟨24, false, ((mkRat (766727) 1000000))⟩,
    ⟨28, false, ((mkRat (524251886431) 1000000000000))⟩,
    ⟨34, false, ((mkRat (24564293201) 25000000000))⟩,
    ⟨37, false, ((mkRat (55895528731) 62500000000))⟩,
    ⟨38, false, ((mkRat (37022543521) 62500000000))⟩,
    ⟨47, false, ((mkRat (171152106519) 200000000000))⟩,
    ⟨48, false, ((mkRat (16061517913) 20000000000))⟩,
    ⟨123, false, ((mkRat (95579291453) 250000000000))⟩,
    ⟨124, false, ((mkRat (27057596659) 50000000000))⟩,
    ⟨127, false, ((mkRat (45306780513) 50000000000))⟩,
    ⟨128, false, ((mkRat (601014980191) 1000000000000))⟩,
    ⟨134, false, ((mkRat (327003463093) 500000000000))⟩,
    ⟨137, false, ((mkRat (110899) 125000))⟩,
    ⟨147, false, ((mkRat (101667491013) 200000000000))⟩,
    ⟨148, false, ((mkRat (49872603957) 100000000000))⟩,
    ⟨234, false, ((mkRat (549969537017) 1000000000000))⟩,
    ⟨237, false, ((mkRat (5472819881) 12500000000))⟩,
    ⟨247, false, ((mkRat (169101) 200000))⟩,
    ⟨347, false, ((mkRat (18753131799) 25000000000))⟩,
    ⟨348, false, ((mkRat (15589478033) 40000000000))⟩,
    ⟨468, false, ((mkRat (595147054197) 1000000000000))⟩,
    ⟨478, false, ((mkRat (6829482087) 20000000000))⟩,
    ⟨479, false, ((mkRat (64363053519) 200000000000))⟩,
    ⟨17, true, ((mkRat (196847) 500000))⟩,
    ⟨236, false, ((mkRat (98159) 500000))⟩,
    ⟨124, true, ((mkRat (338777) 1000000))⟩,
    ⟨146, false, ((mkRat (22197) 62500))⟩,
    ⟨138, false, ((mkRat (64399) 125000))⟩,
    ⟨148, true, ((mkRat (180379) 500000))⟩,
    ⟨149, false, ((mkRat (312727) 1000000))⟩,
    ⟨236, true, ((mkRat (98679) 1000000))⟩,
    ⟨234, true, ((mkRat (310887) 1000000))⟩,
    ⟨49, true, ((mkRat (12097) 31250))⟩,
    ⟨149, true, ((mkRat (197527) 1000000))⟩,
    ⟨478, true, ((mkRat (62143) 250000))⟩,
    ⟨78, true, ((mkRat (71087) 500000))⟩,
    ⟨789, true, ((mkRat (98379) 1000000))⟩,
    ⟨36, true, ((mkRat (145599) 1000000))⟩,
    ⟨46, true, ((mkRat (292103) 1000000))⟩,
    ⟨389, true, ((mkRat (127759) 1000000))⟩,
    ⟨146, true, ((mkRat (118229) 500000))⟩,
    ⟨16, true, ((mkRat (16079) 100000))⟩,
    ⟨167, true, ((mkRat (363173) 1000000))⟩,
    ⟨139, true, ((mkRat (318791) 1000000))⟩,
    ⟨26, true, ((mkRat (78009) 500000))⟩,
    ⟨267, true, ((mkRat (25381) 100000))⟩,
    ⟨268, true, ((mkRat (9497) 62500))⟩,
    ⟨19, true, ((mkRat (225853) 1000000))⟩,
    ⟨138, true, ((mkRat (348079) 1000000))⟩,
    ⟨479, true, ((mkRat (54357) 250000))⟩,
    ⟨89, true, ((mkRat (853) 4000))⟩,
    ⟨17, true, ((mkRat (411853) 1000000))⟩,
    ⟨47, true, ((mkRat (760651) 1000000))⟩,
    ⟨37, true, ((mkRat (799219) 1000000))⟩,
    ⟨38, true, ((mkRat (54613) 125000))⟩,
    ⟨48, true, ((mkRat (346677) 500000))⟩,
    ⟨123, true, ((mkRat (284679) 1000000))⟩,
    ⟨124, true, ((mkRat (211229) 500000))⟩,
    ⟨127, true, ((mkRat (709983) 1000000))⟩,
    ⟨148, true, ((mkRat (383527) 1000000))⟩,
    ⟨178, true, ((mkRat (284379) 1000000))⟩,
    ⟨348, true, ((mkRat (313759) 1000000))⟩,
    ⟨379, true, ((mkRat (159569) 500000))⟩,
    ⟨368, true, ((mkRat (39039) 200000))⟩,
    ⟨146, true, ((mkRat (47581) 200000))⟩,
    ⟨167, true, ((mkRat (396827) 1000000))⟩,
    ⟨46, true, ((mkRat (64259) 200000))⟩,
    ⟨679, true, ((mkRat (5193) 40000))⟩,
    ⟨379, true, ((mkRat (334373) 1000000))⟩,
    ⟨389, true, ((mkRat (133911) 1000000))⟩,
    ⟨46, false, ((mkRat (121803) 250000))⟩,
    ⟨167, false, ((mkRat (544969) 1000000))⟩,
    ⟨236, true, ((mkRat (102351) 1000000))⟩,
    ⟨38, false, ((mkRat (7207) 12500))⟩,
    ⟨238, false, ((mkRat (72917) 250000))⟩,
    ⟨348, false, ((mkRat (191047) 500000))⟩,
    ⟨478, true, ((mkRat (252779) 1000000))⟩,
    ⟨49, false, ((mkRat (486227) 1000000))⟩,
    ⟨129, false, ((mkRat (238889) 500000))⟩,
    ⟨789, true, ((mkRat (50083) 500000))⟩,
    ⟨38, true, ((mkRat (90687) 200000))⟩,
    ⟨39, true, ((mkRat (527449) 1000000))⟩,
    ⟨169, true, ((mkRat (9763) 50000))⟩,
    ⟨269, true, ((mkRat (115647) 1000000))⟩,
    ⟨39, false, ((mkRat (644597) 1000000))⟩,
    ⟨49, true, ((mkRat (402657) 1000000))⟩,
    ⟨149, true, ((mkRat (10351) 50000))⟩,
    ⟨479, true, ((mkRat (230441) 1000000))⟩,
    ⟨24, true, ((mkRat (570313) 1000000))⟩,
    ⟨48, true, ((mkRat (708907) 1000000))⟩,
    ⟨123, true, ((mkRat (288351) 1000000))⟩,
    ⟨124, true, ((mkRat (84781) 200000))⟩,
    ⟨127, true, ((mkRat (743637) 1000000))⟩,
    ⟨137, true, ((mkRat (186541) 250000))⟩,
    ⟨148, true, ((mkRat (19651) 50000))⟩,
    ⟨167, true, ((mkRat (83617) 200000))⟩,
    ⟨178, true, ((mkRat (143083) 500000))⟩,
    ⟨348, true, ((mkRat (319911) 1000000))⟩,
    ⟨367, true, ((mkRat (76239) 200000))⟩,
    ⟨18, true, ((mkRat (169689) 500000))⟩,
    ⟨46, true, ((mkRat (83507) 250000))⟩,
    ⟨237, true, ((mkRat (90831) 500000))⟩,
    ⟨38, true, ((mkRat (459989) 1000000))⟩,
    ⟨234, true, ((mkRat (321189) 1000000))⟩,
    ⟨238, true, ((mkRat (23459) 200000))⟩,
    ⟨134, true, ((mkRat (31709) 62500))⟩,
    ⟨147, true, ((mkRat (158461) 500000))⟩,
    ⟨479, false, ((mkRat (38241) 125000))⟩,
    ⟨149, true, ((mkRat (27393) 125000))⟩,
    ⟨236, true, ((mkRat (27091) 250000))⟩,
    ⟨478, true, ((mkRat (16067) 62500))⟩,
    ⟨789, true, ((mkRat (1013) 10000))⟩,
    ⟨389, true, ((mkRat (17709) 125000))⟩,
    ⟨146, true, ((mkRat (6529) 25000))⟩,
    ⟨16, true, ((mkRat (8511) 50000))⟩,
    ⟨168, true, ((mkRat (12239) 50000))⟩,
    ⟨234, true, ((mkRat (64393) 200000))⟩,
    ⟨169, true, ((mkRat (196817) 1000000))⟩,
    ⟨139, true, ((mkRat (16791) 50000))⟩,
    ⟨267, true, ((mkRat (67433) 250000))⟩,
    ⟨268, true, ((mkRat (172517) 1000000))⟩,
    ⟨249, true, ((mkRat (4943) 25000))⟩,
    ⟨138, true, ((mkRat (380439) 1000000))⟩,
    ⟨89, true, ((mkRat (53807) 250000))⟩,
    ⟨289, true, ((mkRat (89307) 500000))⟩,
    ⟨12, false, ((mkRat (446659) 1000000))⟩,
    ⟨234, false, ((mkRat (34353) 62500))⟩,
    ⟨38, true, ((mkRat (95563) 200000))⟩,
    ⟨49, true, ((mkRat (409383) 1000000))⟩,
    ⟨39, true, ((mkRat (567753) 1000000))⟩,
    ⟨48, true, ((mkRat (717611) 1000000))⟩,
    ⟨123, true, ((mkRat (73591) 250000))⟩,
    ⟨124, true, ((mkRat (11179) 25000))⟩,
    ⟨128, true, ((mkRat (510297) 1000000))⟩,
    ⟨137, true, ((mkRat (763193) 1000000))⟩,
    ⟨148, true, ((mkRat (50643) 125000))⟩,
    ⟨167, true, ((mkRat (209821) 500000))⟩,
    ⟨178, true, ((mkRat (2873) 10000))⟩,
    ⟨248, true, ((mkRat (234667) 500000))⟩,
    ⟨348, true, ((mkRat (40959) 125000))⟩,
    ⟨379, true, ((mkRat (83993) 250000))⟩,
    ⟨468, true, ((mkRat (407227) 1000000))⟩,
    ⟨368, true, ((mkRat (25479) 125000))⟩,
    ⟨236, false, ((mkRat (189159) 1000000))⟩,
    ⟨46, true, ((mkRat (168113) 500000))⟩,
    ⟨679, true, ((mkRat (134287) 1000000))⟩,
    ⟨389, true, ((mkRat (2863) 20000))⟩,
    ⟨16, false, ((mkRat (157751) 500000))⟩,
    ⟨167, false, ((mkRat (270111) 500000))⟩,
    ⟨168, false, ((mkRat (5007) 15625))⟩,
    ⟨38, false, ((mkRat (114723) 200000))⟩,
    ⟨138, false, ((mkRat (126723) 250000))⟩,
    ⟨348, false, ((mkRat (187699) 500000))⟩,
    ⟨478, true, ((mkRat (257959) 1000000))⟩,
    ⟨289, true, ((mkRat (45669) 250000))⟩,
    ⟨789, true, ((mkRat (101677) 1000000))⟩,
    ⟨138, true, ((mkRat (9907) 25000))⟩,
    ⟨268, true, ((mkRat (43871) 250000))⟩,
    ⟨478, false, ((mkRat (164727) 500000))⟩,
    ⟨169, true, ((mkRat (208813) 1000000))⟩,
    ⟨269, true, ((mkRat (11963) 100000))⟩,
    ⟨49, true, ((mkRat (415849) 1000000))⟩,
    ⟨149, true, ((mkRat (226057) 1000000))⟩,
    ⟨479, true, ((mkRat (47167) 200000))⟩,
    ⟨24, true, ((mkRat (146311) 250000))⟩,
    ⟨28, true, ((mkRat (212251) 500000))⟩,
    ⟨48, true, ((mkRat (724077) 1000000))⟩,
    ⟨127, true, ((mkRat (391187) 500000))⟩,
    ⟨137, true, ((mkRat (38829) 50000))⟩,
    ⟨148, true, ((mkRat (412057) 1000000))⟩,
    ⟨167, true, ((mkRat (4361) 10000))⟩,
    ⟨178, true, ((mkRat (287677) 1000000))⟩,
    ⟨248, true, ((mkRat (118349) 250000))⟩,
    ⟨348, true, ((mkRat (6583) 20000))⟩,
    ⟨367, true, ((mkRat (48729) 125000))⟩,
    ⟨379, true, ((mkRat (337827) 1000000))⟩,
    ⟨18, true, ((mkRat (348029) 1000000))⟩,
    ⟨46, true, ((mkRat (339593) 1000000))⟩,
    ⟨237, true, ((mkRat (189703) 1000000))⟩,
    ⟨134, true, ((mkRat (265597) 500000))⟩,
    ⟨147, true, ((mkRat (336901) 1000000))⟩,
    ⟨49, true, ((mkRat (417451) 1000000))⟩,
    ⟨149, true, ((mkRat (116839) 500000))⟩,
    ⟨236, true, ((mkRat (14193) 125000))⟩,
    ⟨478, true, ((mkRat (262403) 1000000))⟩,
    ⟨789, true, ((mkRat (6411) 62500))⟩,
    ⟨368, true, ((mkRat (51967) 250000))⟩,
    ⟨389, true, ((mkRat (149759) 1000000))⟩,
    ⟨146, true, ((mkRat (269511) 1000000))⟩,
    ⟨16, true, ((mkRat (86423) 500000))⟩,
    ⟨238, true, ((mkRat (126431) 1000000))⟩,
    ⟨169, true, ((mkRat (211601) 1000000))⟩,
    ⟨234, true, ((mkRat (339247) 1000000))⟩,
    ⟨139, true, ((mkRat (354783) 1000000))⟩,
    ⟨26, true, ((mkRat (157443) 1000000))⟩,
    ⟨267, true, ((mkRat (68687) 250000))⟩,
    ⟨268, true, ((mkRat (181639) 1000000))⟩,
    ⟨138, true, ((mkRat (50517) 125000))⟩,
    ⟨346, true, ((mkRat (318681) 1000000))⟩,
    ⟨249, true, ((mkRat (105113) 500000))⟩,
    ⟨479, true, ((mkRat (238133) 1000000))⟩,
    ⟨89, true, ((mkRat (108189) 500000))⟩,
    ⟨289, true, ((mkRat (192493) 1000000))⟩,
    ⟨13, false, ((mkRat (290757) 500000))⟩,
    ⟨13, true, ((mkRat (82289) 200000))⟩,
    ⟨234, false, ((mkRat (534717) 1000000))⟩,
    ⟨238, false, ((mkRat (286503) 1000000))⟩,
    ⟨28, true, ((mkRat (216041) 500000))⟩,
    ⟨38, true, ((mkRat (243527) 500000))⟩,
    ⟨48, true, ((mkRat (726829) 1000000))⟩,
    ⟨123, true, ((mkRat (37443) 125000))⟩,
    ⟨124, true, ((mkRat (455511) 1000000))⟩,
    ⟨127, true, ((mkRat (100481) 125000))⟩,
    ⟨147, true, ((mkRat (169001) 500000))⟩,
    ⟨137, true, ((mkRat (78561) 100000))⟩,
    ⟨148, true, ((mkRat (209839) 500000))⟩,
    ⟨167, true, ((mkRat (54861) 125000))⟩,
    ⟨178, true, ((mkRat (4509) 15625))⟩,
    ⟨248, true, ((mkRat (495719) 1000000))⟩,
    ⟨348, true, ((mkRat (335759) 1000000))⟩,
    ⟨367, true, ((mkRat (98467) 250000))⟩,
    ⟨379, true, ((mkRat (69067) 200000))⟩,
    ⟨468, true, ((mkRat (419313) 1000000))⟩,
    ⟨368, true, ((mkRat (213157) 1000000))⟩,
    ⟨236, false, ((mkRat (36803) 200000))⟩,
    ⟨46, true, ((mkRat (85073) 250000))⟩,
    ⟨679, true, ((mkRat (136341) 1000000))⟩,
    ⟨36, true, ((mkRat (36423) 250000))⟩,
    ⟨168, false, ((mkRat (157719) 500000))⟩,
    ⟨38, false, ((mkRat (570641) 1000000))⟩,
    ⟨138, false, ((mkRat (31601) 62500))⟩,
    ⟨348, false, ((mkRat (371819) 1000000))⟩,
    ⟨789, true, ((mkRat (102743) 1000000))⟩,
    ⟨128, true, ((mkRat (544609) 1000000))⟩,
    ⟨138, true, ((mkRat (417499) 1000000))⟩,
    ⟨168, true, ((mkRat (33713) 125000))⟩,
    ⟨178, false, ((mkRat (338183) 1000000))⟩,
    ⟨368, true, ((mkRat (107903) 500000))⟩,
    ⟨478, false, ((mkRat (321367) 1000000))⟩,
    ⟨169, true, ((mkRat (217143) 1000000))⟩,
    ⟨269, true, ((mkRat (61027) 500000))⟩,
    ⟨49, true, ((mkRat (422157) 1000000))⟩,
    ⟨149, true, ((mkRat (237833) 1000000))⟩,
    ⟨13, true, ((mkRat (205769) 500000))⟩,
    ⟨24, true, ((mkRat (118147) 200000))⟩,
    ⟨48, true, ((mkRat (146307) 200000))⟩,
    ⟨127, true, ((mkRat (201659) 250000))⟩,
    ⟨137, true, ((mkRat (31963) 40000))⟩,
    ⟨148, true, ((mkRat (423833) 1000000))⟩,
    ⟨167, true, ((mkRat (111621) 250000))⟩,
    ⟨178, true, ((mkRat (288743) 1000000))⟩,
    ⟨367, true, ((mkRat (200903) 500000))⟩,
    ⟨12, true, ((mkRat (9169) 40000))⟩,
    ⟨18, true, ((mkRat (352493) 1000000))⟩,
    ⟨146, true, ((mkRat (33749) 125000))⟩,
    ⟨368, true, ((mkRat (219359) 1000000))⟩,
    ⟨134, true, ((mkRat (546051) 1000000))⟩,
    ⟨147, true, ((mkRat (174683) 500000))⟩,
    ⟨49, true, ((mkRat (211667) 500000))⟩,
    ⟨149, true, ((mkRat (242589) 1000000))⟩,
    ⟨16, false, ((mkRat (61327) 200000))⟩,
    ⟨236, true, ((mkRat (4729) 40000))⟩,
    ⟨478, true, ((mkRat (269699) 1000000))⟩,
    ⟨789, true, ((mkRat (20827) 200000))⟩,
    ⟨389, true, ((mkRat (149979) 1000000))⟩,
    ⟨36, true, ((mkRat (36427) 250000))⟩,
    ⟨146, true, ((mkRat (273107) 1000000))⟩,
    ⟨46, true, ((mkRat (68721) 200000))⟩,
    ⟨16, true, ((mkRat (44657) 250000))⟩,
    ⟨238, true, ((mkRat (137433) 1000000))⟩,
    ⟨234, true, ((mkRat (91033) 250000))⟩,
    ⟨26, true, ((mkRat (39639) 250000))⟩,
    ⟨267, true, ((mkRat (139579) 500000))⟩,
    ⟨268, true, ((mkRat (1883) 10000))⟩,
    ⟨138, true, ((mkRat (213607) 500000))⟩,
    ⟨346, true, ((mkRat (337541) 1000000))⟩,
    ⟨249, true, ((mkRat (221207) 1000000))⟩,
    ⟨479, true, ((mkRat (244707) 1000000))⟩,
    ⟨13, false, ((mkRat (284701) 500000))⟩,
    ⟨89, true, ((mkRat (216499) 1000000))⟩,
    ⟨289, true, ((mkRat (99417) 500000))⟩,
    ⟨12, false, ((mkRat (25453) 62500))⟩,
    ⟨13, false, ((mkRat (566657) 1000000))⟩,
    ⟨13, true, ((mkRat (52167) 125000))⟩,
    ⟨24, false, ((mkRat (755829) 1000000))⟩,
    ⟨234, false, ((mkRat (264613) 500000))⟩,
    ⟨238, false, ((mkRat (275949) 1000000))⟩,
    ⟨28, true, ((mkRat (27491) 62500))⟩,
    ⟨38, true, ((mkRat (493663) 1000000))⟩,
    ⟨48, true, ((mkRat (732833) 1000000))⟩,
    ⟨123, true, ((mkRat (12169) 40000))⟩,
    ⟨124, true, ((mkRat (459107) 1000000))⟩,
    ⟨127, true, ((mkRat (409321) 500000))⟩,
    ⟨137, true, ((mkRat (808957) 1000000))⟩,
    ⟨147, true, ((mkRat (355349) 1000000))⟩,
    ⟨148, true, ((mkRat (428589) 1000000))⟩,
    ⟨178, true, ((mkRat (58027) 200000))⟩,
    ⟨248, true, ((mkRat (513041) 1000000))⟩,
    ⟨348, true, ((mkRat (335979) 1000000))⟩,
    ⟨367, true, ((mkRat (405359) 1000000))⟩,
    ⟨379, true, ((mkRat (173557) 500000))⟩,
    ⟨468, true, ((mkRat (106231) 250000))⟩,
    ⟨368, true, ((mkRat (44583) 200000))⟩,
    ⟨46, true, ((mkRat (343737) 1000000))⟩,
    ⟨236, false, ((mkRat (3537) 20000))⟩,
    ⟨679, true, ((mkRat (137257) 1000000))⟩,
    ⟨16, false, ((mkRat (289637) 1000000))⟩,
    ⟨36, true, ((mkRat (9169) 62500))⟩,
    ⟨168, false, ((mkRat (78097) 250000))⟩,
    ⟨38, false, ((mkRat (70939) 125000))⟩,
    ⟨138, false, ((mkRat (504057) 1000000))⟩,
    ⟨348, false, ((mkRat (368943) 1000000))⟩,
    ⟨789, true, ((mkRat (20879) 200000))⟩,
    ⟨138, true, ((mkRat (107507) 250000))⟩,
    ⟨168, true, ((mkRat (136827) 500000))⟩,
    ⟨178, false, ((mkRat (83943) 250000))⟩,
    ⟨368, true, ((mkRat (223407) 1000000))⟩,
    ⟨478, false, ((mkRat (321147) 1000000))⟩,
    ⟨169, true, ((mkRat (220167) 1000000))⟩,
    ⟨269, true, ((mkRat (31077) 250000))⟩,
    ⟨49, true, ((mkRat (426961) 1000000))⟩,
    ⟨149, true, ((mkRat (122839) 500000))⟩,
    ⟨469, true, ((mkRat (38439) 200000))⟩,
    ⟨13, true, ((mkRat (104583) 250000))⟩,
    ⟨24, true, ((mkRat (595293) 1000000))⟩,
    ⟨47, true, ((mkRat (191167) 250000))⟩,
    ⟨48, true, ((mkRat (36823) 50000))⟩,
    ⟨128, true, ((mkRat (277477) 500000))⟩,
    ⟨268, false, ((mkRat (234361) 1000000))⟩,
    ⟨169, false, ((mkRat (26047) 100000))⟩,
    ⟨137, true, ((mkRat (813163) 1000000))⟩,
    ⟨148, true, ((mkRat (215839) 500000))⟩,
    ⟨167, true, ((mkRat (56303) 125000))⟩,
    ⟨178, true, ((mkRat (58079) 200000))⟩,
    ⟨347, true, ((mkRat (349339) 500000))⟩,
    ⟨367, true, ((mkRat (409407) 1000000))⟩,
    ⟨467, true, ((mkRat (574159) 1000000))⟩,
    ⟨12, true, ((mkRat (941) 4000))⟩,
    ⟨368, true, ((mkRat (11261) 50000))⟩,
    ⟨134, true, ((mkRat (69433) 125000))⟩,
    ⟨147, true, ((mkRat (358991) 1000000))⟩,
    ⟨49, true, ((mkRat (106969) 250000))⟩,
    ⟨149, true, ((mkRat (24883) 100000))⟩,
    ⟨236, true, ((mkRat (123107) 1000000))⟩,
    ⟨146, true, ((mkRat (69303) 250000))⟩,
    ⟨478, true, ((mkRat (34151) 125000))⟩,
    ⟨789, true, ((mkRat (105097) 1000000))⟩,
    ⟨389, true, ((mkRat (75001) 500000))⟩,
    ⟨36, true, ((mkRat (47) 320))⟩,
    ⟨46, true, ((mkRat (87831) 250000))⟩,
    ⟨16, true, ((mkRat (90641) 500000))⟩,
    ⟨238, true, ((mkRat (37891) 250000))⟩,
    ⟨146, false, ((mkRat (87749) 250000))⟩,
    ⟨234, true, ((mkRat (48407) 125000))⟩,
    ⟨26, true, ((mkRat (40237) 250000))⟩,
    ⟨267, true, ((mkRat (35737) 125000))⟩,
    ⟨268, true, ((mkRat (19403) 100000))⟩,
    ⟨138, true, ((mkRat (88031) 200000))⟩,
    ⟨368, true, ((mkRat (226759) 1000000))⟩,
    ⟨346, true, ((mkRat (176553) 500000))⟩,
    ⟨249, true, ((mkRat (233341) 1000000))⟩,
    ⟨479, true, ((mkRat (249519) 1000000))⟩,
    ⟨13, false, ((mkRat (551151) 1000000))⟩,
    ⟨89, true, ((mkRat (217469) 1000000))⟩,
    ⟨289, true, ((mkRat (50907) 250000))⟩,
    ⟨13, true, ((mkRat (421157) 1000000))⟩,
    ⟨24, false, ((mkRat (146541) 200000))⟩,
    ⟨234, false, ((mkRat (131167) 250000))⟩,
    ⟨238, false, ((mkRat (132523) 500000))⟩,
    ⟨24, true, ((mkRat (75659) 125000))⟩,
    ⟨28, true, ((mkRat (223989) 500000))⟩,
    ⟨37, true, ((mkRat (803897) 1000000))⟩,
    ⟨38, true, ((mkRat (493883) 1000000))⟩,
    ⟨48, true, ((mkRat (147669) 200000))⟩,
    ⟨123, true, ((mkRat (309107) 1000000))⟩,
    ⟨124, true, ((mkRat (115803) 250000))⟩,
    ⟨127, true, ((mkRat (20733) 25000))⟩,
    ⟨147, true, ((mkRat (184557) 500000))⟩,
    ⟨148, true, ((mkRat (43483) 100000))⟩,
    ⟨178, true, ((mkRat (291097) 1000000))⟩,
    ⟨248, true, ((mkRat (529969) 1000000))⟩,
    ⟨348, true, ((mkRat (168001) 500000))⟩,
    ⟨379, true, ((mkRat (348099) 1000000))⟩,
    ⟨468, true, ((mkRat (107557) 250000))⟩,
    ⟨368, true, ((mkRat (235527) 1000000))⟩,
    ⟨236, false, ((mkRat (168633) 1000000))⟩,
    ⟨679, true, ((mkRat (68967) 500000))⟩,
    ⟨36, true, ((mkRat (147361) 1000000))⟩,
    ⟨46, false, ((mkRat (116221) 250000))⟩,
    ⟨146, true, ((mkRat (139097) 500000))⟩,
    ⟨236, true, ((mkRat (123243) 1000000))⟩,
    ⟨168, false, ((mkRat (309553) 1000000))⟩,
    ⟨38, false, ((mkRat (564917) 1000000))⟩,
    ⟨138, false, ((mkRat (100619) 200000))⟩,
    ⟨248, false, ((mkRat (603049) 1000000))⟩,
    ⟨348, false, ((mkRat (367143) 1000000))⟩,
    ⟨789, true, ((mkRat (26307) 250000))⟩,
    ⟨168, true, ((mkRat (13803) 50000))⟩,
    ⟨169, true, ((mkRat (223253) 1000000))⟩,
    ⟨269, true, ((mkRat (5079) 40000))⟩,
    ⟨49, true, ((mkRat (430451) 1000000))⟩,
    ⟨149, true, ((mkRat (7839) 31250))⟩,
    ⟨469, true, ((mkRat (24803) 125000))⟩,
    ⟨13, true, ((mkRat (421643) 1000000))⟩,
    ⟨47, true, ((mkRat (77297) 100000))⟩,
    ⟨48, true, ((mkRat (18523) 25000))⟩,
    ⟨123, true, ((mkRat (309243) 1000000))⟩,
    ⟨124, true, ((mkRat (232097) 500000))⟩,
    ⟨128, true, ((mkRat (56309) 100000))⟩,
    ⟨268, false, ((mkRat (46391) 200000))⟩,
    ⟨169, false, ((mkRat (257803) 1000000))⟩,
    ⟨137, true, ((mkRat (206063) 250000))⟩,
    ⟨148, true, ((mkRat (27303) 62500))⟩,
    ⟨167, true, ((mkRat (454187) 1000000))⟩,
    ⟨178, true, ((mkRat (72807) 250000))⟩,
    ⟨347, true, ((mkRat (70221) 100000))⟩,
    ⟨467, true, ((mkRat (585877) 1000000))⟩,
    ⟨12, true, ((mkRat (241539) 1000000))⟩,
    ⟨134, true, ((mkRat (564727) 1000000))⟩,
    ⟨146, true, ((mkRat (70203) 250000))⟩,
    ⟨49, true, ((mkRat (431103) 1000000))⟩,
    ⟨149, true, ((mkRat (126853) 500000))⟩,
    ⟨16, false, ((mkRat (273787) 1000000))⟩,
    ⟨236, true, ((mkRat (129053) 1000000))⟩,
    ⟨146, true, ((mkRat (141589) 500000))⟩,
    ⟨478, true, ((mkRat (34407) 125000))⟩,
    ⟨789, true, ((mkRat (21127) 200000))⟩,
    ⟨389, true, ((mkRat (37547) 250000))⟩,
    ⟨46, true, ((mkRat (359379) 1000000))⟩,
    ⟨16, true, ((mkRat (92857) 500000))⟩,
    ⟨238, true, ((mkRat (82297) 500000))⟩,
    ⟨146, false, ((mkRat (172563) 500000))⟩,
    ⟨234, true, ((mkRat (25671) 62500))⟩,
    ⟨26, true, ((mkRat (81527) 500000))⟩,
    ⟨267, true, ((mkRat (294141) 1000000))⟩,
    ⟨268, true, ((mkRat (99909) 500000))⟩,
    ⟨138, true, ((mkRat (452483) 1000000))⟩,
    ⟨368, true, ((mkRat (60293) 250000))⟩,
    ⟨346, true, ((mkRat (184467) 500000))⟩,
    ⟨249, true, ((mkRat (122129) 500000))⟩,
    ⟨479, true, ((mkRat (253101) 1000000))⟩,
    ⟨13, false, ((mkRat (532763) 1000000))⟩,
    ⟨89, true, ((mkRat (108983) 500000))⟩,
    ⟨289, true, ((mkRat (10449) 50000))⟩,
    ⟨24, false, ((mkRat (28369) 40000))⟩,
    ⟨234, false, ((mkRat (514689) 1000000))⟩,
    ⟨36, true, ((mkRat (154717) 1000000))⟩,
    ⟨238, false, ((mkRat (254329) 1000000))⟩,
    ⟨28, true, ((mkRat (7123) 15625))⟩,
    ⟨37, true, ((mkRat (807429) 1000000))⟩,
    ⟨38, true, ((mkRat (246953) 500000))⟩,
    ⟨48, true, ((mkRat (742069) 1000000))⟩,
    ⟨123, true, ((mkRat (315053) 1000000))⟩,
    ⟨238, true, ((mkRat (166521) 1000000))⟩,
    ⟨124, true, ((mkRat (234589) 500000))⟩,
    ⟨127, true, ((mkRat (52583) 62500))⟩,
    ⟨147, true, ((mkRat (75949) 200000))⟩,
    ⟨148, true, ((mkRat (219853) 500000))⟩,
    ⟨178, true, ((mkRat (58327) 200000))⟩,
    ⟨248, true, ((mkRat (273119) 500000))⟩,
    ⟨348, true, ((mkRat (84047) 250000))⟩,
    ⟨379, true, ((mkRat (348823) 1000000))⟩,
    ⟨468, true, ((mkRat (437101) 1000000))⟩,
    ⟨368, true, ((mkRat (248457) 1000000))⟩,
    ⟨46, true, ((mkRat (90359) 250000))⟩,
    ⟨236, false, ((mkRat (161029) 1000000))⟩,
    ⟨679, true, ((mkRat (5543) 40000))⟩,
    ⟨46, false, ((mkRat (224737) 500000))⟩,
    ⟨146, true, ((mkRat (283543) 1000000))⟩,
    ⟨236, true, ((mkRat (8157) 62500))⟩,
    ⟨468, false, ((mkRat (475051) 1000000))⟩,
    ⟨168, false, ((mkRat (153099) 500000))⟩,
    ⟨138, false, ((mkRat (502557) 1000000))⟩,
    ⟨248, false, ((mkRat (598949) 1000000))⟩,
    ⟨348, false, ((mkRat (365717) 1000000))⟩,
    ⟨249, false, ((mkRat (288081) 1000000))⟩,
    ⟨789, true, ((mkRat (105711) 1000000))⟩,
    ⟨168, true, ((mkRat (139249) 500000))⟩,
    ⟨49, true, ((mkRat (108269) 250000))⟩,
    ⟨149, true, ((mkRat (127711) 500000))⟩,
    ⟨469, true, ((mkRat (20497) 100000))⟩,
    ⟨13, true, ((mkRat (433431) 1000000))⟩,
    ⟨24, true, ((mkRat (61749) 100000))⟩,
    ⟨38, true, ((mkRat (248087) 500000))⟩,
    ⟨47, true, ((mkRat (779177) 1000000))⟩,
    ⟨48, true, ((mkRat (372021) 500000))⟩,
    ⟨123, true, ((mkRat (9891) 31250))⟩,
    ⟨124, true, ((mkRat (469543) 1000000))⟩,
    ⟨128, true, ((mkRat (142829) 250000))⟩,
    ⟨268, false, ((mkRat (229517) 1000000))⟩,
    ⟨137, true, ((mkRat (418559) 500000))⟩,
    ⟨148, true, ((mkRat (220711) 500000))⟩,
    ⟨178, true, ((mkRat (291711) 1000000))⟩,
    ⟨347, true, ((mkRat (176111) 250000))⟩,
    ⟨467, true, ((mkRat (298323) 500000))⟩,
    ⟨12, true, ((mkRat (25419) 100000))⟩,
    ⟨134, true, ((mkRat (36623) 62500))⟩,
    ⟨146, true, ((mkRat (285881) 1000000))⟩,
    ⟨234, false, ((mkRat (10159) 20000))⟩,
    ⟨49, true, ((mkRat (216789) 500000))⟩,
    ⟨149, true, ((mkRat (13063) 50000))⟩,
    ⟨16, false, ((mkRat (6351) 25000))⟩,
    ⟨236, true, ((mkRat (17019) 125000))⟩,
    ⟨146, true, ((mkRat (289959) 1000000))⟩,
    ⟨478, true, ((mkRat (69207) 250000))⟩,
    ⟨789, true, ((mkRat (53009) 500000))⟩,
    ⟨389, true, ((mkRat (150283) 1000000))⟩,
    ⟨123, false, ((mkRat (365719) 1000000))⟩,
    ⟨46, true, ((mkRat (372653) 1000000))⟩,
    ⟨16, true, ((mkRat (195651) 1000000))⟩,
    ⟨238, true, ((mkRat (182931) 1000000))⟩,
    ⟨168, true, ((mkRat (283787) 1000000))⟩,
    ⟨169, true, ((mkRat (227101) 1000000))⟩,
    ⟨234, true, ((mkRat (110311) 250000))⟩,
    ⟨26, true, ((mkRat (166243) 1000000))⟩,
    ⟨267, true, ((mkRat (303577) 1000000))⟩,
    ⟨268, true, ((mkRat (103471) 500000))⟩,
    ⟨138, true, ((mkRat (234167) 500000))⟩,
    ⟨368, true, ((mkRat (10401) 40000))⟩,
    ⟨346, true, ((mkRat (195457) 500000))⟩,
    ⟨238, false, ((mkRat (7441) 31250))⟩,
    ⟨249, true, ((mkRat (129697) 500000))⟩,
    ⟨479, true, ((mkRat (257241) 1000000))⟩,
    ⟨13, false, ((mkRat (254157) 500000))⟩,
    ⟨89, true, ((mkRat (27457) 125000))⟩,
    ⟨289, true, ((mkRat (6739) 31250))⟩,
    ⟨12, false, ((mkRat (41149) 125000))⟩,
    ⟨24, false, ((mkRat (678717) 1000000))⟩,
    ⟨36, true, ((mkRat (33001) 200000))⟩,
    ⟨46, false, ((mkRat (209737) 500000))⟩,
    ⟨28, true, ((mkRat (93237) 200000))⟩,
    ⟨38, true, ((mkRat (51803) 100000))⟩,
    ⟨48, false, ((mkRat (32061) 40000))⟩,
    ⟨48, true, ((mkRat (373117) 500000))⟩,
    ⟨123, true, ((mkRat (40269) 125000))⟩,
    ⟨238, true, ((mkRat (189471) 1000000))⟩,
    ⟨124, true, ((mkRat (475959) 1000000))⟩,
    ⟨124, false, ((mkRat (531111) 1000000))⟩,
    ⟨148, true, ((mkRat (22363) 50000))⟩,
    ⟨167, true, ((mkRat (114669) 250000))⟩,
    ⟨178, true, ((mkRat (146009) 500000))⟩,
    ⟨237, true, ((mkRat (300183) 1000000))⟩,
    ⟨234, false, ((mkRat (500873) 1000000))⟩,
    ⟨248, true, ((mkRat (284021) 500000))⟩,
    ⟨348, true, ((mkRat (336283) 1000000))⟩,
    ⟨379, true, ((mkRat (349301) 1000000))⟩,
    ⟨468, true, ((mkRat (447311) 1000000))⟩,
    ⟨368, true, ((mkRat (5409) 20000))⟩,
    ⟨389, true, ((mkRat (152263) 1000000))⟩,
    ⟨689, true, ((mkRat (69629) 500000))⟩,
    ⟨467, false, ((mkRat (319207) 500000))⟩,
    ⟨146, true, ((mkRat (146973) 500000))⟩,
    ⟨236, true, ((mkRat (70121) 500000))⟩,
    ⟨346, false, ((mkRat (85693) 200000))⟩,
    ⟨138, false, ((mkRat (251087) 500000))⟩,
    ⟨238, true, ((mkRat (192231) 1000000))⟩,
    ⟨248, false, ((mkRat (148387) 250000))⟩,
    ⟨348, false, ((mkRat (363167) 1000000))⟩,
    ⟨468, false, ((mkRat (18863) 40000))⟩,
    ⟨139, false, ((mkRat (27169) 62500))⟩,
    ⟨149, true, ((mkRat (135019) 500000))⟩,
    ⟨389, true, ((mkRat (76149) 500000))⟩,
    ⟨169, true, ((mkRat (57977) 250000))⟩,
    ⟨269, true, ((mkRat (135307) 1000000))⟩,
    ⟨49, true, ((mkRat (6831) 15625))⟩,
    ⟨469, true, ((mkRat (214653) 1000000))⟩,
    ⟨389, true, ((mkRat (152641) 1000000))⟩,
    ⟨47, true, ((mkRat (31497) 40000))⟩,
    ⟨123, true, ((mkRat (163121) 500000))⟩,
    ⟨124, true, ((mkRat (239973) 500000))⟩,
    ⟨129, true, ((mkRat (92043) 200000))⟩,
    ⟨148, true, ((mkRat (228019) 500000))⟩,
    ⟨347, true, ((mkRat (706111) 1000000))⟩,
    ⟨348, true, ((mkRat (338641) 1000000))⟩,
    ⟨134, true, ((mkRat (310769) 500000))⟩,
    ⟨138, false, ((mkRat (501773) 1000000))⟩,
    ⟨238, true, ((mkRat (52793) 250000))⟩,
    ⟨12, true, ((mkRat (291947) 1000000))⟩,
    ⟨24, true, ((mkRat (324103) 500000))⟩,
    ⟨234, true, ((mkRat (60219) 125000))⟩,
    ⟨247, true, ((mkRat (106487) 125000))⟩]
theorem mmmm_node_rpppmmmppEndRecords_eq : mmmm_node_rpppmmmppEndRecords = mmmm_node_rpppmmmppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rpppmmmppEndArea0_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (0,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea1_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (12,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea2_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (24,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea3_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (36,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea4_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (48,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea5_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (60,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea6_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (72,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea7_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (84,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea8_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (96,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea9_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (108,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea10_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (120,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea11_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (132,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea12_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (144,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea13_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (156,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea14_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (168,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea15_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (180,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea16_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (192,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea17_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (204,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea18_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (216,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea19_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (228,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea20_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (240,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea21_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (252,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea22_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (264,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea23_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (276,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea24_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (288,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea25_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (300,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea26_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (312,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea27_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (324,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea28_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (336,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea29_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (348,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea30_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (360,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea31_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (372,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea32_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (384,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea33_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (396,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea34_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (408,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea35_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (420,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea36_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (432,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea37_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (444,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea38_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (456,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea39_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (468,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea40_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (480,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea41_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (492,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea42_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (504,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea43_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (516,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea44_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (528,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea45_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (540,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea46_checked :
    mmmm_node_rpppmmmppEnd.area.checkSlice .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 mmmm_node_rpppmmmppEndRecords (552,6) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmppEndArea_checked :
    mmmm_node_rpppmmmppEnd.area.check .mmmm mmmm_node_rpppmmmppEndInput mmmm_node_rpppmmmppEndFacts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rpppmmmppEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 6)] mmmm_node_rpppmmmppEndRecords_eq (by decide +kernel) mmmm_node_rpppmmmppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmmppEndArea0_checked, mmmm_node_rpppmmmppEndArea1_checked, mmmm_node_rpppmmmppEndArea2_checked, mmmm_node_rpppmmmppEndArea3_checked, mmmm_node_rpppmmmppEndArea4_checked, mmmm_node_rpppmmmppEndArea5_checked, mmmm_node_rpppmmmppEndArea6_checked, mmmm_node_rpppmmmppEndArea7_checked, mmmm_node_rpppmmmppEndArea8_checked, mmmm_node_rpppmmmppEndArea9_checked, mmmm_node_rpppmmmppEndArea10_checked, mmmm_node_rpppmmmppEndArea11_checked, mmmm_node_rpppmmmppEndArea12_checked, mmmm_node_rpppmmmppEndArea13_checked, mmmm_node_rpppmmmppEndArea14_checked, mmmm_node_rpppmmmppEndArea15_checked, mmmm_node_rpppmmmppEndArea16_checked, mmmm_node_rpppmmmppEndArea17_checked, mmmm_node_rpppmmmppEndArea18_checked, mmmm_node_rpppmmmppEndArea19_checked, mmmm_node_rpppmmmppEndArea20_checked, mmmm_node_rpppmmmppEndArea21_checked, mmmm_node_rpppmmmppEndArea22_checked, mmmm_node_rpppmmmppEndArea23_checked, mmmm_node_rpppmmmppEndArea24_checked, mmmm_node_rpppmmmppEndArea25_checked, mmmm_node_rpppmmmppEndArea26_checked, mmmm_node_rpppmmmppEndArea27_checked, mmmm_node_rpppmmmppEndArea28_checked, mmmm_node_rpppmmmppEndArea29_checked, mmmm_node_rpppmmmppEndArea30_checked, mmmm_node_rpppmmmppEndArea31_checked, mmmm_node_rpppmmmppEndArea32_checked, mmmm_node_rpppmmmppEndArea33_checked, mmmm_node_rpppmmmppEndArea34_checked, mmmm_node_rpppmmmppEndArea35_checked, mmmm_node_rpppmmmppEndArea36_checked, mmmm_node_rpppmmmppEndArea37_checked, mmmm_node_rpppmmmppEndArea38_checked, mmmm_node_rpppmmmppEndArea39_checked, mmmm_node_rpppmmmppEndArea40_checked, mmmm_node_rpppmmmppEndArea41_checked, mmmm_node_rpppmmmppEndArea42_checked, mmmm_node_rpppmmmppEndArea43_checked, mmmm_node_rpppmmmppEndArea44_checked, mmmm_node_rpppmmmppEndArea45_checked, mmmm_node_rpppmmmppEndArea46_checked]

theorem mmmm_node_rpppmmmppEnd_checked : mmmm_node_rpppmmmppEnd.check .mmmm mmmm_node_rpppmmmppEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))) = true := by
  apply AreaLeaf.check_of_parts mmmm_node_rpppmmmppEndSigns_checked mmmm_node_rpppmmmppEndArea_checked
  rw [← mmmm_node_rpppmmmppEndRecords_eq]
  decide +kernel

def mmmm_node_rpppmmmpp : Branch :=
  .refine mmmm_node_rpppmmmppStage0 (.area mmmm_node_rpppmmmppEnd)

theorem mmmm_node_rpppmmmpp_checked : mmmm_node_rpppmmmpp.check .mmmm [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205047) 1000000), (mkRat (834421) 1000000)), ((mkRat (1778) 15625), (mkRat (582673) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (825791) 1000000)), ((mkRat (191877) 500000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821177) 1000000))] (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))) = true := by
  change mmmm_node_rpppmmmppStage0.check .mmmm mmmm_node_rpppmmmppStage0Input (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))) && (mmmm_node_rpppmmmppEnd.check .mmmm mmmm_node_rpppmmmppEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))))))))) = true
  rw [mmmm_node_rpppmmmppStage0_checked, mmmm_node_rpppmmmppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
