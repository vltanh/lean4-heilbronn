module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppmmmmppmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmmmppmpStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-13223675489) 200000000000)),
    .box (0, 4, 6) false ((mkRat (-44530838903) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-22597137509) 250000000000)),
    .box (1, 5, 7) true ((mkRat (2121380297) 50000000000)),
    .box (1, 5, 8) true ((mkRat (14725885713) 500000000000)),
    .box (1, 6, 7) true ((mkRat (-2621839241) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-1564770547) 125000000000)),
    .box (1, 7, 9) false ((mkRat (78505316787) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (2630145939) 50000000000)),
    .box (2, 5, 7) false ((mkRat (21657891009) 250000000000)),
    .box (3, 5, 8) false ((mkRat (645022647) 100000000000)),
    .box (4, 5, 7) true ((mkRat (-10641410977) 500000000000)),
    .box (4, 6, 7) true ((mkRat (45865528913) 1000000000000)),
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(4, 6, 7), [], 2, ((2, 6, 7), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 2, ((2, 6, 8), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨2, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨5, 0, 7, 8, 9⟩ ((5, 8, 9), false)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (6600287) 15625000))),
    (.floor (0, 1, 8) false, ((mkRat (16385687) 50000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (876606532663) 1000000000000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (964971) 1000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (297501524271) 1000000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (964971) 1000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (85068948447) 100000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (3870021639) 3906250000))),
    (.cap (0, 3, 7) true .box, ((mkRat (6429316029) 7812500000))),
    (.cap (0, 3, 8) true .box, ((mkRat (5965776801) 6250000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (50224144357) 62500000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (143261401) 250000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (226773197) 250000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (13014260247) 15625000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (22176304473) 31250000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (34395828699) 50000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [49, 8, 13], ⟨areaIndex (3, 4, 5), false, ((mkRat (309363) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [50, 41, 19], ⟨areaIndex (0, 3, 9), false, ((mkRat (636953) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [5, 13, 6, 8, 49], ⟨areaIndex (0, 2, 5), true, ((mkRat (25521) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [7, 18, 10, 14, 51], ⟨areaIndex (0, 4, 7), true, ((mkRat (288259) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [10, 17, 9, 19, 59], ⟨areaIndex (0, 6, 7), true, ((mkRat (28727) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [20, 27, 21, 24, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (57209) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [38, 0, 63, 12, 49], ⟨areaIndex (1, 3, 9), true, ((mkRat (97367) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [33, 7, 38, 5, 59], ⟨areaIndex (2, 3, 4), true, ((mkRat (141569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [37, 10, 40, 7, 51], ⟨areaIndex (3, 4, 7), true, ((mkRat (288259) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [40, 12, 42, 10, 51], ⟨areaIndex (3, 7, 9), true, ((mkRat (237) 2500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [37, 1, 27, 7, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (133739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [65, 14, 37, 6, 49], ⟨areaIndex (2, 4, 8), true, ((mkRat (117653) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 8⟩), [69, 13, 34, 14, 47], ⟨areaIndex (4, 5, 8), true, ((mkRat (6459) 62500))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [20, 13, 30, 1, 22, 7, 47], ⟨areaIndex (1, 3, 5), true, ((mkRat (138261) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [21, 62, 35, 3, 23, 61, 48], ⟨areaIndex (1, 4, 6), true, ((mkRat (115379) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [7, 29, 66, 4, 10, 27, 55], ⟨areaIndex (0, 4, 7), true, ((mkRat (57757) 200000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 7 9), [67, 4, 19, 24, 12, 29, 50], ⟨areaIndex (1, 8, 9), true, ((mkRat (100809) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [7, 36, 13, 31, 8, 35, 58], ⟨areaIndex (0, 2, 6), true, ((mkRat (46919) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [66, 75, 73, 31, 10, 35, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (7343) 50000))⟩⟩,
    ⟨.relation (.six 4 8 0 3 7 9), [67, 14, 19, 37, 12, 43, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (95197) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [68, 15, 7, 28, 1, 39, 45], ⟨areaIndex (4, 5, 6), true, ((mkRat (21267) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 44, 37, 19, 14, 67, 51], ⟨areaIndex (4, 7, 9), true, ((mkRat (1403) 10000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [46, 6, 49], ⟨areaIndex (2, 3, 4), false, ((mkRat (148557) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [78, 13, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (58467) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [70, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (4521) 15625))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [35, 23, 72], ⟨areaIndex (1, 2, 4), true, ((mkRat (301379) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [42, 64, 74], ⟨areaIndex (1, 3, 8), true, ((mkRat (36397) 125000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [35, 36, 78], ⟨areaIndex (2, 4, 5), true, ((mkRat (58467) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [38, 67, 79], ⟨areaIndex (3, 4, 7), true, ((mkRat (3281) 10000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 42, 77], ⟨areaIndex (3, 4, 8), true, ((mkRat (281197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [45, 71, 8, 2, 82, 27, 87], ⟨areaIndex (4, 5, 8), true, ((mkRat (139269) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 3, true⟩, [47, 85, 13, 60, 5, 49], ⟨areaIndex (0, 3, 5), false, ((mkRat (18317) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 2, 3, true⟩, [47, 85, 13, 60, 46, 80], ⟨areaIndex (2, 3, 5), false, ((mkRat (447067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 4, false⟩, [47, 85, 13, 60, 7, 65], ⟨areaIndex (3, 4, 5), true, ((mkRat (279209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [47, 35, 81, 75, 12, 33, 38], ⟨areaIndex (3, 6, 9), true, ((mkRat (4437) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 4, true⟩, [48, 76, 62, 75, 1, 83, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (121147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [89, 39, 15, 9, 0, 71], ⟨areaIndex (1, 3, 6), true, ((mkRat (132049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [50, 67, 19, 12, 4, 84, 29], ⟨areaIndex (1, 8, 9), true, ((mkRat (142433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [50, 67, 19, 12, 82, 87, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (27377) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 4, false⟩, [53, 35, 93, 23, 1, 47], ⟨areaIndex (0, 4, 6), false, ((mkRat (636667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 4, true⟩, [90, 39, 36, 31, 6, 7, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (381029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 5, true⟩, [90, 39, 36, 31, 60, 8], ⟨areaIndex (0, 5, 6), true, ((mkRat (100509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [90, 39, 36, 31, 83, 68, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (72411) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 5, false⟩, [90, 39, 36, 31, 85, 91], ⟨areaIndex (4, 5, 6), true, ((mkRat (59447) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [39, 9, 99], ⟨areaIndex (0, 3, 5), true, ((mkRat (286509) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [92, 9, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (11877) 40000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [88, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (325269) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [31, 23, 94], ⟨areaIndex (1, 2, 3), true, ((mkRat (318049) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [35, 23, 100], ⟨areaIndex (1, 2, 4), true, ((mkRat (165411) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [42, 64, 95], ⟨areaIndex (1, 3, 8), true, ((mkRat (208) 625))⟩⟩,
    ⟨.relation (.fan (2, 4, 5) 6), [35, 36, 101], ⟨areaIndex (2, 4, 5), true, ((mkRat (152447) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 42, 96], ⟨areaIndex (3, 4, 8), true, ((mkRat (64577) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [5, 13, 6, 102, 49], ⟨areaIndex (0, 2, 5), true, ((mkRat (52357) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [105, 27, 106, 107, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (76991) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [38, 0, 111, 103, 49], ⟨areaIndex (1, 3, 9), true, ((mkRat (22259) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [40, 103, 42, 10, 51], ⟨areaIndex (3, 7, 9), true, ((mkRat (48273) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 5, 7⟩), [32, 91, 30, 86, 57], ⟨areaIndex (2, 3, 4), true, ((mkRat (85407) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 5⟩), [114, 13, 108, 7, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (73359) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 6⟩), [36, 102, 39, 110, 90], ⟨areaIndex (0, 5, 6), true, ((mkRat (51583) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 2, 3, 4, 6⟩), [108, 39, 36, 115, 90], ⟨areaIndex (4, 5, 6), true, ((mkRat (62233) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [39, 1, 28, 7, 94, 13, 97], ⟨areaIndex (1, 3, 5), true, ((mkRat (80461) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [109, 2, 104, 118, 11, 25, 49], ⟨areaIndex (1, 5, 8), true, ((mkRat (2317) 15625))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [7, 36, 13, 31, 102, 35, 58], ⟨areaIndex (0, 2, 6), true, ((mkRat (37761) 200000))⟩⟩,
    ⟨.relation (.six 3 5 1 2 4 6), [106, 39, 35, 118, 23, 115, 90], ⟨areaIndex (1, 4, 6), true, ((mkRat (32667) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 44, 109, 19, 104, 113, 51], ⟨areaIndex (4, 7, 9), true, ((mkRat (74883) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [119, 2, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (20893) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [39, 9, 116], ⟨areaIndex (0, 3, 5), true, ((mkRat (144583) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [35, 23, 121], ⟨areaIndex (1, 2, 4), true, ((mkRat (69867) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [42, 112, 95], ⟨areaIndex (1, 3, 8), true, ((mkRat (43341) 125000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [35, 36, 117], ⟨areaIndex (2, 4, 5), true, ((mkRat (155233) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [38, 113, 122], ⟨areaIndex (3, 4, 7), true, ((mkRat (21207) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [45, 118, 124, 2, 104, 27, 109], ⟨areaIndex (4, 5, 8), true, ((mkRat (153889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 3, true⟩, [47, 127, 13, 110, 5, 49], ⟨areaIndex (0, 3, 5), false, ((mkRat (567529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 2, 3, true⟩, [47, 127, 13, 110, 46, 80], ⟨areaIndex (2, 3, 5), false, ((mkRat (110373) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 4, false⟩, [47, 127, 13, 110, 7, 114], ⟨areaIndex (3, 4, 5), true, ((mkRat (149249) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [47, 35, 98, 120, 103, 33, 38], ⟨areaIndex (3, 6, 9), true, ((mkRat (112653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [49, 132, 13, 124, 5, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (211289) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [49, 132, 13, 124, 49], ⟨areaIndex (3, 4, 5), false, ((mkRat (7607) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [130, 39, 116, 9, 0, 118], ⟨areaIndex (1, 3, 6), true, ((mkRat (70047) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [50, 113, 19, 103, 123, 126, 29], ⟨areaIndex (1, 8, 9), true, ((mkRat (7499) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [50, 113, 19, 103, 104, 109, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (146227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 4, true⟩, [131, 39, 36, 31, 6, 7, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (192333) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 5, true⟩, [131, 39, 36, 31, 134, 124], ⟨areaIndex (0, 5, 6), true, ((mkRat (5271) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 4, true⟩, [131, 39, 36, 31, 80, 135], ⟨areaIndex (3, 4, 6), false, ((mkRat (477349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 5, false⟩, [131, 39, 36, 31, 127, 132], ⟨areaIndex (4, 5, 6), true, ((mkRat (128277) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [39, 9, 140], ⟨areaIndex (0, 3, 5), true, ((mkRat (14571) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [133, 9, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (298653) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [129, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (339889) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [31, 23, 136], ⟨areaIndex (1, 2, 3), true, ((mkRat (163047) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [42, 112, 137], ⟨areaIndex (1, 3, 8), true, ((mkRat (14171) 40000))⟩⟩,
    ⟨.relation (.fan (2, 4, 5) 6), [35, 36, 142], ⟨areaIndex (2, 4, 5), true, ((mkRat (314277) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 42, 138], ⟨areaIndex (3, 4, 8), true, ((mkRat (332227) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [5, 13, 6, 143, 49], ⟨areaIndex (0, 2, 5), true, ((mkRat (53217) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [146, 27, 125, 147, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (169869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [38, 0, 151, 144, 49], ⟨areaIndex (1, 3, 9), true, ((mkRat (1818) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [40, 144, 42, 10, 51], ⟨areaIndex (3, 7, 9), true, ((mkRat (48357) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 5, 7⟩), [32, 132, 30, 128, 57], ⟨areaIndex (2, 3, 4), true, ((mkRat (177969) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 5⟩), [154, 13, 148, 7, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (302649) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 6⟩), [36, 143, 39, 150, 131], ⟨areaIndex (0, 5, 6), true, ((mkRat (106227) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 2, 3, 4, 6⟩), [148, 39, 36, 155, 131], ⟨areaIndex (4, 5, 6), true, ((mkRat (25991) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [39, 1, 28, 7, 136, 13, 97], ⟨areaIndex (1, 3, 5), true, ((mkRat (162097) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [149, 2, 145, 158, 11, 25, 49], ⟨areaIndex (1, 5, 8), true, ((mkRat (151943) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [7, 36, 13, 31, 143, 35, 135], ⟨areaIndex (0, 2, 6), true, ((mkRat (192709) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 1 2 4 6), [125, 39, 35, 158, 23, 155, 131], ⟨areaIndex (1, 4, 6), true, ((mkRat (34297) 200000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 4 5), [6, 39, 148, 9, 13, 31, 141], ⟨areaIndex (0, 2, 5), true, ((mkRat (214557) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [159, 2, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (337943) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [39, 9, 156], ⟨areaIndex (0, 3, 5), true, ((mkRat (292227) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [35, 23, 161], ⟨areaIndex (1, 2, 4), true, ((mkRat (71497) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [42, 152, 137], ⟨areaIndex (1, 3, 8), true, ((mkRat (89833) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [35, 36, 157], ⟨areaIndex (2, 4, 5), true, ((mkRat (63191) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [45, 158, 164, 2, 145, 27, 149], ⟨areaIndex (4, 5, 8), true, ((mkRat (19691) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 2, true⟩, [47, 167, 13, 162, 47], ⟨areaIndex (0, 2, 5), false, ((mkRat (34751) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 3, true⟩, [47, 167, 13, 162, 5, 49], ⟨areaIndex (0, 3, 5), false, ((mkRat (561893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 2, 3, true⟩, [47, 167, 13, 162, 46, 80], ⟨areaIndex (2, 3, 5), false, ((mkRat (109951) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 4, false⟩, [47, 167, 13, 162, 7, 154], ⟨areaIndex (3, 4, 5), true, ((mkRat (152087) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [47, 35, 139, 160, 144, 33, 38], ⟨areaIndex (3, 6, 9), true, ((mkRat (5641) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [49, 172, 13, 164, 49], ⟨areaIndex (3, 4, 5), false, ((mkRat (605499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [170, 39, 156, 9, 0, 158], ⟨areaIndex (1, 3, 6), true, ((mkRat (70847) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [50, 153, 19, 144, 163, 166, 29], ⟨areaIndex (1, 8, 9), true, ((mkRat (151883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [50, 153, 19, 144, 145, 149, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (149049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 2, true⟩, [171, 39, 36, 31, 46, 169], ⟨areaIndex (0, 2, 6), false, ((mkRat (191889) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 4, true⟩, [171, 39, 36, 31, 6, 7, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (77157) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 5, true⟩, [171, 39, 36, 31, 162, 164], ⟨areaIndex (0, 5, 6), true, ((mkRat (107163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 4, true⟩, [171, 39, 36, 31, 80, 174], ⟨areaIndex (3, 4, 6), false, ((mkRat (475079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 5, false⟩, [171, 39, 36, 31, 167, 172], ⟨areaIndex (4, 5, 6), true, ((mkRat (131131) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (185451999811) 250000000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (8519063343) 15625000000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [146, 53], ⟨areaIndex (2, 3, 4), true, ((mkRat (181291) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [39, 9, 180], ⟨areaIndex (0, 3, 5), true, ((mkRat (293163) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [173, 9, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (14941) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [168, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (42941) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [31, 23, 175], ⟨areaIndex (1, 2, 3), true, ((mkRat (163847) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [42, 152, 176], ⟨areaIndex (1, 3, 8), true, ((mkRat (72247) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 5) 6), [35, 36, 182], ⟨areaIndex (2, 4, 5), true, ((mkRat (317131) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 42, 177], ⟨areaIndex (3, 4, 8), true, ((mkRat (335049) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [187, 27, 165, 188, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (175959) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [38, 0, 191, 185, 49], ⟨areaIndex (1, 3, 9), true, ((mkRat (59109) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [40, 185, 42, 10, 51], ⟨areaIndex (3, 7, 9), true, ((mkRat (96731) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 5⟩), [183, 13, 189, 7, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (152781) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 6⟩), [36, 184, 39, 162, 171], ⟨areaIndex (0, 5, 6), true, ((mkRat (107361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 2, 3, 4, 6⟩), [189, 39, 36, 194, 171], ⟨areaIndex (4, 5, 6), true, ((mkRat (131673) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [39, 1, 28, 7, 175, 13, 97], ⟨areaIndex (1, 3, 5), true, ((mkRat (162331) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [190, 2, 186, 197, 11, 25, 49], ⟨areaIndex (1, 5, 8), true, ((mkRat (38221) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [7, 36, 13, 31, 184, 35, 178], ⟨areaIndex (3, 4, 5), true, ((mkRat (306003) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [7, 36, 13, 31, 184, 35, 174], ⟨areaIndex (0, 2, 6), true, ((mkRat (193951) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 1 2 4 6), [165, 39, 35, 197, 23, 199, 171], ⟨areaIndex (1, 4, 6), true, ((mkRat (1397) 8000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 4 5), [6, 39, 189, 9, 13, 31, 181], ⟨areaIndex (0, 2, 5), true, ((mkRat (216141) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [198, 2, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (84721) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [39, 9, 195], ⟨areaIndex (0, 3, 5), true, ((mkRat (293361) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [35, 23, 201], ⟨areaIndex (1, 2, 4), true, ((mkRat (577) 1600))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [42, 192, 176], ⟨areaIndex (1, 3, 8), true, ((mkRat (363101) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [35, 36, 196], ⟨areaIndex (2, 4, 5), true, ((mkRat (317673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [45, 197, 204, 2, 186, 27, 190], ⟨areaIndex (4, 5, 8), true, ((mkRat (19809) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 2, true⟩, [47, 207, 13, 202, 47], ⟨areaIndex (0, 2, 5), false, ((mkRat (277149) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 3, true⟩, [47, 207, 13, 202, 5, 49], ⟨areaIndex (0, 3, 5), false, ((mkRat (560129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 2, 3, true⟩, [47, 207, 13, 202, 46, 80], ⟨areaIndex (2, 3, 5), false, ((mkRat (17571) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 4, false⟩, [47, 207, 13, 202, 7, 183], ⟨areaIndex (3, 4, 5), true, ((mkRat (61211) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [47, 35, 179, 200, 185, 33, 38], ⟨areaIndex (3, 6, 9), true, ((mkRat (28209) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [49, 212, 13, 204, 49], ⟨areaIndex (3, 4, 5), false, ((mkRat (120873) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [210, 39, 195, 9, 0, 197], ⟨areaIndex (1, 3, 6), true, ((mkRat (142179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [50, 193, 19, 185, 203, 206, 29], ⟨areaIndex (1, 8, 9), true, ((mkRat (6097) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [50, 193, 19, 185, 186, 190, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (749) 5000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 2, true⟩, [211, 39, 36, 31, 46, 209], ⟨areaIndex (0, 2, 6), false, ((mkRat (19129) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 4, true⟩, [211, 39, 36, 31, 6, 7, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (193069) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 5, true⟩, [211, 39, 36, 31, 202, 204], ⟨areaIndex (0, 5, 6), true, ((mkRat (107867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 4, true⟩, [211, 39, 36, 31, 80, 214], ⟨areaIndex (3, 4, 6), false, ((mkRat (118567) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 5, false⟩, [211, 39, 36, 31, 207, 212], ⟨areaIndex (4, 5, 6), true, ((mkRat (132051) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (185451999811) 250000000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (8519063343) 15625000000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [187, 53], ⟨areaIndex (2, 3, 4), true, ((mkRat (182181) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [39, 9, 220], ⟨areaIndex (0, 3, 5), true, ((mkRat (293867) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [213, 9, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (74709) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [208, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (43059) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [31, 23, 215], ⟨areaIndex (1, 2, 3), true, ((mkRat (328179) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [42, 192, 216], ⟨areaIndex (1, 3, 8), true, ((mkRat (363643) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 5) 6), [35, 36, 222], ⟨areaIndex (2, 4, 5), true, ((mkRat (318051) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 42, 217], ⟨areaIndex (3, 4, 8), true, ((mkRat (1679) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [227, 27, 205, 228, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (178217) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [38, 0, 231, 225, 49], ⟨areaIndex (1, 3, 9), true, ((mkRat (59451) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [40, 225, 42, 10, 51], ⟨areaIndex (3, 7, 9), true, ((mkRat (24183) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 5⟩), [223, 13, 229, 7, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (76621) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 6⟩), [36, 224, 39, 202, 211], ⟨areaIndex (0, 5, 6), true, ((mkRat (4319) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 2, 3, 4, 6⟩), [229, 39, 36, 234, 211], ⟨areaIndex (4, 5, 6), true, ((mkRat (132221) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [39, 1, 28, 7, 215, 13, 97], ⟨areaIndex (1, 3, 5), true, ((mkRat (81201) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [230, 2, 226, 237, 11, 25, 49], ⟨areaIndex (1, 5, 8), true, ((mkRat (76567) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [7, 36, 13, 31, 224, 35, 218], ⟨areaIndex (3, 4, 5), true, ((mkRat (307133) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [7, 36, 13, 31, 224, 35, 214], ⟨areaIndex (0, 2, 6), true, ((mkRat (194423) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 1 2 4 6), [205, 39, 35, 237, 23, 239, 211], ⟨areaIndex (1, 4, 6), true, ((mkRat (35151) 200000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 4 5), [6, 39, 229, 9, 13, 31, 221], ⟨areaIndex (0, 2, 5), true, ((mkRat (216691) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [238, 2, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (169567) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [39, 9, 235], ⟨areaIndex (0, 3, 5), true, ((mkRat (11759) 40000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [35, 23, 241], ⟨areaIndex (1, 2, 4), true, ((mkRat (72351) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [42, 232, 216], ⟨areaIndex (1, 3, 8), true, ((mkRat (364327) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [35, 36, 236], ⟨areaIndex (2, 4, 5), true, ((mkRat (318221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [45, 237, 244, 2, 226, 27, 230], ⟨areaIndex (4, 5, 8), true, ((mkRat (79361) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 2, true⟩, [47, 247, 13, 242, 47], ⟨areaIndex (0, 2, 5), false, ((mkRat (443) 800))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 3, true⟩, [47, 247, 13, 242, 5, 49], ⟨areaIndex (0, 3, 5), false, ((mkRat (559567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 2, 3, true⟩, [47, 247, 13, 242, 46, 80], ⟨areaIndex (2, 3, 5), false, ((mkRat (439107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [47, 35, 219, 240, 225, 33, 38], ⟨areaIndex (3, 6, 9), true, ((mkRat (112837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [49, 239, 13, 244, 49], ⟨areaIndex (3, 4, 5), false, ((mkRat (603751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [250, 39, 235, 9, 0, 237], ⟨areaIndex (1, 3, 6), true, ((mkRat (142333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [50, 233, 19, 225, 243, 246, 29], ⟨areaIndex (1, 8, 9), true, ((mkRat (152593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [50, 233, 19, 225, 226, 230, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (37499) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 2, true⟩, [251, 39, 36, 31, 46, 249], ⟨areaIndex (0, 2, 6), false, ((mkRat (191099) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 5, true⟩, [251, 39, 36, 31, 242, 244], ⟨areaIndex (0, 5, 6), true, ((mkRat (21631) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 4, true⟩, [251, 39, 36, 31, 80, 253], ⟨areaIndex (3, 4, 6), false, ((mkRat (59233) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 5, false⟩, [251, 39, 36, 31, 247, 239], ⟨areaIndex (4, 5, 6), true, ((mkRat (26489) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [39, 9, 258], ⟨areaIndex (0, 3, 5), true, ((mkRat (58831) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [252, 9, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (298837) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [248, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (172361) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [31, 23, 254], ⟨areaIndex (1, 2, 3), true, ((mkRat (328333) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [42, 232, 255], ⟨areaIndex (1, 3, 8), true, ((mkRat (72899) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 5) 6), [35, 36, 260], ⟨areaIndex (2, 4, 5), true, ((mkRat (63689) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 42, 256], ⟨areaIndex (3, 4, 8), true, ((mkRat (83999) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [264, 27, 245, 265, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (7161) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [38, 0, 268, 262, 49], ⟨areaIndex (1, 3, 9), true, ((mkRat (59573) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 6⟩), [36, 261, 39, 242, 251], ⟨areaIndex (0, 5, 6), true, ((mkRat (108193) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 2, 3, 4, 6⟩), [266, 39, 36, 239, 251], ⟨areaIndex (4, 5, 6), true, ((mkRat (132493) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [39, 1, 28, 7, 254, 13, 97], ⟨areaIndex (1, 3, 5), true, ((mkRat (20303) 125000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [267, 2, 263, 272, 11, 25, 49], ⟨areaIndex (1, 5, 8), true, ((mkRat (153201) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [7, 36, 13, 31, 261, 35, 257], ⟨areaIndex (3, 4, 5), true, ((mkRat (30751) 100000))⟩⟩,
    ⟨.relation (.six 3 5 1 2 4 6), [245, 39, 35, 272, 23, 274, 251], ⟨areaIndex (1, 4, 6), true, ((mkRat (88073) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 4 5), [6, 39, 266, 9, 13, 31, 259], ⟨areaIndex (0, 2, 5), true, ((mkRat (216953) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [273, 2, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (339201) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [39, 9, 270], ⟨areaIndex (0, 3, 5), true, ((mkRat (294193) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [35, 23, 275], ⟨areaIndex (1, 2, 4), true, ((mkRat (181073) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [42, 269, 255], ⟨areaIndex (1, 3, 8), true, ((mkRat (364739) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [35, 36, 271], ⟨areaIndex (2, 4, 5), true, ((mkRat (318493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [45, 272, 278, 2, 263, 27, 267], ⟨areaIndex (4, 5, 8), true, ((mkRat (39697) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 2, true⟩, [47, 281, 13, 276, 47], ⟨areaIndex (0, 2, 5), false, ((mkRat (276739) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 3, true⟩, [47, 281, 13, 276, 5, 49], ⟨areaIndex (0, 3, 5), false, ((mkRat (69911) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 2, 3, true⟩, [47, 281, 13, 276, 46, 80], ⟨areaIndex (2, 3, 5), false, ((mkRat (439023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [49, 274, 13, 278, 49], ⟨areaIndex (3, 4, 5), false, ((mkRat (603533) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [284, 39, 270, 9, 0, 272], ⟨areaIndex (1, 3, 6), true, ((mkRat (17801) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [50, 233, 19, 262, 277, 280, 29], ⟨areaIndex (1, 8, 9), true, ((mkRat (152647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [50, 233, 19, 262, 263, 267, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (4689) 31250))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 2, true⟩, [285, 39, 36, 31, 46, 283], ⟨areaIndex (0, 2, 6), false, ((mkRat (382009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 5, true⟩, [285, 39, 36, 31, 276, 278], ⟨areaIndex (0, 5, 6), true, ((mkRat (54139) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 4, true⟩, [285, 39, 36, 31, 80, 286], ⟨areaIndex (3, 4, 6), false, ((mkRat (236857) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 5, false⟩, [285, 39, 36, 31, 281, 274], ⟨areaIndex (4, 5, 6), true, ((mkRat (2072) 15625))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [39, 9, 291], ⟨areaIndex (0, 3, 5), true, ((mkRat (147139) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [282, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (86197) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [31, 23, 287], ⟨areaIndex (1, 2, 3), true, ((mkRat (41051) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [42, 269, 288], ⟨areaIndex (1, 3, 8), true, ((mkRat (364793) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 5) 6), [35, 36, 293], ⟨areaIndex (2, 4, 5), true, ((mkRat (19913) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 42, 289], ⟨areaIndex (3, 4, 8), true, ((mkRat (21003) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [296, 27, 279, 297, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (179309) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [38, 0, 300, 262, 49], ⟨areaIndex (1, 3, 9), true, ((mkRat (119231) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 6⟩), [36, 294, 39, 276, 285], ⟨areaIndex (0, 5, 6), true, ((mkRat (13537) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 2, 3, 4, 6⟩), [298, 39, 36, 274, 285], ⟨areaIndex (4, 5, 6), true, ((mkRat (132633) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [39, 1, 28, 7, 287, 13, 97], ⟨areaIndex (1, 3, 5), true, ((mkRat (32487) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [299, 2, 295, 304, 11, 25, 49], ⟨areaIndex (1, 5, 8), true, ((mkRat (153221) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [7, 36, 13, 31, 294, 35, 290], ⟨areaIndex (3, 4, 5), true, ((mkRat (76923) 250000))⟩⟩,
    ⟨.relation (.six 3 5 1 2 4 6), [279, 39, 35, 304, 23, 306, 285], ⟨areaIndex (1, 4, 6), true, ((mkRat (176303) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 4 5), [6, 39, 298, 9, 13, 31, 292], ⟨areaIndex (0, 2, 5), true, ((mkRat (108527) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 44, 299, 19, 295, 233, 51], ⟨areaIndex (4, 7, 9), true, ((mkRat (15309) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [305, 2, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (339221) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [39, 9, 302], ⟨areaIndex (0, 3, 5), true, ((mkRat (36787) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [35, 23, 307], ⟨areaIndex (1, 2, 4), true, ((mkRat (362303) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [42, 301, 288], ⟨areaIndex (1, 3, 8), true, ((mkRat (182439) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [35, 36, 303], ⟨areaIndex (2, 4, 5), true, ((mkRat (318633) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [38, 233, 309], ⟨areaIndex (3, 4, 7), true, ((mkRat (171411) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [45, 304, 311, 2, 295, 27, 299], ⟨areaIndex (4, 5, 8), true, ((mkRat (158807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 2, true⟩, [47, 314, 13, 308, 47], ⟨areaIndex (0, 2, 5), false, ((mkRat (276669) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 3, true⟩, [47, 314, 13, 308, 5, 49], ⟨areaIndex (0, 3, 5), false, ((mkRat (69893) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 2, 3, true⟩, [47, 314, 13, 308, 46, 80], ⟨areaIndex (2, 3, 5), false, ((mkRat (21949) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [49, 306, 13, 311, 49], ⟨areaIndex (3, 4, 5), false, ((mkRat (60343) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [318, 39, 302, 9, 0, 304], ⟨areaIndex (1, 3, 6), true, ((mkRat (142447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [50, 233, 19, 262, 310, 313, 29], ⟨areaIndex (1, 8, 9), true, ((mkRat (30533) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [50, 233, 19, 262, 295, 299, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (75031) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 2, true⟩, [319, 39, 36, 31, 46, 317], ⟨areaIndex (0, 2, 6), false, ((mkRat (381911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 5, true⟩, [319, 39, 36, 31, 308, 311], ⟨areaIndex (0, 5, 6), true, ((mkRat (108331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 4, true⟩, [319, 39, 36, 31, 80, 320], ⟨areaIndex (3, 4, 6), false, ((mkRat (473641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 5, false⟩, [319, 39, 36, 31, 314, 306], ⟨areaIndex (4, 5, 6), true, ((mkRat (132689) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [39, 9, 325], ⟨areaIndex (0, 3, 5), true, ((mkRat (294331) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [316, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (344807) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [31, 23, 321], ⟨areaIndex (1, 2, 3), true, ((mkRat (328447) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [42, 301, 322], ⟨areaIndex (1, 3, 8), true, ((mkRat (11403) 31250))⟩⟩,
    ⟨.relation (.fan (2, 4, 5) 6), [35, 36, 327], ⟨areaIndex (2, 4, 5), true, ((mkRat (318689) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 42, 323], ⟨areaIndex (3, 4, 8), true, ((mkRat (168031) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [330, 27, 312, 331, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (179417) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [38, 0, 334, 262, 49], ⟨areaIndex (1, 3, 9), true, ((mkRat (3727) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 6⟩), [36, 328, 39, 308, 319], ⟨areaIndex (0, 5, 6), true, ((mkRat (108339) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 2, 3, 4, 6⟩), [332, 39, 36, 306, 319], ⟨areaIndex (4, 5, 6), true, ((mkRat (132701) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [39, 1, 28, 7, 321, 13, 97], ⟨areaIndex (1, 3, 5), true, ((mkRat (162441) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [333, 2, 329, 338, 11, 25, 49], ⟨areaIndex (1, 5, 8), true, ((mkRat (153227) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [7, 36, 13, 31, 328, 35, 324], ⟨areaIndex (3, 4, 5), true, ((mkRat (38473) 125000))⟩⟩,
    ⟨.relation (.six 3 5 1 2 4 6), [312, 39, 35, 338, 23, 340, 319], ⟨areaIndex (1, 4, 6), true, ((mkRat (1411) 8000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 4 5), [6, 39, 332, 9, 13, 31, 326], ⟨areaIndex (0, 2, 5), true, ((mkRat (217103) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 44, 333, 19, 329, 233, 51], ⟨areaIndex (4, 7, 9), true, ((mkRat (76547) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [339, 2, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (339227) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [315, 7, 50], ⟨areaIndex (0, 4, 7), true, ((mkRat (99119) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [39, 9, 336], ⟨areaIndex (0, 3, 5), true, ((mkRat (294339) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [35, 23, 341], ⟨areaIndex (1, 2, 4), true, ((mkRat (2899) 8000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [42, 335, 322], ⟨areaIndex (1, 3, 8), true, ((mkRat (364929) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [35, 36, 337], ⟨areaIndex (2, 4, 5), true, ((mkRat (318701) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [38, 233, 343], ⟨areaIndex (3, 4, 7), true, ((mkRat (171413) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [45, 338, 346, 2, 329, 27, 333], ⟨areaIndex (4, 5, 8), true, ((mkRat (158813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 2, true⟩, [47, 349, 13, 342, 47], ⟨areaIndex (0, 2, 5), false, ((mkRat (55327) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 3, true⟩, [47, 349, 13, 342, 5, 49], ⟨areaIndex (0, 3, 5), false, ((mkRat (279537) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 2, 3, true⟩, [47, 349, 13, 342, 46, 80], ⟨areaIndex (2, 3, 5), false, ((mkRat (438959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [49, 340, 13, 346, 49], ⟨areaIndex (3, 4, 5), false, ((mkRat (603387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [353, 39, 336, 9, 0, 338], ⟨areaIndex (1, 3, 6), true, ((mkRat (28493) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [50, 233, 19, 262, 344, 348, 29], ⟨areaIndex (1, 8, 9), true, ((mkRat (4771) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [50, 233, 19, 262, 329, 333, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (30013) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 2, true⟩, [354, 39, 36, 31, 46, 352], ⟨areaIndex (0, 2, 6), false, ((mkRat (47733) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 5, true⟩, [354, 39, 36, 31, 342, 346], ⟨areaIndex (0, 5, 6), true, ((mkRat (27089) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 4, true⟩, [354, 39, 36, 31, 80, 355], ⟨areaIndex (3, 4, 6), false, ((mkRat (473611) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 5, false⟩, [354, 39, 36, 31, 349, 340], ⟨areaIndex (4, 5, 6), true, ((mkRat (13273) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [39, 9, 360], ⟨areaIndex (0, 3, 5), true, ((mkRat (73589) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [351, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (344813) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [31, 23, 356], ⟨areaIndex (1, 2, 3), true, ((mkRat (65693) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [42, 335, 357], ⟨areaIndex (1, 3, 8), true, ((mkRat (45617) 125000))⟩⟩,
    ⟨.relation (.fan (2, 4, 5) 6), [35, 36, 362], ⟨areaIndex (2, 4, 5), true, ((mkRat (31873) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 42, 358], ⟨areaIndex (3, 4, 8), true, ((mkRat (67213) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 345, 6, 10, 49], ⟨areaIndex (0, 2, 7), true, ((mkRat (261681) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [365, 27, 347, 366, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (22433) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [38, 0, 370, 262, 49], ⟨areaIndex (1, 3, 9), true, ((mkRat (59639) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 6⟩), [36, 363, 39, 342, 354], ⟨areaIndex (0, 5, 6), true, ((mkRat (2709) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 2, 3, 4, 6⟩), [367, 39, 36, 340, 354], ⟨areaIndex (4, 5, 6), true, ((mkRat (2074) 15625))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [39, 1, 28, 7, 356, 13, 97], ⟨areaIndex (1, 3, 5), true, ((mkRat (162443) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [368, 2, 364, 374, 11, 25, 49], ⟨areaIndex (1, 5, 8), true, ((mkRat (153229) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [7, 36, 13, 31, 363, 35, 359], ⟨areaIndex (3, 4, 5), true, ((mkRat (76957) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [7, 36, 13, 31, 363, 35, 355], ⟨areaIndex (0, 2, 6), true, ((mkRat (97407) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [350, 377, 345, 31, 10, 35, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (10611) 62500))⟩⟩,
    ⟨.relation (.six 3 5 1 2 4 6), [347, 39, 35, 374, 23, 376, 354], ⟨areaIndex (1, 4, 6), true, ((mkRat (22051) 125000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 4 5), [6, 39, 367, 9, 13, 31, 361], ⟨areaIndex (0, 2, 5), true, ((mkRat (1737) 8000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 44, 368, 19, 364, 233, 51], ⟨areaIndex (4, 7, 9), true, ((mkRat (30619) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [375, 2, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (339229) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [350, 7, 50], ⟨areaIndex (0, 4, 7), true, ((mkRat (1239) 3125))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [39, 9, 372], ⟨areaIndex (0, 3, 5), true, ((mkRat (7359) 25000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [35, 23, 379], ⟨areaIndex (1, 2, 4), true, ((mkRat (45301) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [42, 371, 357], ⟨areaIndex (1, 3, 8), true, ((mkRat (7299) 20000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [35, 36, 373], ⟨areaIndex (2, 4, 5), true, ((mkRat (19921) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [38, 233, 381], ⟨areaIndex (3, 4, 7), true, ((mkRat (342827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 2, true⟩, [47, 387, 13, 380, 47], ⟨areaIndex (0, 2, 5), false, ((mkRat (110647) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 3, true⟩, [47, 387, 13, 380, 5, 49], ⟨areaIndex (0, 3, 5), false, ((mkRat (279519) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 2, 3, true⟩, [47, 387, 13, 380, 46, 80], ⟨areaIndex (2, 3, 5), false, ((mkRat (438949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [49, 376, 13, 384, 49], ⟨areaIndex (3, 4, 5), false, ((mkRat (301683) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [390, 39, 372, 9, 0, 374], ⟨areaIndex (1, 3, 6), true, ((mkRat (5699) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [50, 233, 19, 262, 382, 386, 29], ⟨areaIndex (1, 8, 9), true, ((mkRat (76337) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 2, true⟩, [391, 39, 36, 31, 46, 389], ⟨areaIndex (0, 2, 6), false, ((mkRat (4773) 12500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 4, true⟩, [391, 39, 36, 31, 6, 7, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (96589) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 5, true⟩, [391, 39, 36, 31, 380, 384], ⟨areaIndex (0, 5, 6), true, ((mkRat (6773) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 4, true⟩, [391, 39, 36, 31, 80, 392], ⟨areaIndex (3, 4, 6), false, ((mkRat (94719) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 5, false⟩, [391, 39, 36, 31, 387, 376], ⟨areaIndex (4, 5, 6), true, ((mkRat (132749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [56, 381, 233, 38, 31, 35, 378], ⟨areaIndex (2, 6, 9), true, ((mkRat (103061) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [39, 9, 397], ⟨areaIndex (0, 3, 5), true, ((mkRat (9199) 31250))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [42, 371, 394], ⟨areaIndex (1, 3, 8), true, ((mkRat (45619) 125000))⟩⟩,
    ⟨.relation (.fan (2, 4, 5) 6), [35, 36, 399], ⟨areaIndex (2, 4, 5), true, ((mkRat (318749) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 6⟩), [36, 401, 39, 380, 391], ⟨areaIndex (0, 5, 6), true, ((mkRat (108369) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 2, 3, 4, 6⟩), [403, 39, 36, 376, 391], ⟨areaIndex (4, 5, 6), true, ((mkRat (8297) 62500))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [39, 1, 28, 7, 393, 13, 97], ⟨areaIndex (1, 3, 5), true, ((mkRat (32489) 200000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [7, 36, 13, 31, 401, 35, 395], ⟨areaIndex (3, 4, 5), true, ((mkRat (6157) 20000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [7, 36, 13, 31, 401, 35, 392], ⟨areaIndex (0, 2, 6), true, ((mkRat (194823) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [388, 408, 383, 31, 10, 35, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (169779) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 1 2 4 6), [385, 39, 35, 406, 23, 407, 391], ⟨areaIndex (1, 4, 6), true, ((mkRat (22053) 125000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 4 5), [6, 39, 403, 9, 13, 31, 398], ⟨areaIndex (0, 2, 5), true, ((mkRat (13571) 62500))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [388, 404, 383, 39, 10, 405, 49], ⟨areaIndex (5, 6, 7), true, ((mkRat (167709) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 44, 402, 19, 382, 233, 51], ⟨areaIndex (1, 7, 9), true, ((mkRat (8597) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [28, 2, 404], ⟨areaIndex (0, 1, 6), true, ((mkRat (294369) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [400, 408, 17], ⟨areaIndex (0, 2, 9), true, ((mkRat (97721) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [35, 23, 410], ⟨areaIndex (1, 2, 4), true, ((mkRat (45303) 125000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [35, 36, 405], ⟨areaIndex (2, 4, 5), true, ((mkRat (9961) 31250))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [36, 409, 412], ⟨areaIndex (2, 5, 7), true, ((mkRat (53811) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 2, true⟩, [47, 417, 13, 411, 47], ⟨areaIndex (0, 2, 5), false, ((mkRat (553219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 3, true⟩, [47, 417, 13, 411, 5, 49], ⟨areaIndex (0, 3, 5), false, ((mkRat (279511) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 2, 3, true⟩, [47, 417, 13, 411, 46, 80], ⟨areaIndex (2, 3, 5), false, ((mkRat (13717) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 7, false⟩, [47, 35, 396, 408, 10, 32, 388], ⟨areaIndex (3, 6, 7), true, ((mkRat (2517) 12500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 2, true⟩, [421, 39, 36, 31, 46, 419], ⟨areaIndex (0, 2, 6), false, ((mkRat (95457) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [421, 39, 36, 31, 5, 420], ⟨areaIndex (0, 3, 6), false, ((mkRat (75609) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 4, true⟩, [421, 39, 36, 31, 6, 7, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (386359) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 369 (0, 2, 7) true, [((mkRat (-261681) 500000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 6 (0, 2, 4) true, [((mkRat (-347) 500), []), (1, [1])]⟩,
    ⟨.endpoint 10 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 416 (1, 2, 4) true, [((mkRat (-45303) 125000), []), (-1, [0, 1]), (1, [0, 3]), (1, [1])]⟩,
    ⟨.endpoint 40 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 43 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 29 (1, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [0, 8]), (1, [0, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 27 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 30 (2, 3, 5) true, [((mkRat (-279) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 408 (0, 2, 6) true, [((mkRat (-194823) 1000000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 423 (0, 2, 6) true, [((mkRat (95457) 250000), []), (-1, [1, 7])]⟩,
    ⟨.endpoint 422 (3, 6, 7) false, [((mkRat (-2517) 12500), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 414 (0, 1, 6) false, [((mkRat (-294369) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 38 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 415 (0, 2, 9) true, [((mkRat (-97721) 250000), []), (1, [1, 13])]⟩,
    ⟨.endpoint 381 (4, 7, 9) false, [((mkRat (-30619) 200000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 42 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 420 (0, 3, 5) true, [((mkRat (279511) 500000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 424 (0, 3, 6) true, [((mkRat (75609) 250000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 13 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 425 (0, 4, 6) false, [((mkRat (-386359) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 418 (2, 5, 7) false, [((mkRat (-53811) 125000), []), (-1, [1, 5]), (1, [1, 9]), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 417 (2, 4, 5) true, [((mkRat (-9961) 31250), []), (1, [1]), (-1, [1, 5]), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 406 (1, 3, 5) false, [((mkRat (-32489) 200000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (2, 3, 7, 5) [6, 9] false), [((mkRat (-93) 125), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 8]), (-1, [4, 9]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.relation (.quad (2, 3, 9, 5) [6] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 12]), (-1, [4, 13]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.endpoint 39 (3, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    ⟨.endpoint 413 (1, 7, 9) false, [((mkRat (-8597) 62500), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩],
    [⟨0, 2, true, ((mkRat (771) 8000))⟩,
    ⟨1, 1, true, ((mkRat (59367) 100000))⟩,
    ⟨2, 1, true, ((mkRat (347) 500))⟩,
    ⟨3, 2, false, ((mkRat (308163) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (37633) 50000))⟩,
    ⟨4, 3, true, ((mkRat (771) 8000))⟩,
    ⟨5, 3, true, ((mkRat (96747) 1000000))⟩,
    ⟨6, 10, false, ((mkRat (881559) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (881501) 1000000))⟩,
    ⟨7, 10, true, ((mkRat (472747) 1000000))⟩,
    ⟨8, 11, true, ((mkRat (162053) 200000))⟩,
    ⟨9, 0, false, ((mkRat (482277) 500000))⟩,
    ⟨10, 4, false, ((mkRat (527107) 1000000))⟩,
    ⟨10, 5, true, ((mkRat (67541) 200000))⟩,
    ⟨11, 7, true, ((mkRat (40379) 200000))⟩,
    ⟨12, 7, false, ((mkRat (110037) 200000))⟩,
    ⟨13, 6, false, ((mkRat (185883) 250000))⟩,
    ⟨14, 6, true, ((mkRat (152593) 500000))⟩,
    ⟨15, 12, true, ((mkRat (6372) 15625))⟩,
    ⟨15, 13, true, ((mkRat (41667) 125000))⟩,
    ⟨16, 13, true, ((mkRat (405073) 1000000))⟩,
    ⟨17, 13, false, ((mkRat (789699) 1000000))⟩,
    ⟨18, 12, false, ((mkRat (42831) 50000))⟩,
    ⟨19, 5, false, ((mkRat (721457) 1000000))⟩,
    ⟨20, 7, false, ((mkRat (265783) 500000))⟩,
    ⟨21, 4, true, ((mkRat (125671) 1000000))⟩,
    ⟨22, 6, true, ((mkRat (405891) 1000000))⟩,
    ⟨23, 4, false, ((mkRat (505283) 1000000))⟩,
    ⟨24, 4, false, ((mkRat (227753) 500000))⟩,
    ⟨25, 5, false, ((mkRat (35981) 50000))⟩,
    ⟨26, 1, false, ((mkRat (482277) 500000))⟩,
    ⟨27, 3, false, ((mkRat (40019) 100000))⟩,
    ⟨28, 4, false, ((mkRat (23271) 62500))⟩,
    ⟨29, 8, true, ((mkRat (304583) 500000))⟩,
    ⟨0, 2, true, ((mkRat (96417) 1000000))⟩,
    ⟨3, 2, false, ((mkRat (1539) 5000))⟩,
    ⟨3, 9, true, ((mkRat (752733) 1000000))⟩,
    ⟨5, 3, true, ((mkRat (96931) 1000000))⟩,
    ⟨6, 10, false, ((mkRat (440771) 500000))⟩,
    ⟨7, 9, false, ((mkRat (88147) 100000))⟩,
    ⟨7, 10, true, ((mkRat (236521) 500000))⟩,
    ⟨8, 11, true, ((mkRat (810689) 1000000))⟩,
    ⟨9, 0, false, ((mkRat (192837) 200000))⟩,
    ⟨10, 2, true, ((mkRat (51727) 500000))⟩,
    ⟨10, 5, true, ((mkRat (85023) 250000))⟩,
    ⟨11, 7, true, ((mkRat (100991) 500000))⟩,
    ⟨13, 6, false, ((mkRat (185297) 250000))⟩,
    ⟨15, 12, true, ((mkRat (412493) 1000000))⟩,
    ⟨16, 13, true, ((mkRat (6332) 15625))⟩,
    ⟨17, 13, false, ((mkRat (157811) 200000))⟩,
    ⟨18, 12, false, ((mkRat (428197) 500000))⟩,
    ⟨19, 5, false, ((mkRat (168407) 250000))⟩,
    ⟨20, 7, false, ((mkRat (265287) 500000))⟩,
    ⟨21, 4, true, ((mkRat (25193) 200000))⟩,
    ⟨22, 6, true, ((mkRat (405937) 1000000))⟩,
    ⟨26, 1, false, ((mkRat (192837) 200000))⟩,
    ⟨27, 3, false, ((mkRat (197727) 500000))⟩,
    ⟨28, 4, false, ((mkRat (35389) 100000))⟩,
    ⟨30, 13, true, ((mkRat (101943) 250000))⟩,
    ⟨29, 8, true, ((mkRat (306701) 500000))⟩,
    ⟨3, 2, false, ((mkRat (38203) 125000))⟩,
    ⟨3, 9, true, ((mkRat (378729) 500000))⟩,
    ⟨5, 3, true, ((mkRat (48547) 500000))⟩,
    ⟨6, 10, false, ((mkRat (440233) 500000))⟩,
    ⟨7, 9, false, ((mkRat (881283) 1000000))⟩,
    ⟨7, 10, true, ((mkRat (120133) 250000))⟩,
    ⟨7, 11, true, ((mkRat (406063) 500000))⟩,
    ⟨8, 11, true, ((mkRat (817493) 1000000))⟩,
    ⟨9, 0, false, ((mkRat (47853) 50000))⟩,
    ⟨10, 2, true, ((mkRat (32071) 250000))⟩,
    ⟨10, 5, true, ((mkRat (344427) 1000000))⟩,
    ⟨11, 7, true, ((mkRat (202059) 1000000))⟩,
    ⟨13, 6, false, ((mkRat (73259) 100000))⟩,
    ⟨15, 12, true, ((mkRat (6598) 15625))⟩,
    ⟨17, 13, false, ((mkRat (787687) 1000000))⟩,
    ⟨18, 12, false, ((mkRat (85499) 100000))⟩,
    ⟨31, 7, false, ((mkRat (250023) 500000))⟩,
    ⟨19, 5, false, ((mkRat (33359) 50000))⟩,
    ⟨21, 4, true, ((mkRat (126441) 1000000))⟩,
    ⟨22, 6, true, ((mkRat (405977) 1000000))⟩,
    ⟨32, 13, false, ((mkRat (78751) 100000))⟩,
    ⟨26, 1, false, ((mkRat (47853) 50000))⟩,
    ⟨27, 3, false, ((mkRat (189117) 500000))⟩,
    ⟨28, 4, false, ((mkRat (342893) 1000000))⟩,
    ⟨30, 13, true, ((mkRat (16587) 40000))⟩,
    ⟨29, 8, true, ((mkRat (628449) 1000000))⟩],
    [((mkRat (347) 500), (mkRat (47853) 50000)), ((mkRat (347) 500), (mkRat (47853) 50000)), ((mkRat (32071) 250000), (mkRat (38203) 125000)), ((mkRat (48547) 500000), (mkRat (189117) 500000)), ((mkRat (126441) 1000000), (mkRat (342893) 1000000)), ((mkRat (344427) 1000000), (mkRat (33359) 50000)), ((mkRat (405977) 1000000), (mkRat (73259) 100000)), ((mkRat (202059) 1000000), (mkRat (250023) 500000)), ((mkRat (628449) 1000000), 1), ((mkRat (378729) 500000), (mkRat (881283) 1000000)), ((mkRat (120133) 250000), (mkRat (440233) 500000)), ((mkRat (817493) 1000000), 1), ((mkRat (6598) 15625), (mkRat (85499) 100000)), ((mkRat (16587) 40000), (mkRat (78751) 100000))]⟩⟩

def bittt_node_rmpppmmmmppmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (-1917119203) 12500000000)),
    .box (0, 4, 6) false ((mkRat (-54210650309) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-6220447133) 50000000000)),
    .box (1, 5, 7) true ((mkRat (-12439347579) 500000000000)),
    .box (1, 5, 8) true ((mkRat (-28502446653) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (16890650437) 200000000000)),
    .box (1, 6, 7) true ((mkRat (-70491781053) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-58682231459) 500000000000)),
    .box (1, 7, 9) false ((mkRat (521198933) 7812500000)),
    .box (1, 8, 9) false ((mkRat (3785418873) 100000000000)),
    .box (2, 4, 5) true ((mkRat (1178418627) 25000000000)),
    .box (2, 5, 7) false ((mkRat (-111107244913) 500000000000)),
    .box (2, 5, 8) false ((mkRat (-144605934511) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (16696806579) 250000000000)),
    .box (3, 4, 5) true ((mkRat (-21559563459) 250000000000)),
    .box (3, 5, 8) false ((mkRat (-5941437231) 40000000000)),
    .box (3, 6, 8) false ((mkRat (4408541963) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-87472133797) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (7129311543) 200000000000)),
    .box (4, 6, 7) true ((mkRat (-19574888579) 500000000000)),
    .box (5, 6, 7) true ((mkRat (76202686629) 1000000000000)),
    .box (5, 6, 8) true ((mkRat (53813677143) 1000000000000)),
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(4, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 2, ((2, 6, 8), false)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 4, 5), [], 6, ((4, 5, 6), true)⟩ false ((mkRat (123221227771) 500000000000)),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨5, 0, 7, 8, 9⟩ ((5, 8, 9), false)],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (120409) 250000))),
    (.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 2, 5) true, ((mkRat (119516169) 500000000))),
    (.floor (0, 3, 4) true, ((mkRat (55275163249) 62500000000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (47853) 50000))),
    (.cap (0, 1, 4) false .box, ((mkRat (9049815801) 25000000000))),
    (.cap (0, 1, 6) false .box, ((mkRat (3505662927) 5000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (1828128159) 6250000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (47853) 50000))),
    (.cap (0, 3, 4) true .box, ((mkRat (123443049163) 125000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (162739910689) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (200165762121) 250000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (58647214557) 62500000000))),
    (.cap (0, 4, 6) false .box, ((mkRat (356485641727) 500000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (63120427) 125000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (138838689) 250000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (30526799959) 62500000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (47202091477) 125000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (657789053441) 1000000000000)))], #[⟨.relation (.fan (0, 3, 7) 9), [45, 34, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (76833) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [49, 28, 19], ⟨areaIndex (1, 4, 6), false, ((mkRat (73871) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [20, 3, 22, 1, 40], ⟨areaIndex (1, 3, 5), true, ((mkRat (104389) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 6⟩), [28, 0, 19, 5, 49], ⟨areaIndex (0, 2, 6), true, ((mkRat (24609) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [32, 1, 55, 9, 44], ⟨areaIndex (1, 3, 6), true, ((mkRat (57031) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [26, 7, 31, 4, 53], ⟨areaIndex (2, 3, 4), true, ((mkRat (147883) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [33, 11, 35, 10, 46], ⟨areaIndex (3, 7, 9), true, ((mkRat (96433) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 5⟩), [58, 12, 27, 7, 42], ⟨areaIndex (3, 4, 5), true, ((mkRat (272189) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [58, 13, 30, 5, 43], ⟨areaIndex (2, 4, 8), true, ((mkRat (237847) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 8⟩), [61, 12, 27, 13, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (20889) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 2, 3, 4, 6⟩), [27, 32, 29, 60, 51], ⟨areaIndex (4, 5, 6), true, ((mkRat (135747) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [32, 2, 22, 7, 57, 12, 47], ⟨areaIndex (1, 3, 5), true, ((mkRat (14237) 100000))⟩⟩,
    ⟨.relation (.six 0 4 2 3 5 6), [32, 5, 29, 7, 24, 12, 51], ⟨areaIndex (0, 4, 6), true, ((mkRat (82327) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [8, 19, 32, 0, 9, 18, 48], ⟨areaIndex (0, 5, 6), true, ((mkRat (31443) 200000))⟩⟩,
    ⟨.relation (.six 3 5 1 2 4 6), [17, 32, 28, 64, 19, 60, 51], ⟨areaIndex (1, 4, 6), true, ((mkRat (17081) 100000))⟩⟩,
    ⟨.relation (.six 4 8 0 3 7 9), [59, 13, 16, 30, 11, 36, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (6151) 62500))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 37, 30, 16, 13, 59, 46], ⟨areaIndex (4, 7, 9), true, ((mkRat (17997) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [28, 56, 65], ⟨areaIndex (0, 2, 4), true, ((mkRat (701507) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [32, 9, 66], ⟨areaIndex (0, 3, 5), true, ((mkRat (68643) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [62, 12, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (58089) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [28, 29, 63], ⟨areaIndex (2, 4, 5), true, ((mkRat (321747) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 59, 69], ⟨areaIndex (3, 4, 7), true, ((mkRat (333409) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 35, 68], ⟨areaIndex (3, 4, 8), true, ((mkRat (4444) 15625))⟩⟩,
    ⟨.relation (.contact 0), [70], ⟨areaIndex (0, 1, 3), true, ((mkRat (701507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [38, 64, 71, 3, 72, 21, 75], ⟨areaIndex (4, 5, 8), true, ((mkRat (140971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 2, true⟩, [42, 73, 12, 6, 42], ⟨areaIndex (0, 2, 5), false, ((mkRat (542313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 3, true⟩, [42, 73, 12, 6, 4, 43], ⟨areaIndex (0, 3, 5), false, ((mkRat (11011) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 2, 3, true⟩, [42, 73, 12, 6, 41, 50], ⟨areaIndex (2, 3, 5), false, ((mkRat (3751) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 4, false⟩, [42, 73, 12, 6, 7, 58], ⟨areaIndex (3, 4, 5), true, ((mkRat (311691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [42, 28, 65, 56, 11, 26, 31], ⟨areaIndex (3, 6, 9), true, ((mkRat (55537) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [43, 81, 12, 71, 43], ⟨areaIndex (3, 4, 5), false, ((mkRat (55133) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [79, 32, 66, 9, 76, 64], ⟨areaIndex (1, 3, 6), true, ((mkRat (142549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [45, 59, 16, 11, 72, 75, 36], ⟨areaIndex (4, 8, 9), true, ((mkRat (69507) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 2, false⟩, [49, 28, 67, 19, 0, 70], ⟨areaIndex (0, 2, 6), true, ((mkRat (198129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 4, false⟩, [49, 28, 67, 19, 2, 42], ⟨areaIndex (0, 4, 6), false, ((mkRat (620947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 2, true⟩, [80, 32, 29, 24, 41, 78], ⟨areaIndex (0, 2, 6), false, ((mkRat (345919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 4, true⟩, [80, 32, 29, 24, 70, 7, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (88017) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 4, true⟩, [80, 32, 29, 24, 50, 83], ⟨areaIndex (3, 4, 6), false, ((mkRat (199521) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 5, false⟩, [80, 32, 29, 24, 73, 81], ⟨areaIndex (4, 5, 6), true, ((mkRat (3141) 20000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [28, 86, 89], ⟨areaIndex (0, 2, 4), true, ((mkRat (365607) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [82, 9, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (148537) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [77, 12, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (326971) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 5) 6), [28, 29, 91], ⟨areaIndex (2, 4, 5), true, ((mkRat (6861) 20000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [31, 35, 85], ⟨areaIndex (3, 4, 8), true, ((mkRat (162507) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [33, 93, 35, 10, 46], ⟨areaIndex (3, 7, 9), true, ((mkRat (6139) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 5, 7⟩), [25, 81, 23, 74, 52], ⟨areaIndex (2, 3, 4), true, ((mkRat (92741) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 5⟩), [98, 12, 95, 7, 42], ⟨areaIndex (3, 4, 5), true, ((mkRat (33503) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 2, 3, 4, 6⟩), [95, 32, 29, 99, 80], ⟨areaIndex (4, 5, 6), true, ((mkRat (168119) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [32, 2, 22, 7, 84, 12, 87], ⟨areaIndex (1, 3, 5), true, ((mkRat (20967) 125000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [71, 19, 32, 0, 9, 18, 48], ⟨areaIndex (0, 5, 6), true, ((mkRat (84521) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [7, 29, 12, 24, 71, 28, 88], ⟨areaIndex (3, 4, 5), true, ((mkRat (177523) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [7, 29, 12, 24, 71, 28, 83], ⟨areaIndex (0, 2, 6), true, ((mkRat (44553) 200000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 4 5), [92, 32, 95, 9, 12, 24, 90], ⟨areaIndex (0, 2, 5), true, ((mkRat (6801) 25000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 37, 96, 16, 94, 97, 46], ⟨areaIndex (4, 7, 9), true, ((mkRat (154091) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [28, 104, 89], ⟨areaIndex (0, 2, 4), true, ((mkRat (15117) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [32, 9, 102], ⟨areaIndex (0, 3, 5), true, ((mkRat (177521) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [28, 29, 100], ⟨areaIndex (2, 4, 5), true, ((mkRat (354119) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 97, 106], ⟨areaIndex (3, 4, 7), true, ((mkRat (69063) 200000))⟩⟩,
    ⟨.relation (.contact 0), [107], ⟨areaIndex (0, 1, 3), true, ((mkRat (15117) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 2, true⟩, [42, 109, 12, 105, 42], ⟨areaIndex (0, 2, 5), false, ((mkRat (509941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 3, true⟩, [42, 109, 12, 105, 4, 43], ⟨areaIndex (0, 3, 5), false, ((mkRat (517147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 2, 3, true⟩, [42, 109, 12, 105, 41, 50], ⟨areaIndex (2, 3, 5), false, ((mkRat (368473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 2, 4, true⟩, [43, 103, 12, 108, 42, 98], ⟨areaIndex (2, 4, 5), false, ((mkRat (252691) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [43, 103, 12, 108, 43], ⟨areaIndex (3, 4, 5), false, ((mkRat (539503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [113, 32, 102, 9, 111, 101], ⟨areaIndex (1, 3, 6), true, ((mkRat (166091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [113, 32, 102, 9, 7, 103], ⟨areaIndex (3, 4, 6), true, ((mkRat (222893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 2, true⟩, [114, 32, 29, 24, 41, 112], ⟨areaIndex (0, 2, 6), false, ((mkRat (81589) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [114, 32, 29, 24, 4, 113], ⟨areaIndex (0, 3, 6), false, ((mkRat (116313) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 4, true⟩, [114, 32, 29, 24, 107, 7, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (460043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 2, 3, true⟩, [114, 32, 29, 24, 114], ⟨areaIndex (2, 3, 6), false, ((mkRat (182473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 4, true⟩, [114, 32, 29, 24, 50, 116], ⟨areaIndex (3, 4, 6), false, ((mkRat (195223) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 5, false⟩, [114, 32, 29, 24, 109, 103], ⟨areaIndex (4, 5, 6), true, ((mkRat (44747) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 0, 5, false⟩, [115, 124, 29, 28, 112, 12], ⟨areaIndex (0, 5, 6), false, ((mkRat (6103) 20000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 4, 5, true⟩, [115, 124, 29, 28, 115], ⟨areaIndex (4, 5, 6), false, ((mkRat (159691) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [28, 104, 121], ⟨areaIndex (0, 2, 4), true, ((mkRat (12122) 15625))⟩⟩,
    ⟨.relation (.fan (2, 4, 5) 6), [28, 29, 124], ⟨areaIndex (2, 4, 5), true, ((mkRat (91247) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [127, 111, 41, 39, 43], ⟨areaIndex (0, 1, 2), true, ((mkRat (486571) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 5, 7⟩), [25, 103, 23, 110, 52], ⟨areaIndex (2, 3, 4), true, ((mkRat (98331) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 5⟩), [130, 12, 128, 7, 42], ⟨areaIndex (3, 4, 5), true, ((mkRat (356389) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 2, 3, 4, 6⟩), [128, 32, 29, 131, 114], ⟨areaIndex (4, 5, 6), true, ((mkRat (18207) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 4⟩), [28, 117, 118, 19, 54], ⟨areaIndex (2, 3, 6), true, ((mkRat (48971) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [32, 2, 22, 7, 117, 12, 87], ⟨areaIndex (1, 3, 5), true, ((mkRat (85631) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [108, 19, 32, 129, 9, 18, 48], ⟨areaIndex (0, 5, 6), true, ((mkRat (172129) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [7, 29, 12, 133, 108, 28, 119], ⟨areaIndex (3, 4, 5), true, ((mkRat (95277) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [7, 29, 12, 133, 108, 28, 116], ⟨areaIndex (0, 2, 6), true, ((mkRat (230539) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 4 5), [127, 32, 128, 9, 12, 133, 123], ⟨areaIndex (0, 2, 5), true, ((mkRat (295053) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [7, 29, 127, 32, 41, 126, 125], ⟨areaIndex (2, 3, 4), true, ((mkRat (49959) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 6)), [133, 137, 120], ⟨areaIndex (0, 2, 3), true, ((mkRat (19171) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [28, 137, 121], ⟨areaIndex (0, 2, 4), true, ((mkRat (391791) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [32, 9, 135], ⟨areaIndex (0, 3, 5), true, ((mkRat (358129) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [122, 28, 123], ⟨areaIndex (2, 3, 4), false, ((mkRat (479919) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [28, 29, 132], ⟨areaIndex (2, 4, 5), true, ((mkRat (36807) 100000))⟩⟩,
    ⟨.relation (.contact 0), [141], ⟨areaIndex (0, 1, 3), true, ((mkRat (391791) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 2, true⟩, [42, 144, 12, 138, 42], ⟨areaIndex (0, 2, 5), false, ((mkRat (49599) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 3, true⟩, [42, 144, 12, 138, 140, 43], ⟨areaIndex (0, 3, 5), false, ((mkRat (251237) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 2, 3, true⟩, [42, 144, 12, 138, 41, 143], ⟨areaIndex (2, 3, 5), false, ((mkRat (180603) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 2, 4, true⟩, [43, 136, 12, 142, 42, 139], ⟨areaIndex (2, 4, 5), false, ((mkRat (250519) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [43, 136, 12, 142, 43], ⟨areaIndex (3, 4, 5), false, ((mkRat (16763) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [147, 32, 135, 9, 145, 134], ⟨areaIndex (1, 3, 6), true, ((mkRat (88363) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [147, 32, 135, 9, 7, 136], ⟨areaIndex (3, 4, 6), true, ((mkRat (117113) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 2, true⟩, [148, 32, 29, 133, 41, 146], ⟨areaIndex (0, 2, 6), false, ((mkRat (63179) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [148, 32, 29, 133, 140, 147], ⟨areaIndex (0, 3, 6), false, ((mkRat (4381) 20000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 4, true⟩, [148, 32, 29, 133, 141, 7, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (474567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 2, 3, true⟩, [148, 32, 29, 133, 148], ⟨areaIndex (2, 3, 6), false, ((mkRat (87603) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 4, true⟩, [148, 32, 29, 133, 143, 150], ⟨areaIndex (3, 4, 6), false, ((mkRat (383759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 5, false⟩, [148, 32, 29, 133, 144, 136], ⟨areaIndex (4, 5, 6), true, ((mkRat (192891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 0, 5, false⟩, [149, 158, 29, 28, 146, 12], ⟨areaIndex (0, 5, 6), false, ((mkRat (147301) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 4, 5, true⟩, [149, 158, 29, 28, 149], ⟨areaIndex (4, 5, 6), false, ((mkRat (157519) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [28, 137, 155], ⟨areaIndex (0, 2, 4), true, ((mkRat (399053) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 5) 6), [28, 29, 158], ⟨areaIndex (2, 4, 5), true, ((mkRat (378891) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [161, 145, 41, 39, 43], ⟨areaIndex (0, 1, 2), true, ((mkRat (10521) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 2, 3, 4, 6⟩), [162, 32, 29, 136, 148], ⟨areaIndex (4, 5, 6), true, ((mkRat (195677) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 4⟩), [28, 151, 152, 19, 54], ⟨areaIndex (2, 3, 6), true, ((mkRat (103473) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [32, 2, 22, 7, 151, 12, 87], ⟨areaIndex (1, 3, 5), true, ((mkRat (34571) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [142, 19, 32, 163, 9, 18, 48], ⟨areaIndex (0, 5, 6), true, ((mkRat (2812) 15625))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [7, 29, 12, 165, 142, 28, 153], ⟨areaIndex (3, 4, 5), true, ((mkRat (79253) 200000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [7, 29, 12, 165, 142, 28, 150], ⟨areaIndex (0, 2, 6), true, ((mkRat (2917) 12500))⟩⟩,
    ⟨.relation (.six 3 6 0 2 4 5), [161, 32, 162, 9, 12, 165, 157], ⟨areaIndex (0, 2, 5), true, ((mkRat (77577) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [7, 29, 161, 32, 41, 160, 159], ⟨areaIndex (2, 3, 4), true, ((mkRat (218343) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 6)), [165, 169, 154], ⟨areaIndex (0, 2, 3), true, ((mkRat (117783) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [28, 169, 155], ⟨areaIndex (0, 2, 4), true, ((mkRat (800927) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [32, 9, 167], ⟨areaIndex (0, 3, 5), true, ((mkRat (22873) 62500))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [156, 28, 157], ⟨areaIndex (2, 3, 4), false, ((mkRat (93193) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [28, 29, 164], ⟨areaIndex (2, 4, 5), true, ((mkRat (381677) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [173], ⟨areaIndex (0, 1, 3), true, ((mkRat (800927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 2, true⟩, [42, 176, 12, 170, 42], ⟨areaIndex (0, 2, 5), false, ((mkRat (482383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 3, true⟩, [42, 176, 12, 170, 172, 43], ⟨areaIndex (0, 3, 5), false, ((mkRat (486303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 2, 3, true⟩, [42, 176, 12, 170, 41, 175], ⟨areaIndex (2, 3, 5), false, ((mkRat (351509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 2, 4, true⟩, [43, 168, 12, 174, 42, 171], ⟨areaIndex (2, 4, 5), false, ((mkRat (245849) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [43, 168, 12, 174, 43], ⟨areaIndex (3, 4, 5), false, ((mkRat (528577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [179, 32, 167, 9, 177, 166], ⟨areaIndex (1, 3, 6), true, ((mkRat (11639) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [179, 32, 167, 9, 7, 168], ⟨areaIndex (3, 4, 6), true, ((mkRat (244913) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 2, true⟩, [180, 32, 29, 165, 41, 178], ⟨areaIndex (0, 2, 6), false, ((mkRat (7613) 25000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [180, 32, 29, 165, 172, 179], ⟨areaIndex (0, 3, 6), false, ((mkRat (39563) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 4, true⟩, [180, 32, 29, 165, 173, 7, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (489683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 2, 3, true⟩, [180, 32, 29, 165, 180], ⟨areaIndex (2, 3, 6), false, ((mkRat (165509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 4, true⟩, [180, 32, 29, 165, 175, 182], ⟨areaIndex (3, 4, 6), false, ((mkRat (74433) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 5, false⟩, [180, 32, 29, 165, 176, 168], ⟨areaIndex (4, 5, 6), true, ((mkRat (102911) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 0, 5, false⟩, [181, 190, 29, 28, 178, 12], ⟨areaIndex (0, 5, 6), false, ((mkRat (282317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 4, 5, true⟩, [181, 190, 29, 28, 181], ⟨areaIndex (4, 5, 6), false, ((mkRat (152849) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [28, 169, 187], ⟨areaIndex (0, 2, 4), true, ((mkRat (816043) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 5) 6), [28, 29, 190], ⟨areaIndex (2, 4, 5), true, ((mkRat (195911) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [193, 177, 41, 39, 43], ⟨areaIndex (0, 1, 2), true, ((mkRat (110923) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 2, 3, 4, 6⟩), [194, 32, 29, 168, 180], ⟨areaIndex (4, 5, 6), true, ((mkRat (208507) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 4⟩), [28, 183, 184, 19, 54], ⟨areaIndex (2, 3, 6), true, ((mkRat (27139) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [174, 19, 32, 195, 9, 18, 48], ⟨areaIndex (0, 5, 6), true, ((mkRat (186673) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [177, 28, 7, 19, 39, 188, 185], ⟨areaIndex (1, 3, 4), true, ((mkRat (317951) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [7, 29, 12, 197, 174, 28, 185], ⟨areaIndex (3, 4, 5), true, ((mkRat (207507) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [7, 29, 12, 197, 174, 28, 182], ⟨areaIndex (0, 2, 6), true, ((mkRat (47819) 200000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 4 5), [193, 32, 194, 9, 12, 197, 189], ⟨areaIndex (0, 2, 5), true, ((mkRat (328959) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [7, 29, 193, 32, 41, 192, 191], ⟨areaIndex (2, 3, 4), true, ((mkRat (24343) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [199, 43, 177], ⟨areaIndex (0, 1, 4), true, ((mkRat (131333) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 6)), [197, 201, 186], ⟨areaIndex (0, 2, 3), true, ((mkRat (37459) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [28, 201, 187], ⟨areaIndex (0, 2, 4), true, ((mkRat (410889) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [32, 9, 198], ⟨areaIndex (0, 3, 5), true, ((mkRat (372673) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [188, 28, 189], ⟨areaIndex (2, 3, 4), false, ((mkRat (222337) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [28, 29, 196], ⟨areaIndex (2, 4, 5), true, ((mkRat (394507) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [206], ⟨areaIndex (0, 1, 3), true, ((mkRat (410889) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 2, true⟩, [42, 209, 12, 202, 42], ⟨areaIndex (0, 2, 5), false, ((mkRat (469553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 3, true⟩, [42, 209, 12, 202, 205, 43], ⟨areaIndex (0, 3, 5), false, ((mkRat (9399) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 2, 3, true⟩, [42, 209, 12, 202, 41, 208], ⟨areaIndex (2, 3, 5), false, ((mkRat (338737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 2, 4, true⟩, [43, 200, 12, 207, 42, 203], ⟨areaIndex (2, 4, 5), false, ((mkRat (241419) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [43, 200, 12, 207, 43], ⟨areaIndex (3, 4, 5), false, ((mkRat (32617) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 2, true⟩, [213, 32, 29, 197, 41, 211], ⟨areaIndex (0, 2, 6), false, ((mkRat (73007) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [213, 32, 29, 197, 205, 212], ⟨areaIndex (0, 3, 6), false, ((mkRat (42691) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 4, true⟩, [213, 32, 29, 197, 206, 7, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (127591) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 5, true⟩, [213, 32, 29, 197, 202, 207], ⟨areaIndex (0, 5, 6), true, ((mkRat (24079) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 2, 3, true⟩, [213, 32, 29, 197, 213], ⟨areaIndex (2, 3, 6), false, ((mkRat (152737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 4, true⟩, [213, 32, 29, 197, 208, 215], ⟨areaIndex (3, 4, 6), false, ((mkRat (178699) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 5, false⟩, [213, 32, 29, 197, 209, 200], ⟨areaIndex (4, 5, 6), true, ((mkRat (222253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 0, 5, false⟩, [214, 222, 29, 28, 211, 12], ⟨areaIndex (0, 5, 6), false, ((mkRat (135379) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 4, 5, true⟩, [214, 222, 29, 28, 214], ⟨areaIndex (4, 5, 6), false, ((mkRat (148419) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [28, 201, 218], ⟨areaIndex (0, 2, 4), true, ((mkRat (842459) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [32, 9, 219], ⟨areaIndex (0, 3, 5), true, ((mkRat (47329) 125000))⟩⟩,
    ⟨.relation (.fan (2, 4, 5) 6), [28, 29, 222], ⟨areaIndex (2, 4, 5), true, ((mkRat (408253) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [225, 210, 41, 39, 43], ⟨areaIndex (0, 1, 2), true, ((mkRat (593827) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 6⟩), [9, 204, 218, 210, 43], ⟨areaIndex (0, 1, 6), true, ((mkRat (437063) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 6⟩), [28, 228, 19, 225, 49], ⟨areaIndex (0, 2, 6), true, ((mkRat (240521) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 2, 4⟩), [28, 229, 19, 218, 216], ⟨areaIndex (1, 4, 6), true, ((mkRat (7543) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 3, 5⟩), [29, 9, 32, 230, 223], ⟨areaIndex (2, 3, 6), true, ((mkRat (114557) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 3, 5⟩), [29, 9, 32, 230, 220], ⟨areaIndex (0, 5, 6), true, ((mkRat (203077) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 5⟩), [28, 233, 29, 218, 216], ⟨areaIndex (4, 5, 6), true, ((mkRat (56801) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [210, 28, 7, 19, 39, 220, 216], ⟨areaIndex (1, 3, 4), true, ((mkRat (44253) 125000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [7, 29, 12, 232, 226, 28, 216], ⟨areaIndex (3, 4, 5), true, ((mkRat (438711) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [7, 29, 12, 232, 226, 28, 215], ⟨areaIndex (0, 2, 6), true, ((mkRat (245493) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 4 5), [225, 32, 227, 9, 12, 232, 221], ⟨areaIndex (0, 2, 5), true, ((mkRat (177631) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [7, 29, 225, 32, 41, 224, 223], ⟨areaIndex (2, 3, 4), true, ((mkRat (272467) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [235, 43, 210], ⟨areaIndex (0, 1, 4), true, ((mkRat (188257) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 6)), [232, 237, 217], ⟨areaIndex (0, 2, 3), true, ((mkRat (94643) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [227, 238, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (171303) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [236, 226, 12], ⟨areaIndex (0, 3, 4), true, ((mkRat (910343) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [32, 9, 233], ⟨areaIndex (0, 3, 5), true, ((mkRat (389077) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [220, 28, 221], ⟨areaIndex (2, 3, 4), false, ((mkRat (83427) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [28, 29, 234], ⟨areaIndex (2, 4, 5), true, ((mkRat (103301) 250000))⟩⟩,
    ⟨.relation (.contact 0), [242], ⟨areaIndex (0, 1, 3), true, ((mkRat (171303) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 2, true⟩, [42, 246, 12, 238, 42], ⟨areaIndex (0, 2, 5), false, ((mkRat (56357) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 3, true⟩, [42, 246, 12, 238, 241, 43], ⟨areaIndex (0, 3, 5), false, ((mkRat (55853) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [43, 236, 12, 244, 241, 242], ⟨areaIndex (0, 2, 5), true, ((mkRat (355279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 2, 3, true⟩, [43, 236, 12, 244, 41, 245], ⟨areaIndex (2, 3, 5), false, ((mkRat (80621) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 2, 4, true⟩, [43, 236, 12, 244, 42, 239], ⟨areaIndex (2, 4, 5), false, ((mkRat (232103) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [43, 236, 12, 244, 43], ⟨areaIndex (3, 4, 5), false, ((mkRat (126367) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 5, true⟩, [249, 32, 233, 9, 12, 253], ⟨areaIndex (4, 5, 6), false, ((mkRat (2757) 10000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 3, false⟩, [49, 28, 231, 19, 247, 41, 243], ⟨areaIndex (0, 3, 6), true, ((mkRat (101343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 5, true⟩, [251, 32, 29, 232, 250, 244], ⟨areaIndex (0, 5, 6), true, ((mkRat (107331) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 2, 3, true⟩, [251, 32, 29, 232, 251], ⟨areaIndex (2, 3, 6), false, ((mkRat (34121) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 5, false⟩, [251, 32, 29, 232, 246, 236], ⟨areaIndex (4, 5, 6), true, ((mkRat (3071) 12500))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 0, 5, false⟩, [252, 258, 29, 28, 248, 12], ⟨areaIndex (0, 5, 6), false, ((mkRat (125787) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [258, 12, 256], ⟨areaIndex (0, 4, 6), true, ((mkRat (276671) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 6⟩), [255, 240, 260, 247, 43], ⟨areaIndex (0, 1, 6), true, ((mkRat (249621) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 2, 4⟩), [28, 261, 19, 260, 54], ⟨areaIndex (0, 2, 6), true, ((mkRat (26503) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 3, 5⟩), [29, 255, 32, 262, 257], ⟨areaIndex (0, 5, 6), true, ((mkRat (124823) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 3, 5⟩), [257, 259, 29, 255, 32], ⟨areaIndex (0, 2, 6), false, ((mkRat (13393) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 5⟩), [28, 263, 29, 260, 264], ⟨areaIndex (4, 5, 6), true, ((mkRat (139397) 500000))⟩⟩]⟩, .interval 265 254⟩

def bittt_node_rmpppmmmmppmpStage0Input : Box := [((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (82587) 250000), (mkRat (964971) 1000000)), ((mkRat (6019) 62500), (mkRat (308301) 1000000)), ((mkRat (6019) 62500), (mkRat (400237) 1000000)), ((mkRat (12397) 100000), (mkRat (10603) 20000)), ((mkRat (80399) 250000), (mkRat (185923) 250000)), ((mkRat (304197) 1000000), (mkRat (440763) 500000)), ((mkRat (122293) 1000000), (mkRat (648781) 1000000)), ((mkRat (19021) 31250), 1), ((mkRat (376299) 500000), (mkRat (88157) 100000)), ((mkRat (47221) 100000), (mkRat (881573) 1000000)), ((mkRat (809797) 1000000), 1), ((mkRat (81457) 200000), (mkRat (173211) 200000)), ((mkRat (83281) 250000), (mkRat (197943) 250000))]

def bittt_node_rmpppmmmmppmpStage0Facts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))

def bittt_node_rmpppmmmmppmpStage0SignData1 : List SignStep := (bittt_node_rmpppmmmmppmpStage0.signs.drop 0).take 8
def bittt_node_rmpppmmmmppmpStage0Facts1 : List SFact := bittt_node_rmpppmmmmppmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmpStage0Facts0
theorem bittt_node_rmpppmmmmppmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts0 bittt_node_rmpppmmmmppmpStage0SignData1 = some bittt_node_rmpppmmmmppmpStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmppmpStage0SignData2 : List SignStep := (bittt_node_rmpppmmmmppmpStage0.signs.drop 8).take 8
def bittt_node_rmpppmmmmppmpStage0Facts2 : List SFact := bittt_node_rmpppmmmmppmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmpStage0Facts1
theorem bittt_node_rmpppmmmmppmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts1 bittt_node_rmpppmmmmppmpStage0SignData2 = some bittt_node_rmpppmmmmppmpStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmppmpStage0SignData3 : List SignStep := (bittt_node_rmpppmmmmppmpStage0.signs.drop 16).take 8
def bittt_node_rmpppmmmmppmpStage0Facts3 : List SFact := bittt_node_rmpppmmmmppmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmpStage0Facts2
theorem bittt_node_rmpppmmmmppmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts2 bittt_node_rmpppmmmmppmpStage0SignData3 = some bittt_node_rmpppmmmmppmpStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmppmpStage0SignData4 : List SignStep := (bittt_node_rmpppmmmmppmpStage0.signs.drop 24).take 8
def bittt_node_rmpppmmmmppmpStage0Facts4 : List SFact := bittt_node_rmpppmmmmppmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmpStage0Facts3
theorem bittt_node_rmpppmmmmppmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts3 bittt_node_rmpppmmmmppmpStage0SignData4 = some bittt_node_rmpppmmmmppmpStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmppmpStage0SignData5 : List SignStep := (bittt_node_rmpppmmmmppmpStage0.signs.drop 32).take 8
def bittt_node_rmpppmmmmppmpStage0Facts5 : List SFact := bittt_node_rmpppmmmmppmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmpStage0Facts4
theorem bittt_node_rmpppmmmmppmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts4 bittt_node_rmpppmmmmppmpStage0SignData5 = some bittt_node_rmpppmmmmppmpStage0Facts5 := by
  decide +kernel

def bittt_node_rmpppmmmmppmpStage0SignData6 : List SignStep := (bittt_node_rmpppmmmmppmpStage0.signs.drop 40).take 2
def bittt_node_rmpppmmmmppmpStage0Facts6 : List SFact := bittt_node_rmpppmmmmppmpStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmpStage0Facts5
theorem bittt_node_rmpppmmmmppmpStage0Signs6_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts5 bittt_node_rmpppmmmmppmpStage0SignData6 = some bittt_node_rmpppmmmmppmpStage0Facts6 := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts0 bittt_node_rmpppmmmmppmpStage0.signs = some bittt_node_rmpppmmmmppmpStage0Facts6 := by
  let chunks := bittt_node_rmpppmmmmppmpStage0SignData1 ++ (bittt_node_rmpppmmmmppmpStage0SignData2 ++ (bittt_node_rmpppmmmmppmpStage0SignData3 ++ (bittt_node_rmpppmmmmppmpStage0SignData4 ++ (bittt_node_rmpppmmmmppmpStage0SignData5 ++ (bittt_node_rmpppmmmmppmpStage0SignData6)))))
  have hSteps : chunks = bittt_node_rmpppmmmmppmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts0 steps = some bittt_node_rmpppmmmmppmpStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmppmpStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmppmpStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmppmpStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmppmpStage0Signs4_checked (replaySigns_compose bittt_node_rmpppmmmmppmpStage0Signs5_checked (bittt_node_rmpppmmmmppmpStage0Signs6_checked))))))

theorem bittt_node_rmpppmmmmppmpStage0Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmppmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmppmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmppmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmppmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmppmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmppmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Seeds6_checked :
    (listSlice bittt_node_rmpppmmmmppmpStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Seeds7_checked :
    (listSlice bittt_node_rmpppmmmmppmpStage0.area.seeds (56,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Seeds_checked : bittt_node_rmpppmmmmppmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppmpStage0Seeds0_checked, bittt_node_rmpppmmmmppmpStage0Seeds1_checked, bittt_node_rmpppmmmmppmpStage0Seeds2_checked, bittt_node_rmpppmmmmppmpStage0Seeds3_checked, bittt_node_rmpppmmmmppmpStage0Seeds4_checked, bittt_node_rmpppmmmmppmpStage0Seeds5_checked, bittt_node_rmpppmmmmppmpStage0Seeds6_checked, bittt_node_rmpppmmmmppmpStage0Seeds7_checked]

def bittt_node_rmpppmmmmppmpStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (6600287) 15625000))⟩,
    ⟨18, true, ((mkRat (16385687) 50000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (876606532663) 1000000000000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨245, true, ((mkRat (279) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (964971) 1000000))⟩,
    ⟨23, false, ((mkRat (297501524271) 1000000000000))⟩,
    ⟨24, false, ((mkRat (964971) 1000000))⟩,
    ⟨27, false, ((mkRat (85068948447) 100000000000))⟩,
    ⟨34, false, ((mkRat (3870021639) 3906250000))⟩,
    ⟨37, false, ((mkRat (6429316029) 7812500000))⟩,
    ⟨38, false, ((mkRat (5965776801) 6250000000))⟩,
    ⟨48, false, ((mkRat (50224144357) 62500000000))⟩,
    ⟨124, false, ((mkRat (143261401) 250000000))⟩,
    ⟨128, false, ((mkRat (226773197) 250000000))⟩,
    ⟨138, false, ((mkRat (13014260247) 15625000000))⟩,
    ⟨347, false, ((mkRat (22176304473) 31250000000))⟩,
    ⟨357, false, ((mkRat (34395828699) 50000000000))⟩,
    ⟨345, false, ((mkRat (309363) 500000))⟩,
    ⟨39, false, ((mkRat (636953) 1000000))⟩,
    ⟨25, true, ((mkRat (25521) 125000))⟩,
    ⟨47, true, ((mkRat (288259) 1000000))⟩,
    ⟨67, true, ((mkRat (28727) 250000))⟩,
    ⟨134, true, ((mkRat (57209) 500000))⟩,
    ⟨139, true, ((mkRat (97367) 1000000))⟩,
    ⟨234, true, ((mkRat (141569) 1000000))⟩,
    ⟨347, true, ((mkRat (288259) 1000000))⟩,
    ⟨379, true, ((mkRat (237) 2500))⟩,
    ⟨134, true, ((mkRat (133739) 1000000))⟩,
    ⟨248, true, ((mkRat (117653) 500000))⟩,
    ⟨458, true, ((mkRat (6459) 62500))⟩,
    ⟨135, true, ((mkRat (138261) 1000000))⟩,
    ⟨146, true, ((mkRat (115379) 1000000))⟩,
    ⟨47, true, ((mkRat (57757) 200000))⟩,
    ⟨189, true, ((mkRat (100809) 1000000))⟩,
    ⟨26, true, ((mkRat (46919) 250000))⟩,
    ⟨267, true, ((mkRat (7343) 50000))⟩,
    ⟨489, true, ((mkRat (95197) 1000000))⟩,
    ⟨456, true, ((mkRat (21267) 200000))⟩,
    ⟨479, true, ((mkRat (1403) 10000))⟩,
    ⟨234, false, ((mkRat (148557) 250000))⟩,
    ⟨46, true, ((mkRat (58467) 200000))⟩,
    ⟨48, true, ((mkRat (4521) 15625))⟩,
    ⟨124, true, ((mkRat (301379) 1000000))⟩,
    ⟨138, true, ((mkRat (36397) 125000))⟩,
    ⟨245, true, ((mkRat (58467) 200000))⟩,
    ⟨347, true, ((mkRat (3281) 10000))⟩,
    ⟨348, true, ((mkRat (281197) 1000000))⟩,
    ⟨458, true, ((mkRat (139269) 1000000))⟩,
    ⟨35, false, ((mkRat (18317) 31250))⟩,
    ⟨235, false, ((mkRat (447067) 1000000))⟩,
    ⟨345, true, ((mkRat (279209) 1000000))⟩,
    ⟨369, true, ((mkRat (4437) 40000))⟩,
    ⟨146, true, ((mkRat (121147) 1000000))⟩,
    ⟨136, true, ((mkRat (132049) 1000000))⟩,
    ⟨189, true, ((mkRat (142433) 1000000))⟩,
    ⟨489, true, ((mkRat (27377) 200000))⟩,
    ⟨46, false, ((mkRat (636667) 1000000))⟩,
    ⟨46, true, ((mkRat (381029) 1000000))⟩,
    ⟨56, true, ((mkRat (100509) 1000000))⟩,
    ⟨146, true, ((mkRat (72411) 500000))⟩,
    ⟨456, true, ((mkRat (59447) 500000))⟩,
    ⟨35, true, ((mkRat (286509) 1000000))⟩,
    ⟨39, true, ((mkRat (11877) 40000))⟩,
    ⟨48, true, ((mkRat (325269) 1000000))⟩,
    ⟨123, true, ((mkRat (318049) 1000000))⟩,
    ⟨124, true, ((mkRat (165411) 500000))⟩,
    ⟨138, true, ((mkRat (208) 625))⟩,
    ⟨245, true, ((mkRat (152447) 500000))⟩,
    ⟨348, true, ((mkRat (64577) 200000))⟩,
    ⟨25, true, ((mkRat (52357) 250000))⟩,
    ⟨134, true, ((mkRat (76991) 500000))⟩,
    ⟨139, true, ((mkRat (22259) 200000))⟩,
    ⟨379, true, ((mkRat (48273) 500000))⟩,
    ⟨234, true, ((mkRat (85407) 500000))⟩,
    ⟨345, true, ((mkRat (73359) 250000))⟩,
    ⟨56, true, ((mkRat (51583) 500000))⟩,
    ⟨456, true, ((mkRat (62233) 500000))⟩,
    ⟨135, true, ((mkRat (80461) 500000))⟩,
    ⟨158, true, ((mkRat (2317) 15625))⟩,
    ⟨26, true, ((mkRat (37761) 200000))⟩,
    ⟨146, true, ((mkRat (32667) 200000))⟩,
    ⟨479, true, ((mkRat (74883) 500000))⟩,
    ⟨18, true, ((mkRat (20893) 62500))⟩,
    ⟨35, true, ((mkRat (144583) 500000))⟩,
    ⟨124, true, ((mkRat (69867) 200000))⟩,
    ⟨138, true, ((mkRat (43341) 125000))⟩,
    ⟨245, true, ((mkRat (155233) 500000))⟩,
    ⟨347, true, ((mkRat (21207) 62500))⟩,
    ⟨458, true, ((mkRat (153889) 1000000))⟩,
    ⟨35, false, ((mkRat (567529) 1000000))⟩,
    ⟨235, false, ((mkRat (110373) 250000))⟩,
    ⟨345, true, ((mkRat (149249) 500000))⟩,
    ⟨369, true, ((mkRat (112653) 1000000))⟩,
    ⟨25, true, ((mkRat (211289) 1000000))⟩,
    ⟨345, false, ((mkRat (7607) 12500))⟩,
    ⟨136, true, ((mkRat (70047) 500000))⟩,
    ⟨189, true, ((mkRat (7499) 50000))⟩,
    ⟨489, true, ((mkRat (146227) 1000000))⟩,
    ⟨46, true, ((mkRat (192333) 500000))⟩,
    ⟨56, true, ((mkRat (5271) 50000))⟩,
    ⟨346, false, ((mkRat (477349) 1000000))⟩,
    ⟨456, true, ((mkRat (128277) 1000000))⟩,
    ⟨35, true, ((mkRat (14571) 50000))⟩,
    ⟨39, true, ((mkRat (298653) 1000000))⟩,
    ⟨48, true, ((mkRat (339889) 1000000))⟩,
    ⟨123, true, ((mkRat (163047) 500000))⟩,
    ⟨138, true, ((mkRat (14171) 40000))⟩,
    ⟨245, true, ((mkRat (314277) 1000000))⟩,
    ⟨348, true, ((mkRat (332227) 1000000))⟩,
    ⟨25, true, ((mkRat (53217) 250000))⟩,
    ⟨134, true, ((mkRat (169869) 1000000))⟩,
    ⟨139, true, ((mkRat (1818) 15625))⟩,
    ⟨379, true, ((mkRat (48357) 500000))⟩,
    ⟨234, true, ((mkRat (177969) 1000000))⟩,
    ⟨345, true, ((mkRat (302649) 1000000))⟩,
    ⟨56, true, ((mkRat (106227) 1000000))⟩,
    ⟨456, true, ((mkRat (25991) 200000))⟩,
    ⟨135, true, ((mkRat (162097) 1000000))⟩,
    ⟨158, true, ((mkRat (151943) 1000000))⟩,
    ⟨26, true, ((mkRat (192709) 1000000))⟩,
    ⟨146, true, ((mkRat (34297) 200000))⟩,
    ⟨25, true, ((mkRat (214557) 1000000))⟩,
    ⟨18, true, ((mkRat (337943) 1000000))⟩,
    ⟨35, true, ((mkRat (292227) 1000000))⟩,
    ⟨124, true, ((mkRat (71497) 200000))⟩,
    ⟨138, true, ((mkRat (89833) 250000))⟩,
    ⟨245, true, ((mkRat (63191) 200000))⟩,
    ⟨458, true, ((mkRat (19691) 125000))⟩,
    ⟨25, false, ((mkRat (34751) 62500))⟩,
    ⟨35, false, ((mkRat (561893) 1000000))⟩,
    ⟨235, false, ((mkRat (109951) 250000))⟩,
    ⟨345, true, ((mkRat (152087) 500000))⟩,
    ⟨369, true, ((mkRat (5641) 50000))⟩,
    ⟨345, false, ((mkRat (605499) 1000000))⟩,
    ⟨136, true, ((mkRat (70847) 500000))⟩,
    ⟨189, true, ((mkRat (151883) 1000000))⟩,
    ⟨489, true, ((mkRat (149049) 1000000))⟩,
    ⟨26, false, ((mkRat (191889) 500000))⟩,
    ⟨46, true, ((mkRat (77157) 200000))⟩,
    ⟨56, true, ((mkRat (107163) 1000000))⟩,
    ⟨346, false, ((mkRat (475079) 1000000))⟩,
    ⟨456, true, ((mkRat (131131) 1000000))⟩,
    ⟨234, true, ((mkRat (181291) 1000000))⟩,
    ⟨35, true, ((mkRat (293163) 1000000))⟩,
    ⟨39, true, ((mkRat (14941) 50000))⟩,
    ⟨48, true, ((mkRat (42941) 125000))⟩,
    ⟨123, true, ((mkRat (163847) 500000))⟩,
    ⟨138, true, ((mkRat (72247) 200000))⟩,
    ⟨245, true, ((mkRat (317131) 1000000))⟩,
    ⟨348, true, ((mkRat (335049) 1000000))⟩,
    ⟨134, true, ((mkRat (175959) 1000000))⟩,
    ⟨139, true, ((mkRat (59109) 500000))⟩,
    ⟨379, true, ((mkRat (96731) 1000000))⟩,
    ⟨345, true, ((mkRat (152781) 500000))⟩,
    ⟨56, true, ((mkRat (107361) 1000000))⟩,
    ⟨456, true, ((mkRat (131673) 1000000))⟩,
    ⟨135, true, ((mkRat (162331) 1000000))⟩,
    ⟨158, true, ((mkRat (38221) 250000))⟩,
    ⟨345, true, ((mkRat (306003) 1000000))⟩,
    ⟨26, true, ((mkRat (193951) 1000000))⟩,
    ⟨146, true, ((mkRat (1397) 8000))⟩,
    ⟨25, true, ((mkRat (216141) 1000000))⟩,
    ⟨18, true, ((mkRat (84721) 250000))⟩,
    ⟨35, true, ((mkRat (293361) 1000000))⟩,
    ⟨124, true, ((mkRat (577) 1600))⟩,
    ⟨138, true, ((mkRat (363101) 1000000))⟩,
    ⟨245, true, ((mkRat (317673) 1000000))⟩,
    ⟨458, true, ((mkRat (19809) 125000))⟩,
    ⟨25, false, ((mkRat (277149) 500000))⟩,
    ⟨35, false, ((mkRat (560129) 1000000))⟩,
    ⟨235, false, ((mkRat (17571) 40000))⟩,
    ⟨345, true, ((mkRat (61211) 200000))⟩,
    ⟨369, true, ((mkRat (28209) 250000))⟩,
    ⟨345, false, ((mkRat (120873) 200000))⟩,
    ⟨136, true, ((mkRat (142179) 1000000))⟩,
    ⟨189, true, ((mkRat (6097) 40000))⟩,
    ⟨489, true, ((mkRat (749) 5000))⟩,
    ⟨26, false, ((mkRat (19129) 50000))⟩,
    ⟨46, true, ((mkRat (193069) 500000))⟩,
    ⟨56, true, ((mkRat (107867) 1000000))⟩,
    ⟨346, false, ((mkRat (118567) 250000))⟩,
    ⟨456, true, ((mkRat (132051) 1000000))⟩,
    ⟨234, true, ((mkRat (182181) 1000000))⟩,
    ⟨35, true, ((mkRat (293867) 1000000))⟩,
    ⟨39, true, ((mkRat (74709) 250000))⟩,
    ⟨48, true, ((mkRat (43059) 125000))⟩,
    ⟨123, true, ((mkRat (328179) 1000000))⟩,
    ⟨138, true, ((mkRat (363643) 1000000))⟩,
    ⟨245, true, ((mkRat (318051) 1000000))⟩,
    ⟨348, true, ((mkRat (1679) 5000))⟩,
    ⟨134, true, ((mkRat (178217) 1000000))⟩,
    ⟨139, true, ((mkRat (59451) 500000))⟩,
    ⟨379, true, ((mkRat (24183) 250000))⟩,
    ⟨345, true, ((mkRat (76621) 250000))⟩,
    ⟨56, true, ((mkRat (4319) 40000))⟩,
    ⟨456, true, ((mkRat (132221) 1000000))⟩,
    ⟨135, true, ((mkRat (81201) 500000))⟩,
    ⟨158, true, ((mkRat (76567) 500000))⟩,
    ⟨345, true, ((mkRat (307133) 1000000))⟩,
    ⟨26, true, ((mkRat (194423) 1000000))⟩,
    ⟨146, true, ((mkRat (35151) 200000))⟩,
    ⟨25, true, ((mkRat (216691) 1000000))⟩,
    ⟨18, true, ((mkRat (169567) 500000))⟩,
    ⟨35, true, ((mkRat (11759) 40000))⟩,
    ⟨124, true, ((mkRat (72351) 200000))⟩,
    ⟨138, true, ((mkRat (364327) 1000000))⟩,
    ⟨245, true, ((mkRat (318221) 1000000))⟩,
    ⟨458, true, ((mkRat (79361) 500000))⟩,
    ⟨25, false, ((mkRat (443) 800))⟩,
    ⟨35, false, ((mkRat (559567) 1000000))⟩,
    ⟨235, false, ((mkRat (439107) 1000000))⟩,
    ⟨369, true, ((mkRat (112837) 1000000))⟩,
    ⟨345, false, ((mkRat (603751) 1000000))⟩,
    ⟨136, true, ((mkRat (142333) 1000000))⟩,
    ⟨189, true, ((mkRat (152593) 1000000))⟩,
    ⟨489, true, ((mkRat (37499) 250000))⟩,
    ⟨26, false, ((mkRat (191099) 500000))⟩,
    ⟨56, true, ((mkRat (21631) 200000))⟩,
    ⟨346, false, ((mkRat (59233) 125000))⟩,
    ⟨456, true, ((mkRat (26489) 200000))⟩,
    ⟨35, true, ((mkRat (58831) 200000))⟩,
    ⟨39, true, ((mkRat (298837) 1000000))⟩,
    ⟨48, true, ((mkRat (172361) 500000))⟩,
    ⟨123, true, ((mkRat (328333) 1000000))⟩,
    ⟨138, true, ((mkRat (72899) 200000))⟩,
    ⟨245, true, ((mkRat (63689) 200000))⟩,
    ⟨348, true, ((mkRat (83999) 250000))⟩,
    ⟨134, true, ((mkRat (7161) 40000))⟩,
    ⟨139, true, ((mkRat (59573) 500000))⟩,
    ⟨56, true, ((mkRat (108193) 1000000))⟩,
    ⟨456, true, ((mkRat (132493) 1000000))⟩,
    ⟨135, true, ((mkRat (20303) 125000))⟩,
    ⟨158, true, ((mkRat (153201) 1000000))⟩,
    ⟨345, true, ((mkRat (30751) 100000))⟩,
    ⟨146, true, ((mkRat (88073) 500000))⟩,
    ⟨25, true, ((mkRat (216953) 1000000))⟩,
    ⟨18, true, ((mkRat (339201) 1000000))⟩,
    ⟨35, true, ((mkRat (294193) 1000000))⟩,
    ⟨124, true, ((mkRat (181073) 500000))⟩,
    ⟨138, true, ((mkRat (364739) 1000000))⟩,
    ⟨245, true, ((mkRat (318493) 1000000))⟩,
    ⟨458, true, ((mkRat (39697) 250000))⟩,
    ⟨25, false, ((mkRat (276739) 500000))⟩,
    ⟨35, false, ((mkRat (69911) 125000))⟩,
    ⟨235, false, ((mkRat (439023) 1000000))⟩,
    ⟨345, false, ((mkRat (603533) 1000000))⟩,
    ⟨136, true, ((mkRat (17801) 125000))⟩,
    ⟨189, true, ((mkRat (152647) 1000000))⟩,
    ⟨489, true, ((mkRat (4689) 31250))⟩,
    ⟨26, false, ((mkRat (382009) 1000000))⟩,
    ⟨56, true, ((mkRat (54139) 500000))⟩,
    ⟨346, false, ((mkRat (236857) 500000))⟩,
    ⟨456, true, ((mkRat (2072) 15625))⟩,
    ⟨35, true, ((mkRat (147139) 500000))⟩,
    ⟨48, true, ((mkRat (86197) 250000))⟩,
    ⟨123, true, ((mkRat (41051) 125000))⟩,
    ⟨138, true, ((mkRat (364793) 1000000))⟩,
    ⟨245, true, ((mkRat (19913) 62500))⟩,
    ⟨348, true, ((mkRat (21003) 62500))⟩,
    ⟨134, true, ((mkRat (179309) 1000000))⟩,
    ⟨139, true, ((mkRat (119231) 1000000))⟩,
    ⟨56, true, ((mkRat (13537) 125000))⟩,
    ⟨456, true, ((mkRat (132633) 1000000))⟩,
    ⟨135, true, ((mkRat (32487) 200000))⟩,
    ⟨158, true, ((mkRat (153221) 1000000))⟩,
    ⟨345, true, ((mkRat (76923) 250000))⟩,
    ⟨146, true, ((mkRat (176303) 1000000))⟩,
    ⟨25, true, ((mkRat (108527) 500000))⟩,
    ⟨479, true, ((mkRat (15309) 100000))⟩,
    ⟨18, true, ((mkRat (339221) 1000000))⟩,
    ⟨35, true, ((mkRat (36787) 125000))⟩,
    ⟨124, true, ((mkRat (362303) 1000000))⟩,
    ⟨138, true, ((mkRat (182439) 500000))⟩,
    ⟨245, true, ((mkRat (318633) 1000000))⟩,
    ⟨347, true, ((mkRat (171411) 500000))⟩,
    ⟨458, true, ((mkRat (158807) 1000000))⟩,
    ⟨25, false, ((mkRat (276669) 500000))⟩,
    ⟨35, false, ((mkRat (69893) 125000))⟩,
    ⟨235, false, ((mkRat (21949) 50000))⟩,
    ⟨345, false, ((mkRat (60343) 100000))⟩,
    ⟨136, true, ((mkRat (142447) 1000000))⟩,
    ⟨189, true, ((mkRat (30533) 200000))⟩,
    ⟨489, true, ((mkRat (75031) 500000))⟩,
    ⟨26, false, ((mkRat (381911) 1000000))⟩,
    ⟨56, true, ((mkRat (108331) 1000000))⟩,
    ⟨346, false, ((mkRat (473641) 1000000))⟩,
    ⟨456, true, ((mkRat (132689) 1000000))⟩,
    ⟨35, true, ((mkRat (294331) 1000000))⟩,
    ⟨48, true, ((mkRat (344807) 1000000))⟩,
    ⟨123, true, ((mkRat (328447) 1000000))⟩,
    ⟨138, true, ((mkRat (11403) 31250))⟩,
    ⟨245, true, ((mkRat (318689) 1000000))⟩,
    ⟨348, true, ((mkRat (168031) 500000))⟩,
    ⟨134, true, ((mkRat (179417) 1000000))⟩,
    ⟨139, true, ((mkRat (3727) 31250))⟩,
    ⟨56, true, ((mkRat (108339) 1000000))⟩,
    ⟨456, true, ((mkRat (132701) 1000000))⟩,
    ⟨135, true, ((mkRat (162441) 1000000))⟩,
    ⟨158, true, ((mkRat (153227) 1000000))⟩,
    ⟨345, true, ((mkRat (38473) 125000))⟩,
    ⟨146, true, ((mkRat (1411) 8000))⟩,
    ⟨25, true, ((mkRat (217103) 1000000))⟩,
    ⟨479, true, ((mkRat (76547) 500000))⟩,
    ⟨18, true, ((mkRat (339227) 1000000))⟩,
    ⟨47, true, ((mkRat (99119) 250000))⟩,
    ⟨35, true, ((mkRat (294339) 1000000))⟩,
    ⟨124, true, ((mkRat (2899) 8000))⟩,
    ⟨138, true, ((mkRat (364929) 1000000))⟩,
    ⟨245, true, ((mkRat (318701) 1000000))⟩,
    ⟨347, true, ((mkRat (171413) 500000))⟩,
    ⟨458, true, ((mkRat (158813) 1000000))⟩,
    ⟨25, false, ((mkRat (55327) 100000))⟩,
    ⟨35, false, ((mkRat (279537) 500000))⟩,
    ⟨235, false, ((mkRat (438959) 1000000))⟩,
    ⟨345, false, ((mkRat (603387) 1000000))⟩,
    ⟨136, true, ((mkRat (28493) 200000))⟩,
    ⟨189, true, ((mkRat (4771) 31250))⟩,
    ⟨489, true, ((mkRat (30013) 200000))⟩,
    ⟨26, false, ((mkRat (47733) 125000))⟩,
    ⟨56, true, ((mkRat (27089) 250000))⟩,
    ⟨346, false, ((mkRat (473611) 1000000))⟩,
    ⟨456, true, ((mkRat (13273) 100000))⟩,
    ⟨35, true, ((mkRat (73589) 250000))⟩,
    ⟨48, true, ((mkRat (344813) 1000000))⟩,
    ⟨123, true, ((mkRat (65693) 200000))⟩,
    ⟨138, true, ((mkRat (45617) 125000))⟩,
    ⟨245, true, ((mkRat (31873) 100000))⟩,
    ⟨348, true, ((mkRat (67213) 200000))⟩,
    ⟨27, true, ((mkRat (261681) 500000))⟩,
    ⟨134, true, ((mkRat (22433) 125000))⟩,
    ⟨139, true, ((mkRat (59639) 500000))⟩,
    ⟨56, true, ((mkRat (2709) 25000))⟩,
    ⟨456, true, ((mkRat (2074) 15625))⟩,
    ⟨135, true, ((mkRat (162443) 1000000))⟩,
    ⟨158, true, ((mkRat (153229) 1000000))⟩,
    ⟨345, true, ((mkRat (76957) 250000))⟩,
    ⟨26, true, ((mkRat (97407) 500000))⟩,
    ⟨267, true, ((mkRat (10611) 62500))⟩,
    ⟨146, true, ((mkRat (22051) 125000))⟩,
    ⟨25, true, ((mkRat (1737) 8000))⟩,
    ⟨479, true, ((mkRat (30619) 200000))⟩,
    ⟨18, true, ((mkRat (339229) 1000000))⟩,
    ⟨47, true, ((mkRat (1239) 3125))⟩,
    ⟨35, true, ((mkRat (7359) 25000))⟩,
    ⟨124, true, ((mkRat (45301) 125000))⟩,
    ⟨138, true, ((mkRat (7299) 20000))⟩,
    ⟨245, true, ((mkRat (19921) 62500))⟩,
    ⟨347, true, ((mkRat (342827) 1000000))⟩,
    ⟨25, false, ((mkRat (110647) 200000))⟩,
    ⟨35, false, ((mkRat (279519) 500000))⟩,
    ⟨235, false, ((mkRat (438949) 1000000))⟩,
    ⟨345, false, ((mkRat (301683) 500000))⟩,
    ⟨136, true, ((mkRat (5699) 40000))⟩,
    ⟨189, true, ((mkRat (76337) 500000))⟩,
    ⟨26, false, ((mkRat (4773) 12500))⟩,
    ⟨46, true, ((mkRat (96589) 250000))⟩,
    ⟨56, true, ((mkRat (6773) 62500))⟩,
    ⟨346, false, ((mkRat (94719) 200000))⟩,
    ⟨456, true, ((mkRat (132749) 1000000))⟩,
    ⟨269, true, ((mkRat (103061) 1000000))⟩,
    ⟨35, true, ((mkRat (9199) 31250))⟩,
    ⟨138, true, ((mkRat (45619) 125000))⟩,
    ⟨245, true, ((mkRat (318749) 1000000))⟩,
    ⟨56, true, ((mkRat (108369) 1000000))⟩,
    ⟨456, true, ((mkRat (8297) 62500))⟩,
    ⟨135, true, ((mkRat (32489) 200000))⟩,
    ⟨345, true, ((mkRat (6157) 20000))⟩,
    ⟨26, true, ((mkRat (194823) 1000000))⟩,
    ⟨267, true, ((mkRat (169779) 1000000))⟩,
    ⟨146, true, ((mkRat (22053) 125000))⟩,
    ⟨25, true, ((mkRat (13571) 62500))⟩,
    ⟨567, true, ((mkRat (167709) 1000000))⟩,
    ⟨179, true, ((mkRat (8597) 62500))⟩,
    ⟨16, true, ((mkRat (294369) 1000000))⟩,
    ⟨29, true, ((mkRat (97721) 250000))⟩,
    ⟨124, true, ((mkRat (45303) 125000))⟩,
    ⟨245, true, ((mkRat (9961) 31250))⟩,
    ⟨257, true, ((mkRat (53811) 125000))⟩,
    ⟨25, false, ((mkRat (553219) 1000000))⟩,
    ⟨35, false, ((mkRat (279511) 500000))⟩,
    ⟨235, false, ((mkRat (13717) 31250))⟩,
    ⟨367, true, ((mkRat (2517) 12500))⟩,
    ⟨26, false, ((mkRat (95457) 250000))⟩,
    ⟨36, false, ((mkRat (75609) 250000))⟩,
    ⟨46, true, ((mkRat (386359) 1000000))⟩]
theorem bittt_node_rmpppmmmmppmpStage0Records_eq : bittt_node_rmpppmmmmppmpStage0Records = bittt_node_rmpppmmmmppmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmppmpStage0Area0_checked :
    bittt_node_rmpppmmmmppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Area1_checked :
    bittt_node_rmpppmmmmppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Area2_checked :
    bittt_node_rmpppmmmmppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Area3_checked :
    bittt_node_rmpppmmmmppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Area4_checked :
    bittt_node_rmpppmmmmppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Area5_checked :
    bittt_node_rmpppmmmmppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Area6_checked :
    bittt_node_rmpppmmmmppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Area7_checked :
    bittt_node_rmpppmmmmppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Area8_checked :
    bittt_node_rmpppmmmmppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Area9_checked :
    bittt_node_rmpppmmmmppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Area10_checked :
    bittt_node_rmpppmmmmppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Area11_checked :
    bittt_node_rmpppmmmmppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Area12_checked :
    bittt_node_rmpppmmmmppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Area13_checked :
    bittt_node_rmpppmmmmppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Area14_checked :
    bittt_node_rmpppmmmmppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Area15_checked :
    bittt_node_rmpppmmmmppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Area16_checked :
    bittt_node_rmpppmmmmppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Area17_checked :
    bittt_node_rmpppmmmmppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Area18_checked :
    bittt_node_rmpppmmmmppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Area19_checked :
    bittt_node_rmpppmmmmppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Area20_checked :
    bittt_node_rmpppmmmmppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Area21_checked :
    bittt_node_rmpppmmmmppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Area22_checked :
    bittt_node_rmpppmmmmppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Area23_checked :
    bittt_node_rmpppmmmmppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Area24_checked :
    bittt_node_rmpppmmmmppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Area25_checked :
    bittt_node_rmpppmmmmppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Area26_checked :
    bittt_node_rmpppmmmmppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Area27_checked :
    bittt_node_rmpppmmmmppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Area28_checked :
    bittt_node_rmpppmmmmppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Area29_checked :
    bittt_node_rmpppmmmmppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Area30_checked :
    bittt_node_rmpppmmmmppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records (360,8) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Area_checked :
    bittt_node_rmpppmmmmppmpStage0.area.check .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmppmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 8)] bittt_node_rmpppmmmmppmpStage0Records_eq (by decide +kernel) bittt_node_rmpppmmmmppmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppmpStage0Area0_checked, bittt_node_rmpppmmmmppmpStage0Area1_checked, bittt_node_rmpppmmmmppmpStage0Area2_checked, bittt_node_rmpppmmmmppmpStage0Area3_checked, bittt_node_rmpppmmmmppmpStage0Area4_checked, bittt_node_rmpppmmmmppmpStage0Area5_checked, bittt_node_rmpppmmmmppmpStage0Area6_checked, bittt_node_rmpppmmmmppmpStage0Area7_checked, bittt_node_rmpppmmmmppmpStage0Area8_checked, bittt_node_rmpppmmmmppmpStage0Area9_checked, bittt_node_rmpppmmmmppmpStage0Area10_checked, bittt_node_rmpppmmmmppmpStage0Area11_checked, bittt_node_rmpppmmmmppmpStage0Area12_checked, bittt_node_rmpppmmmmppmpStage0Area13_checked, bittt_node_rmpppmmmmppmpStage0Area14_checked, bittt_node_rmpppmmmmppmpStage0Area15_checked, bittt_node_rmpppmmmmppmpStage0Area16_checked, bittt_node_rmpppmmmmppmpStage0Area17_checked, bittt_node_rmpppmmmmppmpStage0Area18_checked, bittt_node_rmpppmmmmppmpStage0Area19_checked, bittt_node_rmpppmmmmppmpStage0Area20_checked, bittt_node_rmpppmmmmppmpStage0Area21_checked, bittt_node_rmpppmmmmppmpStage0Area22_checked, bittt_node_rmpppmmmmppmpStage0Area23_checked, bittt_node_rmpppmmmmppmpStage0Area24_checked, bittt_node_rmpppmmmmppmpStage0Area25_checked, bittt_node_rmpppmmmmppmpStage0Area26_checked, bittt_node_rmpppmmmmppmpStage0Area27_checked, bittt_node_rmpppmmmmppmpStage0Area28_checked, bittt_node_rmpppmmmmppmpStage0Area29_checked, bittt_node_rmpppmmmmppmpStage0Area30_checked]

theorem bittt_node_rmpppmmmmppmpStage0Factors0_checked :
    (listSlice bittt_node_rmpppmmmmppmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Factors1_checked :
    (listSlice bittt_node_rmpppmmmmppmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Factors2_checked :
    (listSlice bittt_node_rmpppmmmmppmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Factors3_checked :
    (listSlice bittt_node_rmpppmmmmppmpStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Factors4_checked :
    (listSlice bittt_node_rmpppmmmmppmpStage0.coordinate.factors (32,1)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Factors_checked : bittt_node_rmpppmmmmppmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppmpStage0Factors0_checked, bittt_node_rmpppmmmmppmpStage0Factors1_checked, bittt_node_rmpppmmmmppmpStage0Factors2_checked, bittt_node_rmpppmmmmppmpStage0Factors3_checked, bittt_node_rmpppmmmmppmpStage0Factors4_checked]

def bittt_node_rmpppmmmmppmpStage0CutData1 : List Cut := (bittt_node_rmpppmmmmppmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmppmpStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (771) 8000), (mkRat (308163) 1000000)), ((mkRat (6019) 62500), (mkRat (400237) 1000000)), ((mkRat (12397) 100000), (mkRat (10603) 20000)), ((mkRat (80399) 250000), (mkRat (185923) 250000)), ((mkRat (304197) 1000000), (mkRat (440763) 500000)), ((mkRat (122293) 1000000), (mkRat (648781) 1000000)), ((mkRat (19021) 31250), 1), ((mkRat (37633) 50000), (mkRat (88157) 100000)), ((mkRat (47221) 100000), (mkRat (881573) 1000000)), ((mkRat (809797) 1000000), 1), ((mkRat (81457) 200000), (mkRat (173211) 200000)), ((mkRat (83281) 250000), (mkRat (197943) 250000))]
theorem bittt_node_rmpppmmmmppmpStage0Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0CutData1 = some bittt_node_rmpppmmmmppmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmppmpStage0CutData2 : List Cut := (bittt_node_rmpppmmmmppmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmppmpStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (771) 8000), (mkRat (308163) 1000000)), ((mkRat (96747) 1000000), (mkRat (400237) 1000000)), ((mkRat (12397) 100000), (mkRat (10603) 20000)), ((mkRat (80399) 250000), (mkRat (185923) 250000)), ((mkRat (304197) 1000000), (mkRat (440763) 500000)), ((mkRat (122293) 1000000), (mkRat (648781) 1000000)), ((mkRat (19021) 31250), 1), ((mkRat (37633) 50000), (mkRat (881501) 1000000)), ((mkRat (472747) 1000000), (mkRat (881559) 1000000)), ((mkRat (809797) 1000000), 1), ((mkRat (81457) 200000), (mkRat (173211) 200000)), ((mkRat (83281) 250000), (mkRat (197943) 250000))]
theorem bittt_node_rmpppmmmmppmpStage0Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmpStage0CutBox1 bittt_node_rmpppmmmmppmpStage0CutData2 = some bittt_node_rmpppmmmmppmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmppmpStage0CutData3 : List Cut := (bittt_node_rmpppmmmmppmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmppmpStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (482277) 500000)), ((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (771) 8000), (mkRat (308163) 1000000)), ((mkRat (96747) 1000000), (mkRat (400237) 1000000)), ((mkRat (12397) 100000), (mkRat (527107) 1000000)), ((mkRat (67541) 200000), (mkRat (185923) 250000)), ((mkRat (304197) 1000000), (mkRat (440763) 500000)), ((mkRat (40379) 200000), (mkRat (648781) 1000000)), ((mkRat (19021) 31250), 1), ((mkRat (37633) 50000), (mkRat (881501) 1000000)), ((mkRat (472747) 1000000), (mkRat (881559) 1000000)), ((mkRat (162053) 200000), 1), ((mkRat (81457) 200000), (mkRat (173211) 200000)), ((mkRat (83281) 250000), (mkRat (197943) 250000))]
theorem bittt_node_rmpppmmmmppmpStage0Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmpStage0CutBox2 bittt_node_rmpppmmmmppmpStage0CutData3 = some bittt_node_rmpppmmmmppmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmppmpStage0CutData4 : List Cut := (bittt_node_rmpppmmmmppmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmppmpStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (482277) 500000)), ((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (771) 8000), (mkRat (308163) 1000000)), ((mkRat (96747) 1000000), (mkRat (400237) 1000000)), ((mkRat (12397) 100000), (mkRat (527107) 1000000)), ((mkRat (67541) 200000), (mkRat (185923) 250000)), ((mkRat (152593) 500000), (mkRat (185883) 250000)), ((mkRat (40379) 200000), (mkRat (110037) 200000)), ((mkRat (19021) 31250), 1), ((mkRat (37633) 50000), (mkRat (881501) 1000000)), ((mkRat (472747) 1000000), (mkRat (881559) 1000000)), ((mkRat (162053) 200000), 1), ((mkRat (6372) 15625), (mkRat (173211) 200000)), ((mkRat (41667) 125000), (mkRat (197943) 250000))]
theorem bittt_node_rmpppmmmmppmpStage0Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmpStage0CutBox3 bittt_node_rmpppmmmmppmpStage0CutData4 = some bittt_node_rmpppmmmmppmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmppmpStage0CutData5 : List Cut := (bittt_node_rmpppmmmmppmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmppmpStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (482277) 500000)), ((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (771) 8000), (mkRat (308163) 1000000)), ((mkRat (96747) 1000000), (mkRat (400237) 1000000)), ((mkRat (12397) 100000), (mkRat (527107) 1000000)), ((mkRat (67541) 200000), (mkRat (721457) 1000000)), ((mkRat (152593) 500000), (mkRat (185883) 250000)), ((mkRat (40379) 200000), (mkRat (265783) 500000)), ((mkRat (19021) 31250), 1), ((mkRat (37633) 50000), (mkRat (881501) 1000000)), ((mkRat (472747) 1000000), (mkRat (881559) 1000000)), ((mkRat (162053) 200000), 1), ((mkRat (6372) 15625), (mkRat (42831) 50000)), ((mkRat (405073) 1000000), (mkRat (789699) 1000000))]
theorem bittt_node_rmpppmmmmppmpStage0Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmpStage0CutBox4 bittt_node_rmpppmmmmppmpStage0CutData5 = some bittt_node_rmpppmmmmppmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmppmpStage0CutData6 : List Cut := (bittt_node_rmpppmmmmppmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmppmpStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (482277) 500000)), ((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (771) 8000), (mkRat (308163) 1000000)), ((mkRat (96747) 1000000), (mkRat (400237) 1000000)), ((mkRat (125671) 1000000), (mkRat (227753) 500000)), ((mkRat (67541) 200000), (mkRat (35981) 50000)), ((mkRat (405891) 1000000), (mkRat (185883) 250000)), ((mkRat (40379) 200000), (mkRat (265783) 500000)), ((mkRat (19021) 31250), 1), ((mkRat (37633) 50000), (mkRat (881501) 1000000)), ((mkRat (472747) 1000000), (mkRat (881559) 1000000)), ((mkRat (162053) 200000), 1), ((mkRat (6372) 15625), (mkRat (42831) 50000)), ((mkRat (405073) 1000000), (mkRat (789699) 1000000))]
theorem bittt_node_rmpppmmmmppmpStage0Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmpStage0CutBox5 bittt_node_rmpppmmmmppmpStage0CutData6 = some bittt_node_rmpppmmmmppmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmppmpStage0CutData7 : List Cut := (bittt_node_rmpppmmmmppmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmppmpStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (482277) 500000)), ((mkRat (347) 500), (mkRat (482277) 500000)), ((mkRat (96417) 1000000), (mkRat (308163) 1000000)), ((mkRat (96747) 1000000), (mkRat (40019) 100000)), ((mkRat (125671) 1000000), (mkRat (23271) 62500)), ((mkRat (67541) 200000), (mkRat (35981) 50000)), ((mkRat (405891) 1000000), (mkRat (185883) 250000)), ((mkRat (40379) 200000), (mkRat (265783) 500000)), ((mkRat (304583) 500000), 1), ((mkRat (37633) 50000), (mkRat (881501) 1000000)), ((mkRat (472747) 1000000), (mkRat (881559) 1000000)), ((mkRat (162053) 200000), 1), ((mkRat (6372) 15625), (mkRat (42831) 50000)), ((mkRat (405073) 1000000), (mkRat (789699) 1000000))]
theorem bittt_node_rmpppmmmmppmpStage0Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmpStage0CutBox6 bittt_node_rmpppmmmmppmpStage0CutData7 = some bittt_node_rmpppmmmmppmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmppmpStage0CutData8 : List Cut := (bittt_node_rmpppmmmmppmpStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmmppmpStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (482277) 500000)), ((mkRat (347) 500), (mkRat (482277) 500000)), ((mkRat (96417) 1000000), (mkRat (1539) 5000)), ((mkRat (96931) 1000000), (mkRat (40019) 100000)), ((mkRat (125671) 1000000), (mkRat (23271) 62500)), ((mkRat (67541) 200000), (mkRat (35981) 50000)), ((mkRat (405891) 1000000), (mkRat (185883) 250000)), ((mkRat (40379) 200000), (mkRat (265783) 500000)), ((mkRat (304583) 500000), 1), ((mkRat (752733) 1000000), (mkRat (88147) 100000)), ((mkRat (472747) 1000000), (mkRat (440771) 500000)), ((mkRat (162053) 200000), 1), ((mkRat (6372) 15625), (mkRat (42831) 50000)), ((mkRat (405073) 1000000), (mkRat (789699) 1000000))]
theorem bittt_node_rmpppmmmmppmpStage0Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmpStage0CutBox7 bittt_node_rmpppmmmmppmpStage0CutData8 = some bittt_node_rmpppmmmmppmpStage0CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmmmppmpStage0CutData9 : List Cut := (bittt_node_rmpppmmmmppmpStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmmmppmpStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (192837) 200000)), ((mkRat (347) 500), (mkRat (482277) 500000)), ((mkRat (51727) 500000), (mkRat (1539) 5000)), ((mkRat (96931) 1000000), (mkRat (40019) 100000)), ((mkRat (125671) 1000000), (mkRat (23271) 62500)), ((mkRat (85023) 250000), (mkRat (35981) 50000)), ((mkRat (405891) 1000000), (mkRat (185883) 250000)), ((mkRat (40379) 200000), (mkRat (265783) 500000)), ((mkRat (304583) 500000), 1), ((mkRat (752733) 1000000), (mkRat (88147) 100000)), ((mkRat (236521) 500000), (mkRat (440771) 500000)), ((mkRat (810689) 1000000), 1), ((mkRat (6372) 15625), (mkRat (42831) 50000)), ((mkRat (405073) 1000000), (mkRat (789699) 1000000))]
theorem bittt_node_rmpppmmmmppmpStage0Cut9_checked : fastRefineBox (bittt_node_rmpppmmmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmpStage0CutBox8 bittt_node_rmpppmmmmppmpStage0CutData9 = some bittt_node_rmpppmmmmppmpStage0CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmmmppmpStage0CutData10 : List Cut := (bittt_node_rmpppmmmmppmpStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmpppmmmmppmpStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (192837) 200000)), ((mkRat (347) 500), (mkRat (482277) 500000)), ((mkRat (51727) 500000), (mkRat (1539) 5000)), ((mkRat (96931) 1000000), (mkRat (40019) 100000)), ((mkRat (125671) 1000000), (mkRat (23271) 62500)), ((mkRat (85023) 250000), (mkRat (35981) 50000)), ((mkRat (405891) 1000000), (mkRat (185297) 250000)), ((mkRat (100991) 500000), (mkRat (265783) 500000)), ((mkRat (304583) 500000), 1), ((mkRat (752733) 1000000), (mkRat (88147) 100000)), ((mkRat (236521) 500000), (mkRat (440771) 500000)), ((mkRat (810689) 1000000), 1), ((mkRat (412493) 1000000), (mkRat (42831) 50000)), ((mkRat (6332) 15625), (mkRat (157811) 200000))]
theorem bittt_node_rmpppmmmmppmpStage0Cut10_checked : fastRefineBox (bittt_node_rmpppmmmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmpStage0CutBox9 bittt_node_rmpppmmmmppmpStage0CutData10 = some bittt_node_rmpppmmmmppmpStage0CutBox10 := by
  decide +kernel

def bittt_node_rmpppmmmmppmpStage0CutData11 : List Cut := (bittt_node_rmpppmmmmppmpStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmpppmmmmppmpStage0CutBox11 : Box := [((mkRat (347) 500), (mkRat (192837) 200000)), ((mkRat (347) 500), (mkRat (482277) 500000)), ((mkRat (51727) 500000), (mkRat (1539) 5000)), ((mkRat (96931) 1000000), (mkRat (40019) 100000)), ((mkRat (25193) 200000), (mkRat (23271) 62500)), ((mkRat (85023) 250000), (mkRat (168407) 250000)), ((mkRat (405937) 1000000), (mkRat (185297) 250000)), ((mkRat (100991) 500000), (mkRat (265287) 500000)), ((mkRat (304583) 500000), 1), ((mkRat (752733) 1000000), (mkRat (88147) 100000)), ((mkRat (236521) 500000), (mkRat (440771) 500000)), ((mkRat (810689) 1000000), 1), ((mkRat (412493) 1000000), (mkRat (428197) 500000)), ((mkRat (6332) 15625), (mkRat (157811) 200000))]
theorem bittt_node_rmpppmmmmppmpStage0Cut11_checked : fastRefineBox (bittt_node_rmpppmmmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmpStage0CutBox10 bittt_node_rmpppmmmmppmpStage0CutData11 = some bittt_node_rmpppmmmmppmpStage0CutBox11 := by
  decide +kernel

def bittt_node_rmpppmmmmppmpStage0CutData12 : List Cut := (bittt_node_rmpppmmmmppmpStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmpppmmmmppmpStage0CutBox12 : Box := [((mkRat (347) 500), (mkRat (192837) 200000)), ((mkRat (347) 500), (mkRat (192837) 200000)), ((mkRat (51727) 500000), (mkRat (1539) 5000)), ((mkRat (96931) 1000000), (mkRat (197727) 500000)), ((mkRat (25193) 200000), (mkRat (35389) 100000)), ((mkRat (85023) 250000), (mkRat (168407) 250000)), ((mkRat (405937) 1000000), (mkRat (185297) 250000)), ((mkRat (100991) 500000), (mkRat (265287) 500000)), ((mkRat (306701) 500000), 1), ((mkRat (752733) 1000000), (mkRat (88147) 100000)), ((mkRat (236521) 500000), (mkRat (440771) 500000)), ((mkRat (810689) 1000000), 1), ((mkRat (412493) 1000000), (mkRat (428197) 500000)), ((mkRat (101943) 250000), (mkRat (157811) 200000))]
theorem bittt_node_rmpppmmmmppmpStage0Cut12_checked : fastRefineBox (bittt_node_rmpppmmmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmpStage0CutBox11 bittt_node_rmpppmmmmppmpStage0CutData12 = some bittt_node_rmpppmmmmppmpStage0CutBox12 := by
  decide +kernel

def bittt_node_rmpppmmmmppmpStage0CutData13 : List Cut := (bittt_node_rmpppmmmmppmpStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmpppmmmmppmpStage0CutBox13 : Box := [((mkRat (347) 500), (mkRat (192837) 200000)), ((mkRat (347) 500), (mkRat (192837) 200000)), ((mkRat (51727) 500000), (mkRat (38203) 125000)), ((mkRat (48547) 500000), (mkRat (197727) 500000)), ((mkRat (25193) 200000), (mkRat (35389) 100000)), ((mkRat (85023) 250000), (mkRat (168407) 250000)), ((mkRat (405937) 1000000), (mkRat (185297) 250000)), ((mkRat (100991) 500000), (mkRat (265287) 500000)), ((mkRat (306701) 500000), 1), ((mkRat (378729) 500000), (mkRat (881283) 1000000)), ((mkRat (236521) 500000), (mkRat (440233) 500000)), ((mkRat (810689) 1000000), 1), ((mkRat (412493) 1000000), (mkRat (428197) 500000)), ((mkRat (101943) 250000), (mkRat (157811) 200000))]
theorem bittt_node_rmpppmmmmppmpStage0Cut13_checked : fastRefineBox (bittt_node_rmpppmmmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmpStage0CutBox12 bittt_node_rmpppmmmmppmpStage0CutData13 = some bittt_node_rmpppmmmmppmpStage0CutBox13 := by
  decide +kernel

def bittt_node_rmpppmmmmppmpStage0CutData14 : List Cut := (bittt_node_rmpppmmmmppmpStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmpppmmmmppmpStage0CutBox14 : Box := [((mkRat (347) 500), (mkRat (47853) 50000)), ((mkRat (347) 500), (mkRat (192837) 200000)), ((mkRat (32071) 250000), (mkRat (38203) 125000)), ((mkRat (48547) 500000), (mkRat (197727) 500000)), ((mkRat (25193) 200000), (mkRat (35389) 100000)), ((mkRat (85023) 250000), (mkRat (168407) 250000)), ((mkRat (405937) 1000000), (mkRat (185297) 250000)), ((mkRat (100991) 500000), (mkRat (265287) 500000)), ((mkRat (306701) 500000), 1), ((mkRat (378729) 500000), (mkRat (881283) 1000000)), ((mkRat (120133) 250000), (mkRat (440233) 500000)), ((mkRat (817493) 1000000), 1), ((mkRat (412493) 1000000), (mkRat (428197) 500000)), ((mkRat (101943) 250000), (mkRat (157811) 200000))]
theorem bittt_node_rmpppmmmmppmpStage0Cut14_checked : fastRefineBox (bittt_node_rmpppmmmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmpStage0CutBox13 bittt_node_rmpppmmmmppmpStage0CutData14 = some bittt_node_rmpppmmmmppmpStage0CutBox14 := by
  decide +kernel

def bittt_node_rmpppmmmmppmpStage0CutData15 : List Cut := (bittt_node_rmpppmmmmppmpStage0.coordinate.updates.drop 70).take 5
def bittt_node_rmpppmmmmppmpStage0CutBox15 : Box := [((mkRat (347) 500), (mkRat (47853) 50000)), ((mkRat (347) 500), (mkRat (192837) 200000)), ((mkRat (32071) 250000), (mkRat (38203) 125000)), ((mkRat (48547) 500000), (mkRat (197727) 500000)), ((mkRat (25193) 200000), (mkRat (35389) 100000)), ((mkRat (344427) 1000000), (mkRat (168407) 250000)), ((mkRat (405937) 1000000), (mkRat (73259) 100000)), ((mkRat (202059) 1000000), (mkRat (265287) 500000)), ((mkRat (306701) 500000), 1), ((mkRat (378729) 500000), (mkRat (881283) 1000000)), ((mkRat (120133) 250000), (mkRat (440233) 500000)), ((mkRat (817493) 1000000), 1), ((mkRat (6598) 15625), (mkRat (428197) 500000)), ((mkRat (101943) 250000), (mkRat (787687) 1000000))]
theorem bittt_node_rmpppmmmmppmpStage0Cut15_checked : fastRefineBox (bittt_node_rmpppmmmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmpStage0CutBox14 bittt_node_rmpppmmmmppmpStage0CutData15 = some bittt_node_rmpppmmmmppmpStage0CutBox15 := by
  decide +kernel

def bittt_node_rmpppmmmmppmpStage0CutData16 : List Cut := (bittt_node_rmpppmmmmppmpStage0.coordinate.updates.drop 75).take 5
def bittt_node_rmpppmmmmppmpStage0CutBox16 : Box := [((mkRat (347) 500), (mkRat (47853) 50000)), ((mkRat (347) 500), (mkRat (192837) 200000)), ((mkRat (32071) 250000), (mkRat (38203) 125000)), ((mkRat (48547) 500000), (mkRat (197727) 500000)), ((mkRat (126441) 1000000), (mkRat (35389) 100000)), ((mkRat (344427) 1000000), (mkRat (33359) 50000)), ((mkRat (405977) 1000000), (mkRat (73259) 100000)), ((mkRat (202059) 1000000), (mkRat (250023) 500000)), ((mkRat (306701) 500000), 1), ((mkRat (378729) 500000), (mkRat (881283) 1000000)), ((mkRat (120133) 250000), (mkRat (440233) 500000)), ((mkRat (817493) 1000000), 1), ((mkRat (6598) 15625), (mkRat (85499) 100000)), ((mkRat (101943) 250000), (mkRat (787687) 1000000))]
theorem bittt_node_rmpppmmmmppmpStage0Cut16_checked : fastRefineBox (bittt_node_rmpppmmmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmpStage0CutBox15 bittt_node_rmpppmmmmppmpStage0CutData16 = some bittt_node_rmpppmmmmppmpStage0CutBox16 := by
  decide +kernel

def bittt_node_rmpppmmmmppmpStage0CutData17 : List Cut := (bittt_node_rmpppmmmmppmpStage0.coordinate.updates.drop 80).take 5
def bittt_node_rmpppmmmmppmpStage0CutBox17 : Box := [((mkRat (347) 500), (mkRat (47853) 50000)), ((mkRat (347) 500), (mkRat (47853) 50000)), ((mkRat (32071) 250000), (mkRat (38203) 125000)), ((mkRat (48547) 500000), (mkRat (189117) 500000)), ((mkRat (126441) 1000000), (mkRat (342893) 1000000)), ((mkRat (344427) 1000000), (mkRat (33359) 50000)), ((mkRat (405977) 1000000), (mkRat (73259) 100000)), ((mkRat (202059) 1000000), (mkRat (250023) 500000)), ((mkRat (306701) 500000), 1), ((mkRat (378729) 500000), (mkRat (881283) 1000000)), ((mkRat (120133) 250000), (mkRat (440233) 500000)), ((mkRat (817493) 1000000), 1), ((mkRat (6598) 15625), (mkRat (85499) 100000)), ((mkRat (16587) 40000), (mkRat (78751) 100000))]
theorem bittt_node_rmpppmmmmppmpStage0Cut17_checked : fastRefineBox (bittt_node_rmpppmmmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmpStage0CutBox16 bittt_node_rmpppmmmmppmpStage0CutData17 = some bittt_node_rmpppmmmmppmpStage0CutBox17 := by
  decide +kernel

def bittt_node_rmpppmmmmppmpStage0CutData18 : List Cut := (bittt_node_rmpppmmmmppmpStage0.coordinate.updates.drop 85).take 1
def bittt_node_rmpppmmmmppmpStage0CutBox18 : Box := [((mkRat (347) 500), (mkRat (47853) 50000)), ((mkRat (347) 500), (mkRat (47853) 50000)), ((mkRat (32071) 250000), (mkRat (38203) 125000)), ((mkRat (48547) 500000), (mkRat (189117) 500000)), ((mkRat (126441) 1000000), (mkRat (342893) 1000000)), ((mkRat (344427) 1000000), (mkRat (33359) 50000)), ((mkRat (405977) 1000000), (mkRat (73259) 100000)), ((mkRat (202059) 1000000), (mkRat (250023) 500000)), ((mkRat (628449) 1000000), 1), ((mkRat (378729) 500000), (mkRat (881283) 1000000)), ((mkRat (120133) 250000), (mkRat (440233) 500000)), ((mkRat (817493) 1000000), 1), ((mkRat (6598) 15625), (mkRat (85499) 100000)), ((mkRat (16587) 40000), (mkRat (78751) 100000))]
theorem bittt_node_rmpppmmmmppmpStage0Cut18_checked : fastRefineBox (bittt_node_rmpppmmmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmpStage0CutBox17 bittt_node_rmpppmmmmppmpStage0CutData18 = some bittt_node_rmpppmmmmppmpStage0CutBox18 := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0.coordinate.updates = some bittt_node_rmpppmmmmppmpStage0.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmppmpStage0CutData1 ++ (bittt_node_rmpppmmmmppmpStage0CutData2 ++ (bittt_node_rmpppmmmmppmpStage0CutData3 ++ (bittt_node_rmpppmmmmppmpStage0CutData4 ++ (bittt_node_rmpppmmmmppmpStage0CutData5 ++ (bittt_node_rmpppmmmmppmpStage0CutData6 ++ (bittt_node_rmpppmmmmppmpStage0CutData7 ++ (bittt_node_rmpppmmmmppmpStage0CutData8 ++ (bittt_node_rmpppmmmmppmpStage0CutData9 ++ (bittt_node_rmpppmmmmppmpStage0CutData10 ++ (bittt_node_rmpppmmmmppmpStage0CutData11 ++ (bittt_node_rmpppmmmmppmpStage0CutData12 ++ (bittt_node_rmpppmmmmppmpStage0CutData13 ++ (bittt_node_rmpppmmmmppmpStage0CutData14 ++ (bittt_node_rmpppmmmmppmpStage0CutData15 ++ (bittt_node_rmpppmmmmppmpStage0CutData16 ++ (bittt_node_rmpppmmmmppmpStage0CutData17 ++ (bittt_node_rmpppmmmmppmpStage0CutData18)))))))))))))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmppmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmppmpStage0CutBox18 = bittt_node_rmpppmmmmppmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmpStage0Input updates = some bittt_node_rmpppmmmmppmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmppmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmpStage0Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmpStage0Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmpStage0Cut9_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmpStage0Cut10_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmpStage0Cut11_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmpStage0Cut12_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmpStage0Cut13_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmpStage0Cut14_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmpStage0Cut15_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmpStage0Cut16_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmpStage0Cut17_checked (bittt_node_rmpppmmmmppmpStage0Cut18_checked)))))))))))))))))))

theorem bittt_node_rmpppmmmmppmpStage0Coordinate_checked :
    bittt_node_rmpppmmmmppmpStage0.coordinate.check .bittt bittt_node_rmpppmmmmppmpStage0Input bittt_node_rmpppmmmmppmpStage0Facts6 bittt_node_rmpppmmmmppmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmppmpStage0Factors_checked bittt_node_rmpppmmmmppmpStage0Cuts_checked

theorem bittt_node_rmpppmmmmppmpStage0_checked : bittt_node_rmpppmmmmppmpStage0.check .bittt bittt_node_rmpppmmmmppmpStage0Input (Bracket.fact (2, 4, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmppmpStage0Signs_checked bittt_node_rmpppmmmmppmpStage0Area_checked (bittt_node_rmpppmmmmppmpStage0Records_eq ▸ bittt_node_rmpppmmmmppmpStage0Coordinate_checked)

def bittt_node_rmpppmmmmppmpEndInput : Box := [((mkRat (347) 500), (mkRat (47853) 50000)), ((mkRat (347) 500), (mkRat (47853) 50000)), ((mkRat (32071) 250000), (mkRat (38203) 125000)), ((mkRat (48547) 500000), (mkRat (189117) 500000)), ((mkRat (126441) 1000000), (mkRat (342893) 1000000)), ((mkRat (344427) 1000000), (mkRat (33359) 50000)), ((mkRat (405977) 1000000), (mkRat (73259) 100000)), ((mkRat (202059) 1000000), (mkRat (250023) 500000)), ((mkRat (628449) 1000000), 1), ((mkRat (378729) 500000), (mkRat (881283) 1000000)), ((mkRat (120133) 250000), (mkRat (440233) 500000)), ((mkRat (817493) 1000000), 1), ((mkRat (6598) 15625), (mkRat (85499) 100000)), ((mkRat (16587) 40000), (mkRat (78751) 100000))]

def bittt_node_rmpppmmmmppmpEndFacts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))

def bittt_node_rmpppmmmmppmpEndSignData1 : List SignStep := (bittt_node_rmpppmmmmppmpEnd.signs.drop 0).take 8
def bittt_node_rmpppmmmmppmpEndFacts1 : List SFact := bittt_node_rmpppmmmmppmpEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmpEndFacts0
theorem bittt_node_rmpppmmmmppmpEndSigns1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts0 bittt_node_rmpppmmmmppmpEndSignData1 = some bittt_node_rmpppmmmmppmpEndFacts1 := by
  decide +kernel

def bittt_node_rmpppmmmmppmpEndSignData2 : List SignStep := (bittt_node_rmpppmmmmppmpEnd.signs.drop 8).take 8
def bittt_node_rmpppmmmmppmpEndFacts2 : List SFact := bittt_node_rmpppmmmmppmpEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmpEndFacts1
theorem bittt_node_rmpppmmmmppmpEndSigns2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts1 bittt_node_rmpppmmmmppmpEndSignData2 = some bittt_node_rmpppmmmmppmpEndFacts2 := by
  decide +kernel

def bittt_node_rmpppmmmmppmpEndSignData3 : List SignStep := (bittt_node_rmpppmmmmppmpEnd.signs.drop 16).take 8
def bittt_node_rmpppmmmmppmpEndFacts3 : List SFact := bittt_node_rmpppmmmmppmpEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmpEndFacts2
theorem bittt_node_rmpppmmmmppmpEndSigns3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts2 bittt_node_rmpppmmmmppmpEndSignData3 = some bittt_node_rmpppmmmmppmpEndFacts3 := by
  decide +kernel

def bittt_node_rmpppmmmmppmpEndSignData4 : List SignStep := (bittt_node_rmpppmmmmppmpEnd.signs.drop 24).take 8
def bittt_node_rmpppmmmmppmpEndFacts4 : List SFact := bittt_node_rmpppmmmmppmpEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmpEndFacts3
theorem bittt_node_rmpppmmmmppmpEndSigns4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts3 bittt_node_rmpppmmmmppmpEndSignData4 = some bittt_node_rmpppmmmmppmpEndFacts4 := by
  decide +kernel

def bittt_node_rmpppmmmmppmpEndSignData5 : List SignStep := (bittt_node_rmpppmmmmppmpEnd.signs.drop 32).take 8
def bittt_node_rmpppmmmmppmpEndFacts5 : List SFact := bittt_node_rmpppmmmmppmpEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmpEndFacts4
theorem bittt_node_rmpppmmmmppmpEndSigns5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts4 bittt_node_rmpppmmmmppmpEndSignData5 = some bittt_node_rmpppmmmmppmpEndFacts5 := by
  decide +kernel

def bittt_node_rmpppmmmmppmpEndSignData6 : List SignStep := (bittt_node_rmpppmmmmppmpEnd.signs.drop 40).take 2
def bittt_node_rmpppmmmmppmpEndFacts6 : List SFact := bittt_node_rmpppmmmmppmpEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmpEndFacts5
theorem bittt_node_rmpppmmmmppmpEndSigns6_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts5 bittt_node_rmpppmmmmppmpEndSignData6 = some bittt_node_rmpppmmmmppmpEndFacts6 := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpEndSigns_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts0 bittt_node_rmpppmmmmppmpEnd.signs = some bittt_node_rmpppmmmmppmpEndFacts6 := by
  let chunks := bittt_node_rmpppmmmmppmpEndSignData1 ++ (bittt_node_rmpppmmmmppmpEndSignData2 ++ (bittt_node_rmpppmmmmppmpEndSignData3 ++ (bittt_node_rmpppmmmmppmpEndSignData4 ++ (bittt_node_rmpppmmmmppmpEndSignData5 ++ (bittt_node_rmpppmmmmppmpEndSignData6)))))
  have hSteps : chunks = bittt_node_rmpppmmmmppmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts0 steps = some bittt_node_rmpppmmmmppmpEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmppmpEndSigns1_checked (replaySigns_compose bittt_node_rmpppmmmmppmpEndSigns2_checked (replaySigns_compose bittt_node_rmpppmmmmppmpEndSigns3_checked (replaySigns_compose bittt_node_rmpppmmmmppmpEndSigns4_checked (replaySigns_compose bittt_node_rmpppmmmmppmpEndSigns5_checked (bittt_node_rmpppmmmmppmpEndSigns6_checked))))))

theorem bittt_node_rmpppmmmmppmpEndSeeds0_checked :
    (listSlice bittt_node_rmpppmmmmppmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpEndSeeds1_checked :
    (listSlice bittt_node_rmpppmmmmppmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpEndSeeds2_checked :
    (listSlice bittt_node_rmpppmmmmppmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpEndSeeds3_checked :
    (listSlice bittt_node_rmpppmmmmppmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpEndSeeds4_checked :
    (listSlice bittt_node_rmpppmmmmppmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpEndSeeds5_checked :
    (listSlice bittt_node_rmpppmmmmppmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpEndSeeds6_checked :
    (listSlice bittt_node_rmpppmmmmppmpEnd.area.seeds (48,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpEndSeeds_checked : bittt_node_rmpppmmmmppmpEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppmpEndSeeds0_checked, bittt_node_rmpppmmmmppmpEndSeeds1_checked, bittt_node_rmpppmmmmppmpEndSeeds2_checked, bittt_node_rmpppmmmmppmpEndSeeds3_checked, bittt_node_rmpppmmmmppmpEndSeeds4_checked, bittt_node_rmpppmmmmppmpEndSeeds5_checked, bittt_node_rmpppmmmmppmpEndSeeds6_checked]

def bittt_node_rmpppmmmmppmpEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (120409) 250000))⟩,
    ⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨25, true, ((mkRat (119516169) 500000000))⟩,
    ⟨34, true, ((mkRat (55275163249) 62500000000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨245, true, ((mkRat (279) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (47853) 50000))⟩,
    ⟨14, false, ((mkRat (9049815801) 25000000000))⟩,
    ⟨16, false, ((mkRat (3505662927) 5000000000))⟩,
    ⟨23, false, ((mkRat (1828128159) 6250000000))⟩,
    ⟨24, false, ((mkRat (47853) 50000))⟩,
    ⟨34, false, ((mkRat (123443049163) 125000000000))⟩,
    ⟨35, false, ((mkRat (162739910689) 250000000000))⟩,
    ⟨37, false, ((mkRat (200165762121) 250000000000))⟩,
    ⟨38, false, ((mkRat (58647214557) 62500000000))⟩,
    ⟨46, false, ((mkRat (356485641727) 500000000000))⟩,
    ⟨123, false, ((mkRat (63120427) 125000000))⟩,
    ⟨124, false, ((mkRat (138838689) 250000000))⟩,
    ⟨234, false, ((mkRat (30526799959) 62500000000))⟩,
    ⟨235, false, ((mkRat (47202091477) 125000000000))⟩,
    ⟨357, false, ((mkRat (657789053441) 1000000000000))⟩,
    ⟨39, false, ((mkRat (76833) 125000))⟩,
    ⟨146, false, ((mkRat (73871) 200000))⟩,
    ⟨135, true, ((mkRat (104389) 1000000))⟩,
    ⟨26, true, ((mkRat (24609) 125000))⟩,
    ⟨136, true, ((mkRat (57031) 500000))⟩,
    ⟨234, true, ((mkRat (147883) 1000000))⟩,
    ⟨379, true, ((mkRat (96433) 1000000))⟩,
    ⟨345, true, ((mkRat (272189) 1000000))⟩,
    ⟨248, true, ((mkRat (237847) 1000000))⟩,
    ⟨458, true, ((mkRat (20889) 200000))⟩,
    ⟨456, true, ((mkRat (135747) 1000000))⟩,
    ⟨135, true, ((mkRat (14237) 100000))⟩,
    ⟨46, true, ((mkRat (82327) 200000))⟩,
    ⟨56, true, ((mkRat (31443) 200000))⟩,
    ⟨146, true, ((mkRat (17081) 100000))⟩,
    ⟨489, true, ((mkRat (6151) 62500))⟩,
    ⟨479, true, ((mkRat (17997) 125000))⟩,
    ⟨24, true, ((mkRat (701507) 1000000))⟩,
    ⟨35, true, ((mkRat (68643) 200000))⟩,
    ⟨48, true, ((mkRat (58089) 200000))⟩,
    ⟨245, true, ((mkRat (321747) 1000000))⟩,
    ⟨347, true, ((mkRat (333409) 1000000))⟩,
    ⟨348, true, ((mkRat (4444) 15625))⟩,
    ⟨13, true, ((mkRat (701507) 1000000))⟩,
    ⟨458, true, ((mkRat (140971) 1000000))⟩,
    ⟨25, false, ((mkRat (542313) 1000000))⟩,
    ⟨35, false, ((mkRat (11011) 20000))⟩,
    ⟨235, false, ((mkRat (3751) 10000))⟩,
    ⟨345, true, ((mkRat (311691) 1000000))⟩,
    ⟨369, true, ((mkRat (55537) 500000))⟩,
    ⟨345, false, ((mkRat (55133) 100000))⟩,
    ⟨136, true, ((mkRat (142549) 1000000))⟩,
    ⟨489, true, ((mkRat (69507) 500000))⟩,
    ⟨26, true, ((mkRat (198129) 1000000))⟩,
    ⟨46, false, ((mkRat (620947) 1000000))⟩,
    ⟨26, false, ((mkRat (345919) 1000000))⟩,
    ⟨46, true, ((mkRat (88017) 200000))⟩,
    ⟨346, false, ((mkRat (199521) 500000))⟩,
    ⟨456, true, ((mkRat (3141) 20000))⟩,
    ⟨24, true, ((mkRat (365607) 500000))⟩,
    ⟨39, true, ((mkRat (148537) 500000))⟩,
    ⟨48, true, ((mkRat (326971) 1000000))⟩,
    ⟨245, true, ((mkRat (6861) 20000))⟩,
    ⟨348, true, ((mkRat (162507) 500000))⟩,
    ⟨379, true, ((mkRat (6139) 62500))⟩,
    ⟨234, true, ((mkRat (92741) 500000))⟩,
    ⟨345, true, ((mkRat (33503) 100000))⟩,
    ⟨456, true, ((mkRat (168119) 1000000))⟩,
    ⟨135, true, ((mkRat (20967) 125000))⟩,
    ⟨56, true, ((mkRat (84521) 500000))⟩,
    ⟨345, true, ((mkRat (177523) 500000))⟩,
    ⟨26, true, ((mkRat (44553) 200000))⟩,
    ⟨25, true, ((mkRat (6801) 25000))⟩,
    ⟨479, true, ((mkRat (154091) 1000000))⟩,
    ⟨24, true, ((mkRat (15117) 20000))⟩,
    ⟨35, true, ((mkRat (177521) 500000))⟩,
    ⟨245, true, ((mkRat (354119) 1000000))⟩,
    ⟨347, true, ((mkRat (69063) 200000))⟩,
    ⟨13, true, ((mkRat (15117) 20000))⟩,
    ⟨25, false, ((mkRat (509941) 1000000))⟩,
    ⟨35, false, ((mkRat (517147) 1000000))⟩,
    ⟨235, false, ((mkRat (368473) 1000000))⟩,
    ⟨245, false, ((mkRat (252691) 500000))⟩,
    ⟨345, false, ((mkRat (539503) 1000000))⟩,
    ⟨136, true, ((mkRat (166091) 1000000))⟩,
    ⟨346, true, ((mkRat (222893) 1000000))⟩,
    ⟨26, false, ((mkRat (81589) 250000))⟩,
    ⟨36, false, ((mkRat (116313) 500000))⟩,
    ⟨46, true, ((mkRat (460043) 1000000))⟩,
    ⟨236, false, ((mkRat (182473) 1000000))⟩,
    ⟨346, false, ((mkRat (195223) 500000))⟩,
    ⟨456, true, ((mkRat (44747) 250000))⟩,
    ⟨56, false, ((mkRat (6103) 20000))⟩,
    ⟨456, false, ((mkRat (159691) 500000))⟩,
    ⟨24, true, ((mkRat (12122) 15625))⟩,
    ⟨245, true, ((mkRat (91247) 250000))⟩,
    ⟨12, true, ((mkRat (486571) 1000000))⟩,
    ⟨234, true, ((mkRat (98331) 500000))⟩,
    ⟨345, true, ((mkRat (356389) 1000000))⟩,
    ⟨456, true, ((mkRat (18207) 100000))⟩,
    ⟨236, true, ((mkRat (48971) 500000))⟩,
    ⟨135, true, ((mkRat (85631) 500000))⟩,
    ⟨56, true, ((mkRat (172129) 1000000))⟩,
    ⟨345, true, ((mkRat (95277) 250000))⟩,
    ⟨26, true, ((mkRat (230539) 1000000))⟩,
    ⟨25, true, ((mkRat (295053) 1000000))⟩,
    ⟨234, true, ((mkRat (49959) 250000))⟩,
    ⟨23, true, ((mkRat (19171) 200000))⟩,
    ⟨24, true, ((mkRat (391791) 500000))⟩,
    ⟨35, true, ((mkRat (358129) 1000000))⟩,
    ⟨234, false, ((mkRat (479919) 1000000))⟩,
    ⟨245, true, ((mkRat (36807) 100000))⟩,
    ⟨13, true, ((mkRat (391791) 500000))⟩,
    ⟨25, false, ((mkRat (49599) 100000))⟩,
    ⟨35, false, ((mkRat (251237) 500000))⟩,
    ⟨235, false, ((mkRat (180603) 500000))⟩,
    ⟨245, false, ((mkRat (250519) 500000))⟩,
    ⟨345, false, ((mkRat (16763) 31250))⟩,
    ⟨136, true, ((mkRat (88363) 500000))⟩,
    ⟨346, true, ((mkRat (117113) 500000))⟩,
    ⟨26, false, ((mkRat (63179) 200000))⟩,
    ⟨36, false, ((mkRat (4381) 20000))⟩,
    ⟨46, true, ((mkRat (474567) 1000000))⟩,
    ⟨236, false, ((mkRat (87603) 500000))⟩,
    ⟨346, false, ((mkRat (383759) 1000000))⟩,
    ⟨456, true, ((mkRat (192891) 1000000))⟩,
    ⟨56, false, ((mkRat (147301) 500000))⟩,
    ⟨456, false, ((mkRat (157519) 500000))⟩,
    ⟨24, true, ((mkRat (399053) 500000))⟩,
    ⟨245, true, ((mkRat (378891) 1000000))⟩,
    ⟨12, true, ((mkRat (10521) 20000))⟩,
    ⟨456, true, ((mkRat (195677) 1000000))⟩,
    ⟨236, true, ((mkRat (103473) 1000000))⟩,
    ⟨135, true, ((mkRat (34571) 200000))⟩,
    ⟨56, true, ((mkRat (2812) 15625))⟩,
    ⟨345, true, ((mkRat (79253) 200000))⟩,
    ⟨26, true, ((mkRat (2917) 12500))⟩,
    ⟨25, true, ((mkRat (77577) 250000))⟩,
    ⟨234, true, ((mkRat (218343) 1000000))⟩,
    ⟨23, true, ((mkRat (117783) 1000000))⟩,
    ⟨24, true, ((mkRat (800927) 1000000))⟩,
    ⟨35, true, ((mkRat (22873) 62500))⟩,
    ⟨234, false, ((mkRat (93193) 200000))⟩,
    ⟨245, true, ((mkRat (381677) 1000000))⟩,
    ⟨13, true, ((mkRat (800927) 1000000))⟩,
    ⟨25, false, ((mkRat (482383) 1000000))⟩,
    ⟨35, false, ((mkRat (486303) 1000000))⟩,
    ⟨235, false, ((mkRat (351509) 1000000))⟩,
    ⟨245, false, ((mkRat (245849) 500000))⟩,
    ⟨345, false, ((mkRat (528577) 1000000))⟩,
    ⟨136, true, ((mkRat (11639) 62500))⟩,
    ⟨346, true, ((mkRat (244913) 1000000))⟩,
    ⟨26, false, ((mkRat (7613) 25000))⟩,
    ⟨36, false, ((mkRat (39563) 200000))⟩,
    ⟨46, true, ((mkRat (489683) 1000000))⟩,
    ⟨236, false, ((mkRat (165509) 1000000))⟩,
    ⟨346, false, ((mkRat (74433) 200000))⟩,
    ⟨456, true, ((mkRat (102911) 500000))⟩,
    ⟨56, false, ((mkRat (282317) 1000000))⟩,
    ⟨456, false, ((mkRat (152849) 500000))⟩,
    ⟨24, true, ((mkRat (816043) 1000000))⟩,
    ⟨245, true, ((mkRat (195911) 500000))⟩,
    ⟨12, true, ((mkRat (110923) 200000))⟩,
    ⟨456, true, ((mkRat (208507) 1000000))⟩,
    ⟨236, true, ((mkRat (27139) 250000))⟩,
    ⟨56, true, ((mkRat (186673) 1000000))⟩,
    ⟨134, true, ((mkRat (317951) 1000000))⟩,
    ⟨345, true, ((mkRat (207507) 500000))⟩,
    ⟨26, true, ((mkRat (47819) 200000))⟩,
    ⟨25, true, ((mkRat (328959) 1000000))⟩,
    ⟨234, true, ((mkRat (24343) 100000))⟩,
    ⟨14, true, ((mkRat (131333) 1000000))⟩,
    ⟨23, true, ((mkRat (37459) 250000))⟩,
    ⟨24, true, ((mkRat (410889) 500000))⟩,
    ⟨35, true, ((mkRat (372673) 1000000))⟩,
    ⟨234, false, ((mkRat (222337) 500000))⟩,
    ⟨245, true, ((mkRat (394507) 1000000))⟩,
    ⟨13, true, ((mkRat (410889) 500000))⟩,
    ⟨25, false, ((mkRat (469553) 1000000))⟩,
    ⟨35, false, ((mkRat (9399) 20000))⟩,
    ⟨235, false, ((mkRat (338737) 1000000))⟩,
    ⟨245, false, ((mkRat (241419) 500000))⟩,
    ⟨345, false, ((mkRat (32617) 62500))⟩,
    ⟨26, false, ((mkRat (73007) 250000))⟩,
    ⟨36, false, ((mkRat (42691) 250000))⟩,
    ⟨46, true, ((mkRat (127591) 250000))⟩,
    ⟨56, true, ((mkRat (24079) 125000))⟩,
    ⟨236, false, ((mkRat (152737) 1000000))⟩,
    ⟨346, false, ((mkRat (178699) 500000))⟩,
    ⟨456, true, ((mkRat (222253) 1000000))⟩,
    ⟨56, false, ((mkRat (135379) 500000))⟩,
    ⟨456, false, ((mkRat (148419) 500000))⟩,
    ⟨24, true, ((mkRat (842459) 1000000))⟩,
    ⟨35, true, ((mkRat (47329) 125000))⟩,
    ⟨245, true, ((mkRat (408253) 1000000))⟩,
    ⟨12, true, ((mkRat (593827) 1000000))⟩,
    ⟨16, true, ((mkRat (437063) 1000000))⟩,
    ⟨26, true, ((mkRat (240521) 1000000))⟩,
    ⟨146, true, ((mkRat (7543) 25000))⟩,
    ⟨236, true, ((mkRat (114557) 1000000))⟩,
    ⟨56, true, ((mkRat (203077) 1000000))⟩,
    ⟨456, true, ((mkRat (56801) 250000))⟩,
    ⟨134, true, ((mkRat (44253) 125000))⟩,
    ⟨345, true, ((mkRat (438711) 1000000))⟩,
    ⟨26, true, ((mkRat (245493) 1000000))⟩,
    ⟨25, true, ((mkRat (177631) 500000))⟩,
    ⟨234, true, ((mkRat (272467) 1000000))⟩,
    ⟨14, true, ((mkRat (188257) 1000000))⟩,
    ⟨23, true, ((mkRat (94643) 500000))⟩,
    ⟨24, true, ((mkRat (171303) 200000))⟩,
    ⟨34, true, ((mkRat (910343) 1000000))⟩,
    ⟨35, true, ((mkRat (389077) 1000000))⟩,
    ⟨234, false, ((mkRat (83427) 200000))⟩,
    ⟨245, true, ((mkRat (103301) 250000))⟩,
    ⟨13, true, ((mkRat (171303) 200000))⟩,
    ⟨25, false, ((mkRat (56357) 125000))⟩,
    ⟨35, false, ((mkRat (55853) 125000))⟩,
    ⟨25, true, ((mkRat (355279) 1000000))⟩,
    ⟨235, false, ((mkRat (80621) 250000))⟩,
    ⟨245, false, ((mkRat (232103) 500000))⟩,
    ⟨345, false, ((mkRat (126367) 250000))⟩,
    ⟨456, false, ((mkRat (2757) 10000))⟩,
    ⟨36, true, ((mkRat (101343) 1000000))⟩,
    ⟨56, true, ((mkRat (107331) 500000))⟩,
    ⟨236, false, ((mkRat (34121) 250000))⟩,
    ⟨456, true, ((mkRat (3071) 12500))⟩,
    ⟨56, false, ((mkRat (125787) 500000))⟩,
    ⟨46, true, ((mkRat (276671) 500000))⟩,
    ⟨16, true, ((mkRat (249621) 500000))⟩,
    ⟨26, true, ((mkRat (26503) 100000))⟩,
    ⟨56, true, ((mkRat (124823) 500000))⟩,
    ⟨26, false, ((mkRat (13393) 50000))⟩,
    ⟨456, true, ((mkRat (139397) 500000))⟩]
theorem bittt_node_rmpppmmmmppmpEndRecords_eq : bittt_node_rmpppmmmmppmpEndRecords = bittt_node_rmpppmmmmppmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmppmpEndArea0_checked :
    bittt_node_rmpppmmmmppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts6 bittt_node_rmpppmmmmppmpEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpEndArea1_checked :
    bittt_node_rmpppmmmmppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts6 bittt_node_rmpppmmmmppmpEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpEndArea2_checked :
    bittt_node_rmpppmmmmppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts6 bittt_node_rmpppmmmmppmpEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpEndArea3_checked :
    bittt_node_rmpppmmmmppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts6 bittt_node_rmpppmmmmppmpEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpEndArea4_checked :
    bittt_node_rmpppmmmmppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts6 bittt_node_rmpppmmmmppmpEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpEndArea5_checked :
    bittt_node_rmpppmmmmppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts6 bittt_node_rmpppmmmmppmpEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpEndArea6_checked :
    bittt_node_rmpppmmmmppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts6 bittt_node_rmpppmmmmppmpEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpEndArea7_checked :
    bittt_node_rmpppmmmmppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts6 bittt_node_rmpppmmmmppmpEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpEndArea8_checked :
    bittt_node_rmpppmmmmppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts6 bittt_node_rmpppmmmmppmpEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpEndArea9_checked :
    bittt_node_rmpppmmmmppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts6 bittt_node_rmpppmmmmppmpEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpEndArea10_checked :
    bittt_node_rmpppmmmmppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts6 bittt_node_rmpppmmmmppmpEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpEndArea11_checked :
    bittt_node_rmpppmmmmppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts6 bittt_node_rmpppmmmmppmpEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpEndArea12_checked :
    bittt_node_rmpppmmmmppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts6 bittt_node_rmpppmmmmppmpEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpEndArea13_checked :
    bittt_node_rmpppmmmmppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts6 bittt_node_rmpppmmmmppmpEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpEndArea14_checked :
    bittt_node_rmpppmmmmppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts6 bittt_node_rmpppmmmmppmpEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpEndArea15_checked :
    bittt_node_rmpppmmmmppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts6 bittt_node_rmpppmmmmppmpEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpEndArea16_checked :
    bittt_node_rmpppmmmmppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts6 bittt_node_rmpppmmmmppmpEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpEndArea17_checked :
    bittt_node_rmpppmmmmppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts6 bittt_node_rmpppmmmmppmpEndRecords (204,9) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmpEndArea_checked :
    bittt_node_rmpppmmmmppmpEnd.area.check .bittt bittt_node_rmpppmmmmppmpEndInput bittt_node_rmpppmmmmppmpEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmppmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 9)] bittt_node_rmpppmmmmppmpEndRecords_eq (by decide +kernel) bittt_node_rmpppmmmmppmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppmpEndArea0_checked, bittt_node_rmpppmmmmppmpEndArea1_checked, bittt_node_rmpppmmmmppmpEndArea2_checked, bittt_node_rmpppmmmmppmpEndArea3_checked, bittt_node_rmpppmmmmppmpEndArea4_checked, bittt_node_rmpppmmmmppmpEndArea5_checked, bittt_node_rmpppmmmmppmpEndArea6_checked, bittt_node_rmpppmmmmppmpEndArea7_checked, bittt_node_rmpppmmmmppmpEndArea8_checked, bittt_node_rmpppmmmmppmpEndArea9_checked, bittt_node_rmpppmmmmppmpEndArea10_checked, bittt_node_rmpppmmmmppmpEndArea11_checked, bittt_node_rmpppmmmmppmpEndArea12_checked, bittt_node_rmpppmmmmppmpEndArea13_checked, bittt_node_rmpppmmmmppmpEndArea14_checked, bittt_node_rmpppmmmmppmpEndArea15_checked, bittt_node_rmpppmmmmppmpEndArea16_checked, bittt_node_rmpppmmmmppmpEndArea17_checked]

theorem bittt_node_rmpppmmmmppmpEnd_checked : bittt_node_rmpppmmmmppmpEnd.check .bittt bittt_node_rmpppmmmmppmpEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmpppmmmmppmpEndSigns_checked bittt_node_rmpppmmmmppmpEndArea_checked
  rw [← bittt_node_rmpppmmmmppmpEndRecords_eq]
  decide +kernel

def bittt_node_rmpppmmmmppmp : Branch :=
  .refine bittt_node_rmpppmmmmppmpStage0 (.area bittt_node_rmpppmmmmppmpEnd)

theorem bittt_node_rmpppmmmmppmp_checked : bittt_node_rmpppmmmmppmp.check .bittt [((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (82587) 250000), (mkRat (964971) 1000000)), ((mkRat (6019) 62500), (mkRat (308301) 1000000)), ((mkRat (6019) 62500), (mkRat (400237) 1000000)), ((mkRat (12397) 100000), (mkRat (10603) 20000)), ((mkRat (80399) 250000), (mkRat (185923) 250000)), ((mkRat (304197) 1000000), (mkRat (440763) 500000)), ((mkRat (122293) 1000000), (mkRat (648781) 1000000)), ((mkRat (19021) 31250), 1), ((mkRat (376299) 500000), (mkRat (88157) 100000)), ((mkRat (47221) 100000), (mkRat (881573) 1000000)), ((mkRat (809797) 1000000), 1), ((mkRat (81457) 200000), (mkRat (173211) 200000)), ((mkRat (83281) 250000), (mkRat (197943) 250000))] (Bracket.fact (2, 4, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  change bittt_node_rmpppmmmmppmpStage0.check .bittt bittt_node_rmpppmmmmppmpStage0Input (Bracket.fact (2, 4, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) && (bittt_node_rmpppmmmmppmpEnd.check .bittt bittt_node_rmpppmmmmppmpEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true
  rw [bittt_node_rmpppmmmmppmpStage0_checked, bittt_node_rmpppmmmmppmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
