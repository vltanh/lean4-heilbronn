module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpppmmppm of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rpppmmppmEnd : AreaLeaf :=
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
    .support ⟨(4, 6, 7), [], 2, ((2, 6, 7), false)⟩ 0 2 true,
    .support ⟨(6, 7, 9), [], 1, ((1, 6, 9), true)⟩ 4 1 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 2, ((2, 8, 9), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 1, ((1, 8, 9), true)⟩ 4 1 true,
    .line ⟨1, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨2, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨2, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .plucker ⟨7, 0, 2, 6, 8⟩ ((6, 7, 8), false),
    .plucker ⟨8, 0, 2, 6, 9⟩ ((6, 8, 9), true)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (408507) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (14277728157) 40000000000))),
    (.floor (0, 1, 9) false, ((mkRat (78383097639) 500000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (408503) 1000000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 7) true, ((mkRat (14277588353) 40000000000))),
    (.cost (0, 2, 9) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (23704284493) 25000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.floor (0, 4, 7) false, ((mkRat (646117) 1000000))),
    (.floor (0, 4, 8) false, ((mkRat (211174536261) 500000000000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (547006577729) 1000000000000))),
    (.cost (1, 2, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 7) true, ((mkRat (1118256607) 2000000000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [8], ((mkRat (279) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.floor (2, 4, 7) false, ((mkRat (22365207091) 40000000000))),
    (.cost (2, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (65224017) 312500000))),
    (.cap (0, 2, 3) true .box, ((mkRat (10435923017) 50000000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (916799) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (197942228729) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (7290949063) 8000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (78225091301) 100000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (36454815217) 40000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (420883652239) 500000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (635280077513) 1000000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (10334381209) 15625000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (179713) 200000))),
    (.cap (1, 4, 7) false .box, ((mkRat (136074867739) 250000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (516975235481) 1000000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (3307022781) 5000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (13607553367) 25000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (898567) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (161484171271) 200000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (139471128653) 250000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (206834847761) 500000000000)))], #[⟨.relation (.fan (0, 3, 7) 8), [45, 35, 16], ⟨areaIndex (0, 3, 8), false, ((mkRat (725369) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [55, 31, 35], ⟨areaIndex (2, 3, 8), false, ((mkRat (358303) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [10, 15, 11, 14, 60], ⟨areaIndex (0, 4, 6), true, ((mkRat (35143) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [28, 10, 32, 5, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (72217) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [63, 35, 28, 33, 57], ⟨areaIndex (2, 3, 8), true, ((mkRat (137997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [32, 1, 24, 10, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (90271) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [33, 1, 25, 10, 50], ⟨areaIndex (0, 4, 8), true, ((mkRat (439199) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [34, 66, 38, 10, 58], ⟨areaIndex (0, 4, 9), true, ((mkRat (57819) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [34, 25, 38, 65, 58], ⟨areaIndex (1, 4, 9), true, ((mkRat (53351) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 3, 6, 7⟩), [63, 36, 29, 32, 56], ⟨areaIndex (3, 4, 6), true, ((mkRat (91971) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 8⟩), [31, 12, 35, 8, 55], ⟨areaIndex (0, 7, 8), true, ((mkRat (44891) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 3, 8⟩), [31, 23, 35, 20, 55], ⟨areaIndex (1, 7, 8), true, ((mkRat (37799) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 4, 8⟩), [30, 35, 31, 32, 59], ⟨areaIndex (2, 3, 7), true, ((mkRat (11269) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 4, 8⟩), [30, 35, 31, 32, 55], ⟨areaIndex (4, 7, 8), true, ((mkRat (214111) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 6, 7⟩), [33, 39, 35, 37, 59], ⟨areaIndex (3, 6, 8), true, ((mkRat (125447) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 2 3 7 8), [72, 15, 35, 7, 31, 11, 61], ⟨areaIndex (0, 6, 7), true, ((mkRat (121401) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [18, 75, 29, 3, 19, 13, 43], ⟨areaIndex (1, 4, 6), true, ((mkRat (27739) 200000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [33, 26, 38, 23, 34, 71, 52], ⟨areaIndex (3, 8, 9), true, ((mkRat (21937) 125000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [10, 26, 32, 4, 12, 68, 47], ⟨areaIndex (1, 3, 9), true, ((mkRat (297383) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 2 3 7 8), [35, 21, 31, 78, 64, 26, 55], ⟨areaIndex (1, 8, 9), true, ((mkRat (122059) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [32, 19, 24, 27, 23, 29, 50], ⟨areaIndex (2, 6, 7), true, ((mkRat (215433) 1000000))⟩⟩,
    ⟨.relation (.six 3 7 1 4 8 9), [38, 23, 79, 32, 68, 35, 53], ⟨areaIndex (3, 7, 9), true, ((mkRat (17727) 62500))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [12, 38, 35, 67, 70, 34, 60], ⟨areaIndex (4, 7, 9), true, ((mkRat (35413) 250000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [0, 37, 65, 15, 1, 74, 44], ⟨areaIndex (1, 6, 8), true, ((mkRat (40219) 250000))⟩⟩,
    ⟨.relation (.six 7 8 0 2 3 4), [5, 73, 10, 31, 6, 35, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (220867) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 82, 10, 26, 1, 81, 50], ⟨areaIndex (0, 7, 9), true, ((mkRat (130347) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 38, 10, 79, 1, 77, 50], ⟨areaIndex (0, 8, 9), true, ((mkRat (128549) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [65, 44, 41], ⟨areaIndex (0, 1, 3), false, ((mkRat (26167) 31250))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [63, 42, 44], ⟨areaIndex (0, 2, 4), false, ((mkRat (167469) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [32, 10, 45], ⟨areaIndex (0, 4, 7), true, ((mkRat (365401) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [32, 10, 47], ⟨areaIndex (0, 3, 7), true, ((mkRat (1827) 2500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [33, 10, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (96351) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [34, 10, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (6473) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [35, 45, 84], ⟨areaIndex (0, 3, 8), false, ((mkRat (298751) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [38, 92, 86], ⟨areaIndex (0, 4, 8), true, ((mkRat (304509) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [29, 19, 76], ⟨areaIndex (1, 2, 4), true, ((mkRat (64939) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [82, 68, 26], ⟨areaIndex (1, 4, 7), true, ((mkRat (170677) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [38, 68, 79], ⟨areaIndex (1, 4, 8), true, ((mkRat (321761) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [64, 31, 35], ⟨areaIndex (2, 3, 7), true, ((mkRat (323997) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 77, 38], ⟨areaIndex (3, 4, 8), true, ((mkRat (45187) 125000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [35, 77, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (45187) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [87, 22, 11, 2, 94, 97, 99], ⟨areaIndex (4, 6, 8), true, ((mkRat (179039) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [88, 29, 62, 7, 91, 64, 99], ⟨areaIndex (3, 6, 8), true, ((mkRat (95149) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 9, true⟩, [45, 35, 84, 91, 4, 78, 26], ⟨areaIndex (1, 8, 9), true, ((mkRat (74519) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 2, 3, false⟩, [45, 35, 84, 91, 5, 98], ⟨areaIndex (2, 3, 8), true, ((mkRat (146503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 3, 4, false⟩, [45, 35, 84, 91, 10, 57], ⟨areaIndex (3, 4, 8), false, ((mkRat (216299) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [45, 35, 84, 91, 89, 32], ⟨areaIndex (4, 7, 8), true, ((mkRat (121381) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [45, 35, 84, 91, 85, 100], ⟨areaIndex (7, 8, 9), true, ((mkRat (114209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [93, 102, 15, 11, 1, 65, 97], ⟨areaIndex (1, 4, 6), true, ((mkRat (42583) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 9, true⟩, [93, 102, 15, 11, 4, 78, 103], ⟨areaIndex (1, 6, 9), true, ((mkRat (43647) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [93, 102, 15, 11, 85, 100, 107], ⟨areaIndex (6, 7, 9), true, ((mkRat (24919) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 4, true⟩, [47, 82, 85, 92, 1, 96], ⟨areaIndex (1, 4, 9), true, ((mkRat (111433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 4, 7, true⟩, [48, 38, 86, 92, 89, 106], ⟨areaIndex (4, 7, 9), true, ((mkRat (155411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 3, false⟩, [49, 29, 108, 19, 17, 63], ⟨areaIndex (2, 3, 6), true, ((mkRat (93703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [49, 29, 108, 19, 23, 98, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (412583) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 4, 7, false⟩, [49, 29, 108, 19, 52, 56], ⟨areaIndex (4, 6, 7), false, ((mkRat (357581) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 7, 8, true⟩, [49, 29, 108, 19, 71, 31, 106], ⟨areaIndex (6, 7, 8), true, ((mkRat (8061) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [52, 112, 26, 111, 0, 10, 90], ⟨areaIndex (0, 3, 9), true, ((mkRat (566697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 2, 3, false⟩, [52, 112, 26, 111, 17, 63, 98], ⟨areaIndex (2, 3, 9), true, ((mkRat (302237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 6, 8, false⟩, [52, 112, 26, 111, 83, 101, 116], ⟨areaIndex (6, 8, 9), true, ((mkRat (177229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 4, false⟩, [53, 38, 103, 111, 1, 48], ⟨areaIndex (0, 4, 9), false, ((mkRat (215469) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 8, 0, 3, true⟩, [55, 35, 31, 104, 5, 45], ⟨areaIndex (0, 3, 8), false, ((mkRat (146011) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 8, 0, 9, true⟩, [55, 35, 31, 104, 9, 117, 85], ⟨areaIndex (0, 8, 9), true, ((mkRat (63221) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 8, 1, 3, true⟩, [55, 35, 31, 104, 17, 51], ⟨areaIndex (1, 3, 8), false, ((mkRat (135959) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 8, 1, 4, true⟩, [55, 35, 31, 104, 95, 65, 96], ⟨areaIndex (1, 4, 8), true, ((mkRat (83849) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 1, true⟩, [57, 106, 35, 99, 0, 1, 3], ⟨areaIndex (0, 1, 8), true, ((mkRat (306033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [57, 106, 35, 99, 10, 90], ⟨areaIndex (0, 3, 8), true, ((mkRat (436403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [57, 106, 35, 99, 44, 47], ⟨areaIndex (0, 4, 8), false, ((mkRat (840641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, true⟩, [57, 106, 35, 99, 10, 89], ⟨areaIndex (0, 4, 8), true, ((mkRat (38267) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [57, 106, 35, 99, 45, 89], ⟨areaIndex (0, 7, 8), false, ((mkRat (157093) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [57, 106, 35, 99, 63, 98], ⟨areaIndex (2, 3, 8), true, ((mkRat (186649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 6, true⟩, [57, 106, 35, 99, 113, 29, 80], ⟨areaIndex (2, 6, 8), true, ((mkRat (74013) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 3, 7, true⟩, [57, 106, 35, 99, 57], ⟨areaIndex (3, 7, 8), false, ((mkRat (203163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [57, 112, 100, 34, 113, 29, 80], ⟨areaIndex (2, 6, 9), true, ((mkRat (107237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [105, 38, 77, 34, 0, 1, 125], ⟨areaIndex (0, 1, 9), true, ((mkRat (1653) 8000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, true⟩, [105, 38, 77, 34, 44, 121], ⟨areaIndex (0, 3, 9), false, ((mkRat (689733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [105, 38, 77, 34, 10, 128], ⟨areaIndex (0, 4, 9), true, ((mkRat (41933) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 7, true⟩, [105, 38, 77, 34, 90, 47, 84], ⟨areaIndex (0, 7, 9), false, ((mkRat (19683) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 8, true⟩, [105, 38, 77, 34, 126, 127], ⟨areaIndex (0, 8, 9), false, ((mkRat (385381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 3, true⟩, [105, 38, 77, 34, 50, 123], ⟨areaIndex (1, 3, 9), false, ((mkRat (493939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [105, 38, 77, 34, 65, 124], ⟨areaIndex (1, 4, 9), true, ((mkRat (149729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 3, true⟩, [105, 38, 77, 34, 54, 61], ⟨areaIndex (2, 3, 9), false, ((mkRat (90811) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 7, true⟩, [105, 38, 77, 34, 98, 56, 31], ⟨areaIndex (2, 7, 9), false, ((mkRat (422573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 7, true⟩, [105, 38, 77, 34, 57, 132], ⟨areaIndex (3, 7, 9), false, ((mkRat (251969) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 8, true⟩, [105, 38, 77, 34, 105], ⟨areaIndex (3, 8, 9), false, ((mkRat (123299) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 6, false⟩, [105, 38, 77, 34, 69, 101], ⟨areaIndex (4, 6, 9), true, ((mkRat (116523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [105, 38, 77, 34, 32, 106], ⟨areaIndex (4, 7, 9), true, ((mkRat (40277) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 6, 7, true⟩, [105, 38, 77, 34, 114, 115, 116], ⟨areaIndex (6, 7, 9), false, ((mkRat (291247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 9, false⟩, [143, 107, 77, 35, 141, 142], ⟨areaIndex (2, 8, 9), false, ((mkRat (179649) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 6), [131, 7, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (167013) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 8), [35, 126, 84], ⟨areaIndex (0, 3, 7), true, ((mkRat (75027) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [146, 136, 85], ⟨areaIndex (0, 4, 7), true, ((mkRat (797543) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [38, 136, 122], ⟨areaIndex (0, 4, 8), true, ((mkRat (744569) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [113, 19, 22], ⟨areaIndex (1, 2, 3), true, ((mkRat (279703) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [133, 19, 109], ⟨areaIndex (1, 2, 9), true, ((mkRat (14993) 40000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [146, 140, 26], ⟨areaIndex (1, 4, 7), true, ((mkRat (222057) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [52, 146, 26], ⟨areaIndex (1, 4, 9), false, ((mkRat (49983) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [130, 31, 35], ⟨areaIndex (2, 3, 7), true, ((mkRat (372649) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [99, 35, 106], ⟨areaIndex (3, 4, 7), true, ((mkRat (348629) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [146, 145, 110], ⟨areaIndex (4, 6, 7), true, ((mkRat (25863) 50000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [38, 145, 119], ⟨areaIndex (4, 6, 8), true, ((mkRat (6043) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [150, 1, 151, 0, 44], ⟨areaIndex (0, 1, 7), true, ((mkRat (399689) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [126, 1, 152, 0, 44], ⟨areaIndex (0, 1, 8), true, ((mkRat (348331) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [157, 10, 158, 5, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (14339) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [99, 150, 35, 10, 57], ⟨areaIndex (0, 3, 8), true, ((mkRat (1391) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [158, 1, 155, 10, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (266599) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [34, 152, 38, 10, 120], ⟨areaIndex (3, 4, 8), true, ((mkRat (365307) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [34, 152, 38, 10, 105], ⟨areaIndex (0, 4, 9), true, ((mkRat (72781) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 3, 6, 7⟩), [163, 159, 29, 158, 56], ⟨areaIndex (3, 4, 6), true, ((mkRat (3363) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 6, 8, 9⟩), [34, 160, 168, 38, 105], ⟨areaIndex (4, 6, 9), true, ((mkRat (155441) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [158, 38, 34, 106, 105], ⟨areaIndex (4, 7, 9), true, ((mkRat (40417) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [170, 161, 26, 151, 52], ⟨areaIndex (0, 7, 9), true, ((mkRat (35583) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [158, 84, 35, 151, 45], ⟨areaIndex (4, 7, 8), true, ((mkRat (125181) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [158, 171, 170, 150, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (384149) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 8, 9⟩), [172, 171, 170, 84, 47], ⟨areaIndex (7, 8, 9), true, ((mkRat (63587) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 7⟩), [31, 164, 35, 149, 129], ⟨areaIndex (2, 3, 8), true, ((mkRat (230629) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [166, 84, 35, 152, 121], ⟨areaIndex (4, 7, 8), true, ((mkRat (64177) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 7⟩), [173, 134, 26, 117, 137], ⟨areaIndex (1, 3, 9), true, ((mkRat (419389) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [170, 134, 26, 167, 137], ⟨areaIndex (1, 4, 9), true, ((mkRat (240051) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [170, 134, 26, 167, 156], ⟨areaIndex (0, 7, 9), true, ((mkRat (151249) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [156, 137, 26, 167, 134], ⟨areaIndex (4, 7, 9), false, ((mkRat (217119) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [156, 137, 26, 167, 170], ⟨areaIndex (0, 1, 9), false, ((mkRat (221997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 7, 8⟩), [26, 122, 134, 174, 137], ⟨areaIndex (1, 8, 9), true, ((mkRat (88393) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [38, 179, 167, 174, 180], ⟨areaIndex (0, 8, 9), true, ((mkRat (171361) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 3, 4⟩), [118, 178, 34, 154, 139], ⟨areaIndex (2, 4, 9), true, ((mkRat (108729) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 7⟩), [184, 26, 170, 154, 156], ⟨areaIndex (2, 7, 9), true, ((mkRat (38401) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 8⟩), [184, 182, 38, 154, 156], ⟨areaIndex (2, 8, 9), true, ((mkRat (73327) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 7, 8⟩), [186, 26, 154, 174, 142], ⟨areaIndex (1, 8, 9), true, ((mkRat (35471) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 8⟩), [34, 187, 38, 177, 156], ⟨areaIndex (3, 8, 9), true, ((mkRat (13879) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 8⟩), [144, 156, 34, 187, 38], ⟨areaIndex (1, 3, 9), false, ((mkRat (242659) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 4, 6, 7⟩), [156, 147, 169, 26, 170], ⟨areaIndex (1, 6, 9), false, ((mkRat (144323) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 4, 7, 8⟩), [38, 26, 178, 174, 180], ⟨areaIndex (1, 8, 9), true, ((mkRat (180441) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [144, 180, 34, 174, 38], ⟨areaIndex (3, 7, 9), false, ((mkRat (448537) 1000000))⟩⟩,
    ⟨.relation (.six 0 1 3 4 7 9), [170, 0, 173, 1, 34, 161, 181], ⟨areaIndex (3, 4, 7), true, ((mkRat (140047) 200000))⟩⟩,
    ⟨.relation (.six 0 1 3 4 8 9), [38, 0, 188, 1, 34, 162, 181], ⟨areaIndex (3, 4, 8), true, ((mkRat (205043) 500000))⟩⟩,
    ⟨.relation (.six 0 1 3 4 8 9), [38, 0, 188, 1, 34, 162, 105], ⟨areaIndex (0, 1, 9), true, ((mkRat (52611) 250000))⟩⟩,
    ⟨.relation (.six 0 1 3 7 8 9), [35, 195, 174, 0, 188, 161, 192], ⟨areaIndex (0, 1, 8), true, ((mkRat (357337) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 4 7 9), [170, 0, 26, 10, 178, 150, 135], ⟨areaIndex (1, 4, 7), true, ((mkRat (101731) 200000))⟩⟩,
    ⟨.relation (.six 0 3 1 4 7 9), [170, 0, 26, 10, 178, 150, 52], ⟨areaIndex (0, 3, 9), true, ((mkRat (161141) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [194, 179, 38, 150, 34, 84, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (58803) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 6 9), [19, 183, 133, 196, 154, 15, 190], ⟨areaIndex (0, 2, 8), true, ((mkRat (181973) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 7 9), [185, 196, 26, 200, 154, 84, 138], ⟨areaIndex (1, 2, 7), true, ((mkRat (65871) 100000))⟩⟩,
    ⟨.relation (.six 1 2 3 7 8 9), [35, 154, 174, 153, 199, 201, 192], ⟨areaIndex (1, 2, 8), true, ((mkRat (502447) 1000000))⟩⟩,
    ⟨.relation (.six 1 4 3 7 8 9), [35, 178, 174, 165, 199, 197, 53], ⟨areaIndex (3, 7, 9), true, ((mkRat (202887) 500000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [10, 26, 193, 195, 150, 178, 47], ⟨areaIndex (1, 3, 9), true, ((mkRat (7126) 15625))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 8), [10, 191, 194, 195, 164, 178, 189], ⟨areaIndex (0, 4, 8), true, ((mkRat (750519) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 4 7 8), [176, 195, 84, 178, 205, 26, 47], ⟨areaIndex (1, 8, 9), true, ((mkRat (194037) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 2 3 4 8), [163, 206, 194, 154, 175, 178, 189], ⟨areaIndex (2, 4, 8), true, ((mkRat (2457) 4000))⟩⟩,
    ⟨.relation (.six 1 9 2 4 7 8), [176, 154, 31, 178, 207, 26, 56], ⟨areaIndex (1, 8, 9), true, ((mkRat (391) 2000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 7 9), [203, 200, 179, 175, 198, 31, 148], ⟨areaIndex (0, 3, 7), true, ((mkRat (77203) 100000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 7 9), [203, 202, 26, 175, 204, 31, 148], ⟨areaIndex (1, 3, 7), true, ((mkRat (745181) 1000000))⟩⟩,
    ⟨.relation (.six 3 7 1 4 8 9), [38, 210, 208, 193, 178, 35, 192], ⟨areaIndex (1, 4, 8), true, ((mkRat (127371) 250000))⟩⟩,
    ⟨.relation (.six 3 7 1 4 8 9), [53, 192, 208, 193, 178, 35, 38], ⟨areaIndex (1, 3, 7), false, ((mkRat (781311) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 7), [212, 127, 209, 211, 161, 194, 176], ⟨areaIndex (0, 1, 3), false, ((mkRat (387827) 1000000))⟩⟩]⟩, .interval 0 213⟩

def mmmm_node_rpppmmppmEndInput : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205047) 1000000), (mkRat (834421) 1000000)), ((mkRat (1778) 15625), (mkRat (582673) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (825791) 1000000)), ((mkRat (191877) 500000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821177) 1000000))]

def mmmm_node_rpppmmppmEndFacts0 : List SFact := (Bracket.fact (2, 7, 8) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))))))))

def mmmm_node_rpppmmppmEndSignData1 : List SignStep := (mmmm_node_rpppmmppmEnd.signs.drop 0).take 8
def mmmm_node_rpppmmppmEndFacts1 : List SFact := mmmm_node_rpppmmppmEndSignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmppmEndFacts0
theorem mmmm_node_rpppmmppmEndSigns1_checked :
    replaySigns .mmmm mmmm_node_rpppmmppmEndInput mmmm_node_rpppmmppmEndFacts0 mmmm_node_rpppmmppmEndSignData1 = some mmmm_node_rpppmmppmEndFacts1 := by
  decide +kernel

def mmmm_node_rpppmmppmEndSignData2 : List SignStep := (mmmm_node_rpppmmppmEnd.signs.drop 8).take 8
def mmmm_node_rpppmmppmEndFacts2 : List SFact := mmmm_node_rpppmmppmEndSignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmppmEndFacts1
theorem mmmm_node_rpppmmppmEndSigns2_checked :
    replaySigns .mmmm mmmm_node_rpppmmppmEndInput mmmm_node_rpppmmppmEndFacts1 mmmm_node_rpppmmppmEndSignData2 = some mmmm_node_rpppmmppmEndFacts2 := by
  decide +kernel

def mmmm_node_rpppmmppmEndSignData3 : List SignStep := (mmmm_node_rpppmmppmEnd.signs.drop 16).take 8
def mmmm_node_rpppmmppmEndFacts3 : List SFact := mmmm_node_rpppmmppmEndSignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmppmEndFacts2
theorem mmmm_node_rpppmmppmEndSigns3_checked :
    replaySigns .mmmm mmmm_node_rpppmmppmEndInput mmmm_node_rpppmmppmEndFacts2 mmmm_node_rpppmmppmEndSignData3 = some mmmm_node_rpppmmppmEndFacts3 := by
  decide +kernel

def mmmm_node_rpppmmppmEndSignData4 : List SignStep := (mmmm_node_rpppmmppmEnd.signs.drop 24).take 7
def mmmm_node_rpppmmppmEndFacts4 : List SFact := mmmm_node_rpppmmppmEndSignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmppmEndFacts3
theorem mmmm_node_rpppmmppmEndSigns4_checked :
    replaySigns .mmmm mmmm_node_rpppmmppmEndInput mmmm_node_rpppmmppmEndFacts3 mmmm_node_rpppmmppmEndSignData4 = some mmmm_node_rpppmmppmEndFacts4 := by
  decide +kernel

theorem mmmm_node_rpppmmppmEndSigns_checked :
    replaySigns .mmmm mmmm_node_rpppmmppmEndInput mmmm_node_rpppmmppmEndFacts0 mmmm_node_rpppmmppmEnd.signs = some mmmm_node_rpppmmppmEndFacts4 := by
  change replaySigns .mmmm mmmm_node_rpppmmppmEndInput mmmm_node_rpppmmppmEndFacts0 (mmmm_node_rpppmmppmEndSignData1 ++ (mmmm_node_rpppmmppmEndSignData2 ++ (mmmm_node_rpppmmppmEndSignData3 ++ (mmmm_node_rpppmmppmEndSignData4)))) = some mmmm_node_rpppmmppmEndFacts4
  simp only [replaySigns_append, mmmm_node_rpppmmppmEndSigns1_checked, mmmm_node_rpppmmppmEndSigns2_checked, mmmm_node_rpppmmppmEndSigns3_checked, mmmm_node_rpppmmppmEndSigns4_checked, Option.bind_some]

theorem mmmm_node_rpppmmppmEndSeeds0_checked :
    (listSlice mmmm_node_rpppmmppmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmppmEndInput mmmm_node_rpppmmppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmppmEndSeeds1_checked :
    (listSlice mmmm_node_rpppmmppmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmppmEndInput mmmm_node_rpppmmppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmppmEndSeeds2_checked :
    (listSlice mmmm_node_rpppmmppmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmppmEndInput mmmm_node_rpppmmppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmppmEndSeeds3_checked :
    (listSlice mmmm_node_rpppmmppmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmppmEndInput mmmm_node_rpppmmppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmppmEndSeeds4_checked :
    (listSlice mmmm_node_rpppmmppmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmppmEndInput mmmm_node_rpppmmppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmppmEndSeeds5_checked :
    (listSlice mmmm_node_rpppmmppmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmppmEndInput mmmm_node_rpppmmppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmppmEndSeeds6_checked :
    (listSlice mmmm_node_rpppmmppmEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmppmEndInput mmmm_node_rpppmmppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmppmEndSeeds7_checked :
    (listSlice mmmm_node_rpppmmppmEnd.area.seeds (56,4)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmppmEndInput mmmm_node_rpppmmppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmppmEndSeeds_checked : mmmm_node_rpppmmppmEnd.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmppmEndInput mmmm_node_rpppmmppmEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmppmEndSeeds0_checked, mmmm_node_rpppmmppmEndSeeds1_checked, mmmm_node_rpppmmppmEndSeeds2_checked, mmmm_node_rpppmmppmEndSeeds3_checked, mmmm_node_rpppmmppmEndSeeds4_checked, mmmm_node_rpppmmppmEndSeeds5_checked, mmmm_node_rpppmmppmEndSeeds6_checked, mmmm_node_rpppmmppmEndSeeds7_checked]

def mmmm_node_rpppmmppmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (408507) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (14277728157) 40000000000))⟩,
    ⟨19, true, ((mkRat (78383097639) 500000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (408503) 1000000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨27, true, ((mkRat (14277588353) 40000000000))⟩,
    ⟨29, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (23704284493) 25000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (646117) 1000000))⟩,
    ⟨48, true, ((mkRat (211174536261) 500000000000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (547006577729) 1000000000000))⟩,
    ⟨129, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (1118256607) 2000000000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (279) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (22365207091) 40000000000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (65224017) 312500000))⟩,
    ⟨23, false, ((mkRat (10435923017) 50000000000))⟩,
    ⟨27, false, ((mkRat (916799) 1000000))⟩,
    ⟨34, false, ((mkRat (197942228729) 200000000000))⟩,
    ⟨37, false, ((mkRat (7290949063) 8000000000))⟩,
    ⟨39, false, ((mkRat (78225091301) 100000000000))⟩,
    ⟨47, false, ((mkRat (36454815217) 40000000000))⟩,
    ⟨48, false, ((mkRat (420883652239) 500000000000))⟩,
    ⟨124, false, ((mkRat (635280077513) 1000000000000))⟩,
    ⟨134, false, ((mkRat (10334381209) 15625000000))⟩,
    ⟨137, false, ((mkRat (179713) 200000))⟩,
    ⟨147, false, ((mkRat (136074867739) 250000000000))⟩,
    ⟨148, false, ((mkRat (516975235481) 1000000000000))⟩,
    ⟨234, false, ((mkRat (3307022781) 5000000000))⟩,
    ⟨237, false, ((mkRat (13607553367) 25000000000))⟩,
    ⟨247, false, ((mkRat (898567) 1000000))⟩,
    ⟨347, false, ((mkRat (161484171271) 200000000000))⟩,
    ⟨348, false, ((mkRat (139471128653) 250000000000))⟩,
    ⟨478, false, ((mkRat (206834847761) 500000000000))⟩,
    ⟨38, false, ((mkRat (725369) 1000000))⟩,
    ⟨238, false, ((mkRat (358303) 1000000))⟩,
    ⟨46, true, ((mkRat (35143) 200000))⟩,
    ⟨234, true, ((mkRat (72217) 200000))⟩,
    ⟨238, true, ((mkRat (137997) 1000000))⟩,
    ⟨134, true, ((mkRat (90271) 250000))⟩,
    ⟨48, true, ((mkRat (439199) 1000000))⟩,
    ⟨49, true, ((mkRat (57819) 250000))⟩,
    ⟨149, true, ((mkRat (53351) 500000))⟩,
    ⟨346, true, ((mkRat (91971) 500000))⟩,
    ⟨78, true, ((mkRat (44891) 250000))⟩,
    ⟨178, true, ((mkRat (37799) 200000))⟩,
    ⟨237, true, ((mkRat (11269) 40000))⟩,
    ⟨478, true, ((mkRat (214111) 1000000))⟩,
    ⟨368, true, ((mkRat (125447) 1000000))⟩,
    ⟨67, true, ((mkRat (121401) 1000000))⟩,
    ⟨146, true, ((mkRat (27739) 200000))⟩,
    ⟨389, true, ((mkRat (21937) 125000))⟩,
    ⟨139, true, ((mkRat (297383) 1000000))⟩,
    ⟨189, true, ((mkRat (122059) 1000000))⟩,
    ⟨267, true, ((mkRat (215433) 1000000))⟩,
    ⟨379, true, ((mkRat (17727) 62500))⟩,
    ⟨479, true, ((mkRat (35413) 250000))⟩,
    ⟨168, true, ((mkRat (40219) 250000))⟩,
    ⟨78, true, ((mkRat (220867) 1000000))⟩,
    ⟨79, true, ((mkRat (130347) 500000))⟩,
    ⟨89, true, ((mkRat (128549) 500000))⟩,
    ⟨13, false, ((mkRat (26167) 31250))⟩,
    ⟨24, false, ((mkRat (167469) 200000))⟩,
    ⟨47, true, ((mkRat (365401) 500000))⟩,
    ⟨37, true, ((mkRat (1827) 2500))⟩,
    ⟨38, true, ((mkRat (96351) 250000))⟩,
    ⟨49, true, ((mkRat (6473) 25000))⟩,
    ⟨38, false, ((mkRat (298751) 500000))⟩,
    ⟨48, true, ((mkRat (304509) 500000))⟩,
    ⟨124, true, ((mkRat (64939) 200000))⟩,
    ⟨147, true, ((mkRat (170677) 500000))⟩,
    ⟨148, true, ((mkRat (321761) 1000000))⟩,
    ⟨237, true, ((mkRat (323997) 1000000))⟩,
    ⟨348, true, ((mkRat (45187) 125000))⟩,
    ⟨379, true, ((mkRat (45187) 125000))⟩,
    ⟨468, true, ((mkRat (179039) 500000))⟩,
    ⟨368, true, ((mkRat (95149) 500000))⟩,
    ⟨189, true, ((mkRat (74519) 500000))⟩,
    ⟨238, true, ((mkRat (146503) 1000000))⟩,
    ⟨348, false, ((mkRat (216299) 500000))⟩,
    ⟨478, true, ((mkRat (121381) 500000))⟩,
    ⟨789, true, ((mkRat (114209) 1000000))⟩,
    ⟨146, true, ((mkRat (42583) 250000))⟩,
    ⟨169, true, ((mkRat (43647) 250000))⟩,
    ⟨679, true, ((mkRat (24919) 125000))⟩,
    ⟨149, true, ((mkRat (111433) 1000000))⟩,
    ⟨479, true, ((mkRat (155411) 1000000))⟩,
    ⟨236, true, ((mkRat (93703) 1000000))⟩,
    ⟨367, true, ((mkRat (412583) 1000000))⟩,
    ⟨467, false, ((mkRat (357581) 500000))⟩,
    ⟨678, true, ((mkRat (8061) 62500))⟩,
    ⟨39, true, ((mkRat (566697) 1000000))⟩,
    ⟨239, true, ((mkRat (302237) 1000000))⟩,
    ⟨689, true, ((mkRat (177229) 1000000))⟩,
    ⟨49, false, ((mkRat (215469) 500000))⟩,
    ⟨38, false, ((mkRat (146011) 250000))⟩,
    ⟨89, true, ((mkRat (63221) 200000))⟩,
    ⟨138, false, ((mkRat (135959) 250000))⟩,
    ⟨148, true, ((mkRat (83849) 250000))⟩,
    ⟨18, true, ((mkRat (306033) 1000000))⟩,
    ⟨38, true, ((mkRat (436403) 1000000))⟩,
    ⟨48, false, ((mkRat (840641) 1000000))⟩,
    ⟨48, true, ((mkRat (38267) 62500))⟩,
    ⟨78, false, ((mkRat (157093) 500000))⟩,
    ⟨238, true, ((mkRat (186649) 1000000))⟩,
    ⟨268, true, ((mkRat (74013) 500000))⟩,
    ⟨378, false, ((mkRat (203163) 1000000))⟩,
    ⟨269, true, ((mkRat (107237) 1000000))⟩,
    ⟨19, true, ((mkRat (1653) 8000))⟩,
    ⟨39, false, ((mkRat (689733) 1000000))⟩,
    ⟨49, true, ((mkRat (41933) 125000))⟩,
    ⟨79, false, ((mkRat (19683) 62500))⟩,
    ⟨89, false, ((mkRat (385381) 1000000))⟩,
    ⟨139, false, ((mkRat (493939) 1000000))⟩,
    ⟨149, true, ((mkRat (149729) 1000000))⟩,
    ⟨239, false, ((mkRat (90811) 200000))⟩,
    ⟨279, false, ((mkRat (422573) 1000000))⟩,
    ⟨379, false, ((mkRat (251969) 500000))⟩,
    ⟨389, false, ((mkRat (123299) 500000))⟩,
    ⟨469, true, ((mkRat (116523) 1000000))⟩,
    ⟨479, true, ((mkRat (40277) 200000))⟩,
    ⟨679, false, ((mkRat (291247) 1000000))⟩,
    ⟨289, false, ((mkRat (179649) 500000))⟩,
    ⟨28, true, ((mkRat (167013) 500000))⟩,
    ⟨37, true, ((mkRat (75027) 100000))⟩,
    ⟨47, true, ((mkRat (797543) 1000000))⟩,
    ⟨48, true, ((mkRat (744569) 1000000))⟩,
    ⟨123, true, ((mkRat (279703) 1000000))⟩,
    ⟨129, true, ((mkRat (14993) 40000))⟩,
    ⟨147, true, ((mkRat (222057) 500000))⟩,
    ⟨149, false, ((mkRat (49983) 200000))⟩,
    ⟨237, true, ((mkRat (372649) 1000000))⟩,
    ⟨347, true, ((mkRat (348629) 500000))⟩,
    ⟨467, true, ((mkRat (25863) 50000))⟩,
    ⟨468, true, ((mkRat (6043) 15625))⟩,
    ⟨17, true, ((mkRat (399689) 1000000))⟩,
    ⟨18, true, ((mkRat (348331) 1000000))⟩,
    ⟨234, true, ((mkRat (14339) 31250))⟩,
    ⟨38, true, ((mkRat (1391) 3125))⟩,
    ⟨134, true, ((mkRat (266599) 500000))⟩,
    ⟨348, true, ((mkRat (365307) 1000000))⟩,
    ⟨49, true, ((mkRat (72781) 200000))⟩,
    ⟨346, true, ((mkRat (3363) 10000))⟩,
    ⟨469, true, ((mkRat (155441) 1000000))⟩,
    ⟨479, true, ((mkRat (40417) 200000))⟩,
    ⟨79, true, ((mkRat (35583) 125000))⟩,
    ⟨478, true, ((mkRat (125181) 500000))⟩,
    ⟨379, true, ((mkRat (384149) 1000000))⟩,
    ⟨789, true, ((mkRat (63587) 500000))⟩,
    ⟨238, true, ((mkRat (230629) 1000000))⟩,
    ⟨478, true, ((mkRat (64177) 250000))⟩,
    ⟨139, true, ((mkRat (419389) 1000000))⟩,
    ⟨149, true, ((mkRat (240051) 1000000))⟩,
    ⟨79, true, ((mkRat (151249) 500000))⟩,
    ⟨479, false, ((mkRat (217119) 1000000))⟩,
    ⟨19, false, ((mkRat (221997) 1000000))⟩,
    ⟨189, true, ((mkRat (88393) 500000))⟩,
    ⟨89, true, ((mkRat (171361) 500000))⟩,
    ⟨249, true, ((mkRat (108729) 500000))⟩,
    ⟨279, true, ((mkRat (38401) 100000))⟩,
    ⟨289, true, ((mkRat (73327) 250000))⟩,
    ⟨189, true, ((mkRat (35471) 200000))⟩,
    ⟨389, true, ((mkRat (13879) 62500))⟩,
    ⟨139, false, ((mkRat (242659) 500000))⟩,
    ⟨169, false, ((mkRat (144323) 500000))⟩,
    ⟨189, true, ((mkRat (180441) 1000000))⟩,
    ⟨379, false, ((mkRat (448537) 1000000))⟩,
    ⟨347, true, ((mkRat (140047) 200000))⟩,
    ⟨348, true, ((mkRat (205043) 500000))⟩,
    ⟨19, true, ((mkRat (52611) 250000))⟩,
    ⟨18, true, ((mkRat (357337) 1000000))⟩,
    ⟨147, true, ((mkRat (101731) 200000))⟩,
    ⟨39, true, ((mkRat (161141) 250000))⟩,
    ⟨389, true, ((mkRat (58803) 250000))⟩,
    ⟨28, true, ((mkRat (181973) 500000))⟩,
    ⟨127, true, ((mkRat (65871) 100000))⟩,
    ⟨128, true, ((mkRat (502447) 1000000))⟩,
    ⟨379, true, ((mkRat (202887) 500000))⟩,
    ⟨139, true, ((mkRat (7126) 15625))⟩,
    ⟨48, true, ((mkRat (750519) 1000000))⟩,
    ⟨189, true, ((mkRat (194037) 1000000))⟩,
    ⟨248, true, ((mkRat (2457) 4000))⟩,
    ⟨189, true, ((mkRat (391) 2000))⟩,
    ⟨37, true, ((mkRat (77203) 100000))⟩,
    ⟨137, true, ((mkRat (745181) 1000000))⟩,
    ⟨148, true, ((mkRat (127371) 250000))⟩,
    ⟨137, false, ((mkRat (781311) 1000000))⟩,
    ⟨13, false, ((mkRat (387827) 1000000))⟩]
theorem mmmm_node_rpppmmppmEndRecords_eq : mmmm_node_rpppmmppmEndRecords = mmmm_node_rpppmmppmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rpppmmppmEndArea0_checked :
    mmmm_node_rpppmmppmEnd.area.checkSlice .mmmm mmmm_node_rpppmmppmEndInput mmmm_node_rpppmmppmEndFacts4 mmmm_node_rpppmmppmEndRecords (0,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmppmEndArea1_checked :
    mmmm_node_rpppmmppmEnd.area.checkSlice .mmmm mmmm_node_rpppmmppmEndInput mmmm_node_rpppmmppmEndFacts4 mmmm_node_rpppmmppmEndRecords (12,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmppmEndArea2_checked :
    mmmm_node_rpppmmppmEnd.area.checkSlice .mmmm mmmm_node_rpppmmppmEndInput mmmm_node_rpppmmppmEndFacts4 mmmm_node_rpppmmppmEndRecords (24,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmppmEndArea3_checked :
    mmmm_node_rpppmmppmEnd.area.checkSlice .mmmm mmmm_node_rpppmmppmEndInput mmmm_node_rpppmmppmEndFacts4 mmmm_node_rpppmmppmEndRecords (36,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmppmEndArea4_checked :
    mmmm_node_rpppmmppmEnd.area.checkSlice .mmmm mmmm_node_rpppmmppmEndInput mmmm_node_rpppmmppmEndFacts4 mmmm_node_rpppmmppmEndRecords (48,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmppmEndArea5_checked :
    mmmm_node_rpppmmppmEnd.area.checkSlice .mmmm mmmm_node_rpppmmppmEndInput mmmm_node_rpppmmppmEndFacts4 mmmm_node_rpppmmppmEndRecords (60,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmppmEndArea6_checked :
    mmmm_node_rpppmmppmEnd.area.checkSlice .mmmm mmmm_node_rpppmmppmEndInput mmmm_node_rpppmmppmEndFacts4 mmmm_node_rpppmmppmEndRecords (72,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmppmEndArea7_checked :
    mmmm_node_rpppmmppmEnd.area.checkSlice .mmmm mmmm_node_rpppmmppmEndInput mmmm_node_rpppmmppmEndFacts4 mmmm_node_rpppmmppmEndRecords (84,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmppmEndArea8_checked :
    mmmm_node_rpppmmppmEnd.area.checkSlice .mmmm mmmm_node_rpppmmppmEndInput mmmm_node_rpppmmppmEndFacts4 mmmm_node_rpppmmppmEndRecords (96,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmppmEndArea9_checked :
    mmmm_node_rpppmmppmEnd.area.checkSlice .mmmm mmmm_node_rpppmmppmEndInput mmmm_node_rpppmmppmEndFacts4 mmmm_node_rpppmmppmEndRecords (108,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmppmEndArea10_checked :
    mmmm_node_rpppmmppmEnd.area.checkSlice .mmmm mmmm_node_rpppmmppmEndInput mmmm_node_rpppmmppmEndFacts4 mmmm_node_rpppmmppmEndRecords (120,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmppmEndArea11_checked :
    mmmm_node_rpppmmppmEnd.area.checkSlice .mmmm mmmm_node_rpppmmppmEndInput mmmm_node_rpppmmppmEndFacts4 mmmm_node_rpppmmppmEndRecords (132,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmppmEndArea12_checked :
    mmmm_node_rpppmmppmEnd.area.checkSlice .mmmm mmmm_node_rpppmmppmEndInput mmmm_node_rpppmmppmEndFacts4 mmmm_node_rpppmmppmEndRecords (144,10) = true := by
  decide +kernel

theorem mmmm_node_rpppmmppmEndArea_checked :
    mmmm_node_rpppmmppmEnd.area.check .mmmm mmmm_node_rpppmmppmEndInput mmmm_node_rpppmmppmEndFacts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rpppmmppmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 10)] mmmm_node_rpppmmppmEndRecords_eq (by decide +kernel) mmmm_node_rpppmmppmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmppmEndArea0_checked, mmmm_node_rpppmmppmEndArea1_checked, mmmm_node_rpppmmppmEndArea2_checked, mmmm_node_rpppmmppmEndArea3_checked, mmmm_node_rpppmmppmEndArea4_checked, mmmm_node_rpppmmppmEndArea5_checked, mmmm_node_rpppmmppmEndArea6_checked, mmmm_node_rpppmmppmEndArea7_checked, mmmm_node_rpppmmppmEndArea8_checked, mmmm_node_rpppmmppmEndArea9_checked, mmmm_node_rpppmmppmEndArea10_checked, mmmm_node_rpppmmppmEndArea11_checked, mmmm_node_rpppmmppmEndArea12_checked]

theorem mmmm_node_rpppmmppmEnd_checked : mmmm_node_rpppmmppmEnd.check .mmmm mmmm_node_rpppmmppmEndInput (Bracket.fact (2, 7, 8) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))) = true := by
  apply AreaLeaf.check_of_parts mmmm_node_rpppmmppmEndSigns_checked mmmm_node_rpppmmppmEndArea_checked
  rw [← mmmm_node_rpppmmppmEndRecords_eq]
  decide +kernel

def mmmm_node_rpppmmppm : Branch :=
  .area mmmm_node_rpppmmppmEnd

theorem mmmm_node_rpppmmppm_checked : mmmm_node_rpppmmppm.check .mmmm [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205047) 1000000), (mkRat (834421) 1000000)), ((mkRat (1778) 15625), (mkRat (582673) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (825791) 1000000)), ((mkRat (191877) 500000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821177) 1000000))] (Bracket.fact (2, 7, 8) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))) = true := by
  change mmmm_node_rpppmmppmEnd.check .mmmm mmmm_node_rpppmmppmEndInput (Bracket.fact (2, 7, 8) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))) = true
  rw [mmmm_node_rpppmmppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
