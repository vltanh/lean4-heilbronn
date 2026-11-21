module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpppmmppp of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rpppmmpppStage0 : Stage :=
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
    .support ⟨(7, 8, 9), [], 1, ((1, 8, 9), true)⟩ 4 1 true,
    .line ⟨1, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨2, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨2, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .capacity ⟨(1, 2, 9), [6], 8, ((2, 8, 9), true)⟩ true ((mkRat (325056758201) 500000000000)),
    .plucker ⟨8, 0, 2, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (166876335021) 1000000000000))),
    (.floor (0, 1, 3) false, ((mkRat (408507) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (14277728157) 40000000000))),
    (.floor (0, 1, 9) false, ((mkRat (78383097639) 500000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 7) true [6, 8], ((mkRat (347) 500))),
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
    (.cost (1, 2, 7) true [6, 8], ((mkRat (347) 500))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 7) true, ((mkRat (1118256607) 2000000000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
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
    (.cap (0, 2, 4) true .box, ((mkRat (916799) 1000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (916799) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (197942228729) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (7290949063) 8000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (78225091301) 100000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (36454815217) 40000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (420883652239) 500000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (635280077513) 1000000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (155168387) 156250000))),
    (.cap (1, 3, 4) true .box, ((mkRat (10334381209) 15625000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (179713) 200000))),
    (.cap (1, 4, 7) false .box, ((mkRat (136074867739) 250000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (516975235481) 1000000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (898567) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (161484171271) 200000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (139471128653) 250000000000)))], #[⟨.relation (.fan (0, 2, 7) 8), [41, 29, 13], ⟨areaIndex (0, 2, 8), false, ((mkRat (730799) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 8), [43, 33, 13], ⟨areaIndex (0, 3, 8), false, ((mkRat (725369) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [6, 7, 39, 45, 43], ⟨areaIndex (0, 2, 4), true, ((mkRat (256653) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [7, 12, 8, 11, 57], ⟨areaIndex (0, 4, 6), true, ((mkRat (35143) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 7⟩), [14, 20, 15, 19, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (235467) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 6⟩), [27, 0, 16, 58, 47], ⟨areaIndex (0, 2, 6), true, ((mkRat (99573) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [25, 60, 30, 14, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (119927) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [30, 2, 20, 7, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (90271) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [31, 2, 21, 7, 49], ⟨areaIndex (0, 4, 8), true, ((mkRat (439199) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [32, 64, 36, 7, 55], ⟨areaIndex (0, 4, 9), true, ((mkRat (57819) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [35, 65, 36, 10, 46], ⟨areaIndex (4, 7, 9), true, ((mkRat (19387) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [32, 21, 36, 63, 55], ⟨areaIndex (1, 4, 9), true, ((mkRat (53351) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 3, 7, 9⟩), [62, 66, 28, 32, 54], ⟨areaIndex (2, 4, 9), true, ((mkRat (108731) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 2, 8⟩), [29, 3, 17, 13, 41], ⟨areaIndex (1, 7, 8), true, ((mkRat (106607) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 3, 4⟩), [25, 20, 30, 17, 53], ⟨areaIndex (1, 3, 7), true, ((mkRat (7061) 12500))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 8), [62, 13, 31, 6, 26, 10, 43], ⟨areaIndex (2, 4, 8), true, ((mkRat (18929) 62500))⟩⟩,
    ⟨.relation (.six 1 7 2 4 8 9), [71, 22, 36, 17, 68, 69, 51], ⟨areaIndex (2, 8, 9), true, ((mkRat (95811) 500000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [31, 22, 36, 70, 32, 69, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (162401) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [7, 22, 30, 4, 9, 67, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (297383) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [30, 16, 20, 24, 70, 27, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (108121) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 7 8), [6, 31, 29, 7, 13, 62, 54], ⟨areaIndex (0, 2, 8), true, ((mkRat (188323) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 2 7 8), [6, 36, 29, 65, 13, 68, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (26317) 200000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [14, 77, 25, 67, 17, 32, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (123727) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [7, 37, 32, 13, 65, 33, 44], ⟨areaIndex (4, 7, 8), true, ((mkRat (75639) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 77, 7, 22, 2, 34, 49], ⟨areaIndex (0, 7, 9), true, ((mkRat (10153) 40000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 36, 7, 23, 2, 73, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (106799) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [30, 7, 43], ⟨areaIndex (0, 4, 7), true, ((mkRat (365401) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [30, 7, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (1827) 2500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [31, 7, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (96351) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [32, 7, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (6473) 25000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [36, 85, 81], ⟨areaIndex (0, 4, 8), true, ((mkRat (282759) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [36, 67, 23], ⟨areaIndex (1, 4, 8), true, ((mkRat (146351) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 8)), [53, 29, 79], ⟨areaIndex (2, 4, 8), false, ((mkRat (654289) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [78, 72, 36], ⟨areaIndex (2, 4, 8), true, ((mkRat (408349) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 73, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (348401) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 73, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (348401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [40, 27, 59, 61, 84, 26, 90], ⟨areaIndex (3, 6, 8), true, ((mkRat (94) 625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 8, 0, 3, true⟩, [41, 29, 13, 76, 5, 43], ⟨areaIndex (0, 3, 8), false, ((mkRat (717037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 8, 3, 4, false⟩, [41, 29, 13, 76, 7, 62, 54], ⟨areaIndex (3, 4, 8), false, ((mkRat (523099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 9, true⟩, [43, 33, 13, 84, 4, 74, 22], ⟨areaIndex (1, 8, 9), true, ((mkRat (120363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [93, 92, 12, 8, 2, 63, 87], ⟨areaIndex (1, 4, 6), true, ((mkRat (19209) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 9, true⟩, [93, 92, 12, 8, 4, 74, 95], ⟨areaIndex (1, 6, 9), true, ((mkRat (75479) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 4, 8, false⟩, [47, 27, 96, 16, 52, 88], ⟨areaIndex (4, 6, 8), false, ((mkRat (107681) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 8, 0, 4, false⟩, [53, 79, 29, 89, 40, 45], ⟨areaIndex (0, 4, 8), false, ((mkRat (409723) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 1, true⟩, [54, 79, 33, 90, 1, 2, 3], ⟨areaIndex (0, 1, 8), true, ((mkRat (66501) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [54, 77, 91, 32, 24, 27, 75], ⟨areaIndex (2, 6, 9), true, ((mkRat (21439) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [94, 36, 73, 32, 1, 2, 100], ⟨areaIndex (0, 1, 9), true, ((mkRat (3597) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, true⟩, [94, 36, 73, 32, 42, 93], ⟨areaIndex (0, 3, 9), false, ((mkRat (191319) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [94, 36, 73, 32, 7, 86], ⟨areaIndex (0, 4, 9), true, ((mkRat (269113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [94, 36, 73, 32, 63, 87], ⟨areaIndex (1, 4, 9), true, ((mkRat (58117) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [94, 36, 73, 32, 30, 79], ⟨areaIndex (4, 7, 9), true, ((mkRat (150279) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 3, 0, 1, 4), false, ((mkRat (833) 1000), (mkRat (639) 1000), (mkRat (38) 125)), ⟨.seed (.cost (0, 3, 7) true [6, 8]), ((mkRat (347) 500))⟩, ⟨.seed (.floor (0, 1, 3) false), ((mkRat (408507) 1000000))⟩, ⟨.seed (.cost (0, 1, 4) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [8, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (1, 3, 7) true .box), ((mkRat (179713) 200000))⟩, ⟨.seed (.cost (1, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (10334381209) 15625000000))⟩⟩) ⟨areaIndex (3, 4, 7), areaIndex (1, 4, 7), areaIndex (1, 3, 7), (mkRat (49284) 15625)⟩, [30, 51], ⟨areaIndex (1, 3, 7), true, ((mkRat (3589) 6250))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [36, 104, 81], ⟨areaIndex (0, 4, 8), true, ((mkRat (575711) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [101, 16, 97], ⟨areaIndex (1, 2, 9), true, ((mkRat (351153) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [106, 105, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (359513) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [36, 105, 95], ⟨areaIndex (1, 4, 8), true, ((mkRat (329597) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [83, 2, 82, 1, 42], ⟨areaIndex (0, 1, 7), true, ((mkRat (46289) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [25, 63, 30, 14, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (50571) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [30, 2, 110, 7, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (27803) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [32, 108, 36, 7, 94], ⟨areaIndex (0, 4, 9), true, ((mkRat (10837) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [32, 111, 36, 114, 94], ⟨areaIndex (1, 4, 9), true, ((mkRat (27537) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 3, 7, 9⟩), [113, 106, 28, 32, 54], ⟨areaIndex (2, 4, 9), true, ((mkRat (126997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 2, 8⟩), [29, 112, 17, 13, 41], ⟨areaIndex (1, 7, 8), true, ((mkRat (107963) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [90, 80, 36, 83, 32, 13, 45], ⟨areaIndex (3, 8, 9), true, ((mkRat (22637) 125000))⟩⟩,
    ⟨.relation (.six 1 7 2 4 8 9), [89, 22, 36, 17, 117, 118, 51], ⟨areaIndex (2, 8, 9), true, ((mkRat (213539) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [7, 22, 30, 102, 83, 116, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (172057) 500000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [30, 16, 110, 24, 107, 27, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (228879) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 7 8), [6, 90, 29, 7, 13, 113, 54], ⟨areaIndex (0, 2, 8), true, ((mkRat (109449) 250000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [14, 106, 25, 116, 17, 32, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (66369) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 9), [1, 37, 121, 13, 102, 33, 103], ⟨areaIndex (1, 7, 8), true, ((mkRat (56659) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [7, 37, 32, 13, 115, 33, 103], ⟨areaIndex (4, 7, 8), true, ((mkRat (39863) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 106, 7, 22, 2, 91, 49], ⟨areaIndex (0, 7, 9), true, ((mkRat (27513) 100000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 36, 7, 95, 2, 119, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (127727) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 7)), [53, 6, 82], ⟨areaIndex (0, 2, 4), true, ((mkRat (105247) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [90, 7, 99], ⟨areaIndex (0, 3, 8), true, ((mkRat (238563) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [32, 7, 103], ⟨areaIndex (0, 4, 9), true, ((mkRat (55179) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [36, 131, 128], ⟨areaIndex (0, 4, 8), true, ((mkRat (624349) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [36, 116, 95], ⟨areaIndex (1, 4, 8), true, ((mkRat (43881) 125000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 8)), [53, 29, 126], ⟨areaIndex (2, 4, 8), false, ((mkRat (129223) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [124, 120, 36], ⟨areaIndex (2, 4, 8), true, ((mkRat (439277) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 119, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (45887) 125000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 119, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (45887) 125000))⟩⟩,
    ⟨.support (.relation (.supportPent (8, 3, 2, 6, 4) false)) ⟨areaIndex (3, 4, 8), areaIndex (4, 6, 8), areaIndex (3, 6, 8), (mkRat (1023) 1000)⟩, [136, 98], ⟨areaIndex (3, 6, 8), true, ((mkRat (173893) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad false), [114], ⟨areaIndex (1, 2, 3), false, ((mkRat (34697) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 8, 1, 9, true⟩, [41, 29, 13, 123, 102, 109, 22], ⟨areaIndex (1, 8, 9), true, ((mkRat (127997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 8, 3, 4, false⟩, [41, 29, 13, 123, 7, 113, 54], ⟨areaIndex (3, 4, 8), false, ((mkRat (26089) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [93, 138, 12, 8, 2, 114, 133], ⟨areaIndex (1, 4, 6), true, ((mkRat (172103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 9, true⟩, [93, 138, 12, 8, 102, 121, 140], ⟨areaIndex (1, 6, 9), true, ((mkRat (84301) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 4, 8, false⟩, [47, 27, 142, 16, 52, 134], ⟨areaIndex (4, 6, 8), false, ((mkRat (33289) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 8, 0, 4, false⟩, [53, 126, 29, 135, 40, 45], ⟨areaIndex (0, 4, 8), false, ((mkRat (819259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [54, 106, 137, 32, 1, 2, 112], ⟨areaIndex (0, 1, 9), true, ((mkRat (11479) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [54, 106, 137, 32, 24, 27, 122], ⟨areaIndex (2, 6, 9), true, ((mkRat (2173) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, true⟩, [141, 36, 119, 32, 42, 93], ⟨areaIndex (0, 3, 9), false, ((mkRat (764709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [141, 36, 119, 32, 7, 132], ⟨areaIndex (0, 4, 9), true, ((mkRat (280279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [141, 36, 119, 32, 114, 133], ⟨areaIndex (1, 4, 9), true, ((mkRat (141857) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [141, 36, 119, 32, 30, 126], ⟨areaIndex (4, 7, 9), true, ((mkRat (30423) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [36, 149, 128], ⟨areaIndex (0, 4, 8), true, ((mkRat (628733) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [27, 16, 142], ⟨areaIndex (1, 2, 4), true, ((mkRat (358103) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [147, 16, 143], ⟨areaIndex (1, 2, 9), true, ((mkRat (92563) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [151, 150, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (96743) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [36, 150, 140], ⟨areaIndex (1, 4, 8), true, ((mkRat (181427) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [129, 1, 39, 38, 42], ⟨areaIndex (0, 1, 2), true, ((mkRat (173189) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [130, 2, 152, 1, 42], ⟨areaIndex (0, 1, 8), true, ((mkRat (60869) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 6⟩), [16, 1, 18, 157, 139], ⟨areaIndex (0, 1, 6), true, ((mkRat (48723) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [30, 1, 114, 83, 42], ⟨areaIndex (1, 3, 7), true, ((mkRat (24597) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [25, 114, 30, 14, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (65381) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [30, 2, 155, 7, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (59177) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [32, 152, 36, 7, 141], ⟨areaIndex (0, 4, 9), true, ((mkRat (281061) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [32, 156, 36, 162, 141], ⟨areaIndex (1, 4, 9), true, ((mkRat (149053) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [136, 127, 36, 83, 32, 13, 45], ⟨areaIndex (3, 8, 9), true, ((mkRat (38977) 200000))⟩⟩,
    ⟨.relation (.six 1 7 2 4 8 9), [135, 22, 36, 17, 124, 125, 51], ⟨areaIndex (2, 8, 9), true, ((mkRat (55317) 250000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [7, 22, 30, 146, 83, 164, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (178067) 500000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [30, 16, 155, 24, 160, 27, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (238461) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 7 8), [6, 136, 29, 7, 13, 161, 54], ⟨areaIndex (0, 2, 8), true, ((mkRat (454863) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [14, 151, 25, 164, 17, 32, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (26897) 200000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [1, 126, 162, 13, 2, 33, 42], ⟨areaIndex (1, 7, 8), true, ((mkRat (59519) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [7, 37, 32, 13, 163, 33, 148], ⟨areaIndex (4, 7, 8), true, ((mkRat (160803) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 151, 7, 22, 2, 137, 49], ⟨areaIndex (0, 7, 9), true, ((mkRat (69723) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 36, 7, 140, 2, 165, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (268337) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [162, 42, 38], ⟨areaIndex (0, 1, 3), false, ((mkRat (181253) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [136, 7, 145], ⟨areaIndex (0, 3, 8), true, ((mkRat (62001) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [36, 163, 174], ⟨areaIndex (0, 4, 8), true, ((mkRat (321199) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [36, 164, 140], ⟨areaIndex (1, 4, 8), true, ((mkRat (7401) 20000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 8)), [53, 29, 172], ⟨areaIndex (2, 4, 8), false, ((mkRat (161191) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [170, 166, 36], ⟨areaIndex (2, 4, 8), true, ((mkRat (448753) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 165, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (76177) 200000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 165, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (76177) 200000))⟩⟩,
    ⟨.support (.relation (.supportPent (8, 3, 2, 6, 4) false)) ⟨areaIndex (3, 4, 8), areaIndex (4, 6, 8), areaIndex (3, 6, 8), (mkRat (1023) 1000)⟩, [181, 144], ⟨areaIndex (3, 6, 8), true, ((mkRat (182577) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad false), [162], ⟨areaIndex (1, 2, 3), false, ((mkRat (65823) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [175, 18, 8, 159, 177, 178, 181], ⟨areaIndex (4, 6, 8), true, ((mkRat (406441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 8, 1, 9, true⟩, [41, 29, 13, 169, 146, 154, 22], ⟨areaIndex (1, 8, 9), true, ((mkRat (130321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 8, 3, 4, false⟩, [41, 29, 13, 169, 7, 161, 54], ⟨areaIndex (3, 4, 8), false, ((mkRat (520901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [93, 183, 12, 8, 2, 162, 178], ⟨areaIndex (1, 4, 6), true, ((mkRat (178273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 9, true⟩, [93, 183, 12, 8, 146, 167, 186], ⟨areaIndex (1, 6, 9), true, ((mkRat (173191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 0, 1, true⟩, [184, 24, 18, 16, 157, 1], ⟨areaIndex (0, 1, 6), true, ((mkRat (102733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 4, 8, false⟩, [47, 27, 188, 16, 52, 179], ⟨areaIndex (4, 6, 8), false, ((mkRat (531669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 8, 0, 4, false⟩, [53, 172, 29, 180, 40, 45], ⟨areaIndex (0, 4, 8), false, ((mkRat (819201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 2, false⟩, [54, 172, 33, 181, 14, 153, 17], ⟨areaIndex (1, 2, 8), true, ((mkRat (483879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 6, true⟩, [54, 172, 33, 181, 24, 27, 168], ⟨areaIndex (2, 6, 8), true, ((mkRat (80809) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [54, 151, 182, 32, 24, 27, 168], ⟨areaIndex (2, 6, 9), true, ((mkRat (54877) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [187, 36, 165, 32, 1, 2, 158], ⟨areaIndex (0, 1, 9), true, ((mkRat (93531) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, true⟩, [187, 36, 165, 32, 42, 93], ⟨areaIndex (0, 3, 9), false, ((mkRat (764329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [187, 36, 165, 32, 7, 177], ⟨areaIndex (0, 4, 9), true, ((mkRat (11359) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [187, 36, 165, 32, 162, 178], ⟨areaIndex (1, 4, 9), true, ((mkRat (150589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [187, 36, 165, 32, 30, 172], ⟨areaIndex (4, 7, 9), true, ((mkRat (152613) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [36, 198, 174], ⟨areaIndex (0, 4, 8), true, ((mkRat (10083) 15625))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [27, 16, 188], ⟨areaIndex (1, 2, 4), true, ((mkRat (364273) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 8), [29, 193, 171], ⟨areaIndex (1, 2, 7), true, ((mkRat (695917) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [195, 16, 189], ⟨areaIndex (1, 2, 9), true, ((mkRat (75189) 200000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [200, 199, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (198101) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [36, 199, 186], ⟨areaIndex (1, 4, 8), true, ((mkRat (37391) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [176, 2, 201, 1, 42], ⟨areaIndex (0, 1, 8), true, ((mkRat (312963) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [30, 1, 162, 83, 42], ⟨areaIndex (1, 3, 7), true, ((mkRat (31801) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [25, 162, 30, 14, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (264481) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [30, 2, 205, 7, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (483019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [32, 201, 36, 7, 187], ⟨areaIndex (0, 4, 9), true, ((mkRat (56899) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [32, 206, 36, 210, 187], ⟨areaIndex (1, 4, 9), true, ((mkRat (152993) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [181, 173, 36, 83, 32, 13, 45], ⟨areaIndex (3, 8, 9), true, ((mkRat (10031) 50000))⟩⟩,
    ⟨.relation (.six 1 7 2 4 8 9), [180, 22, 36, 203, 170, 171, 51], ⟨areaIndex (2, 8, 9), true, ((mkRat (7031) 31250))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [7, 22, 30, 196, 83, 212, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (361881) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [30, 16, 205, 24, 208, 27, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (9709) 40000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 7 8), [6, 181, 29, 7, 13, 209, 54], ⟨areaIndex (0, 2, 8), true, ((mkRat (29191) 62500))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [14, 200, 25, 212, 203, 32, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (67623) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 185, 210, 12, 2, 183, 42], ⟨areaIndex (1, 6, 8), true, ((mkRat (230303) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [1, 172, 210, 13, 2, 33, 42], ⟨areaIndex (1, 7, 8), true, ((mkRat (60249) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [7, 37, 32, 13, 211, 33, 197], ⟨areaIndex (4, 7, 8), true, ((mkRat (1613) 10000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 200, 7, 22, 2, 182, 49], ⟨areaIndex (0, 7, 9), true, ((mkRat (281139) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 36, 7, 186, 2, 213, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (10899) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [210, 42, 38], ⟨areaIndex (0, 1, 3), false, ((mkRat (715409) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [181, 7, 192], ⟨areaIndex (0, 3, 8), true, ((mkRat (101971) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [36, 211, 223], ⟨areaIndex (0, 4, 8), true, ((mkRat (64997) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [194, 16, 219], ⟨areaIndex (1, 2, 8), true, ((mkRat (484921) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 7, 8)), [29, 227, 220], ⟨areaIndex (1, 2, 7), true, ((mkRat (698419) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [36, 212, 186], ⟨areaIndex (1, 4, 8), true, ((mkRat (188157) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 8)), [53, 29, 221], ⟨areaIndex (2, 4, 8), false, ((mkRat (644267) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [218, 214, 36], ⟨areaIndex (2, 4, 8), true, ((mkRat (226619) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 213, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (19331) 50000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 213, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (19331) 50000))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 1, 0, 6, 8) true)) ⟨areaIndex (1, 4, 8), areaIndex (4, 6, 8), areaIndex (1, 4, 6), (mkRat (1023) 1000)⟩, [229, 191], ⟨areaIndex (1, 4, 6), true, ((mkRat (180737) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (8, 3, 2, 6, 4) false)) ⟨areaIndex (3, 4, 8), areaIndex (4, 6, 8), areaIndex (3, 6, 8), (mkRat (1023) 1000)⟩, [232, 191], ⟨areaIndex (3, 6, 8), true, ((mkRat (185687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [224, 18, 8, 190, 226, 229, 232], ⟨areaIndex (4, 6, 8), true, ((mkRat (51671) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 8, 1, 9, true⟩, [41, 29, 13, 217, 196, 204, 22], ⟨areaIndex (1, 8, 9), true, ((mkRat (131243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 8, 3, 4, false⟩, [41, 29, 13, 217, 7, 209, 54], ⟨areaIndex (3, 4, 8), false, ((mkRat (520601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 9, true⟩, [93, 235, 12, 8, 196, 215, 237], ⟨areaIndex (1, 6, 9), true, ((mkRat (175611) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 4, 8, false⟩, [47, 27, 234, 16, 52, 230], ⟨areaIndex (4, 6, 8), false, ((mkRat (531317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 8, 0, 4, false⟩, [53, 221, 29, 231, 40, 45], ⟨areaIndex (0, 4, 8), false, ((mkRat (409587) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 2, false⟩, [54, 221, 33, 232, 14, 202, 228], ⟨areaIndex (1, 2, 8), true, ((mkRat (489653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [54, 200, 233, 32, 24, 27, 216], ⟨areaIndex (2, 6, 9), true, ((mkRat (22049) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [238, 36, 213, 32, 1, 2, 207], ⟨areaIndex (0, 1, 9), true, ((mkRat (11791) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, true⟩, [238, 36, 213, 32, 42, 93], ⟨areaIndex (0, 3, 9), false, ((mkRat (3821) 5000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [238, 36, 213, 32, 7, 226], ⟨areaIndex (0, 4, 9), true, ((mkRat (285491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [238, 36, 213, 32, 210, 229], ⟨areaIndex (1, 4, 9), true, ((mkRat (15351) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [238, 36, 213, 32, 30, 221], ⟨areaIndex (4, 7, 9), true, ((mkRat (15279) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [36, 246, 223], ⟨areaIndex (0, 4, 8), true, ((mkRat (325483) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [27, 16, 234], ⟨areaIndex (1, 2, 4), true, ((mkRat (366737) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 8), [29, 242, 220], ⟨areaIndex (1, 2, 7), true, ((mkRat (703151) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [243, 16, 239], ⟨areaIndex (1, 2, 9), true, ((mkRat (47357) 125000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [248, 247, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (3993) 10000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [36, 247, 237], ⟨areaIndex (1, 4, 8), true, ((mkRat (377753) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [225, 2, 249, 1, 42], ⟨areaIndex (0, 1, 8), true, ((mkRat (158299) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [30, 1, 210, 83, 42], ⟨areaIndex (1, 3, 7), true, ((mkRat (643111) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [232, 1, 210, 225, 42], ⟨areaIndex (1, 3, 8), true, ((mkRat (51051) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [25, 210, 30, 14, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (10619) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [30, 2, 253, 7, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (243121) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [32, 249, 36, 7, 238], ⟨areaIndex (0, 4, 9), true, ((mkRat (285669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [32, 254, 36, 259, 238], ⟨areaIndex (1, 4, 9), true, ((mkRat (154343) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [232, 222, 36, 83, 32, 13, 45], ⟨areaIndex (3, 8, 9), true, ((mkRat (3177) 15625))⟩⟩,
    ⟨.relation (.six 1 7 2 4 8 9), [231, 22, 36, 251, 218, 220, 51], ⟨areaIndex (2, 8, 9), true, ((mkRat (227523) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [7, 22, 30, 244, 83, 261, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (182089) 500000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [30, 16, 253, 24, 256, 27, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (122079) 500000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 8), [232, 16, 254, 24, 257, 27, 49], ⟨areaIndex (2, 6, 8), true, ((mkRat (32981) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 7 8), [6, 232, 29, 7, 13, 258, 54], ⟨areaIndex (0, 2, 8), true, ((mkRat (4721) 10000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [14, 248, 25, 261, 251, 32, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (136189) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 236, 259, 12, 2, 235, 42], ⟨areaIndex (1, 6, 8), true, ((mkRat (116879) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [1, 221, 259, 13, 2, 33, 42], ⟨areaIndex (1, 7, 8), true, ((mkRat (60503) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [7, 37, 32, 13, 260, 33, 245], ⟨areaIndex (4, 7, 8), true, ((mkRat (161471) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 248, 7, 22, 2, 233, 49], ⟨areaIndex (0, 7, 9), true, ((mkRat (56411) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 36, 7, 237, 2, 262, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (137089) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [232, 7, 241], ⟨areaIndex (0, 3, 8), true, ((mkRat (515617) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [36, 260, 273], ⟨areaIndex (0, 4, 8), true, ((mkRat (652847) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [266, 16, 269], ⟨areaIndex (1, 2, 8), true, ((mkRat (491663) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 7, 8)), [29, 276, 270], ⟨areaIndex (1, 2, 7), true, ((mkRat (705669) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [36, 261, 237], ⟨areaIndex (1, 4, 8), true, ((mkRat (189293) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 8)), [53, 29, 271], ⟨areaIndex (2, 4, 8), false, ((mkRat (10064) 15625))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [268, 263, 36], ⟨areaIndex (2, 4, 8), true, ((mkRat (57089) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 262, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (24333) 62500))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 262, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (24333) 62500))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 1, 0, 6, 8) true)) ⟨areaIndex (1, 4, 8), areaIndex (4, 6, 8), areaIndex (1, 4, 6), (mkRat (1023) 1000)⟩, [278, 240], ⟨areaIndex (1, 4, 6), true, ((mkRat (181959) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (8, 3, 2, 6, 4) false)) ⟨areaIndex (3, 4, 8), areaIndex (4, 6, 8), areaIndex (3, 6, 8), (mkRat (1023) 1000)⟩, [281, 240], ⟨areaIndex (3, 6, 8), true, ((mkRat (93561) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 8, 1, 9, true⟩, [41, 29, 13, 267, 244, 252, 22], ⟨areaIndex (1, 8, 9), true, ((mkRat (1317) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 8, 3, 4, false⟩, [41, 29, 13, 267, 7, 258, 54], ⟨areaIndex (3, 4, 8), false, ((mkRat (1041) 2000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 9, true⟩, [93, 284, 12, 8, 244, 264, 285], ⟨areaIndex (1, 6, 9), true, ((mkRat (44179) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 4, 8, false⟩, [47, 27, 283, 16, 52, 279], ⟨areaIndex (4, 6, 8), false, ((mkRat (132799) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 8, 0, 4, false⟩, [53, 271, 29, 280, 40, 45], ⟨areaIndex (0, 4, 8), false, ((mkRat (819153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 2, false⟩, [54, 271, 33, 281, 14, 250, 277], ⟨areaIndex (1, 2, 8), true, ((mkRat (12371) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [54, 248, 282, 32, 24, 27, 265], ⟨areaIndex (2, 6, 9), true, ((mkRat (11041) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [286, 36, 262, 32, 1, 2, 255], ⟨areaIndex (0, 1, 9), true, ((mkRat (47331) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, true⟩, [286, 36, 262, 32, 42, 93], ⟨areaIndex (0, 3, 9), false, ((mkRat (191039) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [286, 36, 262, 32, 7, 275], ⟨areaIndex (0, 4, 9), true, ((mkRat (14303) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [286, 36, 262, 32, 259, 278], ⟨areaIndex (1, 4, 9), true, ((mkRat (77261) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [286, 36, 262, 32, 30, 271], ⟨areaIndex (4, 7, 9), true, ((mkRat (3057) 20000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [36, 294, 273], ⟨areaIndex (0, 4, 8), true, ((mkRat (326619) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [27, 16, 283], ⟨areaIndex (1, 2, 4), true, ((mkRat (367959) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 8), [29, 290, 270], ⟨areaIndex (1, 2, 7), true, ((mkRat (354423) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [291, 16, 287], ⟨areaIndex (1, 2, 9), true, ((mkRat (190063) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [296, 295, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (100093) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [36, 295, 285], ⟨areaIndex (1, 4, 8), true, ((mkRat (189611) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [274, 2, 297, 1, 42], ⟨areaIndex (0, 1, 8), true, ((mkRat (318077) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [30, 1, 259, 83, 42], ⟨areaIndex (1, 3, 7), true, ((mkRat (64549) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [25, 259, 30, 14, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (16613) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [30, 2, 301, 7, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (487357) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [32, 297, 36, 7, 286], ⟨areaIndex (0, 4, 9), true, ((mkRat (28613) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [32, 302, 36, 306, 286], ⟨areaIndex (1, 4, 9), true, ((mkRat (30967) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [281, 272, 36, 83, 32, 13, 45], ⟨areaIndex (3, 8, 9), true, ((mkRat (102277) 500000))⟩⟩,
    ⟨.relation (.six 1 7 2 4 8 9), [280, 22, 36, 299, 268, 270, 51], ⟨areaIndex (2, 8, 9), true, ((mkRat (114713) 500000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [7, 22, 30, 292, 83, 308, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (365081) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [30, 16, 301, 24, 304, 27, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (244643) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 7 8), [6, 281, 29, 7, 13, 305, 54], ⟨areaIndex (0, 2, 8), true, ((mkRat (94893) 200000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [14, 296, 25, 308, 299, 32, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (8553) 62500))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [1, 271, 306, 13, 2, 33, 42], ⟨areaIndex (1, 7, 8), true, ((mkRat (60591) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [7, 37, 32, 13, 307, 33, 293], ⟨areaIndex (4, 7, 8), true, ((mkRat (2524) 15625))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 296, 7, 22, 2, 282, 49], ⟨areaIndex (0, 7, 9), true, ((mkRat (35309) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 36, 7, 285, 2, 309, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (55001) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [281, 7, 289], ⟨areaIndex (0, 3, 8), true, ((mkRat (259173) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [36, 307, 318], ⟨areaIndex (0, 4, 8), true, ((mkRat (130827) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 7, 8)), [29, 290, 315], ⟨areaIndex (1, 2, 7), true, ((mkRat (354511) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [36, 308, 285], ⟨areaIndex (1, 4, 8), true, ((mkRat (75907) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 8)), [53, 29, 316], ⟨areaIndex (2, 4, 8), false, ((mkRat (644031) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [314, 310, 36], ⟨areaIndex (2, 4, 8), true, ((mkRat (229637) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 309, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (195277) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 309, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (195277) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 1, 0, 6, 8) true)) ⟨areaIndex (1, 4, 8), areaIndex (4, 6, 8), areaIndex (1, 4, 6), (mkRat (1023) 1000)⟩, [322, 288], ⟨areaIndex (1, 4, 6), true, ((mkRat (9123) 50000))⟩⟩,
    ⟨.support (.relation (.supportPent (8, 3, 2, 6, 4) false)) ⟨areaIndex (3, 4, 8), areaIndex (4, 6, 8), areaIndex (3, 6, 8), (mkRat (1023) 1000)⟩, [325, 288], ⟨areaIndex (3, 6, 8), true, ((mkRat (187757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 8, 1, 9, true⟩, [41, 29, 13, 313, 292, 300, 22], ⟨areaIndex (1, 8, 9), true, ((mkRat (131897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 8, 3, 4, false⟩, [41, 29, 13, 313, 7, 305, 54], ⟨areaIndex (3, 4, 8), false, ((mkRat (260233) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 9, true⟩, [93, 328, 12, 8, 292, 311, 329], ⟨areaIndex (1, 6, 9), true, ((mkRat (88589) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 4, 8, false⟩, [47, 27, 327, 16, 52, 323], ⟨areaIndex (4, 6, 8), false, ((mkRat (10623) 20000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 8, 0, 4, false⟩, [53, 316, 29, 324, 40, 45], ⟨areaIndex (0, 4, 8), false, ((mkRat (409569) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 2, false⟩, [54, 316, 33, 325, 14, 298, 321], ⟨areaIndex (1, 2, 8), true, ((mkRat (1989) 4000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [54, 296, 326, 32, 24, 27, 312], ⟨areaIndex (2, 6, 9), true, ((mkRat (55233) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [330, 36, 309, 32, 1, 2, 303], ⟨areaIndex (0, 1, 9), true, ((mkRat (94797) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, true⟩, [330, 36, 309, 32, 42, 93], ⟨areaIndex (0, 3, 9), false, ((mkRat (764141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [330, 36, 309, 32, 7, 320], ⟨areaIndex (0, 4, 9), true, ((mkRat (286309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [330, 36, 309, 32, 306, 322], ⟨areaIndex (1, 4, 9), true, ((mkRat (154901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [330, 36, 309, 32, 30, 316], ⟨areaIndex (4, 7, 9), true, ((mkRat (19109) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [36, 338, 318], ⟨areaIndex (0, 4, 8), true, ((mkRat (327157) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [27, 16, 327], ⟨areaIndex (1, 2, 4), true, ((mkRat (18423) 50000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 8), [29, 334, 315], ⟨areaIndex (1, 2, 7), true, ((mkRat (88929) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [335, 16, 331], ⟨areaIndex (1, 2, 9), true, ((mkRat (95161) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [340, 339, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (400773) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [36, 339, 329], ⟨areaIndex (1, 4, 8), true, ((mkRat (189899) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [319, 2, 341, 1, 42], ⟨areaIndex (0, 1, 8), true, ((mkRat (318777) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [30, 1, 306, 83, 42], ⟨areaIndex (1, 3, 7), true, ((mkRat (323157) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [25, 306, 30, 14, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (66481) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [30, 2, 345, 7, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (243887) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [32, 341, 36, 7, 330], ⟨areaIndex (0, 4, 9), true, ((mkRat (286341) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [32, 346, 36, 350, 330], ⟨areaIndex (1, 4, 9), true, ((mkRat (77511) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [325, 317, 36, 83, 32, 13, 45], ⟨areaIndex (3, 8, 9), true, ((mkRat (205113) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 2 4 8 9), [324, 22, 36, 343, 314, 315, 51], ⟨areaIndex (2, 8, 9), true, ((mkRat (7203) 31250))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [7, 22, 30, 336, 83, 352, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (91359) 250000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [30, 16, 345, 24, 348, 27, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (48963) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 7 8), [6, 325, 29, 7, 13, 349, 54], ⟨areaIndex (0, 2, 8), true, ((mkRat (475533) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [14, 340, 25, 352, 343, 32, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (68571) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [1, 316, 350, 13, 2, 33, 42], ⟨areaIndex (1, 7, 8), true, ((mkRat (3789) 31250))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [7, 37, 32, 13, 351, 33, 337], ⟨areaIndex (4, 7, 8), true, ((mkRat (32313) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 340, 7, 22, 2, 326, 49], ⟨areaIndex (0, 7, 9), true, ((mkRat (141329) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 36, 7, 329, 2, 353, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (137683) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [325, 7, 333], ⟨areaIndex (0, 3, 8), true, ((mkRat (519587) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [36, 351, 362], ⟨areaIndex (0, 4, 8), true, ((mkRat (654707) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 7, 8)), [29, 334, 359], ⟨areaIndex (1, 2, 7), true, ((mkRat (355749) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [36, 352, 329], ⟨areaIndex (1, 4, 8), true, ((mkRat (379919) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 8)), [53, 29, 360], ⟨areaIndex (2, 4, 8), false, ((mkRat (322001) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [358, 354, 36], ⟨areaIndex (2, 4, 8), true, ((mkRat (230319) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 353, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (391113) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 353, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (391113) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 1, 0, 6, 8) true)) ⟨areaIndex (1, 4, 8), areaIndex (4, 6, 8), areaIndex (1, 4, 6), (mkRat (1023) 1000)⟩, [366, 332], ⟨areaIndex (1, 4, 6), true, ((mkRat (182661) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (8, 3, 2, 6, 4) false)) ⟨areaIndex (3, 4, 8), areaIndex (4, 6, 8), areaIndex (3, 6, 8), (mkRat (1023) 1000)⟩, [369, 332], ⟨areaIndex (3, 6, 8), true, ((mkRat (188043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 8, 1, 9, true⟩, [41, 29, 13, 357, 336, 344, 22], ⟨areaIndex (1, 8, 9), true, ((mkRat (131977) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 8, 3, 4, false⟩, [41, 29, 13, 357, 7, 349, 54], ⟨areaIndex (3, 4, 8), false, ((mkRat (260227) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 9, true⟩, [93, 372, 12, 8, 336, 355, 373], ⟨areaIndex (1, 6, 9), true, ((mkRat (88683) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 4, 8, false⟩, [47, 27, 371, 16, 52, 367], ⟨areaIndex (4, 6, 8), false, ((mkRat (53113) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 2, false⟩, [54, 360, 33, 369, 14, 342, 365], ⟨areaIndex (1, 2, 8), true, ((mkRat (99761) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [54, 340, 370, 32, 24, 27, 356], ⟨areaIndex (2, 6, 9), true, ((mkRat (55243) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [374, 36, 353, 32, 1, 2, 347], ⟨areaIndex (0, 1, 9), true, ((mkRat (94861) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, true⟩, [374, 36, 353, 32, 42, 93], ⟨areaIndex (0, 3, 9), false, ((mkRat (95517) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [374, 36, 353, 32, 7, 364], ⟨areaIndex (0, 4, 9), true, ((mkRat (143209) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [374, 36, 353, 32, 350, 366], ⟨areaIndex (1, 4, 9), true, ((mkRat (19381) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [374, 36, 353, 32, 30, 360], ⟨areaIndex (4, 7, 9), true, ((mkRat (152881) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [36, 381, 362], ⟨areaIndex (0, 4, 8), true, ((mkRat (10231) 15625))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [27, 16, 371], ⟨areaIndex (1, 2, 4), true, ((mkRat (368661) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 8), [29, 377, 359], ⟨areaIndex (1, 2, 7), true, ((mkRat (713053) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [378, 16, 375], ⟨areaIndex (1, 2, 9), true, ((mkRat (95213) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [383, 382, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (400929) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [36, 382, 373], ⟨areaIndex (1, 4, 8), true, ((mkRat (15201) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [363, 2, 384, 1, 42], ⟨areaIndex (0, 1, 8), true, ((mkRat (19943) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [30, 1, 350, 83, 42], ⟨areaIndex (1, 3, 7), true, ((mkRat (323311) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [25, 350, 30, 14, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (265967) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [30, 2, 388, 7, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (487937) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [32, 384, 36, 7, 374], ⟨areaIndex (0, 4, 9), true, ((mkRat (8951) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [32, 389, 36, 393, 374], ⟨areaIndex (1, 4, 9), true, ((mkRat (19387) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [369, 361, 36, 83, 32, 13, 45], ⟨areaIndex (3, 8, 9), true, ((mkRat (102683) 500000))⟩⟩,
    ⟨.relation (.six 1 7 2 4 8 9), [368, 22, 36, 386, 358, 359, 51], ⟨areaIndex (2, 8, 9), true, ((mkRat (14443) 62500))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [7, 22, 30, 379, 83, 395, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (365593) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [30, 16, 388, 24, 391, 27, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (3061) 12500))⟩⟩,
    ⟨.relation (.six 3 4 0 2 7 8), [6, 369, 29, 7, 13, 392, 54], ⟨areaIndex (0, 2, 8), true, ((mkRat (238009) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [14, 383, 25, 395, 386, 32, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (3433) 25000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [1, 360, 393, 13, 2, 33, 42], ⟨areaIndex (1, 7, 8), true, ((mkRat (4851) 40000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [7, 37, 32, 13, 394, 33, 380], ⟨areaIndex (4, 7, 8), true, ((mkRat (161577) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 383, 7, 22, 2, 370, 49], ⟨areaIndex (0, 7, 9), true, ((mkRat (282743) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 36, 7, 373, 2, 396, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (68879) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [36, 394, 405], ⟨areaIndex (0, 4, 8), true, ((mkRat (163737) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 7, 8)), [29, 377, 402], ⟨areaIndex (1, 2, 7), true, ((mkRat (17827) 25000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [36, 395, 373], ⟨areaIndex (1, 4, 8), true, ((mkRat (380073) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 8)), [53, 29, 403], ⟨areaIndex (2, 4, 8), false, ((mkRat (64399) 100000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [401, 397, 36], ⟨areaIndex (2, 4, 8), true, ((mkRat (14419) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 396, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (195683) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 396, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (195683) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 1, 0, 6, 8) true)) ⟨areaIndex (1, 4, 8), areaIndex (4, 6, 8), areaIndex (1, 4, 6), (mkRat (1023) 1000)⟩, [408, 376], ⟨areaIndex (1, 4, 6), true, ((mkRat (182743) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (8, 3, 2, 6, 4) false)) ⟨areaIndex (3, 4, 8), areaIndex (4, 6, 8), areaIndex (3, 6, 8), (mkRat (1023) 1000)⟩, [411, 376], ⟨areaIndex (3, 6, 8), true, ((mkRat (188173) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad false), [393], ⟨areaIndex (1, 2, 3), false, ((mkRat (512063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 8, 1, 9, true⟩, [41, 29, 13, 400, 379, 387, 22], ⟨areaIndex (1, 8, 9), true, ((mkRat (132011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 8, 3, 4, false⟩, [41, 29, 13, 400, 7, 392, 54], ⟨areaIndex (3, 4, 8), false, ((mkRat (10409) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 9, true⟩, [93, 414, 12, 8, 379, 398, 416], ⟨areaIndex (1, 6, 9), true, ((mkRat (177451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 0, 1, true⟩, [415, 24, 18, 16, 157, 1], ⟨areaIndex (0, 1, 6), true, ((mkRat (52823) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 4, 8, false⟩, [47, 27, 413, 16, 52, 409], ⟨areaIndex (4, 6, 8), false, ((mkRat (531121) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 8, 0, 4, false⟩, [53, 403, 29, 410, 40, 45], ⟨areaIndex (0, 4, 8), false, ((mkRat (6553) 8000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 2, false⟩, [54, 403, 33, 411, 14, 385, 407], ⟨areaIndex (1, 2, 8), true, ((mkRat (49973) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [54, 383, 412, 32, 24, 27, 399], ⟨areaIndex (2, 6, 9), true, ((mkRat (110493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [417, 36, 396, 32, 1, 2, 390], ⟨areaIndex (0, 1, 9), true, ((mkRat (94889) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, true⟩, [417, 36, 396, 32, 42, 93], ⟨areaIndex (0, 3, 9), false, ((mkRat (382067) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [417, 36, 396, 32, 7, 406], ⟨areaIndex (0, 4, 9), true, ((mkRat (286463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [417, 36, 396, 32, 393, 408], ⟨areaIndex (1, 4, 9), true, ((mkRat (77553) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [417, 36, 396, 32, 30, 403], ⟨areaIndex (4, 7, 9), true, ((mkRat (38221) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [36, 426, 405], ⟨areaIndex (0, 4, 8), true, ((mkRat (654979) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [27, 16, 413], ⟨areaIndex (1, 2, 4), true, ((mkRat (368743) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 8), [29, 422, 402], ⟨areaIndex (1, 2, 7), true, ((mkRat (142801) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [423, 16, 418], ⟨areaIndex (1, 2, 9), true, ((mkRat (23809) 62500))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [428, 427, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (40099) 100000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [36, 427, 416], ⟨areaIndex (1, 4, 8), true, ((mkRat (380117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [30, 1, 393, 83, 42], ⟨areaIndex (1, 3, 7), true, ((mkRat (323371) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [25, 393, 30, 14, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (4156) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [30, 2, 433, 7, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (61) 125))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [32, 429, 36, 7, 417], ⟨areaIndex (0, 4, 9), true, ((mkRat (286469) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [32, 434, 36, 437, 417], ⟨areaIndex (1, 4, 9), true, ((mkRat (1241) 8000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [411, 404, 36, 83, 32, 13, 45], ⟨areaIndex (3, 8, 9), true, ((mkRat (205481) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 2 4 8 9), [410, 22, 36, 431, 401, 402, 51], ⟨areaIndex (2, 8, 9), true, ((mkRat (231429) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 7 8), [6, 411, 29, 7, 13, 436, 54], ⟨areaIndex (0, 2, 8), true, ((mkRat (476237) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [14, 428, 25, 439, 431, 32, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (137423) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [1, 403, 437, 13, 2, 33, 42], ⟨areaIndex (1, 7, 8), true, ((mkRat (60643) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [7, 37, 32, 13, 438, 33, 425], ⟨areaIndex (4, 7, 8), true, ((mkRat (80791) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 428, 7, 22, 2, 412, 49], ⟨areaIndex (0, 7, 9), true, ((mkRat (14139) 50000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 36, 7, 416, 2, 440, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (275581) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [437, 42, 38], ⟨areaIndex (0, 1, 3), false, ((mkRat (177607) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [411, 7, 421], ⟨areaIndex (0, 3, 8), true, ((mkRat (130103) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [420, 429, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (108429) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [36, 438, 447], ⟨areaIndex (0, 4, 8), true, ((mkRat (13101) 20000))⟩⟩,
    ⟨.relation (.affine (1, 2, 7, 8)), [29, 422, 444], ⟨areaIndex (1, 2, 7), true, ((mkRat (22313) 31250))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [428, 439, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (401009) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [36, 439, 416], ⟨areaIndex (1, 4, 8), true, ((mkRat (47517) 125000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 8)), [410, 29, 445], ⟨areaIndex (2, 4, 7), true, ((mkRat (71599) 100000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 8)), [53, 29, 445], ⟨areaIndex (2, 4, 8), false, ((mkRat (128797) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [443, 441, 36], ⟨areaIndex (2, 4, 8), true, ((mkRat (115463) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 440, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (391481) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 1, 0, 6, 8) true)) ⟨areaIndex (1, 4, 8), areaIndex (4, 6, 8), areaIndex (1, 4, 6), (mkRat (1023) 1000)⟩, [454, 420], ⟨areaIndex (1, 4, 6), true, ((mkRat (182777) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad false), [437], ⟨areaIndex (1, 2, 3), false, ((mkRat (64) 125))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [448, 18, 8, 419, 451, 454, 458], ⟨areaIndex (4, 6, 8), true, ((mkRat (417811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 8, 1, 9, true⟩, [41, 29, 13, 442, 424, 432, 22], ⟨areaIndex (1, 8, 9), true, ((mkRat (66013) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 8, 3, 4, false⟩, [41, 29, 13, 442, 7, 436, 54], ⟨areaIndex (3, 4, 8), false, ((mkRat (8132) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 7, true⟩, [460, 24, 18, 16, 453, 455, 30], ⟨areaIndex (4, 6, 7), true, ((mkRat (511441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [47, 27, 459, 16, 435, 25, 30], ⟨areaIndex (3, 6, 7), true, ((mkRat (52409) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 4, 8, false⟩, [47, 27, 459, 16, 52, 456], ⟨areaIndex (4, 6, 8), false, ((mkRat (265559) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 8, 0, 4, false⟩, [53, 445, 29, 457, 40, 45], ⟨areaIndex (0, 4, 8), false, ((mkRat (409561) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 2, false⟩, [54, 445, 33, 458, 14, 430, 452], ⟨areaIndex (1, 2, 8), true, ((mkRat (100051) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, true⟩, [463, 36, 440, 32, 42, 93], ⟨areaIndex (0, 3, 9), false, ((mkRat (764133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [463, 36, 440, 32, 7, 451], ⟨areaIndex (0, 4, 9), true, ((mkRat (286483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [463, 36, 440, 32, 437, 454], ⟨areaIndex (1, 4, 9), true, ((mkRat (155129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [463, 36, 440, 32, 30, 445], ⟨areaIndex (4, 7, 9), true, ((mkRat (30577) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [36, 470, 447], ⟨areaIndex (0, 4, 8), true, ((mkRat (81883) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 8), [29, 468, 444], ⟨areaIndex (1, 2, 7), true, ((mkRat (714541) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [472, 471, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (200507) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [36, 471, 462], ⟨areaIndex (1, 4, 8), true, ((mkRat (76031) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 8⟩), [82, 12, 450, 13, 467], ⟨areaIndex (0, 6, 7), true, ((mkRat (107593) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [30, 1, 437, 83, 42], ⟨areaIndex (1, 3, 7), true, ((mkRat (161697) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [458, 1, 437, 449, 42], ⟨areaIndex (1, 3, 8), true, ((mkRat (209093) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [25, 437, 30, 14, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (26599) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [30, 2, 475, 7, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (19521) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [32, 473, 36, 7, 463], ⟨areaIndex (0, 4, 9), true, ((mkRat (57297) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [32, 476, 36, 481, 463], ⟨areaIndex (1, 4, 9), true, ((mkRat (2424) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 3, 6, 8⟩), [480, 461, 27, 458, 456], ⟨areaIndex (3, 4, 6), true, ((mkRat (114553) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [458, 446, 36, 83, 32, 13, 45], ⟨areaIndex (3, 8, 9), true, ((mkRat (51383) 250000))⟩⟩,
    ⟨.relation (.six 1 7 2 4 8 9), [457, 22, 36, 474, 443, 444, 51], ⟨areaIndex (2, 8, 9), true, ((mkRat (115811) 500000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [30, 16, 475, 24, 478, 27, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (61229) 250000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 8), [458, 16, 476, 24, 479, 27, 49], ⟨areaIndex (2, 6, 8), true, ((mkRat (167301) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [1, 464, 481, 477, 2, 465, 42], ⟨areaIndex (1, 6, 7), true, ((mkRat (36097) 125000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [7, 37, 32, 13, 482, 33, 469], ⟨areaIndex (4, 7, 8), true, ((mkRat (10099) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [481, 42, 38], ⟨areaIndex (0, 1, 3), false, ((mkRat (710403) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [466, 473, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (108473) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [472, 483, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (401021) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [36, 483, 462], ⟨areaIndex (1, 4, 8), true, ((mkRat (190081) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 8)), [457, 29, 490], ⟨areaIndex (2, 4, 7), true, ((mkRat (179109) 250000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [29, 486, 37], ⟨areaIndex (2, 7, 9), true, ((mkRat (208811) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 485, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (97883) 250000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 485, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (97883) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 1, 0, 6, 8) true)) ⟨areaIndex (1, 4, 8), areaIndex (4, 6, 8), areaIndex (1, 4, 6), (mkRat (1023) 1000)⟩, [494, 466], ⟨areaIndex (1, 4, 6), true, ((mkRat (18279) 100000))⟩⟩,
    ⟨.relation (.anchorQuad false), [481], ⟨areaIndex (1, 2, 3), false, ((mkRat (20479) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 7, true⟩, [500, 24, 18, 16, 493, 495, 30], ⟨areaIndex (4, 6, 7), true, ((mkRat (102307) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [47, 27, 499, 16, 478, 25, 30], ⟨areaIndex (3, 6, 7), true, ((mkRat (262051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 0, 2, false⟩, [48, 487, 489, 16, 157, 6], ⟨areaIndex (0, 2, 6), true, ((mkRat (13463) 125000))⟩⟩]⟩,
   ⟨[⟨.endpoint 6 (0, 2, 7) true, [((mkRat (-347) 500), []), (1, [1, 9])]⟩,
    ⟨.endpoint 491 (0, 1, 3) false, [((mkRat (710403) 1000000), []), (-1, [0])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 480 (2, 3, 4) true, [((mkRat (73401) 100000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 14 (1, 2, 3) true, [((mkRat (-279) 1000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 30 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 481 (1, 3, 4) true, [((mkRat (20479) 40000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 493 (1, 4, 7) false, [((mkRat (-401021) 1000000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 484 (3, 4, 6) true, [((mkRat (385447) 500000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 503 (0, 2, 6) true, [((mkRat (-13463) 125000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 502 (3, 6, 7) false, [((mkRat (-262051) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 501 (4, 6, 7) true, [((mkRat (-102307) 200000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 490 (4, 7, 8) false, [((mkRat (-10099) 62500), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 497 (3, 4, 8) false, [((mkRat (-347883) 250000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 498 (3, 7, 9) true, [((mkRat (-97883) 250000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 32 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 36 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 37 (7, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [8, 11]), (1, [8, 13]), (1, [9, 10]), (-1, [9, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 477 (0, 6, 7) true, [((mkRat (-107593) 1000000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 12 (0, 6, 8) true, [((mkRat (-93) 1000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 18 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 22 (1, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [0, 8]), (1, [0, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 29 (2, 7, 8) true, [((mkRat (-93) 1000), []), (1, [1, 9]), (-1, [1, 11]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 492 (0, 4, 6) false, [((mkRat (-108473) 500000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 496 (2, 7, 9) true, [((mkRat (-208811) 500000), []), (1, [1, 9]), (-1, [1, 13]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 487 (2, 6, 7) false, [((mkRat (-61229) 250000), []), (-1, [1, 7]), (1, [1, 9]), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 488 (2, 6, 8) false, [((mkRat (-167301) 1000000), []), (-1, [1, 7]), (1, [1, 11]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 16 (1, 2, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 1]), (1, [0, 6]), (1, [1, 7])]⟩,
    ⟨.endpoint 13 (0, 7, 8) false, [((mkRat (-93) 1000), []), (-1, [8, 11]), (1, [9, 10])]⟩],
    [⟨0, 1, true, ((mkRat (347) 500))⟩,
    ⟨1, 0, false, ((mkRat (710403) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (130911) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (113973) 125000))⟩,
    ⟨4, 1, false, ((mkRat (17873) 20000))⟩,
    ⟨5, 2, false, ((mkRat (201463) 1000000))⟩,
    ⟨5, 8, true, ((mkRat (903253) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (224993) 250000))⟩,
    ⟨6, 0, false, ((mkRat (158247) 250000))⟩,
    ⟨7, 0, false, ((mkRat (553641) 1000000))⟩,
    ⟨8, 6, false, ((mkRat (80851) 100000))⟩,
    ⟨9, 7, true, ((mkRat (120521) 1000000))⟩,
    ⟨10, 6, false, ((mkRat (44273) 62500))⟩,
    ⟨11, 7, false, ((mkRat (411413) 1000000))⟩,
    ⟨12, 11, false, ((mkRat (814077) 1000000))⟩,
    ⟨13, 10, true, ((mkRat (149293) 200000))⟩,
    ⟨13, 11, true, ((mkRat (658949) 1000000))⟩,
    ⟨14, 12, false, ((mkRat (56427) 100000))⟩,
    ⟨15, 12, true, ((mkRat (203683) 500000))⟩,
    ⟨15, 13, true, ((mkRat (658951) 1000000))⟩,
    ⟨16, 13, false, ((mkRat (811389) 1000000))⟩,
    ⟨17, 11, false, ((mkRat (162027) 200000))⟩,
    ⟨18, 6, true, ((mkRat (216453) 1000000))⟩,
    ⟨19, 6, true, ((mkRat (56461) 250000))⟩,
    ⟨20, 7, false, ((mkRat (23819) 62500))⟩,
    ⟨21, 13, true, ((mkRat (701713) 1000000))⟩,
    ⟨22, 10, false, ((mkRat (110851) 125000))⟩,
    ⟨23, 6, true, ((mkRat (232723) 1000000))⟩,
    ⟨24, 12, false, ((mkRat (7029) 12500))⟩,
    ⟨25, 6, false, ((mkRat (137853) 200000))⟩,
    ⟨26, 6, false, ((mkRat (686123) 1000000))⟩,
    ⟨27, 2, true, ((mkRat (104067) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (83989) 500000))⟩,
    ⟨3, 1, false, ((mkRat (175363) 200000))⟩,
    ⟨4, 0, true, ((mkRat (454851) 1000000))⟩,
    ⟨4, 1, false, ((mkRat (194959) 250000))⟩,
    ⟨4, 2, true, ((mkRat (9869) 62500))⟩,
    ⟨5, 2, false, ((mkRat (2592) 15625))⟩,
    ⟨5, 3, false, ((mkRat (87933) 500000))⟩,
    ⟨5, 8, true, ((mkRat (62007) 62500))⟩,
    ⟨5, 9, true, ((mkRat (62001) 62500))⟩,
    ⟨7, 0, false, ((mkRat (519629) 1000000))⟩,
    ⟨28, 6, true, ((mkRat (316983) 1000000))⟩,
    ⟨28, 7, true, ((mkRat (4349) 31250))⟩,
    ⟨12, 11, false, ((mkRat (402897) 500000))⟩,
    ⟨13, 10, true, ((mkRat (82481) 100000))⟩,
    ⟨13, 11, true, ((mkRat (148609) 200000))⟩,
    ⟨14, 12, false, ((mkRat (535051) 1000000))⟩,
    ⟨15, 12, true, ((mkRat (464771) 1000000))⟩,
    ⟨15, 13, true, ((mkRat (370129) 500000))⟩,
    ⟨16, 13, false, ((mkRat (790439) 1000000))⟩,
    ⟨17, 11, false, ((mkRat (195481) 250000))⟩,
    ⟨29, 10, true, ((mkRat (830183) 1000000))⟩,
    ⟨20, 7, false, ((mkRat (629) 2000))⟩],
    [((mkRat (454851) 1000000), (mkRat (519629) 1000000)), ((mkRat (347) 500), (mkRat (194959) 250000)), ((mkRat (9869) 62500), (mkRat (2592) 15625)), ((mkRat (83989) 500000), (mkRat (87933) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (316983) 1000000), (mkRat (686123) 1000000)), ((mkRat (4349) 31250), (mkRat (629) 2000)), ((mkRat (62007) 62500), 1), ((mkRat (62001) 62500), 1), ((mkRat (830183) 1000000), (mkRat (110851) 125000)), ((mkRat (148609) 200000), (mkRat (195481) 250000)), ((mkRat (464771) 1000000), (mkRat (535051) 1000000)), ((mkRat (370129) 500000), (mkRat (790439) 1000000))]⟩⟩

def mmmm_node_rpppmmpppEnd : CoordinateLeaf := ⟨mmmm_node_rpppmmpppStage0, 21⟩

def mmmm_node_rpppmmpppStage0Input : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205047) 1000000), (mkRat (834421) 1000000)), ((mkRat (1778) 15625), (mkRat (582673) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (825791) 1000000)), ((mkRat (191877) 500000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821177) 1000000))]

def mmmm_node_rpppmmpppStage0Facts0 : List SFact := (Bracket.fact (2, 7, 8) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))))))))

def mmmm_node_rpppmmpppStage0SignData1 : List SignStep := (mmmm_node_rpppmmpppStage0.signs.drop 0).take 8
def mmmm_node_rpppmmpppStage0Facts1 : List SFact := mmmm_node_rpppmmpppStage0SignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmpppStage0Facts0
theorem mmmm_node_rpppmmpppStage0Signs1_checked :
    replaySigns .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts0 mmmm_node_rpppmmpppStage0SignData1 = some mmmm_node_rpppmmpppStage0Facts1 := by
  decide +kernel

def mmmm_node_rpppmmpppStage0SignData2 : List SignStep := (mmmm_node_rpppmmpppStage0.signs.drop 8).take 8
def mmmm_node_rpppmmpppStage0Facts2 : List SFact := mmmm_node_rpppmmpppStage0SignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmpppStage0Facts1
theorem mmmm_node_rpppmmpppStage0Signs2_checked :
    replaySigns .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts1 mmmm_node_rpppmmpppStage0SignData2 = some mmmm_node_rpppmmpppStage0Facts2 := by
  decide +kernel

def mmmm_node_rpppmmpppStage0SignData3 : List SignStep := (mmmm_node_rpppmmpppStage0.signs.drop 16).take 8
def mmmm_node_rpppmmpppStage0Facts3 : List SFact := mmmm_node_rpppmmpppStage0SignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmpppStage0Facts2
theorem mmmm_node_rpppmmpppStage0Signs3_checked :
    replaySigns .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts2 mmmm_node_rpppmmpppStage0SignData3 = some mmmm_node_rpppmmpppStage0Facts3 := by
  decide +kernel

def mmmm_node_rpppmmpppStage0SignData4 : List SignStep := (mmmm_node_rpppmmpppStage0.signs.drop 24).take 6
def mmmm_node_rpppmmpppStage0Facts4 : List SFact := mmmm_node_rpppmmpppStage0SignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmpppStage0Facts3
theorem mmmm_node_rpppmmpppStage0Signs4_checked :
    replaySigns .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts3 mmmm_node_rpppmmpppStage0SignData4 = some mmmm_node_rpppmmpppStage0Facts4 := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Signs_checked :
    replaySigns .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts0 mmmm_node_rpppmmpppStage0.signs = some mmmm_node_rpppmmpppStage0Facts4 := by
  change replaySigns .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts0 (mmmm_node_rpppmmpppStage0SignData1 ++ (mmmm_node_rpppmmpppStage0SignData2 ++ (mmmm_node_rpppmmpppStage0SignData3 ++ (mmmm_node_rpppmmpppStage0SignData4)))) = some mmmm_node_rpppmmpppStage0Facts4
  simp only [replaySigns_append, mmmm_node_rpppmmpppStage0Signs1_checked, mmmm_node_rpppmmpppStage0Signs2_checked, mmmm_node_rpppmmpppStage0Signs3_checked, mmmm_node_rpppmmpppStage0Signs4_checked, Option.bind_some]

theorem mmmm_node_rpppmmpppStage0Seeds0_checked :
    (listSlice mmmm_node_rpppmmpppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Seeds1_checked :
    (listSlice mmmm_node_rpppmmpppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Seeds2_checked :
    (listSlice mmmm_node_rpppmmpppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Seeds3_checked :
    (listSlice mmmm_node_rpppmmpppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Seeds4_checked :
    (listSlice mmmm_node_rpppmmpppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Seeds5_checked :
    (listSlice mmmm_node_rpppmmpppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Seeds6_checked :
    (listSlice mmmm_node_rpppmmpppStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Seeds_checked : mmmm_node_rpppmmpppStage0.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmpppStage0Seeds0_checked, mmmm_node_rpppmmpppStage0Seeds1_checked, mmmm_node_rpppmmpppStage0Seeds2_checked, mmmm_node_rpppmmpppStage0Seeds3_checked, mmmm_node_rpppmmpppStage0Seeds4_checked, mmmm_node_rpppmmpppStage0Seeds5_checked, mmmm_node_rpppmmpppStage0Seeds6_checked]

def mmmm_node_rpppmmpppStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (166876335021) 1000000000000))⟩,
    ⟨13, true, ((mkRat (408507) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (14277728157) 40000000000))⟩,
    ⟨19, true, ((mkRat (78383097639) 500000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨27, true, ((mkRat (347) 500))⟩,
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
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (1118256607) 2000000000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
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
    ⟨24, false, ((mkRat (916799) 1000000))⟩,
    ⟨27, false, ((mkRat (916799) 1000000))⟩,
    ⟨34, false, ((mkRat (197942228729) 200000000000))⟩,
    ⟨37, false, ((mkRat (7290949063) 8000000000))⟩,
    ⟨39, false, ((mkRat (78225091301) 100000000000))⟩,
    ⟨47, false, ((mkRat (36454815217) 40000000000))⟩,
    ⟨48, false, ((mkRat (420883652239) 500000000000))⟩,
    ⟨124, false, ((mkRat (635280077513) 1000000000000))⟩,
    ⟨127, false, ((mkRat (155168387) 156250000))⟩,
    ⟨134, false, ((mkRat (10334381209) 15625000000))⟩,
    ⟨137, false, ((mkRat (179713) 200000))⟩,
    ⟨147, false, ((mkRat (136074867739) 250000000000))⟩,
    ⟨148, false, ((mkRat (516975235481) 1000000000000))⟩,
    ⟨247, false, ((mkRat (898567) 1000000))⟩,
    ⟨347, false, ((mkRat (161484171271) 200000000000))⟩,
    ⟨348, false, ((mkRat (139471128653) 250000000000))⟩,
    ⟨28, false, ((mkRat (730799) 1000000))⟩,
    ⟨38, false, ((mkRat (725369) 1000000))⟩,
    ⟨24, true, ((mkRat (256653) 500000))⟩,
    ⟨46, true, ((mkRat (35143) 200000))⟩,
    ⟨134, true, ((mkRat (235467) 1000000))⟩,
    ⟨26, true, ((mkRat (99573) 1000000))⟩,
    ⟨234, true, ((mkRat (119927) 500000))⟩,
    ⟨134, true, ((mkRat (90271) 250000))⟩,
    ⟨48, true, ((mkRat (439199) 1000000))⟩,
    ⟨49, true, ((mkRat (57819) 250000))⟩,
    ⟨479, true, ((mkRat (19387) 200000))⟩,
    ⟨149, true, ((mkRat (53351) 500000))⟩,
    ⟨249, true, ((mkRat (108731) 1000000))⟩,
    ⟨178, true, ((mkRat (106607) 1000000))⟩,
    ⟨137, true, ((mkRat (7061) 12500))⟩,
    ⟨248, true, ((mkRat (18929) 62500))⟩,
    ⟨289, true, ((mkRat (95811) 500000))⟩,
    ⟨389, true, ((mkRat (162401) 1000000))⟩,
    ⟨139, true, ((mkRat (297383) 1000000))⟩,
    ⟨267, true, ((mkRat (108121) 500000))⟩,
    ⟨28, true, ((mkRat (188323) 500000))⟩,
    ⟨479, true, ((mkRat (26317) 200000))⟩,
    ⟨249, true, ((mkRat (123727) 1000000))⟩,
    ⟨478, true, ((mkRat (75639) 500000))⟩,
    ⟨79, true, ((mkRat (10153) 40000))⟩,
    ⟨89, true, ((mkRat (106799) 500000))⟩,
    ⟨47, true, ((mkRat (365401) 500000))⟩,
    ⟨37, true, ((mkRat (1827) 2500))⟩,
    ⟨38, true, ((mkRat (96351) 250000))⟩,
    ⟨49, true, ((mkRat (6473) 25000))⟩,
    ⟨48, true, ((mkRat (282759) 500000))⟩,
    ⟨148, true, ((mkRat (146351) 500000))⟩,
    ⟨248, false, ((mkRat (654289) 1000000))⟩,
    ⟨248, true, ((mkRat (408349) 1000000))⟩,
    ⟨348, true, ((mkRat (348401) 1000000))⟩,
    ⟨379, true, ((mkRat (348401) 1000000))⟩,
    ⟨368, true, ((mkRat (94) 625))⟩,
    ⟨38, false, ((mkRat (717037) 1000000))⟩,
    ⟨348, false, ((mkRat (523099) 1000000))⟩,
    ⟨189, true, ((mkRat (120363) 1000000))⟩,
    ⟨146, true, ((mkRat (19209) 125000))⟩,
    ⟨169, true, ((mkRat (75479) 500000))⟩,
    ⟨468, false, ((mkRat (107681) 200000))⟩,
    ⟨48, false, ((mkRat (409723) 500000))⟩,
    ⟨18, true, ((mkRat (66501) 250000))⟩,
    ⟨269, true, ((mkRat (21439) 200000))⟩,
    ⟨19, true, ((mkRat (3597) 20000))⟩,
    ⟨39, false, ((mkRat (191319) 250000))⟩,
    ⟨49, true, ((mkRat (269113) 1000000))⟩,
    ⟨149, true, ((mkRat (58117) 500000))⟩,
    ⟨479, true, ((mkRat (150279) 1000000))⟩,
    ⟨137, true, ((mkRat (3589) 6250))⟩,
    ⟨48, true, ((mkRat (575711) 1000000))⟩,
    ⟨129, true, ((mkRat (351153) 1000000))⟩,
    ⟨147, true, ((mkRat (359513) 1000000))⟩,
    ⟨148, true, ((mkRat (329597) 1000000))⟩,
    ⟨17, true, ((mkRat (46289) 125000))⟩,
    ⟨234, true, ((mkRat (50571) 200000))⟩,
    ⟨134, true, ((mkRat (27803) 62500))⟩,
    ⟨49, true, ((mkRat (10837) 40000))⟩,
    ⟨149, true, ((mkRat (27537) 200000))⟩,
    ⟨249, true, ((mkRat (126997) 1000000))⟩,
    ⟨178, true, ((mkRat (107963) 1000000))⟩,
    ⟨389, true, ((mkRat (22637) 125000))⟩,
    ⟨289, true, ((mkRat (213539) 1000000))⟩,
    ⟨139, true, ((mkRat (172057) 500000))⟩,
    ⟨267, true, ((mkRat (228879) 1000000))⟩,
    ⟨28, true, ((mkRat (109449) 250000))⟩,
    ⟨249, true, ((mkRat (66369) 500000))⟩,
    ⟨178, true, ((mkRat (56659) 500000))⟩,
    ⟨478, true, ((mkRat (39863) 250000))⟩,
    ⟨79, true, ((mkRat (27513) 100000))⟩,
    ⟨89, true, ((mkRat (127727) 500000))⟩,
    ⟨24, true, ((mkRat (105247) 200000))⟩,
    ⟨38, true, ((mkRat (238563) 500000))⟩,
    ⟨49, true, ((mkRat (55179) 200000))⟩,
    ⟨48, true, ((mkRat (624349) 1000000))⟩,
    ⟨148, true, ((mkRat (43881) 125000))⟩,
    ⟨248, false, ((mkRat (129223) 200000))⟩,
    ⟨248, true, ((mkRat (439277) 1000000))⟩,
    ⟨348, true, ((mkRat (45887) 125000))⟩,
    ⟨379, true, ((mkRat (45887) 125000))⟩,
    ⟨368, true, ((mkRat (173893) 1000000))⟩,
    ⟨123, false, ((mkRat (34697) 62500))⟩,
    ⟨189, true, ((mkRat (127997) 1000000))⟩,
    ⟨348, false, ((mkRat (26089) 50000))⟩,
    ⟨146, true, ((mkRat (172103) 1000000))⟩,
    ⟨169, true, ((mkRat (84301) 500000))⟩,
    ⟨468, false, ((mkRat (33289) 62500))⟩,
    ⟨48, false, ((mkRat (819259) 1000000))⟩,
    ⟨19, true, ((mkRat (11479) 62500))⟩,
    ⟨269, true, ((mkRat (2173) 20000))⟩,
    ⟨39, false, ((mkRat (764709) 1000000))⟩,
    ⟨49, true, ((mkRat (280279) 1000000))⟩,
    ⟨149, true, ((mkRat (141857) 1000000))⟩,
    ⟨479, true, ((mkRat (30423) 200000))⟩,
    ⟨48, true, ((mkRat (628733) 1000000))⟩,
    ⟨124, true, ((mkRat (358103) 1000000))⟩,
    ⟨129, true, ((mkRat (92563) 250000))⟩,
    ⟨147, true, ((mkRat (96743) 250000))⟩,
    ⟨148, true, ((mkRat (181427) 500000))⟩,
    ⟨12, true, ((mkRat (173189) 1000000))⟩,
    ⟨18, true, ((mkRat (60869) 200000))⟩,
    ⟨16, true, ((mkRat (48723) 500000))⟩,
    ⟨137, true, ((mkRat (24597) 40000))⟩,
    ⟨234, true, ((mkRat (65381) 250000))⟩,
    ⟨134, true, ((mkRat (59177) 125000))⟩,
    ⟨49, true, ((mkRat (281061) 1000000))⟩,
    ⟨149, true, ((mkRat (149053) 1000000))⟩,
    ⟨389, true, ((mkRat (38977) 200000))⟩,
    ⟨289, true, ((mkRat (55317) 250000))⟩,
    ⟨139, true, ((mkRat (178067) 500000))⟩,
    ⟨267, true, ((mkRat (238461) 1000000))⟩,
    ⟨28, true, ((mkRat (454863) 1000000))⟩,
    ⟨249, true, ((mkRat (26897) 200000))⟩,
    ⟨178, true, ((mkRat (59519) 500000))⟩,
    ⟨478, true, ((mkRat (160803) 1000000))⟩,
    ⟨79, true, ((mkRat (69723) 250000))⟩,
    ⟨89, true, ((mkRat (268337) 1000000))⟩,
    ⟨13, false, ((mkRat (181253) 250000))⟩,
    ⟨38, true, ((mkRat (62001) 125000))⟩,
    ⟨48, true, ((mkRat (321199) 500000))⟩,
    ⟨148, true, ((mkRat (7401) 20000))⟩,
    ⟨248, false, ((mkRat (161191) 250000))⟩,
    ⟨248, true, ((mkRat (448753) 1000000))⟩,
    ⟨348, true, ((mkRat (76177) 200000))⟩,
    ⟨379, true, ((mkRat (76177) 200000))⟩,
    ⟨368, true, ((mkRat (182577) 1000000))⟩,
    ⟨123, false, ((mkRat (65823) 125000))⟩,
    ⟨468, true, ((mkRat (406441) 1000000))⟩,
    ⟨189, true, ((mkRat (130321) 1000000))⟩,
    ⟨348, false, ((mkRat (520901) 1000000))⟩,
    ⟨146, true, ((mkRat (178273) 1000000))⟩,
    ⟨169, true, ((mkRat (173191) 1000000))⟩,
    ⟨16, true, ((mkRat (102733) 1000000))⟩,
    ⟨468, false, ((mkRat (531669) 1000000))⟩,
    ⟨48, false, ((mkRat (819201) 1000000))⟩,
    ⟨128, true, ((mkRat (483879) 1000000))⟩,
    ⟨268, true, ((mkRat (80809) 500000))⟩,
    ⟨269, true, ((mkRat (54877) 500000))⟩,
    ⟨19, true, ((mkRat (93531) 500000))⟩,
    ⟨39, false, ((mkRat (764329) 1000000))⟩,
    ⟨49, true, ((mkRat (11359) 40000))⟩,
    ⟨149, true, ((mkRat (150589) 1000000))⟩,
    ⟨479, true, ((mkRat (152613) 1000000))⟩,
    ⟨48, true, ((mkRat (10083) 15625))⟩,
    ⟨124, true, ((mkRat (364273) 1000000))⟩,
    ⟨127, true, ((mkRat (695917) 1000000))⟩,
    ⟨129, true, ((mkRat (75189) 200000))⟩,
    ⟨147, true, ((mkRat (198101) 500000))⟩,
    ⟨148, true, ((mkRat (37391) 100000))⟩,
    ⟨18, true, ((mkRat (312963) 1000000))⟩,
    ⟨137, true, ((mkRat (31801) 50000))⟩,
    ⟨234, true, ((mkRat (264481) 1000000))⟩,
    ⟨134, true, ((mkRat (483019) 1000000))⟩,
    ⟨49, true, ((mkRat (56899) 200000))⟩,
    ⟨149, true, ((mkRat (152993) 1000000))⟩,
    ⟨389, true, ((mkRat (10031) 50000))⟩,
    ⟨289, true, ((mkRat (7031) 31250))⟩,
    ⟨139, true, ((mkRat (361881) 1000000))⟩,
    ⟨267, true, ((mkRat (9709) 40000))⟩,
    ⟨28, true, ((mkRat (29191) 62500))⟩,
    ⟨249, true, ((mkRat (67623) 500000))⟩,
    ⟨168, true, ((mkRat (230303) 1000000))⟩,
    ⟨178, true, ((mkRat (60249) 500000))⟩,
    ⟨478, true, ((mkRat (1613) 10000))⟩,
    ⟨79, true, ((mkRat (281139) 1000000))⟩,
    ⟨89, true, ((mkRat (10899) 40000))⟩,
    ⟨13, false, ((mkRat (715409) 1000000))⟩,
    ⟨38, true, ((mkRat (101971) 200000))⟩,
    ⟨48, true, ((mkRat (64997) 100000))⟩,
    ⟨128, true, ((mkRat (484921) 1000000))⟩,
    ⟨127, true, ((mkRat (698419) 1000000))⟩,
    ⟨148, true, ((mkRat (188157) 500000))⟩,
    ⟨248, false, ((mkRat (644267) 1000000))⟩,
    ⟨248, true, ((mkRat (226619) 500000))⟩,
    ⟨348, true, ((mkRat (19331) 50000))⟩,
    ⟨379, true, ((mkRat (19331) 50000))⟩,
    ⟨146, true, ((mkRat (180737) 1000000))⟩,
    ⟨368, true, ((mkRat (185687) 1000000))⟩,
    ⟨468, true, ((mkRat (51671) 125000))⟩,
    ⟨189, true, ((mkRat (131243) 1000000))⟩,
    ⟨348, false, ((mkRat (520601) 1000000))⟩,
    ⟨169, true, ((mkRat (175611) 1000000))⟩,
    ⟨468, false, ((mkRat (531317) 1000000))⟩,
    ⟨48, false, ((mkRat (409587) 500000))⟩,
    ⟨128, true, ((mkRat (489653) 1000000))⟩,
    ⟨269, true, ((mkRat (22049) 200000))⟩,
    ⟨19, true, ((mkRat (11791) 62500))⟩,
    ⟨39, false, ((mkRat (3821) 5000))⟩,
    ⟨49, true, ((mkRat (285491) 1000000))⟩,
    ⟨149, true, ((mkRat (15351) 100000))⟩,
    ⟨479, true, ((mkRat (15279) 100000))⟩,
    ⟨48, true, ((mkRat (325483) 500000))⟩,
    ⟨124, true, ((mkRat (366737) 1000000))⟩,
    ⟨127, true, ((mkRat (703151) 1000000))⟩,
    ⟨129, true, ((mkRat (47357) 125000))⟩,
    ⟨147, true, ((mkRat (3993) 10000))⟩,
    ⟨148, true, ((mkRat (377753) 1000000))⟩,
    ⟨18, true, ((mkRat (158299) 500000))⟩,
    ⟨137, true, ((mkRat (643111) 1000000))⟩,
    ⟨138, true, ((mkRat (51051) 125000))⟩,
    ⟨234, true, ((mkRat (10619) 40000))⟩,
    ⟨134, true, ((mkRat (243121) 500000))⟩,
    ⟨49, true, ((mkRat (285669) 1000000))⟩,
    ⟨149, true, ((mkRat (154343) 1000000))⟩,
    ⟨389, true, ((mkRat (3177) 15625))⟩,
    ⟨289, true, ((mkRat (227523) 1000000))⟩,
    ⟨139, true, ((mkRat (182089) 500000))⟩,
    ⟨267, true, ((mkRat (122079) 500000))⟩,
    ⟨268, true, ((mkRat (32981) 200000))⟩,
    ⟨28, true, ((mkRat (4721) 10000))⟩,
    ⟨249, true, ((mkRat (136189) 1000000))⟩,
    ⟨168, true, ((mkRat (116879) 500000))⟩,
    ⟨178, true, ((mkRat (60503) 500000))⟩,
    ⟨478, true, ((mkRat (161471) 1000000))⟩,
    ⟨79, true, ((mkRat (56411) 200000))⟩,
    ⟨89, true, ((mkRat (137089) 500000))⟩,
    ⟨38, true, ((mkRat (515617) 1000000))⟩,
    ⟨48, true, ((mkRat (652847) 1000000))⟩,
    ⟨128, true, ((mkRat (491663) 1000000))⟩,
    ⟨127, true, ((mkRat (705669) 1000000))⟩,
    ⟨148, true, ((mkRat (189293) 500000))⟩,
    ⟨248, false, ((mkRat (10064) 15625))⟩,
    ⟨248, true, ((mkRat (57089) 125000))⟩,
    ⟨348, true, ((mkRat (24333) 62500))⟩,
    ⟨379, true, ((mkRat (24333) 62500))⟩,
    ⟨146, true, ((mkRat (181959) 1000000))⟩,
    ⟨368, true, ((mkRat (93561) 500000))⟩,
    ⟨189, true, ((mkRat (1317) 10000))⟩,
    ⟨348, false, ((mkRat (1041) 2000))⟩,
    ⟨169, true, ((mkRat (44179) 250000))⟩,
    ⟨468, false, ((mkRat (132799) 250000))⟩,
    ⟨48, false, ((mkRat (819153) 1000000))⟩,
    ⟨128, true, ((mkRat (12371) 25000))⟩,
    ⟨269, true, ((mkRat (11041) 100000))⟩,
    ⟨19, true, ((mkRat (47331) 250000))⟩,
    ⟨39, false, ((mkRat (191039) 250000))⟩,
    ⟨49, true, ((mkRat (14303) 50000))⟩,
    ⟨149, true, ((mkRat (77261) 500000))⟩,
    ⟨479, true, ((mkRat (3057) 20000))⟩,
    ⟨48, true, ((mkRat (326619) 500000))⟩,
    ⟨124, true, ((mkRat (367959) 1000000))⟩,
    ⟨127, true, ((mkRat (354423) 500000))⟩,
    ⟨129, true, ((mkRat (190063) 500000))⟩,
    ⟨147, true, ((mkRat (100093) 250000))⟩,
    ⟨148, true, ((mkRat (189611) 500000))⟩,
    ⟨18, true, ((mkRat (318077) 1000000))⟩,
    ⟨137, true, ((mkRat (64549) 100000))⟩,
    ⟨234, true, ((mkRat (16613) 62500))⟩,
    ⟨134, true, ((mkRat (487357) 1000000))⟩,
    ⟨49, true, ((mkRat (28613) 100000))⟩,
    ⟨149, true, ((mkRat (30967) 200000))⟩,
    ⟨389, true, ((mkRat (102277) 500000))⟩,
    ⟨289, true, ((mkRat (114713) 500000))⟩,
    ⟨139, true, ((mkRat (365081) 1000000))⟩,
    ⟨267, true, ((mkRat (244643) 1000000))⟩,
    ⟨28, true, ((mkRat (94893) 200000))⟩,
    ⟨249, true, ((mkRat (8553) 62500))⟩,
    ⟨178, true, ((mkRat (60591) 500000))⟩,
    ⟨478, true, ((mkRat (2524) 15625))⟩,
    ⟨79, true, ((mkRat (35309) 125000))⟩,
    ⟨89, true, ((mkRat (55001) 200000))⟩,
    ⟨38, true, ((mkRat (259173) 500000))⟩,
    ⟨48, true, ((mkRat (130827) 200000))⟩,
    ⟨127, true, ((mkRat (354511) 500000))⟩,
    ⟨148, true, ((mkRat (75907) 200000))⟩,
    ⟨248, false, ((mkRat (644031) 1000000))⟩,
    ⟨248, true, ((mkRat (229637) 500000))⟩,
    ⟨348, true, ((mkRat (195277) 500000))⟩,
    ⟨379, true, ((mkRat (195277) 500000))⟩,
    ⟨146, true, ((mkRat (9123) 50000))⟩,
    ⟨368, true, ((mkRat (187757) 1000000))⟩,
    ⟨189, true, ((mkRat (131897) 1000000))⟩,
    ⟨348, false, ((mkRat (260233) 500000))⟩,
    ⟨169, true, ((mkRat (88589) 500000))⟩,
    ⟨468, false, ((mkRat (10623) 20000))⟩,
    ⟨48, false, ((mkRat (409569) 500000))⟩,
    ⟨128, true, ((mkRat (1989) 4000))⟩,
    ⟨269, true, ((mkRat (55233) 500000))⟩,
    ⟨19, true, ((mkRat (94797) 500000))⟩,
    ⟨39, false, ((mkRat (764141) 1000000))⟩,
    ⟨49, true, ((mkRat (286309) 1000000))⟩,
    ⟨149, true, ((mkRat (154901) 1000000))⟩,
    ⟨479, true, ((mkRat (19109) 125000))⟩,
    ⟨48, true, ((mkRat (327157) 500000))⟩,
    ⟨124, true, ((mkRat (18423) 50000))⟩,
    ⟨127, true, ((mkRat (88929) 125000))⟩,
    ⟨129, true, ((mkRat (95161) 250000))⟩,
    ⟨147, true, ((mkRat (400773) 1000000))⟩,
    ⟨148, true, ((mkRat (189899) 500000))⟩,
    ⟨18, true, ((mkRat (318777) 1000000))⟩,
    ⟨137, true, ((mkRat (323157) 500000))⟩,
    ⟨234, true, ((mkRat (66481) 250000))⟩,
    ⟨134, true, ((mkRat (243887) 500000))⟩,
    ⟨49, true, ((mkRat (286341) 1000000))⟩,
    ⟨149, true, ((mkRat (77511) 500000))⟩,
    ⟨389, true, ((mkRat (205113) 1000000))⟩,
    ⟨289, true, ((mkRat (7203) 31250))⟩,
    ⟨139, true, ((mkRat (91359) 250000))⟩,
    ⟨267, true, ((mkRat (48963) 200000))⟩,
    ⟨28, true, ((mkRat (475533) 1000000))⟩,
    ⟨249, true, ((mkRat (68571) 500000))⟩,
    ⟨178, true, ((mkRat (3789) 31250))⟩,
    ⟨478, true, ((mkRat (32313) 200000))⟩,
    ⟨79, true, ((mkRat (141329) 500000))⟩,
    ⟨89, true, ((mkRat (137683) 500000))⟩,
    ⟨38, true, ((mkRat (519587) 1000000))⟩,
    ⟨48, true, ((mkRat (654707) 1000000))⟩,
    ⟨127, true, ((mkRat (355749) 500000))⟩,
    ⟨148, true, ((mkRat (379919) 1000000))⟩,
    ⟨248, false, ((mkRat (322001) 500000))⟩,
    ⟨248, true, ((mkRat (230319) 500000))⟩,
    ⟨348, true, ((mkRat (391113) 1000000))⟩,
    ⟨379, true, ((mkRat (391113) 1000000))⟩,
    ⟨146, true, ((mkRat (182661) 1000000))⟩,
    ⟨368, true, ((mkRat (188043) 1000000))⟩,
    ⟨189, true, ((mkRat (131977) 1000000))⟩,
    ⟨348, false, ((mkRat (260227) 500000))⟩,
    ⟨169, true, ((mkRat (88683) 500000))⟩,
    ⟨468, false, ((mkRat (53113) 100000))⟩,
    ⟨128, true, ((mkRat (99761) 200000))⟩,
    ⟨269, true, ((mkRat (55243) 500000))⟩,
    ⟨19, true, ((mkRat (94861) 500000))⟩,
    ⟨39, false, ((mkRat (95517) 125000))⟩,
    ⟨49, true, ((mkRat (143209) 500000))⟩,
    ⟨149, true, ((mkRat (19381) 125000))⟩,
    ⟨479, true, ((mkRat (152881) 1000000))⟩,
    ⟨48, true, ((mkRat (10231) 15625))⟩,
    ⟨124, true, ((mkRat (368661) 1000000))⟩,
    ⟨127, true, ((mkRat (713053) 1000000))⟩,
    ⟨129, true, ((mkRat (95213) 250000))⟩,
    ⟨147, true, ((mkRat (400929) 1000000))⟩,
    ⟨148, true, ((mkRat (15201) 40000))⟩,
    ⟨18, true, ((mkRat (19943) 62500))⟩,
    ⟨137, true, ((mkRat (323311) 500000))⟩,
    ⟨234, true, ((mkRat (265967) 1000000))⟩,
    ⟨134, true, ((mkRat (487937) 1000000))⟩,
    ⟨49, true, ((mkRat (8951) 31250))⟩,
    ⟨149, true, ((mkRat (19387) 125000))⟩,
    ⟨389, true, ((mkRat (102683) 500000))⟩,
    ⟨289, true, ((mkRat (14443) 62500))⟩,
    ⟨139, true, ((mkRat (365593) 1000000))⟩,
    ⟨267, true, ((mkRat (3061) 12500))⟩,
    ⟨28, true, ((mkRat (238009) 500000))⟩,
    ⟨249, true, ((mkRat (3433) 25000))⟩,
    ⟨178, true, ((mkRat (4851) 40000))⟩,
    ⟨478, true, ((mkRat (161577) 1000000))⟩,
    ⟨79, true, ((mkRat (282743) 1000000))⟩,
    ⟨89, true, ((mkRat (68879) 250000))⟩,
    ⟨48, true, ((mkRat (163737) 250000))⟩,
    ⟨127, true, ((mkRat (17827) 25000))⟩,
    ⟨148, true, ((mkRat (380073) 1000000))⟩,
    ⟨248, false, ((mkRat (64399) 100000))⟩,
    ⟨248, true, ((mkRat (14419) 31250))⟩,
    ⟨348, true, ((mkRat (195683) 500000))⟩,
    ⟨379, true, ((mkRat (195683) 500000))⟩,
    ⟨146, true, ((mkRat (182743) 1000000))⟩,
    ⟨368, true, ((mkRat (188173) 1000000))⟩,
    ⟨123, false, ((mkRat (512063) 1000000))⟩,
    ⟨189, true, ((mkRat (132011) 1000000))⟩,
    ⟨348, false, ((mkRat (10409) 20000))⟩,
    ⟨169, true, ((mkRat (177451) 1000000))⟩,
    ⟨16, true, ((mkRat (52823) 500000))⟩,
    ⟨468, false, ((mkRat (531121) 1000000))⟩,
    ⟨48, false, ((mkRat (6553) 8000))⟩,
    ⟨128, true, ((mkRat (49973) 100000))⟩,
    ⟨269, true, ((mkRat (110493) 1000000))⟩,
    ⟨19, true, ((mkRat (94889) 500000))⟩,
    ⟨39, false, ((mkRat (382067) 500000))⟩,
    ⟨49, true, ((mkRat (286463) 1000000))⟩,
    ⟨149, true, ((mkRat (77553) 500000))⟩,
    ⟨479, true, ((mkRat (38221) 250000))⟩,
    ⟨48, true, ((mkRat (654979) 1000000))⟩,
    ⟨124, true, ((mkRat (368743) 1000000))⟩,
    ⟨127, true, ((mkRat (142801) 200000))⟩,
    ⟨129, true, ((mkRat (23809) 62500))⟩,
    ⟨147, true, ((mkRat (40099) 100000))⟩,
    ⟨148, true, ((mkRat (380117) 1000000))⟩,
    ⟨137, true, ((mkRat (323371) 500000))⟩,
    ⟨234, true, ((mkRat (4156) 15625))⟩,
    ⟨134, true, ((mkRat (61) 125))⟩,
    ⟨49, true, ((mkRat (286469) 1000000))⟩,
    ⟨149, true, ((mkRat (1241) 8000))⟩,
    ⟨389, true, ((mkRat (205481) 1000000))⟩,
    ⟨289, true, ((mkRat (231429) 1000000))⟩,
    ⟨28, true, ((mkRat (476237) 1000000))⟩,
    ⟨249, true, ((mkRat (137423) 1000000))⟩,
    ⟨178, true, ((mkRat (60643) 500000))⟩,
    ⟨478, true, ((mkRat (80791) 500000))⟩,
    ⟨79, true, ((mkRat (14139) 50000))⟩,
    ⟨89, true, ((mkRat (275581) 1000000))⟩,
    ⟨13, false, ((mkRat (177607) 250000))⟩,
    ⟨38, true, ((mkRat (130103) 250000))⟩,
    ⟨46, true, ((mkRat (108429) 500000))⟩,
    ⟨48, true, ((mkRat (13101) 20000))⟩,
    ⟨127, true, ((mkRat (22313) 31250))⟩,
    ⟨147, true, ((mkRat (401009) 1000000))⟩,
    ⟨148, true, ((mkRat (47517) 125000))⟩,
    ⟨247, true, ((mkRat (71599) 100000))⟩,
    ⟨248, false, ((mkRat (128797) 200000))⟩,
    ⟨248, true, ((mkRat (115463) 250000))⟩,
    ⟨348, true, ((mkRat (391481) 1000000))⟩,
    ⟨146, true, ((mkRat (182777) 1000000))⟩,
    ⟨123, false, ((mkRat (64) 125))⟩,
    ⟨468, true, ((mkRat (417811) 1000000))⟩,
    ⟨189, true, ((mkRat (66013) 500000))⟩,
    ⟨348, false, ((mkRat (8132) 15625))⟩,
    ⟨467, true, ((mkRat (511441) 1000000))⟩,
    ⟨367, true, ((mkRat (52409) 200000))⟩,
    ⟨468, false, ((mkRat (265559) 500000))⟩,
    ⟨48, false, ((mkRat (409561) 500000))⟩,
    ⟨128, true, ((mkRat (100051) 200000))⟩,
    ⟨39, false, ((mkRat (764133) 1000000))⟩,
    ⟨49, true, ((mkRat (286483) 1000000))⟩,
    ⟨149, true, ((mkRat (155129) 1000000))⟩,
    ⟨479, true, ((mkRat (30577) 200000))⟩,
    ⟨48, true, ((mkRat (81883) 125000))⟩,
    ⟨127, true, ((mkRat (714541) 1000000))⟩,
    ⟨147, true, ((mkRat (200507) 500000))⟩,
    ⟨148, true, ((mkRat (76031) 200000))⟩,
    ⟨67, true, ((mkRat (107593) 1000000))⟩,
    ⟨137, true, ((mkRat (161697) 250000))⟩,
    ⟨138, true, ((mkRat (209093) 500000))⟩,
    ⟨234, true, ((mkRat (26599) 100000))⟩,
    ⟨134, true, ((mkRat (19521) 40000))⟩,
    ⟨49, true, ((mkRat (57297) 200000))⟩,
    ⟨149, true, ((mkRat (2424) 15625))⟩,
    ⟨346, true, ((mkRat (114553) 500000))⟩,
    ⟨389, true, ((mkRat (51383) 250000))⟩,
    ⟨289, true, ((mkRat (115811) 500000))⟩,
    ⟨267, true, ((mkRat (61229) 250000))⟩,
    ⟨268, true, ((mkRat (167301) 1000000))⟩,
    ⟨167, true, ((mkRat (36097) 125000))⟩,
    ⟨478, true, ((mkRat (10099) 62500))⟩,
    ⟨13, false, ((mkRat (710403) 1000000))⟩,
    ⟨46, true, ((mkRat (108473) 500000))⟩,
    ⟨147, true, ((mkRat (401021) 1000000))⟩,
    ⟨148, true, ((mkRat (190081) 500000))⟩,
    ⟨247, true, ((mkRat (179109) 250000))⟩,
    ⟨279, true, ((mkRat (208811) 500000))⟩,
    ⟨348, true, ((mkRat (97883) 250000))⟩,
    ⟨379, true, ((mkRat (97883) 250000))⟩,
    ⟨146, true, ((mkRat (18279) 100000))⟩,
    ⟨123, false, ((mkRat (20479) 40000))⟩,
    ⟨467, true, ((mkRat (102307) 200000))⟩,
    ⟨367, true, ((mkRat (262051) 1000000))⟩,
    ⟨26, true, ((mkRat (13463) 125000))⟩]
theorem mmmm_node_rpppmmpppStage0Records_eq : mmmm_node_rpppmmpppStage0Records = mmmm_node_rpppmmpppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rpppmmpppStage0Area0_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (0,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area1_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (12,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area2_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (24,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area3_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (36,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area4_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (48,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area5_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (60,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area6_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (72,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area7_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (84,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area8_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (96,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area9_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (108,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area10_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (120,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area11_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (132,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area12_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (144,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area13_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (156,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area14_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (168,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area15_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (180,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area16_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (192,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area17_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (204,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area18_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (216,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area19_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (228,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area20_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (240,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area21_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (252,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area22_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (264,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area23_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (276,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area24_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (288,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area25_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (300,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area26_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (312,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area27_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (324,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area28_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (336,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area29_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (348,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area30_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (360,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area31_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (372,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area32_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (384,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area33_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (396,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area34_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (408,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area35_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (420,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area36_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (432,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area37_checked :
    mmmm_node_rpppmmpppStage0.area.checkSlice .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records (444,4) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Area_checked :
    mmmm_node_rpppmmpppStage0.area.check .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rpppmmpppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 4)] mmmm_node_rpppmmpppStage0Records_eq (by decide +kernel) mmmm_node_rpppmmpppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmpppStage0Area0_checked, mmmm_node_rpppmmpppStage0Area1_checked, mmmm_node_rpppmmpppStage0Area2_checked, mmmm_node_rpppmmpppStage0Area3_checked, mmmm_node_rpppmmpppStage0Area4_checked, mmmm_node_rpppmmpppStage0Area5_checked, mmmm_node_rpppmmpppStage0Area6_checked, mmmm_node_rpppmmpppStage0Area7_checked, mmmm_node_rpppmmpppStage0Area8_checked, mmmm_node_rpppmmpppStage0Area9_checked, mmmm_node_rpppmmpppStage0Area10_checked, mmmm_node_rpppmmpppStage0Area11_checked, mmmm_node_rpppmmpppStage0Area12_checked, mmmm_node_rpppmmpppStage0Area13_checked, mmmm_node_rpppmmpppStage0Area14_checked, mmmm_node_rpppmmpppStage0Area15_checked, mmmm_node_rpppmmpppStage0Area16_checked, mmmm_node_rpppmmpppStage0Area17_checked, mmmm_node_rpppmmpppStage0Area18_checked, mmmm_node_rpppmmpppStage0Area19_checked, mmmm_node_rpppmmpppStage0Area20_checked, mmmm_node_rpppmmpppStage0Area21_checked, mmmm_node_rpppmmpppStage0Area22_checked, mmmm_node_rpppmmpppStage0Area23_checked, mmmm_node_rpppmmpppStage0Area24_checked, mmmm_node_rpppmmpppStage0Area25_checked, mmmm_node_rpppmmpppStage0Area26_checked, mmmm_node_rpppmmpppStage0Area27_checked, mmmm_node_rpppmmpppStage0Area28_checked, mmmm_node_rpppmmpppStage0Area29_checked, mmmm_node_rpppmmpppStage0Area30_checked, mmmm_node_rpppmmpppStage0Area31_checked, mmmm_node_rpppmmpppStage0Area32_checked, mmmm_node_rpppmmpppStage0Area33_checked, mmmm_node_rpppmmpppStage0Area34_checked, mmmm_node_rpppmmpppStage0Area35_checked, mmmm_node_rpppmmpppStage0Area36_checked, mmmm_node_rpppmmpppStage0Area37_checked]

theorem mmmm_node_rpppmmpppStage0Factors0_checked :
    (listSlice mmmm_node_rpppmmpppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Factors1_checked :
    (listSlice mmmm_node_rpppmmpppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Factors2_checked :
    (listSlice mmmm_node_rpppmmpppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Factors3_checked :
    (listSlice mmmm_node_rpppmmpppStage0.coordinate.factors (24,6)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Factors_checked : mmmm_node_rpppmmpppStage0.coordinate.factors.all (CoordinateFactor.check .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmpppStage0Factors0_checked, mmmm_node_rpppmmpppStage0Factors1_checked, mmmm_node_rpppmmpppStage0Factors2_checked, mmmm_node_rpppmmpppStage0Factors3_checked]

def mmmm_node_rpppmmpppStage0CutData1 : List Cut := (mmmm_node_rpppmmpppStage0.coordinate.updates.drop 0).take 5
def mmmm_node_rpppmmpppStage0CutBox1 : Box := [((mkRat (408507) 1000000), (mkRat (710403) 1000000)), ((mkRat (347) 500), (mkRat (17873) 20000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (130911) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205047) 1000000), (mkRat (834421) 1000000)), ((mkRat (1778) 15625), (mkRat (582673) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (825791) 1000000)), ((mkRat (191877) 500000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821177) 1000000))]
theorem mmmm_node_rpppmmpppStage0Cut1_checked : fastRefineBox (mmmm_node_rpppmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0CutData1 = some mmmm_node_rpppmmpppStage0CutBox1 := by
  decide +kernel

def mmmm_node_rpppmmpppStage0CutData2 : List Cut := (mmmm_node_rpppmmpppStage0.coordinate.updates.drop 5).take 5
def mmmm_node_rpppmmpppStage0CutBox2 : Box := [((mkRat (408507) 1000000), (mkRat (553641) 1000000)), ((mkRat (347) 500), (mkRat (17873) 20000)), ((mkRat (20287) 200000), (mkRat (201463) 1000000)), ((mkRat (130911) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205047) 1000000), (mkRat (834421) 1000000)), ((mkRat (1778) 15625), (mkRat (582673) 1000000)), ((mkRat (903253) 1000000), 1), ((mkRat (224993) 250000), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (825791) 1000000)), ((mkRat (191877) 500000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821177) 1000000))]
theorem mmmm_node_rpppmmpppStage0Cut2_checked : fastRefineBox (mmmm_node_rpppmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmpppStage0CutBox1 mmmm_node_rpppmmpppStage0CutData2 = some mmmm_node_rpppmmpppStage0CutBox2 := by
  decide +kernel

def mmmm_node_rpppmmpppStage0CutData3 : List Cut := (mmmm_node_rpppmmpppStage0.coordinate.updates.drop 10).take 5
def mmmm_node_rpppmmpppStage0CutBox3 : Box := [((mkRat (408507) 1000000), (mkRat (553641) 1000000)), ((mkRat (347) 500), (mkRat (17873) 20000)), ((mkRat (20287) 200000), (mkRat (201463) 1000000)), ((mkRat (130911) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205047) 1000000), (mkRat (44273) 62500)), ((mkRat (120521) 1000000), (mkRat (411413) 1000000)), ((mkRat (903253) 1000000), 1), ((mkRat (224993) 250000), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (814077) 1000000)), ((mkRat (191877) 500000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821177) 1000000))]
theorem mmmm_node_rpppmmpppStage0Cut3_checked : fastRefineBox (mmmm_node_rpppmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmpppStage0CutBox2 mmmm_node_rpppmmpppStage0CutData3 = some mmmm_node_rpppmmpppStage0CutBox3 := by
  decide +kernel

def mmmm_node_rpppmmpppStage0CutData4 : List Cut := (mmmm_node_rpppmmpppStage0.coordinate.updates.drop 15).take 5
def mmmm_node_rpppmmpppStage0CutBox4 : Box := [((mkRat (408507) 1000000), (mkRat (553641) 1000000)), ((mkRat (347) 500), (mkRat (17873) 20000)), ((mkRat (20287) 200000), (mkRat (201463) 1000000)), ((mkRat (130911) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205047) 1000000), (mkRat (44273) 62500)), ((mkRat (120521) 1000000), (mkRat (411413) 1000000)), ((mkRat (903253) 1000000), 1), ((mkRat (224993) 250000), 1), ((mkRat (149293) 200000), (mkRat (112063) 125000)), ((mkRat (658949) 1000000), (mkRat (814077) 1000000)), ((mkRat (203683) 500000), (mkRat (56427) 100000)), ((mkRat (658951) 1000000), (mkRat (821177) 1000000))]
theorem mmmm_node_rpppmmpppStage0Cut4_checked : fastRefineBox (mmmm_node_rpppmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmpppStage0CutBox3 mmmm_node_rpppmmpppStage0CutData4 = some mmmm_node_rpppmmpppStage0CutBox4 := by
  decide +kernel

def mmmm_node_rpppmmpppStage0CutData5 : List Cut := (mmmm_node_rpppmmpppStage0.coordinate.updates.drop 20).take 5
def mmmm_node_rpppmmpppStage0CutBox5 : Box := [((mkRat (408507) 1000000), (mkRat (553641) 1000000)), ((mkRat (347) 500), (mkRat (17873) 20000)), ((mkRat (20287) 200000), (mkRat (201463) 1000000)), ((mkRat (130911) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (56461) 250000), (mkRat (44273) 62500)), ((mkRat (120521) 1000000), (mkRat (23819) 62500)), ((mkRat (903253) 1000000), 1), ((mkRat (224993) 250000), 1), ((mkRat (149293) 200000), (mkRat (112063) 125000)), ((mkRat (658949) 1000000), (mkRat (162027) 200000)), ((mkRat (203683) 500000), (mkRat (56427) 100000)), ((mkRat (658951) 1000000), (mkRat (811389) 1000000))]
theorem mmmm_node_rpppmmpppStage0Cut5_checked : fastRefineBox (mmmm_node_rpppmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmpppStage0CutBox4 mmmm_node_rpppmmpppStage0CutData5 = some mmmm_node_rpppmmpppStage0CutBox5 := by
  decide +kernel

def mmmm_node_rpppmmpppStage0CutData6 : List Cut := (mmmm_node_rpppmmpppStage0.coordinate.updates.drop 25).take 5
def mmmm_node_rpppmmpppStage0CutBox6 : Box := [((mkRat (408507) 1000000), (mkRat (553641) 1000000)), ((mkRat (347) 500), (mkRat (17873) 20000)), ((mkRat (20287) 200000), (mkRat (201463) 1000000)), ((mkRat (130911) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (232723) 1000000), (mkRat (137853) 200000)), ((mkRat (120521) 1000000), (mkRat (23819) 62500)), ((mkRat (903253) 1000000), 1), ((mkRat (224993) 250000), 1), ((mkRat (149293) 200000), (mkRat (110851) 125000)), ((mkRat (658949) 1000000), (mkRat (162027) 200000)), ((mkRat (203683) 500000), (mkRat (7029) 12500)), ((mkRat (701713) 1000000), (mkRat (811389) 1000000))]
theorem mmmm_node_rpppmmpppStage0Cut6_checked : fastRefineBox (mmmm_node_rpppmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmpppStage0CutBox5 mmmm_node_rpppmmpppStage0CutData6 = some mmmm_node_rpppmmpppStage0CutBox6 := by
  decide +kernel

def mmmm_node_rpppmmpppStage0CutData7 : List Cut := (mmmm_node_rpppmmpppStage0.coordinate.updates.drop 30).take 5
def mmmm_node_rpppmmpppStage0CutBox7 : Box := [((mkRat (454851) 1000000), (mkRat (553641) 1000000)), ((mkRat (347) 500), (mkRat (175363) 200000)), ((mkRat (104067) 1000000), (mkRat (201463) 1000000)), ((mkRat (83989) 500000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (232723) 1000000), (mkRat (686123) 1000000)), ((mkRat (120521) 1000000), (mkRat (23819) 62500)), ((mkRat (903253) 1000000), 1), ((mkRat (224993) 250000), 1), ((mkRat (149293) 200000), (mkRat (110851) 125000)), ((mkRat (658949) 1000000), (mkRat (162027) 200000)), ((mkRat (203683) 500000), (mkRat (7029) 12500)), ((mkRat (701713) 1000000), (mkRat (811389) 1000000))]
theorem mmmm_node_rpppmmpppStage0Cut7_checked : fastRefineBox (mmmm_node_rpppmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmpppStage0CutBox6 mmmm_node_rpppmmpppStage0CutData7 = some mmmm_node_rpppmmpppStage0CutBox7 := by
  decide +kernel

def mmmm_node_rpppmmpppStage0CutData8 : List Cut := (mmmm_node_rpppmmpppStage0.coordinate.updates.drop 35).take 5
def mmmm_node_rpppmmpppStage0CutBox8 : Box := [((mkRat (454851) 1000000), (mkRat (553641) 1000000)), ((mkRat (347) 500), (mkRat (194959) 250000)), ((mkRat (9869) 62500), (mkRat (2592) 15625)), ((mkRat (83989) 500000), (mkRat (87933) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (232723) 1000000), (mkRat (686123) 1000000)), ((mkRat (120521) 1000000), (mkRat (23819) 62500)), ((mkRat (62007) 62500), 1), ((mkRat (224993) 250000), 1), ((mkRat (149293) 200000), (mkRat (110851) 125000)), ((mkRat (658949) 1000000), (mkRat (162027) 200000)), ((mkRat (203683) 500000), (mkRat (7029) 12500)), ((mkRat (701713) 1000000), (mkRat (811389) 1000000))]
theorem mmmm_node_rpppmmpppStage0Cut8_checked : fastRefineBox (mmmm_node_rpppmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmpppStage0CutBox7 mmmm_node_rpppmmpppStage0CutData8 = some mmmm_node_rpppmmpppStage0CutBox8 := by
  decide +kernel

def mmmm_node_rpppmmpppStage0CutData9 : List Cut := (mmmm_node_rpppmmpppStage0.coordinate.updates.drop 40).take 5
def mmmm_node_rpppmmpppStage0CutBox9 : Box := [((mkRat (454851) 1000000), (mkRat (519629) 1000000)), ((mkRat (347) 500), (mkRat (194959) 250000)), ((mkRat (9869) 62500), (mkRat (2592) 15625)), ((mkRat (83989) 500000), (mkRat (87933) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (316983) 1000000), (mkRat (686123) 1000000)), ((mkRat (4349) 31250), (mkRat (23819) 62500)), ((mkRat (62007) 62500), 1), ((mkRat (62001) 62500), 1), ((mkRat (149293) 200000), (mkRat (110851) 125000)), ((mkRat (658949) 1000000), (mkRat (402897) 500000)), ((mkRat (203683) 500000), (mkRat (7029) 12500)), ((mkRat (701713) 1000000), (mkRat (811389) 1000000))]
theorem mmmm_node_rpppmmpppStage0Cut9_checked : fastRefineBox (mmmm_node_rpppmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmpppStage0CutBox8 mmmm_node_rpppmmpppStage0CutData9 = some mmmm_node_rpppmmpppStage0CutBox9 := by
  decide +kernel

def mmmm_node_rpppmmpppStage0CutData10 : List Cut := (mmmm_node_rpppmmpppStage0.coordinate.updates.drop 45).take 5
def mmmm_node_rpppmmpppStage0CutBox10 : Box := [((mkRat (454851) 1000000), (mkRat (519629) 1000000)), ((mkRat (347) 500), (mkRat (194959) 250000)), ((mkRat (9869) 62500), (mkRat (2592) 15625)), ((mkRat (83989) 500000), (mkRat (87933) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (316983) 1000000), (mkRat (686123) 1000000)), ((mkRat (4349) 31250), (mkRat (23819) 62500)), ((mkRat (62007) 62500), 1), ((mkRat (62001) 62500), 1), ((mkRat (82481) 100000), (mkRat (110851) 125000)), ((mkRat (148609) 200000), (mkRat (402897) 500000)), ((mkRat (464771) 1000000), (mkRat (535051) 1000000)), ((mkRat (370129) 500000), (mkRat (811389) 1000000))]
theorem mmmm_node_rpppmmpppStage0Cut10_checked : fastRefineBox (mmmm_node_rpppmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmpppStage0CutBox9 mmmm_node_rpppmmpppStage0CutData10 = some mmmm_node_rpppmmpppStage0CutBox10 := by
  decide +kernel

def mmmm_node_rpppmmpppStage0CutData11 : List Cut := (mmmm_node_rpppmmpppStage0.coordinate.updates.drop 50).take 4
def mmmm_node_rpppmmpppStage0CutBox11 : Box := [((mkRat (454851) 1000000), (mkRat (519629) 1000000)), ((mkRat (347) 500), (mkRat (194959) 250000)), ((mkRat (9869) 62500), (mkRat (2592) 15625)), ((mkRat (83989) 500000), (mkRat (87933) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (316983) 1000000), (mkRat (686123) 1000000)), ((mkRat (4349) 31250), (mkRat (629) 2000)), ((mkRat (62007) 62500), 1), ((mkRat (62001) 62500), 1), ((mkRat (830183) 1000000), (mkRat (110851) 125000)), ((mkRat (148609) 200000), (mkRat (195481) 250000)), ((mkRat (464771) 1000000), (mkRat (535051) 1000000)), ((mkRat (370129) 500000), (mkRat (790439) 1000000))]
theorem mmmm_node_rpppmmpppStage0Cut11_checked : fastRefineBox (mmmm_node_rpppmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmpppStage0CutBox10 mmmm_node_rpppmmpppStage0CutData11 = some mmmm_node_rpppmmpppStage0CutBox11 := by
  decide +kernel

theorem mmmm_node_rpppmmpppStage0Cuts_checked :
    fastRefineBox (mmmm_node_rpppmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0.coordinate.updates = some mmmm_node_rpppmmpppStage0.coordinate.final := by
  let chunks := (mmmm_node_rpppmmpppStage0CutData1 ++ (mmmm_node_rpppmmpppStage0CutData2 ++ (mmmm_node_rpppmmpppStage0CutData3 ++ (mmmm_node_rpppmmpppStage0CutData4 ++ (mmmm_node_rpppmmpppStage0CutData5 ++ (mmmm_node_rpppmmpppStage0CutData6 ++ (mmmm_node_rpppmmpppStage0CutData7 ++ (mmmm_node_rpppmmpppStage0CutData8 ++ (mmmm_node_rpppmmpppStage0CutData9 ++ (mmmm_node_rpppmmpppStage0CutData10 ++ (mmmm_node_rpppmmpppStage0CutData11)))))))))))
  have hUpdates : chunks = mmmm_node_rpppmmpppStage0.coordinate.updates := by rfl
  have hFinal : mmmm_node_rpppmmpppStage0CutBox11 = mmmm_node_rpppmmpppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmmm_node_rpppmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmpppStage0Input updates = some mmmm_node_rpppmmpppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmmm_node_rpppmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmpppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmmm_node_rpppmmpppStage0Cut1_checked (fastRefineBox_compose mmmm_node_rpppmmpppStage0Cut2_checked (fastRefineBox_compose mmmm_node_rpppmmpppStage0Cut3_checked (fastRefineBox_compose mmmm_node_rpppmmpppStage0Cut4_checked (fastRefineBox_compose mmmm_node_rpppmmpppStage0Cut5_checked (fastRefineBox_compose mmmm_node_rpppmmpppStage0Cut6_checked (fastRefineBox_compose mmmm_node_rpppmmpppStage0Cut7_checked (fastRefineBox_compose mmmm_node_rpppmmpppStage0Cut8_checked (fastRefineBox_compose mmmm_node_rpppmmpppStage0Cut9_checked (fastRefineBox_compose mmmm_node_rpppmmpppStage0Cut10_checked (mmmm_node_rpppmmpppStage0Cut11_checked))))))))))))

theorem mmmm_node_rpppmmpppStage0Coordinate_checked :
    mmmm_node_rpppmmpppStage0.coordinate.check .mmmm mmmm_node_rpppmmpppStage0Input mmmm_node_rpppmmpppStage0Facts4 mmmm_node_rpppmmpppStage0Records = true := by
  exact CoordinateStage.check_of_parts mmmm_node_rpppmmpppStage0Factors_checked mmmm_node_rpppmmpppStage0Cuts_checked

theorem mmmm_node_rpppmmpppStage0_checked : mmmm_node_rpppmmpppStage0.check .mmmm mmmm_node_rpppmmpppStage0Input (Bracket.fact (2, 7, 8) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))) = true := by
  exact Stage.check_of_parts mmmm_node_rpppmmpppStage0Signs_checked mmmm_node_rpppmmpppStage0Area_checked (mmmm_node_rpppmmpppStage0Records_eq ▸ mmmm_node_rpppmmpppStage0Coordinate_checked)

theorem mmmm_node_rpppmmpppEnd_checked : mmmm_node_rpppmmpppEnd.check .mmmm [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205047) 1000000), (mkRat (834421) 1000000)), ((mkRat (1778) 15625), (mkRat (582673) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (825791) 1000000)), ((mkRat (191877) 500000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821177) 1000000))] (Bracket.fact (2, 7, 8) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))) = true := by
  apply CoordinateLeaf.check_of_parts mmmm_node_rpppmmpppStage0_checked
  decide +kernel

def mmmm_node_rpppmmppp : Branch :=
  .coordinateEnd mmmm_node_rpppmmpppEnd

theorem mmmm_node_rpppmmppp_checked : mmmm_node_rpppmmppp.check .mmmm [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205047) 1000000), (mkRat (834421) 1000000)), ((mkRat (1778) 15625), (mkRat (582673) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (825791) 1000000)), ((mkRat (191877) 500000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821177) 1000000))] (Bracket.fact (2, 7, 8) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))) = true := by
  change mmmm_node_rpppmmpppEnd.check .mmmm [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205047) 1000000), (mkRat (834421) 1000000)), ((mkRat (1778) 15625), (mkRat (582673) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (825791) 1000000)), ((mkRat (191877) 500000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821177) 1000000))] (Bracket.fact (2, 7, 8) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))) = true
  rw [mmmm_node_rpppmmpppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
