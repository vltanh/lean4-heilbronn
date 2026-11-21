module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpppmmmmm in the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rpppmmmmmStage0 : Stage :=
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
    .plucker ⟨8, 0, 1, 2, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (166876335021) 1000000000000))),
    (.floor (0, 1, 3) false, ((mkRat (408507) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 9) false, ((mkRat (78383097639) 500000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (408503) 1000000))),
    (.floor (0, 3, 4) true, ((mkRat (23704284493) 25000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.floor (0, 4, 8) false, ((mkRat (211174536261) 500000000000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (15872653) 125000000))),
    (.floor (1, 3, 4) true, ((mkRat (7655076881) 50000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (573) 625))),
    (.cap (0, 1, 4) false .box, ((mkRat (65224017) 312500000))),
    (.cap (0, 1, 7) false .box, ((mkRat (573) 625))),
    (.cap (0, 1, 8) false .box, ((mkRat (64212099) 78125000))),
    (.cap (0, 2, 3) true .box, ((mkRat (10435923017) 50000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (197942228729) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (7290949063) 8000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (78225091301) 100000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (36454815217) 40000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (420883652239) 500000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (179713) 200000))),
    (.cap (1, 3, 8) true .box, ((mkRat (2705372173) 3906250000))),
    (.cap (2, 3, 4) true .box, ((mkRat (3307022781) 5000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (898567) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (161484171271) 200000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (139471128653) 250000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (55373708699) 100000000000)))], #[⟨.relation (.fan (0, 1, 8) 9), [24, 3, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (171383) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 8), [42, 31, 11], ⟨areaIndex (0, 3, 8), false, ((mkRat (725369) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 7, 8, 9⟩), [17, 24, 19, 23, 47], ⟨areaIndex (1, 7, 9), true, ((mkRat (105679) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [15, 7, 16, 6, 36], ⟨areaIndex (3, 4, 6), true, ((mkRat (3491) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 9⟩), [29, 17, 32, 15, 50], ⟨areaIndex (1, 3, 9), true, ((mkRat (132839) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [27, 2, 20, 6, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (167573) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [29, 9, 33, 6, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (228467) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 8, 9⟩), [31, 55, 17, 35, 52], ⟨areaIndex (1, 7, 8), true, ((mkRat (26861) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [18, 12, 24, 8, 57, 11, 38], ⟨areaIndex (3, 8, 9), true, ((mkRat (7011) 62500))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [1, 26, 16, 5, 7, 14, 48], ⟨areaIndex (0, 1, 6), true, ((mkRat (66367) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [53, 29, 24, 6, 13, 58, 51], ⟨areaIndex (0, 1, 9), true, ((mkRat (48627) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [11, 29, 35, 6, 12, 28, 50], ⟨areaIndex (0, 8, 9), true, ((mkRat (152059) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 6 8 9), [22, 29, 34, 58, 24, 56, 51], ⟨areaIndex (1, 6, 9), true, ((mkRat (46533) 500000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [60, 29, 35, 58, 24, 27, 51], ⟨areaIndex (1, 7, 9), true, ((mkRat (83007) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [6, 35, 29, 11, 59, 31, 43], ⟨areaIndex (4, 7, 8), true, ((mkRat (4717) 31250))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [58, 35, 27, 24, 20, 61, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (100781) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [66, 63, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (502149) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [24, 63, 64], ⟨areaIndex (0, 1, 8), true, ((mkRat (244097) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [27, 6, 42], ⟨areaIndex (0, 4, 7), true, ((mkRat (365401) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [27, 6, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (1827) 2500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [28, 6, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (96351) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 8)), [31, 46, 60], ⟨areaIndex (1, 3, 8), false, ((mkRat (33563) 50000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [61, 57, 24], ⟨areaIndex (1, 3, 8), true, ((mkRat (67603) 200000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [24, 65, 34], ⟨areaIndex (1, 6, 8), true, ((mkRat (139533) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 61, 68], ⟨areaIndex (3, 4, 8), true, ((mkRat (305957) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 61, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (4659) 15625))⟩⟩,
    ⟨.relation (.quad (2, 3, 7, 4) [6, 8, 9] false), [49], ⟨areaIndex (2, 3, 7), true, ((mkRat (123411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [36, 16, 7, 62, 6, 58], ⟨areaIndex (3, 4, 6), true, ((mkRat (5659) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [39, 24, 64, 63, 2, 45], ⟨areaIndex (0, 4, 9), false, ((mkRat (35849) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 4, true⟩, [42, 31, 11, 73, 2, 58, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (100609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 3, 4, false⟩, [42, 31, 11, 73, 6, 50], ⟨areaIndex (3, 4, 8), false, ((mkRat (13647) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [54, 30, 10, 7, 2, 58, 82], ⟨areaIndex (1, 4, 6), true, ((mkRat (6471) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [54, 30, 10, 7, 12, 78, 35], ⟨areaIndex (6, 7, 9), true, ((mkRat (23861) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [46, 31, 60, 75, 36, 38], ⟨areaIndex (0, 1, 8), false, ((mkRat (821913) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [46, 78, 66, 57, 36, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (149323) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [74, 61, 24, 57, 20, 27, 67], ⟨areaIndex (4, 7, 9), true, ((mkRat (46933) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [48, 80, 26, 25, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (30001) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [50, 88, 78, 29, 6, 71], ⟨areaIndex (0, 4, 9), true, ((mkRat (38079) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 3, false⟩, [50, 88, 78, 29, 58, 17], ⟨areaIndex (1, 3, 9), true, ((mkRat (141819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 7, true⟩, [50, 88, 78, 29, 50], ⟨areaIndex (3, 7, 9), false, ((mkRat (526689) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [83, 68, 61, 29, 16, 84, 76], ⟨areaIndex (1, 6, 9), true, ((mkRat (7929) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, true⟩, [92, 35, 61, 31, 42, 87], ⟨areaIndex (0, 3, 8), false, ((mkRat (721353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 4, true⟩, [92, 35, 61, 31, 58, 20, 21], ⟨areaIndex (1, 4, 8), true, ((mkRat (106167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [92, 35, 61, 31, 17, 66], ⟨areaIndex (1, 7, 8), true, ((mkRat (9491) 62500))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 8), [46, 31, 96], ⟨areaIndex (1, 3, 8), false, ((mkRat (653709) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [61, 91, 24], ⟨areaIndex (1, 3, 8), true, ((mkRat (69399) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [29, 2, 21, 6, 81], ⟨areaIndex (1, 3, 4), true, ((mkRat (168813) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [99, 12, 29, 69, 21, 72, 44], ⟨areaIndex (1, 3, 9), true, ((mkRat (143041) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [98, 12, 24, 72, 100, 11, 38], ⟨areaIndex (3, 8, 9), true, ((mkRat (123841) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [70, 29, 24, 6, 64, 99, 83], ⟨areaIndex (0, 1, 9), true, ((mkRat (291733) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [11, 29, 35, 6, 12, 77, 50], ⟨areaIndex (0, 8, 9), true, ((mkRat (38791) 250000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [96, 29, 35, 99, 24, 27, 83], ⟨areaIndex (1, 7, 9), true, ((mkRat (86433) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [6, 35, 29, 11, 90, 31, 87], ⟨areaIndex (4, 7, 8), true, ((mkRat (41909) 250000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [99, 35, 27, 24, 20, 101, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (102117) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [104, 102, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (557599) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [24, 102, 103], ⟨areaIndex (0, 1, 8), true, ((mkRat (539897) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [104, 93, 85], ⟨areaIndex (1, 6, 7), true, ((mkRat (83807) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 101, 106], ⟨areaIndex (3, 4, 8), true, ((mkRat (159479) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 101, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (309841) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [36, 16, 7, 89, 6, 99], ⟨areaIndex (3, 4, 6), true, ((mkRat (56653) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [86, 24, 103, 102, 2, 45], ⟨areaIndex (0, 4, 9), false, ((mkRat (142513) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [86, 24, 103, 102, 1, 97], ⟨areaIndex (1, 3, 9), false, ((mkRat (410109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [94, 30, 10, 7, 2, 99, 95], ⟨areaIndex (1, 4, 6), true, ((mkRat (104471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [94, 30, 10, 7, 12, 111, 35], ⟨areaIndex (6, 7, 9), true, ((mkRat (30239) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [46, 111, 104, 100, 36, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (369781) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [97, 101, 24, 100, 20, 27, 105], ⟨areaIndex (4, 7, 9), true, ((mkRat (12177) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [48, 112, 26, 25, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (150019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [50, 118, 111, 29, 6, 71], ⟨areaIndex (0, 4, 9), true, ((mkRat (31297) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 3, false⟩, [50, 118, 111, 29, 99, 17], ⟨areaIndex (1, 3, 9), true, ((mkRat (36179) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [50, 118, 111, 29, 16, 115, 109], ⟨areaIndex (1, 6, 9), true, ((mkRat (26991) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 7, true⟩, [50, 118, 111, 29, 50], ⟨areaIndex (3, 7, 9), false, ((mkRat (519589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, true⟩, [123, 35, 101, 31, 42, 117], ⟨areaIndex (0, 3, 8), false, ((mkRat (358747) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [123, 35, 101, 31, 46, 114], ⟨areaIndex (1, 3, 8), false, ((mkRat (325153) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 4, true⟩, [123, 35, 101, 31, 99, 20, 21], ⟨areaIndex (1, 4, 8), true, ((mkRat (106569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [123, 35, 101, 31, 17, 104], ⟨areaIndex (1, 7, 8), true, ((mkRat (77579) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [101, 121, 24], ⟨areaIndex (1, 3, 8), true, ((mkRat (361557) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [6, 108, 124, 37, 45], ⟨areaIndex (0, 1, 3), true, ((mkRat (430239) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [29, 2, 21, 6, 113], ⟨areaIndex (1, 3, 4), true, ((mkRat (169859) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [130, 12, 29, 107, 21, 72, 44], ⟨areaIndex (1, 3, 9), true, ((mkRat (74403) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [128, 12, 24, 72, 131, 11, 38], ⟨areaIndex (3, 8, 9), true, ((mkRat (125903) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [108, 29, 24, 6, 103, 130, 83], ⟨areaIndex (0, 1, 9), true, ((mkRat (301799) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [11, 29, 35, 6, 12, 110, 50], ⟨areaIndex (0, 8, 9), true, ((mkRat (156661) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [127, 29, 35, 130, 24, 27, 83], ⟨areaIndex (1, 7, 9), true, ((mkRat (86803) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [6, 35, 29, 11, 120, 31, 117], ⟨areaIndex (4, 7, 8), true, ((mkRat (170283) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [130, 35, 27, 24, 20, 132, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (51219) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [135, 133, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (113681) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [24, 133, 134], ⟨areaIndex (0, 1, 8), true, ((mkRat (27573) 50000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [132, 131, 24], ⟨areaIndex (1, 3, 8), true, ((mkRat (367709) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [135, 122, 116], ⟨areaIndex (1, 6, 7), true, ((mkRat (429517) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [50, 31, 136], ⟨areaIndex (3, 4, 8), false, ((mkRat (272069) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 132, 137], ⟨areaIndex (3, 4, 8), true, ((mkRat (321341) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 132, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (311903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [36, 16, 7, 119, 6, 130], ⟨areaIndex (3, 4, 6), true, ((mkRat (28353) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [86, 24, 134, 133, 2, 45], ⟨areaIndex (0, 4, 9), false, ((mkRat (11367) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [86, 24, 134, 133, 129, 125], ⟨areaIndex (1, 3, 9), false, ((mkRat (40409) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [124, 30, 10, 7, 2, 130, 126], ⟨areaIndex (1, 4, 6), true, ((mkRat (104721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [124, 30, 10, 7, 12, 144, 35], ⟨areaIndex (6, 7, 9), true, ((mkRat (121373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [46, 144, 135, 131, 36, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (184693) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [125, 132, 24, 131, 20, 27, 136], ⟨areaIndex (4, 7, 9), true, ((mkRat (196633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [48, 145, 26, 25, 0, 129, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (76543) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [50, 151, 144, 29, 6, 71], ⟨areaIndex (0, 4, 9), true, ((mkRat (63017) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [50, 151, 144, 29, 16, 148, 141], ⟨areaIndex (1, 6, 9), true, ((mkRat (4259) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 7, true⟩, [50, 151, 144, 29, 50], ⟨areaIndex (3, 7, 9), false, ((mkRat (129447) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, true⟩, [155, 35, 132, 31, 42, 150], ⟨areaIndex (0, 3, 8), false, ((mkRat (358339) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [155, 35, 132, 31, 46, 147], ⟨areaIndex (1, 3, 8), false, ((mkRat (648361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 4, true⟩, [155, 35, 132, 31, 130, 20, 21], ⟨areaIndex (1, 4, 8), true, ((mkRat (26701) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [155, 35, 132, 31, 17, 135], ⟨areaIndex (1, 7, 8), true, ((mkRat (15583) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [6, 139, 156, 37, 45], ⟨areaIndex (0, 1, 3), true, ((mkRat (221733) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [29, 2, 21, 6, 146], ⟨areaIndex (1, 3, 4), true, ((mkRat (2662) 15625))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [161, 12, 29, 138, 21, 72, 44], ⟨areaIndex (1, 3, 9), true, ((mkRat (149961) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [140, 12, 24, 72, 162, 11, 38], ⟨areaIndex (3, 8, 9), true, ((mkRat (31661) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [139, 29, 24, 6, 134, 161, 142], ⟨areaIndex (0, 1, 9), true, ((mkRat (61071) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [11, 29, 35, 6, 12, 143, 50], ⟨areaIndex (0, 8, 9), true, ((mkRat (19617) 125000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [159, 29, 35, 161, 24, 27, 142], ⟨areaIndex (1, 7, 9), true, ((mkRat (43591) 250000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [6, 35, 29, 11, 153, 31, 150], ⟨areaIndex (4, 7, 8), true, ((mkRat (170731) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [161, 35, 27, 24, 20, 163, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (12821) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [166, 164, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (572719) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [24, 164, 165], ⟨areaIndex (0, 1, 8), true, ((mkRat (555291) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [163, 162, 24], ⟨areaIndex (1, 3, 8), true, ((mkRat (73921) 200000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [166, 154, 149], ⟨areaIndex (1, 6, 7), true, ((mkRat (17281) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [50, 31, 167], ⟨areaIndex (3, 4, 8), false, ((mkRat (54369) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 163, 168], ⟨areaIndex (3, 4, 8), true, ((mkRat (80553) 250000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 163, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (78161) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [36, 16, 7, 152, 6, 161], ⟨areaIndex (3, 4, 6), true, ((mkRat (14183) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [86, 24, 165, 164, 2, 45], ⟨areaIndex (0, 4, 9), false, ((mkRat (568037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [86, 24, 165, 164, 160, 157], ⟨areaIndex (1, 3, 9), false, ((mkRat (401023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [156, 30, 10, 7, 2, 161, 158], ⟨areaIndex (1, 4, 6), true, ((mkRat (10483) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [156, 30, 10, 7, 12, 175, 35], ⟨areaIndex (6, 7, 9), true, ((mkRat (60751) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [46, 175, 166, 162, 36, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (92249) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [157, 163, 24, 162, 20, 27, 167], ⟨areaIndex (4, 7, 9), true, ((mkRat (39437) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [48, 176, 26, 25, 0, 160, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (19369) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [50, 182, 175, 29, 6, 71], ⟨areaIndex (0, 4, 9), true, ((mkRat (315733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [50, 182, 175, 29, 16, 179, 172], ⟨areaIndex (1, 6, 9), true, ((mkRat (13663) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 7, true⟩, [50, 182, 175, 29, 50], ⟨areaIndex (3, 7, 9), false, ((mkRat (129309) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, true⟩, [186, 35, 163, 31, 42, 181], ⟨areaIndex (0, 3, 8), false, ((mkRat (71633) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [186, 35, 163, 31, 46, 178], ⟨areaIndex (1, 3, 8), false, ((mkRat (647543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 4, true⟩, [186, 35, 163, 31, 161, 20, 21], ⟨areaIndex (1, 4, 8), true, ((mkRat (10691) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [186, 35, 163, 31, 17, 166], ⟨areaIndex (1, 7, 8), true, ((mkRat (156133) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [6, 170, 187, 37, 45], ⟨areaIndex (0, 1, 3), true, ((mkRat (111967) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [29, 2, 21, 6, 177], ⟨areaIndex (1, 3, 4), true, ((mkRat (85231) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [192, 12, 29, 169, 21, 72, 44], ⟨areaIndex (1, 3, 9), true, ((mkRat (150411) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [171, 12, 24, 72, 193, 11, 38], ⟨areaIndex (3, 8, 9), true, ((mkRat (63441) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [170, 29, 24, 6, 165, 192, 173], ⟨areaIndex (0, 1, 9), true, ((mkRat (38297) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [11, 29, 35, 6, 12, 174, 50], ⟨areaIndex (0, 8, 9), true, ((mkRat (39259) 250000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [190, 29, 35, 192, 24, 27, 173], ⟨areaIndex (1, 7, 9), true, ((mkRat (10911) 62500))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [6, 35, 29, 11, 184, 31, 181], ⟨areaIndex (4, 7, 8), true, ((mkRat (170993) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [192, 35, 27, 24, 20, 194, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (51301) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [197, 195, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (8968) 15625))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [24, 195, 196], ⟨areaIndex (0, 1, 8), true, ((mkRat (139103) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [194, 193, 24], ⟨areaIndex (1, 3, 8), true, ((mkRat (370293) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [197, 185, 180], ⟨areaIndex (1, 6, 7), true, ((mkRat (108177) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [50, 31, 198], ⟨areaIndex (3, 4, 8), false, ((mkRat (135857) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 194, 199], ⟨areaIndex (3, 4, 8), true, ((mkRat (80621) 250000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 194, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (156441) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [36, 16, 7, 183, 6, 192], ⟨areaIndex (3, 4, 6), true, ((mkRat (113473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [86, 24, 196, 195, 2, 45], ⟨areaIndex (0, 4, 9), false, ((mkRat (567923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [86, 24, 196, 195, 191, 188], ⟨areaIndex (1, 3, 9), false, ((mkRat (99969) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [187, 30, 10, 7, 2, 192, 189], ⟨areaIndex (1, 4, 6), true, ((mkRat (52431) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [187, 30, 10, 7, 12, 206, 35], ⟨areaIndex (6, 7, 9), true, ((mkRat (60773) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [46, 206, 197, 193, 36, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (737773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [188, 194, 24, 193, 20, 27, 198], ⟨areaIndex (4, 7, 9), true, ((mkRat (197431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [48, 207, 26, 25, 0, 191, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (38893) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [50, 213, 206, 29, 6, 71], ⟨areaIndex (0, 4, 9), true, ((mkRat (158011) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [50, 213, 206, 29, 16, 210, 203], ⟨areaIndex (1, 6, 9), true, ((mkRat (34181) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 7, true⟩, [50, 213, 206, 29, 50], ⟨areaIndex (3, 7, 9), false, ((mkRat (51699) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, true⟩, [217, 35, 194, 31, 42, 212], ⟨areaIndex (0, 3, 8), false, ((mkRat (358099) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [217, 35, 194, 31, 46, 209], ⟨areaIndex (1, 3, 8), false, ((mkRat (647217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 4, true⟩, [217, 35, 194, 31, 192, 20, 21], ⟨areaIndex (1, 4, 8), true, ((mkRat (53467) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [217, 35, 194, 31, 17, 197], ⟨areaIndex (1, 7, 8), true, ((mkRat (31249) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [6, 201, 218, 37, 45], ⟨areaIndex (0, 1, 3), true, ((mkRat (449163) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [29, 2, 21, 6, 208], ⟨areaIndex (1, 3, 4), true, ((mkRat (2664) 15625))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [223, 12, 29, 200, 21, 72, 44], ⟨areaIndex (1, 3, 9), true, ((mkRat (7527) 50000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [202, 12, 24, 72, 224, 11, 38], ⟨areaIndex (3, 8, 9), true, ((mkRat (25393) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [201, 29, 24, 6, 196, 223, 204], ⟨areaIndex (0, 1, 9), true, ((mkRat (76689) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [11, 29, 35, 6, 12, 205, 50], ⟨areaIndex (0, 8, 9), true, ((mkRat (157067) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [221, 29, 35, 223, 24, 27, 204], ⟨areaIndex (1, 7, 9), true, ((mkRat (34937) 200000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [6, 35, 29, 11, 215, 31, 212], ⟨areaIndex (4, 7, 8), true, ((mkRat (171081) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [223, 35, 27, 24, 20, 225, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (51307) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [228, 226, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (574441) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [24, 226, 227], ⟨areaIndex (0, 1, 8), true, ((mkRat (556823) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [225, 224, 24], ⟨areaIndex (1, 3, 8), true, ((mkRat (74101) 200000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [228, 216, 211], ⟨areaIndex (1, 6, 7), true, ((mkRat (86591) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [50, 31, 229], ⟨areaIndex (3, 4, 8), false, ((mkRat (27167) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 225, 230], ⟨areaIndex (3, 4, 8), true, ((mkRat (322579) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 225, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (62593) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [36, 16, 7, 214, 6, 223], ⟨areaIndex (3, 4, 6), true, ((mkRat (113477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [86, 24, 227, 226, 2, 45], ⟨areaIndex (0, 4, 9), false, ((mkRat (35493) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [86, 24, 227, 226, 222, 219], ⟨areaIndex (1, 3, 9), false, ((mkRat (399479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [218, 30, 10, 7, 2, 223, 220], ⟨areaIndex (1, 4, 6), true, ((mkRat (13109) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [218, 30, 10, 7, 12, 237, 35], ⟨areaIndex (6, 7, 9), true, ((mkRat (60781) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [46, 237, 228, 224, 36, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (737661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [219, 225, 24, 224, 20, 27, 229], ⟨areaIndex (4, 7, 9), true, ((mkRat (2469) 12500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [48, 238, 26, 25, 0, 222, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (77877) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [50, 244, 237, 29, 6, 71], ⟨areaIndex (0, 4, 9), true, ((mkRat (158063) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [50, 244, 237, 29, 16, 241, 234], ⟨areaIndex (1, 6, 9), true, ((mkRat (68379) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 7, true⟩, [50, 244, 237, 29, 50], ⟨areaIndex (3, 7, 9), false, ((mkRat (516901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, true⟩, [248, 35, 225, 31, 42, 243], ⟨areaIndex (0, 3, 8), false, ((mkRat (44759) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [248, 35, 225, 31, 46, 240], ⟨areaIndex (1, 3, 8), false, ((mkRat (323551) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 4, true⟩, [248, 35, 225, 31, 223, 20, 21], ⟨areaIndex (1, 4, 8), true, ((mkRat (53471) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [248, 35, 225, 31, 17, 228], ⟨areaIndex (1, 7, 8), true, ((mkRat (39073) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [6, 232, 249, 37, 45], ⟨areaIndex (0, 1, 3), true, ((mkRat (11241) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [29, 2, 21, 6, 239], ⟨areaIndex (1, 3, 4), true, ((mkRat (170507) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [254, 12, 29, 231, 21, 72, 44], ⟨areaIndex (1, 3, 9), true, ((mkRat (150591) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [233, 12, 24, 72, 255, 11, 38], ⟨areaIndex (3, 8, 9), true, ((mkRat (7937) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [232, 29, 24, 6, 227, 254, 235], ⟨areaIndex (0, 1, 9), true, ((mkRat (306889) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [11, 29, 35, 6, 12, 236, 50], ⟨areaIndex (0, 8, 9), true, ((mkRat (78539) 500000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [252, 29, 35, 254, 24, 27, 235], ⟨areaIndex (1, 7, 9), true, ((mkRat (174723) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [6, 35, 29, 11, 246, 31, 243], ⟨areaIndex (4, 7, 8), true, ((mkRat (2139) 12500))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [254, 35, 27, 24, 20, 256, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (51309) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [259, 257, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (143653) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [24, 257, 258], ⟨areaIndex (0, 1, 8), true, ((mkRat (556967) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [256, 255, 24], ⟨areaIndex (1, 3, 8), true, ((mkRat (370583) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [259, 247, 242], ⟨areaIndex (1, 6, 7), true, ((mkRat (433043) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [50, 31, 260], ⟨areaIndex (3, 4, 8), false, ((mkRat (543301) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 256, 261], ⟨areaIndex (3, 4, 8), true, ((mkRat (32261) 100000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 256, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (9781) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [36, 16, 7, 245, 6, 254], ⟨areaIndex (3, 4, 6), true, ((mkRat (56739) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [86, 24, 258, 257, 2, 45], ⟨areaIndex (0, 4, 9), false, ((mkRat (4543) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [86, 24, 258, 257, 253, 250], ⟨areaIndex (1, 3, 9), false, ((mkRat (49917) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [249, 30, 10, 7, 2, 254, 251], ⟨areaIndex (1, 4, 6), true, ((mkRat (839) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [249, 30, 10, 7, 12, 268, 35], ⟨areaIndex (6, 7, 9), true, ((mkRat (3799) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [46, 268, 259, 255, 36, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (368811) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [250, 256, 24, 255, 20, 27, 260], ⟨areaIndex (4, 7, 9), true, ((mkRat (98777) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [48, 269, 26, 25, 0, 253, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (77911) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [50, 275, 268, 29, 6, 71], ⟨areaIndex (0, 4, 9), true, ((mkRat (158083) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [50, 275, 268, 29, 16, 272, 265], ⟨areaIndex (1, 6, 9), true, ((mkRat (136769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 7, true⟩, [50, 275, 268, 29, 50], ⟨areaIndex (3, 7, 9), false, ((mkRat (516867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, true⟩, [279, 35, 256, 31, 42, 274], ⟨areaIndex (0, 3, 8), false, ((mkRat (179031) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [279, 35, 256, 31, 46, 271], ⟨areaIndex (1, 3, 8), false, ((mkRat (32353) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 4, true⟩, [279, 35, 256, 31, 254, 20, 21], ⟨areaIndex (1, 4, 8), true, ((mkRat (21389) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [279, 35, 256, 31, 17, 259], ⟨areaIndex (1, 7, 8), true, ((mkRat (156309) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [6, 263, 280, 37, 45], ⟨areaIndex (0, 1, 3), true, ((mkRat (449807) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [29, 2, 21, 6, 270], ⟨areaIndex (1, 3, 4), true, ((mkRat (170511) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [285, 12, 29, 262, 21, 72, 44], ⟨areaIndex (1, 3, 9), true, ((mkRat (150609) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [264, 12, 24, 72, 286, 11, 38], ⟨areaIndex (3, 8, 9), true, ((mkRat (127001) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [263, 29, 24, 6, 258, 285, 266], ⟨areaIndex (0, 1, 9), true, ((mkRat (306941) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [11, 29, 35, 6, 12, 267, 50], ⟨areaIndex (0, 8, 9), true, ((mkRat (78541) 500000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [283, 29, 35, 285, 24, 27, 266], ⟨areaIndex (1, 7, 9), true, ((mkRat (174739) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [6, 35, 29, 11, 277, 31, 274], ⟨areaIndex (4, 7, 8), true, ((mkRat (85567) 500000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [285, 35, 27, 24, 20, 287, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (102619) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [290, 288, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (14367) 25000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [24, 288, 289], ⟨areaIndex (0, 1, 8), true, ((mkRat (557023) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [287, 286, 24], ⟨areaIndex (1, 3, 8), true, ((mkRat (37061) 100000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [290, 278, 273], ⟨areaIndex (1, 6, 7), true, ((mkRat (108269) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [50, 31, 291], ⟨areaIndex (3, 4, 8), false, ((mkRat (543287) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 287, 292], ⟨areaIndex (3, 4, 8), true, ((mkRat (16131) 50000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 287, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (313001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [36, 16, 7, 276, 277, 21, 29], ⟨areaIndex (4, 6, 9), true, ((mkRat (115637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [86, 24, 289, 288, 2, 45], ⟨areaIndex (0, 4, 9), false, ((mkRat (567871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [86, 24, 289, 288, 284, 281], ⟨areaIndex (1, 3, 9), false, ((mkRat (79857) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [280, 30, 10, 7, 2, 285, 282], ⟨areaIndex (1, 4, 6), true, ((mkRat (104877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [280, 30, 10, 7, 12, 299, 35], ⟨areaIndex (6, 7, 9), true, ((mkRat (12157) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [46, 299, 290, 286, 36, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (147521) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [281, 287, 24, 286, 20, 27, 291], ⟨areaIndex (4, 7, 9), true, ((mkRat (98783) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [48, 269, 26, 25, 0, 284, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (31169) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [50, 306, 299, 29, 6, 71], ⟨areaIndex (0, 4, 9), true, ((mkRat (15809) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [50, 306, 299, 29, 16, 303, 296], ⟨areaIndex (1, 6, 9), true, ((mkRat (68387) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 7, true⟩, [50, 306, 299, 29, 50], ⟨areaIndex (3, 7, 9), false, ((mkRat (103371) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, true⟩, [310, 35, 287, 31, 42, 305], ⟨areaIndex (0, 3, 8), false, ((mkRat (179029) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [310, 35, 287, 31, 46, 302], ⟨areaIndex (1, 3, 8), false, ((mkRat (129409) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [310, 35, 287, 31, 17, 290], ⟨areaIndex (1, 7, 8), true, ((mkRat (39079) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [306, 300, 304], ⟨areaIndex (4, 6, 7), true, ((mkRat (434773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [6, 294, 311, 37, 45], ⟨areaIndex (0, 1, 3), true, ((mkRat (28117) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [29, 2, 21, 6, 301], ⟨areaIndex (1, 3, 4), true, ((mkRat (10657) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 7⟩), [26, 71, 314, 5, 49], ⟨areaIndex (0, 4, 6), true, ((mkRat (273291) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [316, 12, 29, 293, 21, 72, 44], ⟨areaIndex (1, 3, 9), true, ((mkRat (18827) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [295, 12, 24, 72, 318, 11, 38], ⟨areaIndex (3, 8, 9), true, ((mkRat (25401) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [294, 29, 24, 6, 289, 316, 297], ⟨areaIndex (0, 1, 9), true, ((mkRat (3837) 12500))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [11, 29, 35, 6, 12, 298, 50], ⟨areaIndex (0, 8, 9), true, ((mkRat (157083) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [313, 29, 35, 316, 24, 27, 297], ⟨areaIndex (1, 7, 9), true, ((mkRat (34949) 200000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [6, 35, 29, 11, 308, 31, 305], ⟨areaIndex (4, 7, 8), true, ((mkRat (171139) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [316, 35, 27, 24, 20, 319, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (5131) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [322, 320, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (114941) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [24, 320, 321], ⟨areaIndex (0, 1, 8), true, ((mkRat (557043) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [319, 318, 24], ⟨areaIndex (1, 3, 8), true, ((mkRat (370621) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [322, 309, 304], ⟨areaIndex (1, 6, 7), true, ((mkRat (433089) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [50, 31, 323], ⟨areaIndex (3, 4, 8), false, ((mkRat (271641) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 319, 324], ⟨areaIndex (3, 4, 8), true, ((mkRat (2581) 8000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 319, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (62601) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [36, 16, 7, 307, 6, 316], ⟨areaIndex (3, 4, 6), true, ((mkRat (113479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [36, 16, 7, 307, 308, 21, 29], ⟨areaIndex (4, 6, 9), true, ((mkRat (115639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [86, 24, 321, 320, 315, 312], ⟨areaIndex (1, 3, 9), false, ((mkRat (199633) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [41, 332, 317, 7, 72, 27], ⟨areaIndex (3, 6, 7), true, ((mkRat (29801) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [311, 30, 10, 7, 12, 331, 35], ⟨areaIndex (6, 7, 9), true, ((mkRat (121571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [46, 331, 322, 318, 36, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (737599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [312, 319, 24, 318, 20, 27, 323], ⟨areaIndex (4, 7, 9), true, ((mkRat (19757) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [50, 338, 331, 29, 6, 71], ⟨areaIndex (0, 4, 9), true, ((mkRat (63237) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [50, 338, 331, 29, 16, 303, 328], ⟨areaIndex (1, 6, 9), true, ((mkRat (17097) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 7, true⟩, [50, 338, 331, 29, 50], ⟨areaIndex (3, 7, 9), false, ((mkRat (516851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, true⟩, [341, 35, 319, 31, 42, 337], ⟨areaIndex (0, 3, 8), false, ((mkRat (358057) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [341, 35, 319, 31, 46, 334], ⟨areaIndex (1, 3, 8), false, ((mkRat (2022) 3125))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [341, 35, 319, 31, 17, 322], ⟨areaIndex (1, 7, 8), true, ((mkRat (78159) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [24, 340, 34], ⟨areaIndex (1, 6, 8), true, ((mkRat (40347) 125000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [25, 26, 332], ⟨areaIndex (2, 3, 4), true, ((mkRat (299479) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [338, 333, 336], ⟨areaIndex (4, 6, 7), true, ((mkRat (21739) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [6, 326, 342, 37, 45], ⟨areaIndex (0, 1, 3), true, ((mkRat (89979) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 8⟩), [71, 10, 317, 11, 45], ⟨areaIndex (0, 6, 7), true, ((mkRat (55467) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [316, 12, 29, 325, 21, 72, 44], ⟨areaIndex (1, 3, 9), true, ((mkRat (75309) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [327, 12, 24, 72, 350, 11, 38], ⟨areaIndex (3, 8, 9), true, ((mkRat (63503) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [326, 29, 24, 6, 321, 316, 329], ⟨areaIndex (0, 1, 9), true, ((mkRat (153483) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [11, 29, 35, 6, 12, 330, 50], ⟨areaIndex (0, 8, 9), true, ((mkRat (39271) 250000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [344, 29, 35, 316, 24, 27, 329], ⟨areaIndex (1, 7, 9), true, ((mkRat (174747) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [6, 35, 29, 11, 339, 31, 337], ⟨areaIndex (4, 7, 8), true, ((mkRat (171141) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [354, 352, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (574713) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [24, 352, 353], ⟨areaIndex (0, 1, 8), true, ((mkRat (11141) 20000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [346, 40, 41], ⟨areaIndex (0, 2, 4), false, ((mkRat (898951) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 351, 324], ⟨areaIndex (3, 4, 8), true, ((mkRat (161313) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 351, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (156503) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [343, 351, 24, 350, 20, 27, 355], ⟨areaIndex (4, 7, 9), true, ((mkRat (49393) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 358 (0, 2, 4) true, [((mkRat (898951) 1000000), []), (-1, [1])]⟩,
    ⟨.endpoint 348 (0, 1, 3) false, [((mkRat (-89979) 200000), []), (1, [0])]⟩,
    ⟨.endpoint 356 (0, 1, 7) false, [((mkRat (-574713) 1000000), []), (1, [0, 8])]⟩,
    ⟨.endpoint 79 (2, 3, 7) true, [((mkRat (-123411) 1000000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 346 (2, 3, 4) true, [((mkRat (700521) 1000000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 335 (3, 6, 7) false, [((mkRat (-29801) 200000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 347 (4, 6, 7) true, [((mkRat (-21739) 50000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 355 (4, 7, 8) false, [((mkRat (-171141) 1000000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 359 (3, 4, 8) false, [((mkRat (-661313) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 357 (0, 1, 8) false, [((mkRat (-11141) 20000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 360 (3, 7, 9) true, [((mkRat (-156503) 500000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 361 (4, 7, 9) false, [((mkRat (-49393) 250000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 29 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 349 (0, 6, 7) true, [((mkRat (-55467) 500000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 24 (1, 8, 9) false, [((mkRat (-93) 1000), []), (1, [0, 10]), (-1, [0, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 26 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 7 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 345 (1, 6, 8) true, [((mkRat (-40347) 125000), []), (-1, [0, 6]), (1, [0, 10]), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.relation (.quad (2, 3, 7, 4) [6, 8, 9] false), [((mkRat (-93) 91), []), (-1, [1]), (1, [1, 2]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 27 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 20 (1, 4, 7) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 31 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 35 (7, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [8, 11]), (1, [8, 13]), (1, [9, 10]), (-1, [9, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩],
    [⟨0, 1, false, ((mkRat (898951) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (89979) 200000))⟩,
    ⟨2, 0, true, ((mkRat (574713) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (877419) 1000000))⟩,
    ⟨4, 1, false, ((mkRat (877113) 1000000))⟩,
    ⟨5, 6, false, ((mkRat (33367) 40000))⟩,
    ⟨6, 7, false, ((mkRat (516141) 1000000))⟩,
    ⟨7, 11, false, ((mkRat (809541) 1000000))⟩,
    ⟨8, 10, true, ((mkRat (325469) 500000))⟩,
    ⟨8, 11, true, ((mkRat (22559) 40000))⟩,
    ⟨9, 0, true, ((mkRat (310679) 500000))⟩,
    ⟨10, 12, false, ((mkRat (651661) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (390063) 500000))⟩,
    ⟨12, 12, true, ((mkRat (84961) 200000))⟩,
    ⟨12, 13, true, ((mkRat (553271) 1000000))⟩,
    ⟨13, 6, true, ((mkRat (105181) 500000))⟩,
    ⟨14, 13, false, ((mkRat (2382) 3125))⟩,
    ⟨15, 6, true, ((mkRat (343011) 1000000))⟩,
    ⟨16, 7, true, ((mkRat (127793) 1000000))⟩,
    ⟨17, 7, false, ((mkRat (128931) 250000))⟩,
    ⟨18, 1, false, ((mkRat (431329) 500000))⟩,
    ⟨19, 2, true, ((mkRat (53903) 500000))⟩,
    ⟨20, 3, false, ((mkRat (222143) 1000000))⟩,
    ⟨20, 8, true, ((mkRat (87929) 100000))⟩,
    ⟨20, 9, true, ((mkRat (440073) 500000))⟩,
    ⟨21, 0, false, ((mkRat (91467) 100000))⟩,
    ⟨5, 6, false, ((mkRat (832991) 1000000))⟩,
    ⟨22, 10, false, ((mkRat (895763) 1000000))⟩,
    ⟨8, 10, true, ((mkRat (327431) 500000))⟩,
    ⟨8, 11, true, ((mkRat (142587) 250000))⟩,
    ⟨9, 0, true, ((mkRat (38867) 62500))⟩,
    ⟨10, 12, false, ((mkRat (649173) 1000000))⟩,
    ⟨12, 12, true, ((mkRat (55641) 125000))⟩,
    ⟨12, 13, true, ((mkRat (279821) 500000))⟩,
    ⟨23, 11, false, ((mkRat (802503) 1000000))⟩,
    ⟨14, 13, false, ((mkRat (75511) 100000))⟩,
    ⟨15, 6, true, ((mkRat (343139) 1000000))⟩,
    ⟨16, 7, true, ((mkRat (16249) 125000))⟩,
    ⟨17, 7, false, ((mkRat (255683) 500000))⟩,
    ⟨18, 1, false, ((mkRat (861677) 1000000))⟩,
    ⟨19, 2, true, ((mkRat (107929) 1000000))⟩,
    ⟨24, 3, true, ((mkRat (25419) 250000))⟩,
    ⟨20, 2, false, ((mkRat (227451) 1000000))⟩,
    ⟨20, 3, false, ((mkRat (55509) 250000))⟩,
    ⟨20, 8, true, ((mkRat (21991) 25000))⟩,
    ⟨20, 9, true, ((mkRat (440239) 500000))⟩,
    ⟨21, 0, false, ((mkRat (91457) 100000))⟩,
    ⟨5, 6, false, ((mkRat (104121) 125000))⟩,
    ⟨22, 10, false, ((mkRat (895749) 1000000))⟩,
    ⟨8, 10, true, ((mkRat (82777) 125000))⟩,
    ⟨8, 11, true, ((mkRat (142649) 250000))⟩,
    ⟨10, 12, false, ((mkRat (5193) 8000))⟩,
    ⟨12, 12, true, ((mkRat (226267) 500000))⟩,
    ⟨12, 13, true, ((mkRat (559887) 1000000))⟩,
    ⟨23, 11, false, ((mkRat (99857) 125000))⟩,
    ⟨14, 13, false, ((mkRat (23509) 31250))⟩,
    ⟨15, 6, true, ((mkRat (172301) 500000))⟩,
    ⟨16, 7, true, ((mkRat (8137) 62500))⟩,
    ⟨17, 7, false, ((mkRat (31857) 62500))⟩,
    ⟨18, 1, false, ((mkRat (430693) 500000))⟩],
    [((mkRat (38867) 62500), (mkRat (91457) 100000)), ((mkRat (408503) 1000000), (mkRat (430693) 500000)), ((mkRat (107929) 1000000), (mkRat (227451) 1000000)), ((mkRat (25419) 250000), (mkRat (55509) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (172301) 500000), (mkRat (104121) 125000)), ((mkRat (8137) 62500), (mkRat (31857) 62500)), ((mkRat (21991) 25000), 1), ((mkRat (440239) 500000), 1), ((mkRat (82777) 125000), (mkRat (895749) 1000000)), ((mkRat (142649) 250000), (mkRat (99857) 125000)), ((mkRat (226267) 500000), (mkRat (5193) 8000)), ((mkRat (559887) 1000000), (mkRat (23509) 31250))]⟩⟩

def mmmm_node_rpppmmmmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (7408425571) 125000000000)),
    .box (0, 3, 8) true ((mkRat (-366856994201) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-3297942957) 8000000000)),
    .box (0, 4, 6) false ((mkRat (-3616056037) 15625000000)),
    .box (0, 4, 8) false ((mkRat (-15151287787) 31250000000)),
    .box (0, 4, 9) false ((mkRat (-1115230397) 3906250000)),
    .box (1, 2, 8) true ((mkRat (-77337124789) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-54177524871) 500000000000)),
    .box (1, 3, 8) true ((mkRat (-13880899463) 125000000000)),
    .box (1, 3, 9) true ((mkRat (21869145227) 500000000000)),
    .box (1, 6, 7) true ((mkRat (-46944141803) 250000000000)),
    .box (1, 6, 8) true ((mkRat (575496547) 31250000000)),
    .box (1, 7, 8) false ((mkRat (358185569) 62500000000)),
    .box (2, 4, 8) false ((mkRat (-828202763) 5000000000)),
    .box (2, 4, 9) false ((mkRat (1017764931) 20000000000)),
    .box (2, 7, 9) true ((mkRat (-23161481519) 1000000000000)),
    .box (2, 8, 9) true ((mkRat (50171718001) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (1826114829) 31250000000)),
    .box (4, 6, 8) true ((mkRat (2907604543) 62500000000)),
    .box (6, 8, 9) true ((mkRat (36057357931) 500000000000)),
    .line ⟨1, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .quadrilateral ⟨(0, 2, 3, 7), [6, 8], 9, ((0, 7, 9), true), ((mkRat (499014932017) 500000000000))⟩,
    .plucker ⟨0, 1, 7, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (38867) 62500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (6696822967) 31250000000))),
    (.floor (0, 1, 7) false, ((mkRat (854724197) 1562500000))),
    (.floor (0, 1, 9) false, ((mkRat (8794319489) 31250000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (408503) 1000000))),
    (.floor (0, 3, 4) true, ((mkRat (237374422441) 250000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (91457) 100000))),
    (.cap (0, 1, 7) false .box, ((mkRat (91457) 100000))),
    (.cap (0, 1, 8) false .box, ((mkRat (81922516293) 100000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247256552749) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (22626533361) 25000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (351723228957) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (113809564859) 125000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (52358317569) 62500000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (892071) 1000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (637347928307) 1000000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (224581) 250000))),
    (.cap (3, 4, 7) false .box, ((mkRat (200342197251) 250000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (527677012527) 1000000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (244189271043) 500000000000)))], #[⟨.relation (.fan (0, 1, 8) 9), [21, 4, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (233709) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 7, 8, 9⟩), [15, 21, 17, 20, 38], ⟨areaIndex (1, 7, 9), true, ((mkRat (28709) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [23, 1, 18, 7, 35], ⟨areaIndex (1, 3, 4), true, ((mkRat (167873) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 8, 9⟩), [27, 44, 15, 28, 42], ⟨areaIndex (1, 7, 8), true, ((mkRat (154023) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [45, 12, 25, 3, 19, 9, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (14391) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [16, 12, 21, 9, 47, 11, 30], ⟨areaIndex (3, 8, 9), true, ((mkRat (4543) 40000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [11, 47, 28, 0, 12, 16, 37], ⟨areaIndex (0, 8, 9), true, ((mkRat (2723) 25000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [43, 25, 21, 7, 49, 45, 41], ⟨areaIndex (0, 1, 9), true, ((mkRat (142187) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [11, 25, 28, 7, 12, 24, 40], ⟨areaIndex (0, 8, 9), true, ((mkRat (153361) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [46, 25, 28, 45, 21, 23, 41], ⟨areaIndex (1, 7, 9), true, ((mkRat (35809) 200000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [45, 28, 23, 21, 18, 48, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (25423) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [52, 50, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (556419) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [21, 50, 51], ⟨areaIndex (0, 1, 8), true, ((mkRat (106147) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [23, 7, 33], ⟨areaIndex (0, 4, 7), true, ((mkRat (184609) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [23, 7, 35], ⟨areaIndex (0, 3, 7), true, ((mkRat (733021) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [25, 7, 34], ⟨areaIndex (0, 4, 9), true, ((mkRat (339051) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [48, 47, 21], ⟨areaIndex (1, 3, 8), true, ((mkRat (70097) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 48, 53], ⟨areaIndex (3, 4, 8), true, ((mkRat (308267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [29, 14, 8, 2, 58, 19, 25], ⟨areaIndex (4, 6, 9), true, ((mkRat (5901) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [31, 21, 51, 50, 1, 36], ⟨areaIndex (0, 4, 9), false, ((mkRat (568397) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [31, 21, 51, 50, 0, 38], ⟨areaIndex (1, 3, 9), false, ((mkRat (187543) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [37, 27, 46, 59, 29, 30], ⟨areaIndex (0, 1, 8), false, ((mkRat (32769) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, true⟩, [42, 28, 48, 27, 33, 34], ⟨areaIndex (0, 3, 8), false, ((mkRat (347161) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [42, 28, 48, 27, 37, 63], ⟨areaIndex (1, 3, 8), false, ((mkRat (623751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [42, 28, 48, 27, 15, 52], ⟨areaIndex (1, 7, 8), true, ((mkRat (133) 800))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 1, 19, 7, 62], ⟨areaIndex (1, 3, 4), true, ((mkRat (170571) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [68, 12, 25, 54, 19, 57, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (149131) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [59, 12, 21, 57, 69, 11, 30], ⟨areaIndex (3, 8, 9), true, ((mkRat (125343) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [55, 25, 21, 7, 51, 68, 41], ⟨areaIndex (0, 1, 9), true, ((mkRat (38807) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [11, 25, 28, 7, 12, 60, 40], ⟨areaIndex (0, 8, 9), true, ((mkRat (78379) 500000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [67, 25, 28, 68, 21, 23, 41], ⟨areaIndex (1, 7, 9), true, ((mkRat (45419) 250000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [7, 28, 25, 11, 58, 27, 34], ⟨areaIndex (4, 7, 8), true, ((mkRat (182649) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [68, 28, 23, 21, 18, 70, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (129) 1250))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [73, 71, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (146283) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [21, 71, 72], ⟨areaIndex (0, 1, 8), true, ((mkRat (280107) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [70, 69, 21], ⟨areaIndex (1, 3, 8), true, ((mkRat (183737) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [40, 27, 74], ⟨areaIndex (3, 4, 8), false, ((mkRat (13143) 25000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 70, 75], ⟨areaIndex (3, 4, 8), true, ((mkRat (321543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [64, 21, 72, 71, 1, 36], ⟨areaIndex (0, 4, 9), false, ((mkRat (282269) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [64, 21, 72, 71, 0, 66], ⟨areaIndex (1, 3, 9), false, ((mkRat (22687) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [42, 28, 70, 27, 37, 82], ⟨areaIndex (1, 3, 8), false, ((mkRat (77681) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [42, 28, 70, 27, 15, 73], ⟨areaIndex (1, 7, 8), true, ((mkRat (166751) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 1, 19, 7, 81], ⟨areaIndex (1, 3, 4), true, ((mkRat (171737) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [85, 12, 25, 76, 19, 57, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (152183) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [78, 12, 21, 57, 86, 11, 30], ⟨areaIndex (3, 8, 9), true, ((mkRat (127381) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [77, 25, 21, 7, 72, 85, 79], ⟨areaIndex (0, 1, 9), true, ((mkRat (79569) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [11, 25, 28, 7, 12, 80, 40], ⟨areaIndex (0, 8, 9), true, ((mkRat (79149) 500000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [84, 25, 28, 85, 21, 23, 79], ⟨areaIndex (1, 7, 9), true, ((mkRat (182647) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [85, 28, 23, 21, 18, 87, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (51767) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [90, 88, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (593923) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [21, 88, 89], ⟨areaIndex (0, 1, 8), true, ((mkRat (284787) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [87, 86, 21], ⟨areaIndex (1, 3, 8), true, ((mkRat (93141) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 87, 91], ⟨areaIndex (3, 4, 8), true, ((mkRat (64783) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [64, 21, 89, 88, 1, 36], ⟨areaIndex (0, 4, 9), false, ((mkRat (140697) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [64, 21, 89, 88, 0, 83], ⟨areaIndex (1, 3, 9), false, ((mkRat (360223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [42, 28, 87, 27, 37, 97], ⟨areaIndex (1, 3, 8), false, ((mkRat (15523) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [42, 28, 87, 27, 15, 90], ⟨areaIndex (1, 7, 8), true, ((mkRat (20867) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 1, 19, 7, 96], ⟨areaIndex (1, 3, 4), true, ((mkRat (172271) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [100, 12, 25, 92, 19, 57, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (9571) 62500))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [94, 12, 21, 57, 101, 11, 30], ⟨areaIndex (3, 8, 9), true, ((mkRat (25599) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [93, 25, 21, 7, 89, 100, 79], ⟨areaIndex (0, 1, 9), true, ((mkRat (80149) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [11, 25, 28, 7, 12, 95, 40], ⟨areaIndex (0, 8, 9), true, ((mkRat (79287) 500000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [99, 25, 28, 100, 21, 23, 79], ⟨areaIndex (1, 7, 9), true, ((mkRat (91387) 500000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [100, 28, 23, 21, 18, 102, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (51827) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [105, 103, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (59637) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [21, 103, 104], ⟨areaIndex (0, 1, 8), true, ((mkRat (57217) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [102, 101, 21], ⟨areaIndex (1, 3, 8), true, ((mkRat (374131) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 102, 106], ⟨areaIndex (3, 4, 8), true, ((mkRat (324649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [64, 21, 104, 103, 1, 36], ⟨areaIndex (0, 4, 9), false, ((mkRat (281237) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [64, 21, 104, 103, 0, 98], ⟨areaIndex (1, 3, 9), false, ((mkRat (359647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [42, 28, 102, 27, 37, 112], ⟨areaIndex (1, 3, 8), false, ((mkRat (620811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [42, 28, 102, 27, 15, 105], ⟨areaIndex (1, 7, 8), true, ((mkRat (2087) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 1, 19, 7, 111], ⟨areaIndex (1, 3, 4), true, ((mkRat (172367) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [115, 12, 25, 107, 19, 57, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (38349) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [109, 12, 21, 57, 116, 11, 30], ⟨areaIndex (3, 8, 9), true, ((mkRat (128181) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [108, 25, 21, 7, 104, 115, 79], ⟨areaIndex (0, 1, 9), true, ((mkRat (160587) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [11, 25, 28, 7, 12, 110, 40], ⟨areaIndex (0, 8, 9), true, ((mkRat (158659) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [114, 25, 28, 115, 21, 23, 79], ⟨areaIndex (1, 7, 9), true, ((mkRat (36559) 200000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [115, 28, 23, 21, 18, 117, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (103683) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [120, 118, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (596969) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [21, 118, 119], ⟨areaIndex (0, 1, 8), true, ((mkRat (572833) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [117, 116, 21], ⟨areaIndex (1, 3, 8), true, ((mkRat (374577) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 117, 121], ⟨areaIndex (3, 4, 8), true, ((mkRat (5076) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [64, 21, 119, 118, 1, 36], ⟨areaIndex (0, 4, 9), false, ((mkRat (281189) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [64, 21, 119, 118, 0, 113], ⟨areaIndex (1, 3, 9), false, ((mkRat (359507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [42, 28, 117, 27, 37, 127], ⟨areaIndex (1, 3, 8), false, ((mkRat (38799) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [42, 28, 117, 27, 15, 120], ⟨areaIndex (1, 7, 8), true, ((mkRat (41741) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 1, 19, 7, 126], ⟨areaIndex (1, 3, 4), true, ((mkRat (172397) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [130, 12, 25, 122, 19, 57, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (7673) 50000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [124, 12, 21, 57, 131, 11, 30], ⟨areaIndex (3, 8, 9), true, ((mkRat (128233) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [123, 25, 21, 7, 119, 130, 79], ⟨areaIndex (0, 1, 9), true, ((mkRat (321329) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [11, 25, 28, 7, 12, 125, 40], ⟨areaIndex (0, 8, 9), true, ((mkRat (39671) 250000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [129, 25, 28, 130, 21, 23, 79], ⟨areaIndex (1, 7, 9), true, ((mkRat (182801) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [130, 28, 23, 21, 18, 132, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (103691) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [135, 133, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (59713) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [21, 133, 134], ⟨areaIndex (0, 1, 8), true, ((mkRat (573013) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [132, 131, 21], ⟨areaIndex (1, 3, 8), true, ((mkRat (374693) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 132, 136], ⟨areaIndex (3, 4, 8), true, ((mkRat (81231) 250000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 132, 28], ⟨areaIndex (3, 7, 9), true, ((mkRat (314233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [64, 21, 134, 133, 1, 36], ⟨areaIndex (0, 4, 9), false, ((mkRat (562349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [64, 21, 134, 133, 0, 128], ⟨areaIndex (1, 3, 9), false, ((mkRat (35947) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [65, 26, 10, 8, 12, 141, 28], ⟨areaIndex (6, 7, 9), true, ((mkRat (15329) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [128, 132, 21, 131, 18, 23, 74], ⟨areaIndex (4, 7, 9), true, ((mkRat (205197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [42, 28, 132, 27, 37, 143], ⟨areaIndex (1, 3, 8), false, ((mkRat (620777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [42, 28, 132, 27, 15, 135], ⟨areaIndex (1, 7, 8), true, ((mkRat (33393) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [145, 61, 144], ⟨areaIndex (4, 6, 7), true, ((mkRat (445849) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 1, 19, 7, 142], ⟨areaIndex (1, 3, 4), true, ((mkRat (34481) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 7⟩), [22, 56, 148, 6, 39], ⟨areaIndex (0, 4, 6), true, ((mkRat (34899) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [149, 12, 25, 137, 19, 57, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (153477) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [139, 12, 21, 57, 151, 11, 30], ⟨areaIndex (3, 8, 9), true, ((mkRat (64123) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [138, 25, 21, 7, 134, 149, 79], ⟨areaIndex (0, 1, 9), true, ((mkRat (321371) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [11, 25, 28, 7, 12, 140, 40], ⟨areaIndex (0, 8, 9), true, ((mkRat (158691) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [147, 25, 28, 149, 21, 23, 79], ⟨areaIndex (1, 7, 9), true, ((mkRat (182803) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [149, 28, 23, 21, 18, 152, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (51847) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [155, 153, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (298587) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [21, 153, 154], ⟨areaIndex (0, 1, 8), true, ((mkRat (286531) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [152, 151, 21], ⟨areaIndex (1, 3, 8), true, ((mkRat (374723) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 152, 156], ⟨areaIndex (3, 4, 8), true, ((mkRat (16247) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [29, 14, 8, 2, 7, 149], ⟨areaIndex (3, 4, 6), true, ((mkRat (114083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [64, 21, 154, 153, 1, 36], ⟨areaIndex (0, 4, 9), false, ((mkRat (562341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [64, 21, 154, 153, 0, 146], ⟨areaIndex (1, 3, 9), false, ((mkRat (17973) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [32, 161, 150, 8, 57, 23], ⟨areaIndex (3, 6, 7), true, ((mkRat (149811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [42, 28, 152, 27, 37, 163], ⟨areaIndex (1, 3, 8), false, ((mkRat (24831) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [42, 28, 152, 27, 15, 155], ⟨areaIndex (1, 7, 8), true, ((mkRat (83483) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 1, 19, 7, 162], ⟨areaIndex (1, 3, 4), true, ((mkRat (21551) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [167, 12, 25, 157, 19, 57, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (76741) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [159, 12, 21, 57, 168, 11, 30], ⟨areaIndex (3, 8, 9), true, ((mkRat (513) 4000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [158, 25, 21, 7, 154, 167, 79], ⟨areaIndex (0, 1, 9), true, ((mkRat (321383) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [11, 25, 28, 7, 12, 160, 40], ⟨areaIndex (0, 8, 9), true, ((mkRat (158693) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [166, 25, 28, 167, 21, 23, 79], ⟨areaIndex (1, 7, 9), true, ((mkRat (45701) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [172, 170, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (597187) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [21, 170, 171], ⟨areaIndex (0, 1, 8), true, ((mkRat (143269) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [169, 168, 21], ⟨areaIndex (1, 3, 8), true, ((mkRat (93683) 250000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 169, 28], ⟨areaIndex (3, 7, 9), true, ((mkRat (1257) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [65, 26, 10, 8, 12, 176, 28], ⟨areaIndex (6, 7, 9), true, ((mkRat (24527) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [165, 169, 21, 168, 18, 23, 74], ⟨areaIndex (4, 7, 9), true, ((mkRat (102601) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [178, 61, 177], ⟨areaIndex (4, 6, 7), true, ((mkRat (445857) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [167, 12, 25, 173, 19, 57, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (153483) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [175, 12, 21, 57, 180, 11, 30], ⟨areaIndex (3, 8, 9), true, ((mkRat (128251) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [174, 25, 21, 7, 171, 167, 79], ⟨areaIndex (0, 1, 9), true, ((mkRat (160693) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [21, 182, 171], ⟨areaIndex (0, 1, 8), true, ((mkRat (573079) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 181, 156], ⟨areaIndex (3, 4, 8), true, ((mkRat (64989) 200000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 181, 28], ⟨areaIndex (3, 7, 9), true, ((mkRat (314251) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [183, 25, 21, 7, 171, 167, 79], ⟨areaIndex (0, 1, 9), true, ((mkRat (321387) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [21, 186, 171], ⟨areaIndex (0, 1, 8), true, ((mkRat (14327) 25000))⟩⟩]⟩,
   ⟨[⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 23 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 18 (1, 4, 7) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 164 (3, 6, 7) false, [((mkRat (-149811) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 179 (4, 6, 7) true, [((mkRat (-445857) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 74 (4, 7, 8) false, [((mkRat (-182649) 1000000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 184 (3, 4, 8) false, [((mkRat (-264989) 200000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 187 (0, 1, 8) false, [((mkRat (-14327) 25000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 185 (3, 7, 9) true, [((mkRat (-314251) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 25 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 21 (1, 8, 9) false, [((mkRat (-93) 1000), []), (1, [0, 10]), (-1, [0, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 22 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 8 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.relation (.quad (2, 3, 7, 4) [6, 8, 9] false), [((mkRat (-93) 91), []), (-1, [1]), (1, [1, 2]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 28 (7, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [8, 11]), (1, [8, 13]), (1, [9, 10]), (-1, [9, 12]), (-1, [10, 13]), (1, [11, 12])]⟩],
    [⟨0, 1, true, ((mkRat (408879) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (21593) 200000))⟩,
    ⟨1, 3, true, ((mkRat (101687) 1000000))⟩,
    ⟨2, 2, false, ((mkRat (227441) 1000000))⟩,
    ⟨2, 3, false, ((mkRat (55501) 250000))⟩,
    ⟨2, 8, true, ((mkRat (879683) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (220131) 250000))⟩,
    ⟨3, 0, false, ((mkRat (228639) 250000))⟩,
    ⟨4, 6, false, ((mkRat (416029) 500000))⟩,
    ⟨5, 7, false, ((mkRat (503673) 1000000))⟩,
    ⟨6, 11, false, ((mkRat (199169) 250000))⟩,
    ⟨7, 10, true, ((mkRat (134143) 200000))⟩,
    ⟨7, 11, true, ((mkRat (114643) 200000))⟩,
    ⟨8, 0, true, ((mkRat (639777) 1000000))⟩,
    ⟨9, 12, false, ((mkRat (129543) 200000))⟩,
    ⟨10, 12, true, ((mkRat (227699) 500000))⟩,
    ⟨10, 13, true, ((mkRat (112263) 200000))⟩,
    ⟨11, 13, false, ((mkRat (750803) 1000000))⟩,
    ⟨12, 6, true, ((mkRat (173577) 500000))⟩,
    ⟨13, 7, true, ((mkRat (1631) 12500))⟩,
    ⟨14, 1, false, ((mkRat (107671) 125000))⟩,
    ⟨0, 1, true, ((mkRat (408897) 1000000))⟩,
    ⟨10, 12, true, ((mkRat (456893) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (375303) 500000))⟩,
    ⟨10, 12, true, ((mkRat (114273) 250000))⟩,
    ⟨15, 11, false, ((mkRat (796607) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (150109) 200000))⟩],
    [((mkRat (639777) 1000000), (mkRat (228639) 250000)), ((mkRat (408897) 1000000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (173577) 500000), (mkRat (416029) 500000)), ((mkRat (1631) 12500), (mkRat (503673) 1000000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (134143) 200000), (mkRat (895749) 1000000)), ((mkRat (114643) 200000), (mkRat (796607) 1000000)), ((mkRat (114273) 250000), (mkRat (129543) 200000)), ((mkRat (112263) 200000), (mkRat (150109) 200000))]⟩⟩

def mmmm_node_rpppmmmmmStage0Input : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205047) 1000000), (mkRat (834421) 1000000)), ((mkRat (1778) 15625), (mkRat (582673) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (825791) 1000000)), ((mkRat (191877) 500000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821177) 1000000))]

def mmmm_node_rpppmmmmmStage0Facts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))))))))

def mmmm_node_rpppmmmmmStage0SignData1 : List SignStep := (mmmm_node_rpppmmmmmStage0.signs.drop 0).take 8
def mmmm_node_rpppmmmmmStage0Facts1 : List SFact := mmmm_node_rpppmmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmmStage0Facts0
theorem mmmm_node_rpppmmmmmStage0Signs1_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts0 mmmm_node_rpppmmmmmStage0SignData1 = some mmmm_node_rpppmmmmmStage0Facts1 := by
  decide +kernel

def mmmm_node_rpppmmmmmStage0SignData2 : List SignStep := (mmmm_node_rpppmmmmmStage0.signs.drop 8).take 8
def mmmm_node_rpppmmmmmStage0Facts2 : List SFact := mmmm_node_rpppmmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmmStage0Facts1
theorem mmmm_node_rpppmmmmmStage0Signs2_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts1 mmmm_node_rpppmmmmmStage0SignData2 = some mmmm_node_rpppmmmmmStage0Facts2 := by
  decide +kernel

def mmmm_node_rpppmmmmmStage0SignData3 : List SignStep := (mmmm_node_rpppmmmmmStage0.signs.drop 16).take 8
def mmmm_node_rpppmmmmmStage0Facts3 : List SFact := mmmm_node_rpppmmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmmStage0Facts2
theorem mmmm_node_rpppmmmmmStage0Signs3_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts2 mmmm_node_rpppmmmmmStage0SignData3 = some mmmm_node_rpppmmmmmStage0Facts3 := by
  decide +kernel

def mmmm_node_rpppmmmmmStage0SignData4 : List SignStep := (mmmm_node_rpppmmmmmStage0.signs.drop 24).take 2
def mmmm_node_rpppmmmmmStage0Facts4 : List SFact := mmmm_node_rpppmmmmmStage0SignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmmStage0Facts3
theorem mmmm_node_rpppmmmmmStage0Signs4_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts3 mmmm_node_rpppmmmmmStage0SignData4 = some mmmm_node_rpppmmmmmStage0Facts4 := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Signs_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts0 mmmm_node_rpppmmmmmStage0.signs = some mmmm_node_rpppmmmmmStage0Facts4 := by
  let chunks := mmmm_node_rpppmmmmmStage0SignData1 ++ (mmmm_node_rpppmmmmmStage0SignData2 ++ (mmmm_node_rpppmmmmmStage0SignData3 ++ (mmmm_node_rpppmmmmmStage0SignData4)))
  have hSteps : chunks = mmmm_node_rpppmmmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts0 steps = some mmmm_node_rpppmmmmmStage0Facts4)
    hSteps (replaySigns_compose mmmm_node_rpppmmmmmStage0Signs1_checked (replaySigns_compose mmmm_node_rpppmmmmmStage0Signs2_checked (replaySigns_compose mmmm_node_rpppmmmmmStage0Signs3_checked (mmmm_node_rpppmmmmmStage0Signs4_checked))))

theorem mmmm_node_rpppmmmmmStage0Seeds0_checked :
    (listSlice mmmm_node_rpppmmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Seeds1_checked :
    (listSlice mmmm_node_rpppmmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Seeds2_checked :
    (listSlice mmmm_node_rpppmmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Seeds3_checked :
    (listSlice mmmm_node_rpppmmmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Seeds4_checked :
    (listSlice mmmm_node_rpppmmmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Seeds5_checked :
    (listSlice mmmm_node_rpppmmmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Seeds6_checked :
    (listSlice mmmm_node_rpppmmmmmStage0.area.seeds (48,5)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Seeds_checked : mmmm_node_rpppmmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmmmmStage0Seeds0_checked, mmmm_node_rpppmmmmmStage0Seeds1_checked, mmmm_node_rpppmmmmmStage0Seeds2_checked, mmmm_node_rpppmmmmmStage0Seeds3_checked, mmmm_node_rpppmmmmmStage0Seeds4_checked, mmmm_node_rpppmmmmmStage0Seeds5_checked, mmmm_node_rpppmmmmmStage0Seeds6_checked]

def mmmm_node_rpppmmmmmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (166876335021) 1000000000000))⟩,
    ⟨13, true, ((mkRat (408507) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨19, true, ((mkRat (78383097639) 500000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (408503) 1000000))⟩,
    ⟨34, true, ((mkRat (23704284493) 25000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (211174536261) 500000000000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (15872653) 125000000))⟩,
    ⟨134, true, ((mkRat (7655076881) 50000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨139, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (279) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (573) 625))⟩,
    ⟨14, false, ((mkRat (65224017) 312500000))⟩,
    ⟨17, false, ((mkRat (573) 625))⟩,
    ⟨18, false, ((mkRat (64212099) 78125000))⟩,
    ⟨23, false, ((mkRat (10435923017) 50000000000))⟩,
    ⟨34, false, ((mkRat (197942228729) 200000000000))⟩,
    ⟨37, false, ((mkRat (7290949063) 8000000000))⟩,
    ⟨39, false, ((mkRat (78225091301) 100000000000))⟩,
    ⟨47, false, ((mkRat (36454815217) 40000000000))⟩,
    ⟨48, false, ((mkRat (420883652239) 500000000000))⟩,
    ⟨137, false, ((mkRat (179713) 200000))⟩,
    ⟨138, false, ((mkRat (2705372173) 3906250000))⟩,
    ⟨234, false, ((mkRat (3307022781) 5000000000))⟩,
    ⟨247, false, ((mkRat (898567) 1000000))⟩,
    ⟨347, false, ((mkRat (161484171271) 200000000000))⟩,
    ⟨348, false, ((mkRat (139471128653) 250000000000))⟩,
    ⟨379, false, ((mkRat (55373708699) 100000000000))⟩,
    ⟨18, true, ((mkRat (171383) 500000))⟩,
    ⟨38, false, ((mkRat (725369) 1000000))⟩,
    ⟨179, true, ((mkRat (105679) 1000000))⟩,
    ⟨346, true, ((mkRat (3491) 31250))⟩,
    ⟨139, true, ((mkRat (132839) 1000000))⟩,
    ⟨134, true, ((mkRat (167573) 1000000))⟩,
    ⟨49, true, ((mkRat (228467) 1000000))⟩,
    ⟨178, true, ((mkRat (26861) 200000))⟩,
    ⟨389, true, ((mkRat (7011) 62500))⟩,
    ⟨16, true, ((mkRat (66367) 500000))⟩,
    ⟨19, true, ((mkRat (48627) 200000))⟩,
    ⟨89, true, ((mkRat (152059) 1000000))⟩,
    ⟨169, true, ((mkRat (46533) 500000))⟩,
    ⟨179, true, ((mkRat (83007) 500000))⟩,
    ⟨478, true, ((mkRat (4717) 31250))⟩,
    ⟨489, true, ((mkRat (100781) 1000000))⟩,
    ⟨17, true, ((mkRat (502149) 1000000))⟩,
    ⟨18, true, ((mkRat (244097) 500000))⟩,
    ⟨47, true, ((mkRat (365401) 500000))⟩,
    ⟨37, true, ((mkRat (1827) 2500))⟩,
    ⟨38, true, ((mkRat (96351) 250000))⟩,
    ⟨138, false, ((mkRat (33563) 50000))⟩,
    ⟨138, true, ((mkRat (67603) 200000))⟩,
    ⟨168, true, ((mkRat (139533) 500000))⟩,
    ⟨348, true, ((mkRat (305957) 1000000))⟩,
    ⟨379, true, ((mkRat (4659) 15625))⟩,
    ⟨237, true, ((mkRat (123411) 1000000))⟩,
    ⟨346, true, ((mkRat (5659) 50000))⟩,
    ⟨49, false, ((mkRat (35849) 62500))⟩,
    ⟨148, true, ((mkRat (100609) 1000000))⟩,
    ⟨348, false, ((mkRat (13647) 25000))⟩,
    ⟨146, true, ((mkRat (6471) 62500))⟩,
    ⟨679, true, ((mkRat (23861) 200000))⟩,
    ⟨18, false, ((mkRat (821913) 1000000))⟩,
    ⟨39, false, ((mkRat (149323) 200000))⟩,
    ⟨479, true, ((mkRat (46933) 250000))⟩,
    ⟨16, true, ((mkRat (30001) 200000))⟩,
    ⟨49, true, ((mkRat (38079) 125000))⟩,
    ⟨139, true, ((mkRat (141819) 1000000))⟩,
    ⟨379, false, ((mkRat (526689) 1000000))⟩,
    ⟨169, true, ((mkRat (7929) 62500))⟩,
    ⟨38, false, ((mkRat (721353) 1000000))⟩,
    ⟨148, true, ((mkRat (106167) 1000000))⟩,
    ⟨178, true, ((mkRat (9491) 62500))⟩,
    ⟨138, false, ((mkRat (653709) 1000000))⟩,
    ⟨138, true, ((mkRat (69399) 200000))⟩,
    ⟨134, true, ((mkRat (168813) 1000000))⟩,
    ⟨139, true, ((mkRat (143041) 1000000))⟩,
    ⟨389, true, ((mkRat (123841) 1000000))⟩,
    ⟨19, true, ((mkRat (291733) 1000000))⟩,
    ⟨89, true, ((mkRat (38791) 250000))⟩,
    ⟨179, true, ((mkRat (86433) 500000))⟩,
    ⟨478, true, ((mkRat (41909) 250000))⟩,
    ⟨489, true, ((mkRat (102117) 1000000))⟩,
    ⟨17, true, ((mkRat (557599) 1000000))⟩,
    ⟨18, true, ((mkRat (539897) 1000000))⟩,
    ⟨167, true, ((mkRat (83807) 200000))⟩,
    ⟨348, true, ((mkRat (159479) 500000))⟩,
    ⟨379, true, ((mkRat (309841) 1000000))⟩,
    ⟨346, true, ((mkRat (56653) 500000))⟩,
    ⟨49, false, ((mkRat (142513) 250000))⟩,
    ⟨139, false, ((mkRat (410109) 1000000))⟩,
    ⟨146, true, ((mkRat (104471) 1000000))⟩,
    ⟨679, true, ((mkRat (30239) 250000))⟩,
    ⟨39, false, ((mkRat (369781) 500000))⟩,
    ⟨479, true, ((mkRat (12177) 62500))⟩,
    ⟨16, true, ((mkRat (150019) 1000000))⟩,
    ⟨49, true, ((mkRat (31297) 100000))⟩,
    ⟨139, true, ((mkRat (36179) 250000))⟩,
    ⟨169, true, ((mkRat (26991) 200000))⟩,
    ⟨379, false, ((mkRat (519589) 1000000))⟩,
    ⟨38, false, ((mkRat (358747) 500000))⟩,
    ⟨138, false, ((mkRat (325153) 500000))⟩,
    ⟨148, true, ((mkRat (106569) 1000000))⟩,
    ⟨178, true, ((mkRat (77579) 500000))⟩,
    ⟨138, true, ((mkRat (361557) 1000000))⟩,
    ⟨13, true, ((mkRat (430239) 1000000))⟩,
    ⟨134, true, ((mkRat (169859) 1000000))⟩,
    ⟨139, true, ((mkRat (74403) 500000))⟩,
    ⟨389, true, ((mkRat (125903) 1000000))⟩,
    ⟨19, true, ((mkRat (301799) 1000000))⟩,
    ⟨89, true, ((mkRat (156661) 1000000))⟩,
    ⟨179, true, ((mkRat (86803) 500000))⟩,
    ⟨478, true, ((mkRat (170283) 1000000))⟩,
    ⟨489, true, ((mkRat (51219) 500000))⟩,
    ⟨17, true, ((mkRat (113681) 200000))⟩,
    ⟨18, true, ((mkRat (27573) 50000))⟩,
    ⟨138, true, ((mkRat (367709) 1000000))⟩,
    ⟨167, true, ((mkRat (429517) 1000000))⟩,
    ⟨348, false, ((mkRat (272069) 500000))⟩,
    ⟨348, true, ((mkRat (321341) 1000000))⟩,
    ⟨379, true, ((mkRat (311903) 1000000))⟩,
    ⟨346, true, ((mkRat (28353) 250000))⟩,
    ⟨49, false, ((mkRat (11367) 20000))⟩,
    ⟨139, false, ((mkRat (40409) 100000))⟩,
    ⟨146, true, ((mkRat (104721) 1000000))⟩,
    ⟨679, true, ((mkRat (121373) 1000000))⟩,
    ⟨39, false, ((mkRat (184693) 250000))⟩,
    ⟨479, true, ((mkRat (196633) 1000000))⟩,
    ⟨16, true, ((mkRat (76543) 500000))⟩,
    ⟨49, true, ((mkRat (63017) 200000))⟩,
    ⟨169, true, ((mkRat (4259) 31250))⟩,
    ⟨379, false, ((mkRat (129447) 250000))⟩,
    ⟨38, false, ((mkRat (358339) 500000))⟩,
    ⟨138, false, ((mkRat (648361) 1000000))⟩,
    ⟨148, true, ((mkRat (26701) 250000))⟩,
    ⟨178, true, ((mkRat (15583) 100000))⟩,
    ⟨13, true, ((mkRat (221733) 500000))⟩,
    ⟨134, true, ((mkRat (2662) 15625))⟩,
    ⟨139, true, ((mkRat (149961) 1000000))⟩,
    ⟨389, true, ((mkRat (31661) 250000))⟩,
    ⟨19, true, ((mkRat (61071) 200000))⟩,
    ⟨89, true, ((mkRat (19617) 125000))⟩,
    ⟨179, true, ((mkRat (43591) 250000))⟩,
    ⟨478, true, ((mkRat (170731) 1000000))⟩,
    ⟨489, true, ((mkRat (12821) 125000))⟩,
    ⟨17, true, ((mkRat (572719) 1000000))⟩,
    ⟨18, true, ((mkRat (555291) 1000000))⟩,
    ⟨138, true, ((mkRat (73921) 200000))⟩,
    ⟨167, true, ((mkRat (17281) 40000))⟩,
    ⟨348, false, ((mkRat (54369) 100000))⟩,
    ⟨348, true, ((mkRat (80553) 250000))⟩,
    ⟨379, true, ((mkRat (78161) 250000))⟩,
    ⟨346, true, ((mkRat (14183) 125000))⟩,
    ⟨49, false, ((mkRat (568037) 1000000))⟩,
    ⟨139, false, ((mkRat (401023) 1000000))⟩,
    ⟨146, true, ((mkRat (10483) 100000))⟩,
    ⟨679, true, ((mkRat (60751) 500000))⟩,
    ⟨39, false, ((mkRat (92249) 125000))⟩,
    ⟨479, true, ((mkRat (39437) 200000))⟩,
    ⟨16, true, ((mkRat (19369) 125000))⟩,
    ⟨49, true, ((mkRat (315733) 1000000))⟩,
    ⟨169, true, ((mkRat (13663) 100000))⟩,
    ⟨379, false, ((mkRat (129309) 250000))⟩,
    ⟨38, false, ((mkRat (71633) 100000))⟩,
    ⟨138, false, ((mkRat (647543) 1000000))⟩,
    ⟨148, true, ((mkRat (10691) 100000))⟩,
    ⟨178, true, ((mkRat (156133) 1000000))⟩,
    ⟨13, true, ((mkRat (111967) 250000))⟩,
    ⟨134, true, ((mkRat (85231) 500000))⟩,
    ⟨139, true, ((mkRat (150411) 1000000))⟩,
    ⟨389, true, ((mkRat (63441) 500000))⟩,
    ⟨19, true, ((mkRat (38297) 125000))⟩,
    ⟨89, true, ((mkRat (39259) 250000))⟩,
    ⟨179, true, ((mkRat (10911) 62500))⟩,
    ⟨478, true, ((mkRat (170993) 1000000))⟩,
    ⟨489, true, ((mkRat (51301) 500000))⟩,
    ⟨17, true, ((mkRat (8968) 15625))⟩,
    ⟨18, true, ((mkRat (139103) 250000))⟩,
    ⟨138, true, ((mkRat (370293) 1000000))⟩,
    ⟨167, true, ((mkRat (108177) 250000))⟩,
    ⟨348, false, ((mkRat (135857) 250000))⟩,
    ⟨348, true, ((mkRat (80621) 250000))⟩,
    ⟨379, true, ((mkRat (156441) 500000))⟩,
    ⟨346, true, ((mkRat (113473) 1000000))⟩,
    ⟨49, false, ((mkRat (567923) 1000000))⟩,
    ⟨139, false, ((mkRat (99969) 250000))⟩,
    ⟨146, true, ((mkRat (52431) 500000))⟩,
    ⟨679, true, ((mkRat (60773) 500000))⟩,
    ⟨39, false, ((mkRat (737773) 1000000))⟩,
    ⟨479, true, ((mkRat (197431) 1000000))⟩,
    ⟨16, true, ((mkRat (38893) 250000))⟩,
    ⟨49, true, ((mkRat (158011) 500000))⟩,
    ⟨169, true, ((mkRat (34181) 250000))⟩,
    ⟨379, false, ((mkRat (51699) 100000))⟩,
    ⟨38, false, ((mkRat (358099) 500000))⟩,
    ⟨138, false, ((mkRat (647217) 1000000))⟩,
    ⟨148, true, ((mkRat (53467) 500000))⟩,
    ⟨178, true, ((mkRat (31249) 200000))⟩,
    ⟨13, true, ((mkRat (449163) 1000000))⟩,
    ⟨134, true, ((mkRat (2664) 15625))⟩,
    ⟨139, true, ((mkRat (7527) 50000))⟩,
    ⟨389, true, ((mkRat (25393) 200000))⟩,
    ⟨19, true, ((mkRat (76689) 250000))⟩,
    ⟨89, true, ((mkRat (157067) 1000000))⟩,
    ⟨179, true, ((mkRat (34937) 200000))⟩,
    ⟨478, true, ((mkRat (171081) 1000000))⟩,
    ⟨489, true, ((mkRat (51307) 500000))⟩,
    ⟨17, true, ((mkRat (574441) 1000000))⟩,
    ⟨18, true, ((mkRat (556823) 1000000))⟩,
    ⟨138, true, ((mkRat (74101) 200000))⟩,
    ⟨167, true, ((mkRat (86591) 200000))⟩,
    ⟨348, false, ((mkRat (27167) 50000))⟩,
    ⟨348, true, ((mkRat (322579) 1000000))⟩,
    ⟨379, true, ((mkRat (62593) 200000))⟩,
    ⟨346, true, ((mkRat (113477) 1000000))⟩,
    ⟨49, false, ((mkRat (35493) 62500))⟩,
    ⟨139, false, ((mkRat (399479) 1000000))⟩,
    ⟨146, true, ((mkRat (13109) 125000))⟩,
    ⟨679, true, ((mkRat (60781) 500000))⟩,
    ⟨39, false, ((mkRat (737661) 1000000))⟩,
    ⟨479, true, ((mkRat (2469) 12500))⟩,
    ⟨16, true, ((mkRat (77877) 500000))⟩,
    ⟨49, true, ((mkRat (158063) 500000))⟩,
    ⟨169, true, ((mkRat (68379) 500000))⟩,
    ⟨379, false, ((mkRat (516901) 1000000))⟩,
    ⟨38, false, ((mkRat (44759) 62500))⟩,
    ⟨138, false, ((mkRat (323551) 500000))⟩,
    ⟨148, true, ((mkRat (53471) 500000))⟩,
    ⟨178, true, ((mkRat (39073) 250000))⟩,
    ⟨13, true, ((mkRat (11241) 25000))⟩,
    ⟨134, true, ((mkRat (170507) 1000000))⟩,
    ⟨139, true, ((mkRat (150591) 1000000))⟩,
    ⟨389, true, ((mkRat (7937) 62500))⟩,
    ⟨19, true, ((mkRat (306889) 1000000))⟩,
    ⟨89, true, ((mkRat (78539) 500000))⟩,
    ⟨179, true, ((mkRat (174723) 1000000))⟩,
    ⟨478, true, ((mkRat (2139) 12500))⟩,
    ⟨489, true, ((mkRat (51309) 500000))⟩,
    ⟨17, true, ((mkRat (143653) 250000))⟩,
    ⟨18, true, ((mkRat (556967) 1000000))⟩,
    ⟨138, true, ((mkRat (370583) 1000000))⟩,
    ⟨167, true, ((mkRat (433043) 1000000))⟩,
    ⟨348, false, ((mkRat (543301) 1000000))⟩,
    ⟨348, true, ((mkRat (32261) 100000))⟩,
    ⟨379, true, ((mkRat (9781) 31250))⟩,
    ⟨346, true, ((mkRat (56739) 500000))⟩,
    ⟨49, false, ((mkRat (4543) 8000))⟩,
    ⟨139, false, ((mkRat (49917) 125000))⟩,
    ⟨146, true, ((mkRat (839) 8000))⟩,
    ⟨679, true, ((mkRat (3799) 31250))⟩,
    ⟨39, false, ((mkRat (368811) 500000))⟩,
    ⟨479, true, ((mkRat (98777) 500000))⟩,
    ⟨16, true, ((mkRat (77911) 500000))⟩,
    ⟨49, true, ((mkRat (158083) 500000))⟩,
    ⟨169, true, ((mkRat (136769) 1000000))⟩,
    ⟨379, false, ((mkRat (516867) 1000000))⟩,
    ⟨38, false, ((mkRat (179031) 250000))⟩,
    ⟨138, false, ((mkRat (32353) 50000))⟩,
    ⟨148, true, ((mkRat (21389) 200000))⟩,
    ⟨178, true, ((mkRat (156309) 1000000))⟩,
    ⟨13, true, ((mkRat (449807) 1000000))⟩,
    ⟨134, true, ((mkRat (170511) 1000000))⟩,
    ⟨139, true, ((mkRat (150609) 1000000))⟩,
    ⟨389, true, ((mkRat (127001) 1000000))⟩,
    ⟨19, true, ((mkRat (306941) 1000000))⟩,
    ⟨89, true, ((mkRat (78541) 500000))⟩,
    ⟨179, true, ((mkRat (174739) 1000000))⟩,
    ⟨478, true, ((mkRat (85567) 500000))⟩,
    ⟨489, true, ((mkRat (102619) 1000000))⟩,
    ⟨17, true, ((mkRat (14367) 25000))⟩,
    ⟨18, true, ((mkRat (557023) 1000000))⟩,
    ⟨138, true, ((mkRat (37061) 100000))⟩,
    ⟨167, true, ((mkRat (108269) 250000))⟩,
    ⟨348, false, ((mkRat (543287) 1000000))⟩,
    ⟨348, true, ((mkRat (16131) 50000))⟩,
    ⟨379, true, ((mkRat (313001) 1000000))⟩,
    ⟨469, true, ((mkRat (115637) 1000000))⟩,
    ⟨49, false, ((mkRat (567871) 1000000))⟩,
    ⟨139, false, ((mkRat (79857) 200000))⟩,
    ⟨146, true, ((mkRat (104877) 1000000))⟩,
    ⟨679, true, ((mkRat (12157) 100000))⟩,
    ⟨39, false, ((mkRat (147521) 200000))⟩,
    ⟨479, true, ((mkRat (98783) 500000))⟩,
    ⟨16, true, ((mkRat (31169) 200000))⟩,
    ⟨49, true, ((mkRat (15809) 50000))⟩,
    ⟨169, true, ((mkRat (68387) 500000))⟩,
    ⟨379, false, ((mkRat (103371) 200000))⟩,
    ⟨38, false, ((mkRat (179029) 250000))⟩,
    ⟨138, false, ((mkRat (129409) 200000))⟩,
    ⟨178, true, ((mkRat (39079) 250000))⟩,
    ⟨467, true, ((mkRat (434773) 1000000))⟩,
    ⟨13, true, ((mkRat (28117) 62500))⟩,
    ⟨134, true, ((mkRat (10657) 62500))⟩,
    ⟨46, true, ((mkRat (273291) 1000000))⟩,
    ⟨139, true, ((mkRat (18827) 125000))⟩,
    ⟨389, true, ((mkRat (25401) 200000))⟩,
    ⟨19, true, ((mkRat (3837) 12500))⟩,
    ⟨89, true, ((mkRat (157083) 1000000))⟩,
    ⟨179, true, ((mkRat (34949) 200000))⟩,
    ⟨478, true, ((mkRat (171139) 1000000))⟩,
    ⟨489, true, ((mkRat (5131) 50000))⟩,
    ⟨17, true, ((mkRat (114941) 200000))⟩,
    ⟨18, true, ((mkRat (557043) 1000000))⟩,
    ⟨138, true, ((mkRat (370621) 1000000))⟩,
    ⟨167, true, ((mkRat (433089) 1000000))⟩,
    ⟨348, false, ((mkRat (271641) 500000))⟩,
    ⟨348, true, ((mkRat (2581) 8000))⟩,
    ⟨379, true, ((mkRat (62601) 200000))⟩,
    ⟨346, true, ((mkRat (113479) 1000000))⟩,
    ⟨469, true, ((mkRat (115639) 1000000))⟩,
    ⟨139, false, ((mkRat (199633) 500000))⟩,
    ⟨367, true, ((mkRat (29801) 200000))⟩,
    ⟨679, true, ((mkRat (121571) 1000000))⟩,
    ⟨39, false, ((mkRat (737599) 1000000))⟩,
    ⟨479, true, ((mkRat (19757) 100000))⟩,
    ⟨49, true, ((mkRat (63237) 200000))⟩,
    ⟨169, true, ((mkRat (17097) 125000))⟩,
    ⟨379, false, ((mkRat (516851) 1000000))⟩,
    ⟨38, false, ((mkRat (358057) 500000))⟩,
    ⟨138, false, ((mkRat (2022) 3125))⟩,
    ⟨178, true, ((mkRat (78159) 500000))⟩,
    ⟨168, true, ((mkRat (40347) 125000))⟩,
    ⟨234, true, ((mkRat (299479) 1000000))⟩,
    ⟨467, true, ((mkRat (21739) 50000))⟩,
    ⟨13, true, ((mkRat (89979) 200000))⟩,
    ⟨67, true, ((mkRat (55467) 500000))⟩,
    ⟨139, true, ((mkRat (75309) 500000))⟩,
    ⟨389, true, ((mkRat (63503) 500000))⟩,
    ⟨19, true, ((mkRat (153483) 500000))⟩,
    ⟨89, true, ((mkRat (39271) 250000))⟩,
    ⟨179, true, ((mkRat (174747) 1000000))⟩,
    ⟨478, true, ((mkRat (171141) 1000000))⟩,
    ⟨17, true, ((mkRat (574713) 1000000))⟩,
    ⟨18, true, ((mkRat (11141) 20000))⟩,
    ⟨24, false, ((mkRat (898951) 1000000))⟩,
    ⟨348, true, ((mkRat (161313) 500000))⟩,
    ⟨379, true, ((mkRat (156503) 500000))⟩,
    ⟨479, true, ((mkRat (49393) 250000))⟩]
theorem mmmm_node_rpppmmmmmStage0Records_eq : mmmm_node_rpppmmmmmStage0Records = mmmm_node_rpppmmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rpppmmmmmStage0Area0_checked :
    mmmm_node_rpppmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 mmmm_node_rpppmmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Area1_checked :
    mmmm_node_rpppmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 mmmm_node_rpppmmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Area2_checked :
    mmmm_node_rpppmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 mmmm_node_rpppmmmmmStage0Records (24,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Area3_checked :
    mmmm_node_rpppmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 mmmm_node_rpppmmmmmStage0Records (36,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Area4_checked :
    mmmm_node_rpppmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 mmmm_node_rpppmmmmmStage0Records (48,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Area5_checked :
    mmmm_node_rpppmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 mmmm_node_rpppmmmmmStage0Records (60,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Area6_checked :
    mmmm_node_rpppmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 mmmm_node_rpppmmmmmStage0Records (72,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Area7_checked :
    mmmm_node_rpppmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 mmmm_node_rpppmmmmmStage0Records (84,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Area8_checked :
    mmmm_node_rpppmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 mmmm_node_rpppmmmmmStage0Records (96,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Area9_checked :
    mmmm_node_rpppmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 mmmm_node_rpppmmmmmStage0Records (108,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Area10_checked :
    mmmm_node_rpppmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 mmmm_node_rpppmmmmmStage0Records (120,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Area11_checked :
    mmmm_node_rpppmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 mmmm_node_rpppmmmmmStage0Records (132,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Area12_checked :
    mmmm_node_rpppmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 mmmm_node_rpppmmmmmStage0Records (144,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Area13_checked :
    mmmm_node_rpppmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 mmmm_node_rpppmmmmmStage0Records (156,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Area14_checked :
    mmmm_node_rpppmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 mmmm_node_rpppmmmmmStage0Records (168,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Area15_checked :
    mmmm_node_rpppmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 mmmm_node_rpppmmmmmStage0Records (180,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Area16_checked :
    mmmm_node_rpppmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 mmmm_node_rpppmmmmmStage0Records (192,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Area17_checked :
    mmmm_node_rpppmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 mmmm_node_rpppmmmmmStage0Records (204,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Area18_checked :
    mmmm_node_rpppmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 mmmm_node_rpppmmmmmStage0Records (216,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Area19_checked :
    mmmm_node_rpppmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 mmmm_node_rpppmmmmmStage0Records (228,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Area20_checked :
    mmmm_node_rpppmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 mmmm_node_rpppmmmmmStage0Records (240,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Area21_checked :
    mmmm_node_rpppmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 mmmm_node_rpppmmmmmStage0Records (252,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Area22_checked :
    mmmm_node_rpppmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 mmmm_node_rpppmmmmmStage0Records (264,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Area23_checked :
    mmmm_node_rpppmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 mmmm_node_rpppmmmmmStage0Records (276,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Area24_checked :
    mmmm_node_rpppmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 mmmm_node_rpppmmmmmStage0Records (288,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Area25_checked :
    mmmm_node_rpppmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 mmmm_node_rpppmmmmmStage0Records (300,9) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Area_checked :
    mmmm_node_rpppmmmmmStage0.area.check .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rpppmmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 9)] mmmm_node_rpppmmmmmStage0Records_eq (by decide +kernel) mmmm_node_rpppmmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmmmmStage0Area0_checked, mmmm_node_rpppmmmmmStage0Area1_checked, mmmm_node_rpppmmmmmStage0Area2_checked, mmmm_node_rpppmmmmmStage0Area3_checked, mmmm_node_rpppmmmmmStage0Area4_checked, mmmm_node_rpppmmmmmStage0Area5_checked, mmmm_node_rpppmmmmmStage0Area6_checked, mmmm_node_rpppmmmmmStage0Area7_checked, mmmm_node_rpppmmmmmStage0Area8_checked, mmmm_node_rpppmmmmmStage0Area9_checked, mmmm_node_rpppmmmmmStage0Area10_checked, mmmm_node_rpppmmmmmStage0Area11_checked, mmmm_node_rpppmmmmmStage0Area12_checked, mmmm_node_rpppmmmmmStage0Area13_checked, mmmm_node_rpppmmmmmStage0Area14_checked, mmmm_node_rpppmmmmmStage0Area15_checked, mmmm_node_rpppmmmmmStage0Area16_checked, mmmm_node_rpppmmmmmStage0Area17_checked, mmmm_node_rpppmmmmmStage0Area18_checked, mmmm_node_rpppmmmmmStage0Area19_checked, mmmm_node_rpppmmmmmStage0Area20_checked, mmmm_node_rpppmmmmmStage0Area21_checked, mmmm_node_rpppmmmmmStage0Area22_checked, mmmm_node_rpppmmmmmStage0Area23_checked, mmmm_node_rpppmmmmmStage0Area24_checked, mmmm_node_rpppmmmmmStage0Area25_checked]

theorem mmmm_node_rpppmmmmmStage0Factors0_checked :
    (listSlice mmmm_node_rpppmmmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 mmmm_node_rpppmmmmmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Factors1_checked :
    (listSlice mmmm_node_rpppmmmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 mmmm_node_rpppmmmmmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Factors2_checked :
    (listSlice mmmm_node_rpppmmmmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 mmmm_node_rpppmmmmmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Factors3_checked :
    (listSlice mmmm_node_rpppmmmmmStage0.coordinate.factors (24,1)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 mmmm_node_rpppmmmmmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Factors_checked : mmmm_node_rpppmmmmmStage0.coordinate.factors.all (CoordinateFactor.check .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 mmmm_node_rpppmmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmmmmStage0Factors0_checked, mmmm_node_rpppmmmmmStage0Factors1_checked, mmmm_node_rpppmmmmmStage0Factors2_checked, mmmm_node_rpppmmmmmStage0Factors3_checked]

def mmmm_node_rpppmmmmmStage0CutData1 : List Cut := (mmmm_node_rpppmmmmmStage0.coordinate.updates.drop 0).take 5
def mmmm_node_rpppmmmmmStage0CutBox1 : Box := [((mkRat (574713) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (877113) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205047) 1000000), (mkRat (834421) 1000000)), ((mkRat (1778) 15625), (mkRat (582673) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (825791) 1000000)), ((mkRat (191877) 500000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821177) 1000000))]
theorem mmmm_node_rpppmmmmmStage0Cut1_checked : fastRefineBox (mmmm_node_rpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0CutData1 = some mmmm_node_rpppmmmmmStage0CutBox1 := by
  decide +kernel

def mmmm_node_rpppmmmmmStage0CutData2 : List Cut := (mmmm_node_rpppmmmmmStage0.coordinate.updates.drop 5).take 5
def mmmm_node_rpppmmmmmStage0CutBox2 : Box := [((mkRat (574713) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (877113) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205047) 1000000), (mkRat (33367) 40000)), ((mkRat (1778) 15625), (mkRat (516141) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (325469) 500000), (mkRat (112063) 125000)), ((mkRat (22559) 40000), (mkRat (809541) 1000000)), ((mkRat (191877) 500000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821177) 1000000))]
theorem mmmm_node_rpppmmmmmStage0Cut2_checked : fastRefineBox (mmmm_node_rpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmStage0CutBox1 mmmm_node_rpppmmmmmStage0CutData2 = some mmmm_node_rpppmmmmmStage0CutBox2 := by
  decide +kernel

def mmmm_node_rpppmmmmmStage0CutData3 : List Cut := (mmmm_node_rpppmmmmmStage0.coordinate.updates.drop 10).take 5
def mmmm_node_rpppmmmmmStage0CutBox3 : Box := [((mkRat (310679) 500000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (877113) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205047) 1000000), (mkRat (33367) 40000)), ((mkRat (1778) 15625), (mkRat (516141) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (325469) 500000), (mkRat (112063) 125000)), ((mkRat (22559) 40000), (mkRat (809541) 1000000)), ((mkRat (84961) 200000), (mkRat (651661) 1000000)), ((mkRat (553271) 1000000), (mkRat (390063) 500000))]
theorem mmmm_node_rpppmmmmmStage0Cut3_checked : fastRefineBox (mmmm_node_rpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmStage0CutBox2 mmmm_node_rpppmmmmmStage0CutData3 = some mmmm_node_rpppmmmmmStage0CutBox3 := by
  decide +kernel

def mmmm_node_rpppmmmmmStage0CutData4 : List Cut := (mmmm_node_rpppmmmmmStage0.coordinate.updates.drop 15).take 5
def mmmm_node_rpppmmmmmStage0CutBox4 : Box := [((mkRat (310679) 500000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (877113) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (343011) 1000000), (mkRat (33367) 40000)), ((mkRat (127793) 1000000), (mkRat (128931) 250000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (325469) 500000), (mkRat (112063) 125000)), ((mkRat (22559) 40000), (mkRat (809541) 1000000)), ((mkRat (84961) 200000), (mkRat (651661) 1000000)), ((mkRat (553271) 1000000), (mkRat (2382) 3125))]
theorem mmmm_node_rpppmmmmmStage0Cut4_checked : fastRefineBox (mmmm_node_rpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmStage0CutBox3 mmmm_node_rpppmmmmmStage0CutData4 = some mmmm_node_rpppmmmmmStage0CutBox4 := by
  decide +kernel

def mmmm_node_rpppmmmmmStage0CutData5 : List Cut := (mmmm_node_rpppmmmmmStage0.coordinate.updates.drop 20).take 5
def mmmm_node_rpppmmmmmStage0CutBox5 : Box := [((mkRat (310679) 500000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (431329) 500000)), ((mkRat (53903) 500000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (222143) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (343011) 1000000), (mkRat (33367) 40000)), ((mkRat (127793) 1000000), (mkRat (128931) 250000)), ((mkRat (87929) 100000), 1), ((mkRat (440073) 500000), 1), ((mkRat (325469) 500000), (mkRat (112063) 125000)), ((mkRat (22559) 40000), (mkRat (809541) 1000000)), ((mkRat (84961) 200000), (mkRat (651661) 1000000)), ((mkRat (553271) 1000000), (mkRat (2382) 3125))]
theorem mmmm_node_rpppmmmmmStage0Cut5_checked : fastRefineBox (mmmm_node_rpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmStage0CutBox4 mmmm_node_rpppmmmmmStage0CutData5 = some mmmm_node_rpppmmmmmStage0CutBox5 := by
  decide +kernel

def mmmm_node_rpppmmmmmStage0CutData6 : List Cut := (mmmm_node_rpppmmmmmStage0.coordinate.updates.drop 25).take 5
def mmmm_node_rpppmmmmmStage0CutBox6 : Box := [((mkRat (310679) 500000), (mkRat (91467) 100000)), ((mkRat (408503) 1000000), (mkRat (431329) 500000)), ((mkRat (53903) 500000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (222143) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (343011) 1000000), (mkRat (832991) 1000000)), ((mkRat (127793) 1000000), (mkRat (128931) 250000)), ((mkRat (87929) 100000), 1), ((mkRat (440073) 500000), 1), ((mkRat (327431) 500000), (mkRat (895763) 1000000)), ((mkRat (142587) 250000), (mkRat (809541) 1000000)), ((mkRat (84961) 200000), (mkRat (651661) 1000000)), ((mkRat (553271) 1000000), (mkRat (2382) 3125))]
theorem mmmm_node_rpppmmmmmStage0Cut6_checked : fastRefineBox (mmmm_node_rpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmStage0CutBox5 mmmm_node_rpppmmmmmStage0CutData6 = some mmmm_node_rpppmmmmmStage0CutBox6 := by
  decide +kernel

def mmmm_node_rpppmmmmmStage0CutData7 : List Cut := (mmmm_node_rpppmmmmmStage0.coordinate.updates.drop 30).take 5
def mmmm_node_rpppmmmmmStage0CutBox7 : Box := [((mkRat (38867) 62500), (mkRat (91467) 100000)), ((mkRat (408503) 1000000), (mkRat (431329) 500000)), ((mkRat (53903) 500000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (222143) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (343011) 1000000), (mkRat (832991) 1000000)), ((mkRat (127793) 1000000), (mkRat (128931) 250000)), ((mkRat (87929) 100000), 1), ((mkRat (440073) 500000), 1), ((mkRat (327431) 500000), (mkRat (895763) 1000000)), ((mkRat (142587) 250000), (mkRat (802503) 1000000)), ((mkRat (55641) 125000), (mkRat (649173) 1000000)), ((mkRat (279821) 500000), (mkRat (2382) 3125))]
theorem mmmm_node_rpppmmmmmStage0Cut7_checked : fastRefineBox (mmmm_node_rpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmStage0CutBox6 mmmm_node_rpppmmmmmStage0CutData7 = some mmmm_node_rpppmmmmmStage0CutBox7 := by
  decide +kernel

def mmmm_node_rpppmmmmmStage0CutData8 : List Cut := (mmmm_node_rpppmmmmmStage0.coordinate.updates.drop 35).take 5
def mmmm_node_rpppmmmmmStage0CutBox8 : Box := [((mkRat (38867) 62500), (mkRat (91467) 100000)), ((mkRat (408503) 1000000), (mkRat (861677) 1000000)), ((mkRat (53903) 500000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (222143) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (343139) 1000000), (mkRat (832991) 1000000)), ((mkRat (16249) 125000), (mkRat (255683) 500000)), ((mkRat (87929) 100000), 1), ((mkRat (440073) 500000), 1), ((mkRat (327431) 500000), (mkRat (895763) 1000000)), ((mkRat (142587) 250000), (mkRat (802503) 1000000)), ((mkRat (55641) 125000), (mkRat (649173) 1000000)), ((mkRat (279821) 500000), (mkRat (75511) 100000))]
theorem mmmm_node_rpppmmmmmStage0Cut8_checked : fastRefineBox (mmmm_node_rpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmStage0CutBox7 mmmm_node_rpppmmmmmStage0CutData8 = some mmmm_node_rpppmmmmmStage0CutBox8 := by
  decide +kernel

def mmmm_node_rpppmmmmmStage0CutData9 : List Cut := (mmmm_node_rpppmmmmmStage0.coordinate.updates.drop 40).take 5
def mmmm_node_rpppmmmmmStage0CutBox9 : Box := [((mkRat (38867) 62500), (mkRat (91467) 100000)), ((mkRat (408503) 1000000), (mkRat (861677) 1000000)), ((mkRat (107929) 1000000), (mkRat (227451) 1000000)), ((mkRat (25419) 250000), (mkRat (55509) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (343139) 1000000), (mkRat (832991) 1000000)), ((mkRat (16249) 125000), (mkRat (255683) 500000)), ((mkRat (21991) 25000), 1), ((mkRat (440073) 500000), 1), ((mkRat (327431) 500000), (mkRat (895763) 1000000)), ((mkRat (142587) 250000), (mkRat (802503) 1000000)), ((mkRat (55641) 125000), (mkRat (649173) 1000000)), ((mkRat (279821) 500000), (mkRat (75511) 100000))]
theorem mmmm_node_rpppmmmmmStage0Cut9_checked : fastRefineBox (mmmm_node_rpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmStage0CutBox8 mmmm_node_rpppmmmmmStage0CutData9 = some mmmm_node_rpppmmmmmStage0CutBox9 := by
  decide +kernel

def mmmm_node_rpppmmmmmStage0CutData10 : List Cut := (mmmm_node_rpppmmmmmStage0.coordinate.updates.drop 45).take 5
def mmmm_node_rpppmmmmmStage0CutBox10 : Box := [((mkRat (38867) 62500), (mkRat (91457) 100000)), ((mkRat (408503) 1000000), (mkRat (861677) 1000000)), ((mkRat (107929) 1000000), (mkRat (227451) 1000000)), ((mkRat (25419) 250000), (mkRat (55509) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (343139) 1000000), (mkRat (104121) 125000)), ((mkRat (16249) 125000), (mkRat (255683) 500000)), ((mkRat (21991) 25000), 1), ((mkRat (440239) 500000), 1), ((mkRat (82777) 125000), (mkRat (895749) 1000000)), ((mkRat (142587) 250000), (mkRat (802503) 1000000)), ((mkRat (55641) 125000), (mkRat (649173) 1000000)), ((mkRat (279821) 500000), (mkRat (75511) 100000))]
theorem mmmm_node_rpppmmmmmStage0Cut10_checked : fastRefineBox (mmmm_node_rpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmStage0CutBox9 mmmm_node_rpppmmmmmStage0CutData10 = some mmmm_node_rpppmmmmmStage0CutBox10 := by
  decide +kernel

def mmmm_node_rpppmmmmmStage0CutData11 : List Cut := (mmmm_node_rpppmmmmmStage0.coordinate.updates.drop 50).take 5
def mmmm_node_rpppmmmmmStage0CutBox11 : Box := [((mkRat (38867) 62500), (mkRat (91457) 100000)), ((mkRat (408503) 1000000), (mkRat (861677) 1000000)), ((mkRat (107929) 1000000), (mkRat (227451) 1000000)), ((mkRat (25419) 250000), (mkRat (55509) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (343139) 1000000), (mkRat (104121) 125000)), ((mkRat (16249) 125000), (mkRat (255683) 500000)), ((mkRat (21991) 25000), 1), ((mkRat (440239) 500000), 1), ((mkRat (82777) 125000), (mkRat (895749) 1000000)), ((mkRat (142649) 250000), (mkRat (99857) 125000)), ((mkRat (226267) 500000), (mkRat (5193) 8000)), ((mkRat (559887) 1000000), (mkRat (75511) 100000))]
theorem mmmm_node_rpppmmmmmStage0Cut11_checked : fastRefineBox (mmmm_node_rpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmStage0CutBox10 mmmm_node_rpppmmmmmStage0CutData11 = some mmmm_node_rpppmmmmmStage0CutBox11 := by
  decide +kernel

def mmmm_node_rpppmmmmmStage0CutData12 : List Cut := (mmmm_node_rpppmmmmmStage0.coordinate.updates.drop 55).take 5
def mmmm_node_rpppmmmmmStage0CutBox12 : Box := [((mkRat (38867) 62500), (mkRat (91457) 100000)), ((mkRat (408503) 1000000), (mkRat (430693) 500000)), ((mkRat (107929) 1000000), (mkRat (227451) 1000000)), ((mkRat (25419) 250000), (mkRat (55509) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (172301) 500000), (mkRat (104121) 125000)), ((mkRat (8137) 62500), (mkRat (31857) 62500)), ((mkRat (21991) 25000), 1), ((mkRat (440239) 500000), 1), ((mkRat (82777) 125000), (mkRat (895749) 1000000)), ((mkRat (142649) 250000), (mkRat (99857) 125000)), ((mkRat (226267) 500000), (mkRat (5193) 8000)), ((mkRat (559887) 1000000), (mkRat (23509) 31250))]
theorem mmmm_node_rpppmmmmmStage0Cut12_checked : fastRefineBox (mmmm_node_rpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmStage0CutBox11 mmmm_node_rpppmmmmmStage0CutData12 = some mmmm_node_rpppmmmmmStage0CutBox12 := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage0Cuts_checked :
    fastRefineBox (mmmm_node_rpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0.coordinate.updates = some mmmm_node_rpppmmmmmStage0.coordinate.final := by
  let chunks := mmmm_node_rpppmmmmmStage0CutData1 ++ (mmmm_node_rpppmmmmmStage0CutData2 ++ (mmmm_node_rpppmmmmmStage0CutData3 ++ (mmmm_node_rpppmmmmmStage0CutData4 ++ (mmmm_node_rpppmmmmmStage0CutData5 ++ (mmmm_node_rpppmmmmmStage0CutData6 ++ (mmmm_node_rpppmmmmmStage0CutData7 ++ (mmmm_node_rpppmmmmmStage0CutData8 ++ (mmmm_node_rpppmmmmmStage0CutData9 ++ (mmmm_node_rpppmmmmmStage0CutData10 ++ (mmmm_node_rpppmmmmmStage0CutData11 ++ (mmmm_node_rpppmmmmmStage0CutData12)))))))))))
  have hUpdates : chunks = mmmm_node_rpppmmmmmStage0.coordinate.updates := by rfl
  have hFinal : mmmm_node_rpppmmmmmStage0CutBox12 = mmmm_node_rpppmmmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmmm_node_rpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmStage0Input updates = some mmmm_node_rpppmmmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmmm_node_rpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmmm_node_rpppmmmmmStage0Cut1_checked (fastRefineBox_compose mmmm_node_rpppmmmmmStage0Cut2_checked (fastRefineBox_compose mmmm_node_rpppmmmmmStage0Cut3_checked (fastRefineBox_compose mmmm_node_rpppmmmmmStage0Cut4_checked (fastRefineBox_compose mmmm_node_rpppmmmmmStage0Cut5_checked (fastRefineBox_compose mmmm_node_rpppmmmmmStage0Cut6_checked (fastRefineBox_compose mmmm_node_rpppmmmmmStage0Cut7_checked (fastRefineBox_compose mmmm_node_rpppmmmmmStage0Cut8_checked (fastRefineBox_compose mmmm_node_rpppmmmmmStage0Cut9_checked (fastRefineBox_compose mmmm_node_rpppmmmmmStage0Cut10_checked (fastRefineBox_compose mmmm_node_rpppmmmmmStage0Cut11_checked (mmmm_node_rpppmmmmmStage0Cut12_checked)))))))))))))

theorem mmmm_node_rpppmmmmmStage0Coordinate_checked :
    mmmm_node_rpppmmmmmStage0.coordinate.check .mmmm mmmm_node_rpppmmmmmStage0Input mmmm_node_rpppmmmmmStage0Facts4 mmmm_node_rpppmmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts mmmm_node_rpppmmmmmStage0Factors_checked mmmm_node_rpppmmmmmStage0Cuts_checked

theorem mmmm_node_rpppmmmmmStage0_checked : mmmm_node_rpppmmmmmStage0.check .mmmm mmmm_node_rpppmmmmmStage0Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))) = true := by
  exact Stage.check_of_parts mmmm_node_rpppmmmmmStage0Signs_checked mmmm_node_rpppmmmmmStage0Area_checked (mmmm_node_rpppmmmmmStage0Records_eq ▸ mmmm_node_rpppmmmmmStage0Coordinate_checked)

def mmmm_node_rpppmmmmmStage1Input : Box := [((mkRat (38867) 62500), (mkRat (91457) 100000)), ((mkRat (408503) 1000000), (mkRat (430693) 500000)), ((mkRat (107929) 1000000), (mkRat (227451) 1000000)), ((mkRat (25419) 250000), (mkRat (55509) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (172301) 500000), (mkRat (104121) 125000)), ((mkRat (8137) 62500), (mkRat (31857) 62500)), ((mkRat (21991) 25000), 1), ((mkRat (440239) 500000), 1), ((mkRat (82777) 125000), (mkRat (895749) 1000000)), ((mkRat (142649) 250000), (mkRat (99857) 125000)), ((mkRat (226267) 500000), (mkRat (5193) 8000)), ((mkRat (559887) 1000000), (mkRat (23509) 31250))]

def mmmm_node_rpppmmmmmStage1Facts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))))))))

def mmmm_node_rpppmmmmmStage1SignData1 : List SignStep := (mmmm_node_rpppmmmmmStage1.signs.drop 0).take 8
def mmmm_node_rpppmmmmmStage1Facts1 : List SFact := mmmm_node_rpppmmmmmStage1SignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmmStage1Facts0
theorem mmmm_node_rpppmmmmmStage1Signs1_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmStage1Input mmmm_node_rpppmmmmmStage1Facts0 mmmm_node_rpppmmmmmStage1SignData1 = some mmmm_node_rpppmmmmmStage1Facts1 := by
  decide +kernel

def mmmm_node_rpppmmmmmStage1SignData2 : List SignStep := (mmmm_node_rpppmmmmmStage1.signs.drop 8).take 8
def mmmm_node_rpppmmmmmStage1Facts2 : List SFact := mmmm_node_rpppmmmmmStage1SignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmmStage1Facts1
theorem mmmm_node_rpppmmmmmStage1Signs2_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmStage1Input mmmm_node_rpppmmmmmStage1Facts1 mmmm_node_rpppmmmmmStage1SignData2 = some mmmm_node_rpppmmmmmStage1Facts2 := by
  decide +kernel

def mmmm_node_rpppmmmmmStage1SignData3 : List SignStep := (mmmm_node_rpppmmmmmStage1.signs.drop 16).take 8
def mmmm_node_rpppmmmmmStage1Facts3 : List SFact := mmmm_node_rpppmmmmmStage1SignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmmStage1Facts2
theorem mmmm_node_rpppmmmmmStage1Signs3_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmStage1Input mmmm_node_rpppmmmmmStage1Facts2 mmmm_node_rpppmmmmmStage1SignData3 = some mmmm_node_rpppmmmmmStage1Facts3 := by
  decide +kernel

def mmmm_node_rpppmmmmmStage1SignData4 : List SignStep := (mmmm_node_rpppmmmmmStage1.signs.drop 24).take 2
def mmmm_node_rpppmmmmmStage1Facts4 : List SFact := mmmm_node_rpppmmmmmStage1SignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmmStage1Facts3
theorem mmmm_node_rpppmmmmmStage1Signs4_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmStage1Input mmmm_node_rpppmmmmmStage1Facts3 mmmm_node_rpppmmmmmStage1SignData4 = some mmmm_node_rpppmmmmmStage1Facts4 := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage1Signs_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmStage1Input mmmm_node_rpppmmmmmStage1Facts0 mmmm_node_rpppmmmmmStage1.signs = some mmmm_node_rpppmmmmmStage1Facts4 := by
  let chunks := mmmm_node_rpppmmmmmStage1SignData1 ++ (mmmm_node_rpppmmmmmStage1SignData2 ++ (mmmm_node_rpppmmmmmStage1SignData3 ++ (mmmm_node_rpppmmmmmStage1SignData4)))
  have hSteps : chunks = mmmm_node_rpppmmmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmmm mmmm_node_rpppmmmmmStage1Input mmmm_node_rpppmmmmmStage1Facts0 steps = some mmmm_node_rpppmmmmmStage1Facts4)
    hSteps (replaySigns_compose mmmm_node_rpppmmmmmStage1Signs1_checked (replaySigns_compose mmmm_node_rpppmmmmmStage1Signs2_checked (replaySigns_compose mmmm_node_rpppmmmmmStage1Signs3_checked (mmmm_node_rpppmmmmmStage1Signs4_checked))))

theorem mmmm_node_rpppmmmmmStage1Seeds0_checked :
    (listSlice mmmm_node_rpppmmmmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmStage1Input mmmm_node_rpppmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage1Seeds1_checked :
    (listSlice mmmm_node_rpppmmmmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmStage1Input mmmm_node_rpppmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage1Seeds2_checked :
    (listSlice mmmm_node_rpppmmmmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmStage1Input mmmm_node_rpppmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage1Seeds3_checked :
    (listSlice mmmm_node_rpppmmmmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmStage1Input mmmm_node_rpppmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage1Seeds4_checked :
    (listSlice mmmm_node_rpppmmmmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmStage1Input mmmm_node_rpppmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage1Seeds5_checked :
    (listSlice mmmm_node_rpppmmmmmStage1.area.seeds (40,3)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmStage1Input mmmm_node_rpppmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage1Seeds_checked : mmmm_node_rpppmmmmmStage1.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmStage1Input mmmm_node_rpppmmmmmStage1Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmmmmStage1Seeds0_checked, mmmm_node_rpppmmmmmStage1Seeds1_checked, mmmm_node_rpppmmmmmStage1Seeds2_checked, mmmm_node_rpppmmmmmStage1Seeds3_checked, mmmm_node_rpppmmmmmStage1Seeds4_checked, mmmm_node_rpppmmmmmStage1Seeds5_checked]

def mmmm_node_rpppmmmmmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (38867) 62500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (6696822967) 31250000000))⟩,
    ⟨17, true, ((mkRat (854724197) 1562500000))⟩,
    ⟨19, true, ((mkRat (8794319489) 31250000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (408503) 1000000))⟩,
    ⟨34, true, ((mkRat (237374422441) 250000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨139, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (91457) 100000))⟩,
    ⟨17, false, ((mkRat (91457) 100000))⟩,
    ⟨18, false, ((mkRat (81922516293) 100000000000))⟩,
    ⟨34, false, ((mkRat (247256552749) 250000000000))⟩,
    ⟨37, false, ((mkRat (22626533361) 25000000000))⟩,
    ⟨39, false, ((mkRat (351723228957) 500000000000))⟩,
    ⟨47, false, ((mkRat (113809564859) 125000000000))⟩,
    ⟨48, false, ((mkRat (52358317569) 62500000000))⟩,
    ⟨137, false, ((mkRat (892071) 1000000))⟩,
    ⟨138, false, ((mkRat (637347928307) 1000000000000))⟩,
    ⟨247, false, ((mkRat (224581) 250000))⟩,
    ⟨347, false, ((mkRat (200342197251) 250000000000))⟩,
    ⟨348, false, ((mkRat (527677012527) 1000000000000))⟩,
    ⟨379, false, ((mkRat (244189271043) 500000000000))⟩,
    ⟨18, true, ((mkRat (233709) 500000))⟩,
    ⟨179, true, ((mkRat (28709) 250000))⟩,
    ⟨134, true, ((mkRat (167873) 1000000))⟩,
    ⟨178, true, ((mkRat (154023) 1000000))⟩,
    ⟨139, true, ((mkRat (14391) 100000))⟩,
    ⟨389, true, ((mkRat (4543) 40000))⟩,
    ⟨89, true, ((mkRat (2723) 25000))⟩,
    ⟨19, true, ((mkRat (142187) 500000))⟩,
    ⟨89, true, ((mkRat (153361) 1000000))⟩,
    ⟨179, true, ((mkRat (35809) 200000))⟩,
    ⟨489, true, ((mkRat (25423) 250000))⟩,
    ⟨17, true, ((mkRat (556419) 1000000))⟩,
    ⟨18, true, ((mkRat (106147) 200000))⟩,
    ⟨47, true, ((mkRat (184609) 250000))⟩,
    ⟨37, true, ((mkRat (733021) 1000000))⟩,
    ⟨49, true, ((mkRat (339051) 1000000))⟩,
    ⟨138, true, ((mkRat (70097) 200000))⟩,
    ⟨348, true, ((mkRat (308267) 1000000))⟩,
    ⟨469, true, ((mkRat (5901) 50000))⟩,
    ⟨49, false, ((mkRat (568397) 1000000))⟩,
    ⟨139, false, ((mkRat (187543) 500000))⟩,
    ⟨18, false, ((mkRat (32769) 40000))⟩,
    ⟨38, false, ((mkRat (347161) 500000))⟩,
    ⟨138, false, ((mkRat (623751) 1000000))⟩,
    ⟨178, true, ((mkRat (133) 800))⟩,
    ⟨134, true, ((mkRat (170571) 1000000))⟩,
    ⟨139, true, ((mkRat (149131) 1000000))⟩,
    ⟨389, true, ((mkRat (125343) 1000000))⟩,
    ⟨19, true, ((mkRat (38807) 125000))⟩,
    ⟨89, true, ((mkRat (78379) 500000))⟩,
    ⟨179, true, ((mkRat (45419) 250000))⟩,
    ⟨478, true, ((mkRat (182649) 1000000))⟩,
    ⟨489, true, ((mkRat (129) 1250))⟩,
    ⟨17, true, ((mkRat (146283) 250000))⟩,
    ⟨18, true, ((mkRat (280107) 500000))⟩,
    ⟨138, true, ((mkRat (183737) 500000))⟩,
    ⟨348, false, ((mkRat (13143) 25000))⟩,
    ⟨348, true, ((mkRat (321543) 1000000))⟩,
    ⟨49, false, ((mkRat (282269) 500000))⟩,
    ⟨139, false, ((mkRat (22687) 62500))⟩,
    ⟨138, false, ((mkRat (77681) 125000))⟩,
    ⟨178, true, ((mkRat (166751) 1000000))⟩,
    ⟨134, true, ((mkRat (171737) 1000000))⟩,
    ⟨139, true, ((mkRat (152183) 1000000))⟩,
    ⟨389, true, ((mkRat (127381) 1000000))⟩,
    ⟨19, true, ((mkRat (79569) 250000))⟩,
    ⟨89, true, ((mkRat (79149) 500000))⟩,
    ⟨179, true, ((mkRat (182647) 1000000))⟩,
    ⟨489, true, ((mkRat (51767) 500000))⟩,
    ⟨17, true, ((mkRat (593923) 1000000))⟩,
    ⟨18, true, ((mkRat (284787) 500000))⟩,
    ⟨138, true, ((mkRat (93141) 250000))⟩,
    ⟨348, true, ((mkRat (64783) 200000))⟩,
    ⟨49, false, ((mkRat (140697) 250000))⟩,
    ⟨139, false, ((mkRat (360223) 1000000))⟩,
    ⟨138, false, ((mkRat (15523) 25000))⟩,
    ⟨178, true, ((mkRat (20867) 125000))⟩,
    ⟨134, true, ((mkRat (172271) 1000000))⟩,
    ⟨139, true, ((mkRat (9571) 62500))⟩,
    ⟨389, true, ((mkRat (25599) 200000))⟩,
    ⟨19, true, ((mkRat (80149) 250000))⟩,
    ⟨89, true, ((mkRat (79287) 500000))⟩,
    ⟨179, true, ((mkRat (91387) 500000))⟩,
    ⟨489, true, ((mkRat (51827) 500000))⟩,
    ⟨17, true, ((mkRat (59637) 100000))⟩,
    ⟨18, true, ((mkRat (57217) 100000))⟩,
    ⟨138, true, ((mkRat (374131) 1000000))⟩,
    ⟨348, true, ((mkRat (324649) 1000000))⟩,
    ⟨49, false, ((mkRat (281237) 500000))⟩,
    ⟨139, false, ((mkRat (359647) 1000000))⟩,
    ⟨138, false, ((mkRat (620811) 1000000))⟩,
    ⟨178, true, ((mkRat (2087) 12500))⟩,
    ⟨134, true, ((mkRat (172367) 1000000))⟩,
    ⟨139, true, ((mkRat (38349) 250000))⟩,
    ⟨389, true, ((mkRat (128181) 1000000))⟩,
    ⟨19, true, ((mkRat (160587) 500000))⟩,
    ⟨89, true, ((mkRat (158659) 1000000))⟩,
    ⟨179, true, ((mkRat (36559) 200000))⟩,
    ⟨489, true, ((mkRat (103683) 1000000))⟩,
    ⟨17, true, ((mkRat (596969) 1000000))⟩,
    ⟨18, true, ((mkRat (572833) 1000000))⟩,
    ⟨138, true, ((mkRat (374577) 1000000))⟩,
    ⟨348, true, ((mkRat (5076) 15625))⟩,
    ⟨49, false, ((mkRat (281189) 500000))⟩,
    ⟨139, false, ((mkRat (359507) 1000000))⟩,
    ⟨138, false, ((mkRat (38799) 62500))⟩,
    ⟨178, true, ((mkRat (41741) 250000))⟩,
    ⟨134, true, ((mkRat (172397) 1000000))⟩,
    ⟨139, true, ((mkRat (7673) 50000))⟩,
    ⟨389, true, ((mkRat (128233) 1000000))⟩,
    ⟨19, true, ((mkRat (321329) 1000000))⟩,
    ⟨89, true, ((mkRat (39671) 250000))⟩,
    ⟨179, true, ((mkRat (182801) 1000000))⟩,
    ⟨489, true, ((mkRat (103691) 1000000))⟩,
    ⟨17, true, ((mkRat (59713) 100000))⟩,
    ⟨18, true, ((mkRat (573013) 1000000))⟩,
    ⟨138, true, ((mkRat (374693) 1000000))⟩,
    ⟨348, true, ((mkRat (81231) 250000))⟩,
    ⟨379, true, ((mkRat (314233) 1000000))⟩,
    ⟨49, false, ((mkRat (562349) 1000000))⟩,
    ⟨139, false, ((mkRat (35947) 100000))⟩,
    ⟨679, true, ((mkRat (15329) 125000))⟩,
    ⟨479, true, ((mkRat (205197) 1000000))⟩,
    ⟨138, false, ((mkRat (620777) 1000000))⟩,
    ⟨178, true, ((mkRat (33393) 200000))⟩,
    ⟨467, true, ((mkRat (445849) 1000000))⟩,
    ⟨134, true, ((mkRat (34481) 200000))⟩,
    ⟨46, true, ((mkRat (34899) 125000))⟩,
    ⟨139, true, ((mkRat (153477) 1000000))⟩,
    ⟨389, true, ((mkRat (64123) 500000))⟩,
    ⟨19, true, ((mkRat (321371) 1000000))⟩,
    ⟨89, true, ((mkRat (158691) 1000000))⟩,
    ⟨179, true, ((mkRat (182803) 1000000))⟩,
    ⟨489, true, ((mkRat (51847) 500000))⟩,
    ⟨17, true, ((mkRat (298587) 500000))⟩,
    ⟨18, true, ((mkRat (286531) 500000))⟩,
    ⟨138, true, ((mkRat (374723) 1000000))⟩,
    ⟨348, true, ((mkRat (16247) 50000))⟩,
    ⟨346, true, ((mkRat (114083) 1000000))⟩,
    ⟨49, false, ((mkRat (562341) 1000000))⟩,
    ⟨139, false, ((mkRat (17973) 50000))⟩,
    ⟨367, true, ((mkRat (149811) 1000000))⟩,
    ⟨138, false, ((mkRat (24831) 40000))⟩,
    ⟨178, true, ((mkRat (83483) 500000))⟩,
    ⟨134, true, ((mkRat (21551) 125000))⟩,
    ⟨139, true, ((mkRat (76741) 500000))⟩,
    ⟨389, true, ((mkRat (513) 4000))⟩,
    ⟨19, true, ((mkRat (321383) 1000000))⟩,
    ⟨89, true, ((mkRat (158693) 1000000))⟩,
    ⟨179, true, ((mkRat (45701) 250000))⟩,
    ⟨17, true, ((mkRat (597187) 1000000))⟩,
    ⟨18, true, ((mkRat (143269) 250000))⟩,
    ⟨138, true, ((mkRat (93683) 250000))⟩,
    ⟨379, true, ((mkRat (1257) 4000))⟩,
    ⟨679, true, ((mkRat (24527) 200000))⟩,
    ⟨479, true, ((mkRat (102601) 500000))⟩,
    ⟨467, true, ((mkRat (445857) 1000000))⟩,
    ⟨139, true, ((mkRat (153483) 1000000))⟩,
    ⟨389, true, ((mkRat (128251) 1000000))⟩,
    ⟨19, true, ((mkRat (160693) 500000))⟩,
    ⟨18, true, ((mkRat (573079) 1000000))⟩,
    ⟨348, true, ((mkRat (64989) 200000))⟩,
    ⟨379, true, ((mkRat (314251) 1000000))⟩,
    ⟨19, true, ((mkRat (321387) 1000000))⟩,
    ⟨18, true, ((mkRat (14327) 25000))⟩]
theorem mmmm_node_rpppmmmmmStage1Records_eq : mmmm_node_rpppmmmmmStage1Records = mmmm_node_rpppmmmmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rpppmmmmmStage1Area0_checked :
    mmmm_node_rpppmmmmmStage1.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage1Input mmmm_node_rpppmmmmmStage1Facts4 mmmm_node_rpppmmmmmStage1Records (0,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage1Area1_checked :
    mmmm_node_rpppmmmmmStage1.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage1Input mmmm_node_rpppmmmmmStage1Facts4 mmmm_node_rpppmmmmmStage1Records (12,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage1Area2_checked :
    mmmm_node_rpppmmmmmStage1.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage1Input mmmm_node_rpppmmmmmStage1Facts4 mmmm_node_rpppmmmmmStage1Records (24,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage1Area3_checked :
    mmmm_node_rpppmmmmmStage1.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage1Input mmmm_node_rpppmmmmmStage1Facts4 mmmm_node_rpppmmmmmStage1Records (36,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage1Area4_checked :
    mmmm_node_rpppmmmmmStage1.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage1Input mmmm_node_rpppmmmmmStage1Facts4 mmmm_node_rpppmmmmmStage1Records (48,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage1Area5_checked :
    mmmm_node_rpppmmmmmStage1.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage1Input mmmm_node_rpppmmmmmStage1Facts4 mmmm_node_rpppmmmmmStage1Records (60,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage1Area6_checked :
    mmmm_node_rpppmmmmmStage1.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage1Input mmmm_node_rpppmmmmmStage1Facts4 mmmm_node_rpppmmmmmStage1Records (72,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage1Area7_checked :
    mmmm_node_rpppmmmmmStage1.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage1Input mmmm_node_rpppmmmmmStage1Facts4 mmmm_node_rpppmmmmmStage1Records (84,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage1Area8_checked :
    mmmm_node_rpppmmmmmStage1.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage1Input mmmm_node_rpppmmmmmStage1Facts4 mmmm_node_rpppmmmmmStage1Records (96,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage1Area9_checked :
    mmmm_node_rpppmmmmmStage1.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage1Input mmmm_node_rpppmmmmmStage1Facts4 mmmm_node_rpppmmmmmStage1Records (108,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage1Area10_checked :
    mmmm_node_rpppmmmmmStage1.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage1Input mmmm_node_rpppmmmmmStage1Facts4 mmmm_node_rpppmmmmmStage1Records (120,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage1Area11_checked :
    mmmm_node_rpppmmmmmStage1.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage1Input mmmm_node_rpppmmmmmStage1Facts4 mmmm_node_rpppmmmmmStage1Records (132,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage1Area12_checked :
    mmmm_node_rpppmmmmmStage1.area.checkSlice .mmmm mmmm_node_rpppmmmmmStage1Input mmmm_node_rpppmmmmmStage1Facts4 mmmm_node_rpppmmmmmStage1Records (144,1) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage1Area_checked :
    mmmm_node_rpppmmmmmStage1.area.check .mmmm mmmm_node_rpppmmmmmStage1Input mmmm_node_rpppmmmmmStage1Facts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rpppmmmmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 1)] mmmm_node_rpppmmmmmStage1Records_eq (by decide +kernel) mmmm_node_rpppmmmmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmmmmStage1Area0_checked, mmmm_node_rpppmmmmmStage1Area1_checked, mmmm_node_rpppmmmmmStage1Area2_checked, mmmm_node_rpppmmmmmStage1Area3_checked, mmmm_node_rpppmmmmmStage1Area4_checked, mmmm_node_rpppmmmmmStage1Area5_checked, mmmm_node_rpppmmmmmStage1Area6_checked, mmmm_node_rpppmmmmmStage1Area7_checked, mmmm_node_rpppmmmmmStage1Area8_checked, mmmm_node_rpppmmmmmStage1Area9_checked, mmmm_node_rpppmmmmmStage1Area10_checked, mmmm_node_rpppmmmmmStage1Area11_checked, mmmm_node_rpppmmmmmStage1Area12_checked]

theorem mmmm_node_rpppmmmmmStage1Factors0_checked :
    (listSlice mmmm_node_rpppmmmmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmmmmmStage1Input mmmm_node_rpppmmmmmStage1Facts4 mmmm_node_rpppmmmmmStage1Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage1Factors1_checked :
    (listSlice mmmm_node_rpppmmmmmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmmmmmStage1Input mmmm_node_rpppmmmmmStage1Facts4 mmmm_node_rpppmmmmmStage1Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage1Factors_checked : mmmm_node_rpppmmmmmStage1.coordinate.factors.all (CoordinateFactor.check .mmmm mmmm_node_rpppmmmmmStage1Input mmmm_node_rpppmmmmmStage1Facts4 mmmm_node_rpppmmmmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmmmmStage1Factors0_checked, mmmm_node_rpppmmmmmStage1Factors1_checked]

def mmmm_node_rpppmmmmmStage1CutData1 : List Cut := (mmmm_node_rpppmmmmmStage1.coordinate.updates.drop 0).take 5
def mmmm_node_rpppmmmmmStage1CutBox1 : Box := [((mkRat (38867) 62500), (mkRat (91457) 100000)), ((mkRat (408879) 1000000), (mkRat (430693) 500000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (172301) 500000), (mkRat (104121) 125000)), ((mkRat (8137) 62500), (mkRat (31857) 62500)), ((mkRat (21991) 25000), 1), ((mkRat (440239) 500000), 1), ((mkRat (82777) 125000), (mkRat (895749) 1000000)), ((mkRat (142649) 250000), (mkRat (99857) 125000)), ((mkRat (226267) 500000), (mkRat (5193) 8000)), ((mkRat (559887) 1000000), (mkRat (23509) 31250))]
theorem mmmm_node_rpppmmmmmStage1Cut1_checked : fastRefineBox (mmmm_node_rpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmStage1Input mmmm_node_rpppmmmmmStage1CutData1 = some mmmm_node_rpppmmmmmStage1CutBox1 := by
  decide +kernel

def mmmm_node_rpppmmmmmStage1CutData2 : List Cut := (mmmm_node_rpppmmmmmStage1.coordinate.updates.drop 5).take 5
def mmmm_node_rpppmmmmmStage1CutBox2 : Box := [((mkRat (38867) 62500), (mkRat (228639) 250000)), ((mkRat (408879) 1000000), (mkRat (430693) 500000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (172301) 500000), (mkRat (416029) 500000)), ((mkRat (8137) 62500), (mkRat (503673) 1000000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (82777) 125000), (mkRat (895749) 1000000)), ((mkRat (142649) 250000), (mkRat (99857) 125000)), ((mkRat (226267) 500000), (mkRat (5193) 8000)), ((mkRat (559887) 1000000), (mkRat (23509) 31250))]
theorem mmmm_node_rpppmmmmmStage1Cut2_checked : fastRefineBox (mmmm_node_rpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmStage1CutBox1 mmmm_node_rpppmmmmmStage1CutData2 = some mmmm_node_rpppmmmmmStage1CutBox2 := by
  decide +kernel

def mmmm_node_rpppmmmmmStage1CutData3 : List Cut := (mmmm_node_rpppmmmmmStage1.coordinate.updates.drop 10).take 5
def mmmm_node_rpppmmmmmStage1CutBox3 : Box := [((mkRat (639777) 1000000), (mkRat (228639) 250000)), ((mkRat (408879) 1000000), (mkRat (430693) 500000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (172301) 500000), (mkRat (416029) 500000)), ((mkRat (8137) 62500), (mkRat (503673) 1000000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (134143) 200000), (mkRat (895749) 1000000)), ((mkRat (114643) 200000), (mkRat (199169) 250000)), ((mkRat (226267) 500000), (mkRat (129543) 200000)), ((mkRat (559887) 1000000), (mkRat (23509) 31250))]
theorem mmmm_node_rpppmmmmmStage1Cut3_checked : fastRefineBox (mmmm_node_rpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmStage1CutBox2 mmmm_node_rpppmmmmmStage1CutData3 = some mmmm_node_rpppmmmmmStage1CutBox3 := by
  decide +kernel

def mmmm_node_rpppmmmmmStage1CutData4 : List Cut := (mmmm_node_rpppmmmmmStage1.coordinate.updates.drop 15).take 5
def mmmm_node_rpppmmmmmStage1CutBox4 : Box := [((mkRat (639777) 1000000), (mkRat (228639) 250000)), ((mkRat (408879) 1000000), (mkRat (430693) 500000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (173577) 500000), (mkRat (416029) 500000)), ((mkRat (1631) 12500), (mkRat (503673) 1000000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (134143) 200000), (mkRat (895749) 1000000)), ((mkRat (114643) 200000), (mkRat (199169) 250000)), ((mkRat (227699) 500000), (mkRat (129543) 200000)), ((mkRat (112263) 200000), (mkRat (750803) 1000000))]
theorem mmmm_node_rpppmmmmmStage1Cut4_checked : fastRefineBox (mmmm_node_rpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmStage1CutBox3 mmmm_node_rpppmmmmmStage1CutData4 = some mmmm_node_rpppmmmmmStage1CutBox4 := by
  decide +kernel

def mmmm_node_rpppmmmmmStage1CutData5 : List Cut := (mmmm_node_rpppmmmmmStage1.coordinate.updates.drop 20).take 5
def mmmm_node_rpppmmmmmStage1CutBox5 : Box := [((mkRat (639777) 1000000), (mkRat (228639) 250000)), ((mkRat (408897) 1000000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (173577) 500000), (mkRat (416029) 500000)), ((mkRat (1631) 12500), (mkRat (503673) 1000000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (134143) 200000), (mkRat (895749) 1000000)), ((mkRat (114643) 200000), (mkRat (199169) 250000)), ((mkRat (114273) 250000), (mkRat (129543) 200000)), ((mkRat (112263) 200000), (mkRat (375303) 500000))]
theorem mmmm_node_rpppmmmmmStage1Cut5_checked : fastRefineBox (mmmm_node_rpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmStage1CutBox4 mmmm_node_rpppmmmmmStage1CutData5 = some mmmm_node_rpppmmmmmStage1CutBox5 := by
  decide +kernel

def mmmm_node_rpppmmmmmStage1CutData6 : List Cut := (mmmm_node_rpppmmmmmStage1.coordinate.updates.drop 25).take 2
def mmmm_node_rpppmmmmmStage1CutBox6 : Box := [((mkRat (639777) 1000000), (mkRat (228639) 250000)), ((mkRat (408897) 1000000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (173577) 500000), (mkRat (416029) 500000)), ((mkRat (1631) 12500), (mkRat (503673) 1000000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (134143) 200000), (mkRat (895749) 1000000)), ((mkRat (114643) 200000), (mkRat (796607) 1000000)), ((mkRat (114273) 250000), (mkRat (129543) 200000)), ((mkRat (112263) 200000), (mkRat (150109) 200000))]
theorem mmmm_node_rpppmmmmmStage1Cut6_checked : fastRefineBox (mmmm_node_rpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmStage1CutBox5 mmmm_node_rpppmmmmmStage1CutData6 = some mmmm_node_rpppmmmmmStage1CutBox6 := by
  decide +kernel

theorem mmmm_node_rpppmmmmmStage1Cuts_checked :
    fastRefineBox (mmmm_node_rpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmStage1Input mmmm_node_rpppmmmmmStage1.coordinate.updates = some mmmm_node_rpppmmmmmStage1.coordinate.final := by
  let chunks := mmmm_node_rpppmmmmmStage1CutData1 ++ (mmmm_node_rpppmmmmmStage1CutData2 ++ (mmmm_node_rpppmmmmmStage1CutData3 ++ (mmmm_node_rpppmmmmmStage1CutData4 ++ (mmmm_node_rpppmmmmmStage1CutData5 ++ (mmmm_node_rpppmmmmmStage1CutData6)))))
  have hUpdates : chunks = mmmm_node_rpppmmmmmStage1.coordinate.updates := by rfl
  have hFinal : mmmm_node_rpppmmmmmStage1CutBox6 = mmmm_node_rpppmmmmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmmm_node_rpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmStage1Input updates = some mmmm_node_rpppmmmmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmmm_node_rpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose mmmm_node_rpppmmmmmStage1Cut1_checked (fastRefineBox_compose mmmm_node_rpppmmmmmStage1Cut2_checked (fastRefineBox_compose mmmm_node_rpppmmmmmStage1Cut3_checked (fastRefineBox_compose mmmm_node_rpppmmmmmStage1Cut4_checked (fastRefineBox_compose mmmm_node_rpppmmmmmStage1Cut5_checked (mmmm_node_rpppmmmmmStage1Cut6_checked)))))))

theorem mmmm_node_rpppmmmmmStage1Coordinate_checked :
    mmmm_node_rpppmmmmmStage1.coordinate.check .mmmm mmmm_node_rpppmmmmmStage1Input mmmm_node_rpppmmmmmStage1Facts4 mmmm_node_rpppmmmmmStage1Records = true := by
  exact CoordinateStage.check_of_parts mmmm_node_rpppmmmmmStage1Factors_checked mmmm_node_rpppmmmmmStage1Cuts_checked

theorem mmmm_node_rpppmmmmmStage1_checked : mmmm_node_rpppmmmmmStage1.check .mmmm mmmm_node_rpppmmmmmStage1Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))) = true := by
  exact Stage.check_of_parts mmmm_node_rpppmmmmmStage1Signs_checked mmmm_node_rpppmmmmmStage1Area_checked (mmmm_node_rpppmmmmmStage1Records_eq ▸ mmmm_node_rpppmmmmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
