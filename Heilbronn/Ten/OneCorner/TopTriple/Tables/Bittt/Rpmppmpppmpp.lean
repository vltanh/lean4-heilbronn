module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmppmpppmpp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmppmpppmppStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-1328863047) 12500000000)),
    .box (0, 3, 9) true ((mkRat (-19387029151) 40000000000)),
    .box (0, 4, 5) false ((mkRat (-46966071293) 250000000000)),
    .box (0, 4, 6) false ((mkRat (-28426352429) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-9940667077) 62500000000)),
    .box (0, 5, 8) true ((mkRat (303296897) 125000000000)),
    .box (0, 5, 9) true ((mkRat (-19865304823) 500000000000)),
    .box (0, 6, 9) true ((mkRat (74255900997) 1000000000000)),
    .box (0, 7, 9) true ((mkRat (-116885273343) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-9287273473) 62500000000)),
    .box (1, 3, 5) false ((mkRat (-8533583937) 125000000000)),
    .box (1, 3, 9) true ((mkRat (1578105083) 250000000000)),
    .box (1, 5, 6) true ((mkRat (-12632414663) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-25264554387) 100000000000)),
    .box (1, 5, 8) true ((mkRat (-52822977217) 250000000000)),
    .box (1, 5, 9) true ((mkRat (-146772012997) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-408336443) 100000000000)),
    .box (1, 6, 9) true ((mkRat (4180354143) 250000000000)),
    .box (2, 4, 9) false ((mkRat (2697168247) 50000000000)),
    .box (2, 5, 6) false ((mkRat (10151231789) 250000000000)),
    .box (2, 5, 7) false ((mkRat (-3837423933) 500000000000)),
    .box (2, 5, 8) false ((mkRat (8156670089) 200000000000)),
    .box (2, 5, 9) false ((mkRat (34267929563) 500000000000)),
    .box (2, 6, 7) false ((mkRat (7013254199) 500000000000)),
    .box (2, 7, 9) true ((mkRat (-16755467177) 100000000000)),
    .box (3, 4, 5) true ((mkRat (-172069070781) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-106469827093) 500000000000)),
    .box (3, 5, 9) false ((mkRat (-234598032809) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-78223309) 125000000000)),
    .box (4, 5, 7) true ((mkRat (-42184903227) 100000000000)),
    .box (4, 5, 9) true ((mkRat (-11135727047) 500000000000)),
    .box (4, 6, 7) true ((mkRat (-38742946821) 500000000000)),
    .box (4, 6, 9) true ((mkRat (70762825257) 1000000000000)),
    .box (5, 7, 9) true ((mkRat (-91480032803) 1000000000000)),
    .box (6, 7, 9) true ((mkRat (-4219860951) 1000000000000)),
    .box (6, 8, 9) true ((mkRat (41072330087) 500000000000)),
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 8, ((0, 6, 8), true)⟩ 7 8 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(4, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (229577) 500000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (94683753379) 500000000000))),
    (.floor (0, 1, 8) false, ((mkRat (124859813413) 500000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (91633768717) 100000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 4, 5) false, ((mkRat (46966071293) 250000000000))),
    (.floor (0, 4, 6) false, ((mkRat (28426352429) 100000000000))),
    (.floor (0, 4, 7) false, ((mkRat (359946486961) 500000000000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (172069070781) 500000000000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 5, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (814272004959) 1000000000000))),
    (.cap (0, 1, 4) false .box, ((mkRat (96217199187) 500000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (494690477431) 500000000000))),
    (.cap (0, 3, 6) true .box, ((mkRat (564383614939) 1000000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (943359850733) 1000000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (829003477929) 1000000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (248957965009) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (470688802657) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (40007354027) 50000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (67913034647) 125000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (687318290651) 1000000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (426667246221) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (8714970953) 12500000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (68631902757) 100000000000))),
    (.cap (3, 5, 9) false .box, ((mkRat (28945316559) 50000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (388623997273) 500000000000))),
    (.cap (5, 7, 8) true .box, ((mkRat (267593219149) 500000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [51, 7, 11], ⟨areaIndex (3, 4, 5), false, ((mkRat (708517) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [56, 38, 16], ⟨areaIndex (0, 4, 6), false, ((mkRat (284689) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [64, 38, 44], ⟨areaIndex (4, 5, 6), false, ((mkRat (6332) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 6⟩), [7, 2, 0, 14, 52], ⟨areaIndex (0, 1, 5), true, ((mkRat (6679) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [6, 14, 7, 12, 52], ⟨areaIndex (0, 4, 5), true, ((mkRat (49459) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [6, 15, 7, 13, 55], ⟨areaIndex (0, 3, 7), true, ((mkRat (76403) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 8⟩), [9, 14, 7, 17, 52], ⟨areaIndex (0, 5, 8), true, ((mkRat (129683) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [10, 14, 7, 18, 52], ⟨areaIndex (0, 5, 9), true, ((mkRat (129683) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [32, 13, 42, 6, 58], ⟨areaIndex (3, 4, 7), true, ((mkRat (280081) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [32, 13, 42, 6, 61], ⟨areaIndex (0, 4, 9), true, ((mkRat (109129) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [32, 36, 29, 42, 61], ⟨areaIndex (4, 5, 9), true, ((mkRat (69239) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [29, 15, 36, 7, 55], ⟨areaIndex (3, 5, 7), true, ((mkRat (193901) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [30, 17, 39, 8, 67], ⟨areaIndex (3, 6, 8), true, ((mkRat (75951) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [38, 45, 39, 44, 68], ⟨areaIndex (6, 7, 8), true, ((mkRat (64027) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 5, 6⟩), [36, 16, 38, 15, 56], ⟨areaIndex (5, 6, 7), true, ((mkRat (24031) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [32, 19, 42, 10, 58], ⟨areaIndex (3, 7, 9), true, ((mkRat (166553) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [45, 71, 78, 15, 33, 16, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (12457) 125000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [45, 13, 39, 15, 37, 16, 59], ⟨areaIndex (4, 5, 6), true, ((mkRat (172909) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 4 5 7), [70, 26, 36, 3, 15, 24, 56], ⟨areaIndex (1, 5, 8), true, ((mkRat (212829) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [14, 31, 45, 6, 72, 30, 66], ⟨areaIndex (0, 6, 8), true, ((mkRat (86961) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [9, 42, 20, 74, 10, 41, 56], ⟨areaIndex (3, 8, 9), true, ((mkRat (20599) 125000))⟩⟩,
    ⟨.relation (.six 4 7 0 5 8 9), [72, 42, 20, 36, 73, 41, 56], ⟨areaIndex (5, 8, 9), true, ((mkRat (11773) 125000))⟩⟩,
    ⟨.relation (.six 5 8 0 3 6 9), [8, 87, 34, 72, 10, 45, 62], ⟨areaIndex (0, 6, 9), true, ((mkRat (1499) 10000))⟩⟩,
    ⟨.relation (.six 5 8 1 3 4 6), [22, 45, 30, 84, 23, 37, 62], ⟨areaIndex (1, 4, 6), true, ((mkRat (104451) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 5 7), [70, 48, 36, 20, 15, 43, 56], ⟨areaIndex (5, 8, 9), true, ((mkRat (97293) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [51, 7, 70], ⟨areaIndex (3, 4, 5), false, ((mkRat (139709) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [82, 7, 14], ⟨areaIndex (0, 3, 6), true, ((mkRat (35707) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [77, 7, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (379901) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [43, 75, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (202129) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [16, 88, 46], ⟨areaIndex (0, 7, 9), true, ((mkRat (3359) 10000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [30, 23, 89], ⟨areaIndex (1, 3, 4), true, ((mkRat (290451) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [32, 81, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (352553) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 86, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (43849) 125000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [64, 83, 80], ⟨areaIndex (4, 6, 7), false, ((mkRat (101643) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [43, 76, 90], ⟨areaIndex (4, 5, 8), true, ((mkRat (328771) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [80, 45, 79], ⟨areaIndex (5, 7, 8), true, ((mkRat (158589) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [49, 21, 5, 69, 92, 23, 28], ⟨areaIndex (3, 5, 6), true, ((mkRat (115003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [51, 30, 12, 92, 9, 98], ⟨areaIndex (3, 6, 8), true, ((mkRat (41629) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 9, true⟩, [52, 102, 14, 7, 10, 88], ⟨areaIndex (0, 5, 9), true, ((mkRat (139059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [52, 102, 14, 7, 1, 96, 89], ⟨areaIndex (1, 4, 5), true, ((mkRat (127423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [52, 102, 14, 7, 67, 30], ⟨areaIndex (4, 5, 6), false, ((mkRat (45801) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [52, 102, 14, 7, 20, 86, 47], ⟨areaIndex (5, 8, 9), true, ((mkRat (104829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [56, 42, 95, 75, 56], ⟨areaIndex (0, 4, 9), false, ((mkRat (256239) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 5, 6, false⟩, [57, 43, 20, 75, 14, 83, 45], ⟨areaIndex (5, 6, 9), true, ((mkRat (102287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [62, 45, 103, 102, 6, 70, 94], ⟨areaIndex (0, 4, 6), true, ((mkRat (164893) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [62, 45, 103, 102, 10, 104, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (185613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 1, 4, true⟩, [63, 109, 34, 102, 96, 105, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (133417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 7, 8, false⟩, [63, 109, 34, 102, 35, 101, 48], ⟨areaIndex (6, 7, 8), true, ((mkRat (129013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [99, 46, 42, 40, 83, 36], ⟨areaIndex (4, 5, 9), true, ((mkRat (79319) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [65, 113, 45, 80, 36, 100], ⟨areaIndex (4, 5, 6), true, ((mkRat (179647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [65, 113, 45, 80, 64, 41], ⟨areaIndex (4, 6, 7), false, ((mkRat (485881) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 6) 5), [102, 7, 14], ⟨areaIndex (0, 3, 6), true, ((mkRat (301003) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [54, 34, 111], ⟨areaIndex (0, 3, 6), false, ((mkRat (550391) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [16, 85, 113], ⟨areaIndex (0, 7, 8), true, ((mkRat (79187) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [16, 111, 46], ⟨areaIndex (0, 7, 9), true, ((mkRat (371613) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [30, 23, 112], ⟨areaIndex (1, 3, 4), true, ((mkRat (319417) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [30, 102, 115], ⟨areaIndex (3, 4, 5), true, ((mkRat (7753) 20000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 6), [102, 103, 45], ⟨areaIndex (3, 5, 8), true, ((mkRat (374519) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [43, 114, 107], ⟨areaIndex (4, 5, 8), true, ((mkRat (356467) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [6, 14, 7, 110, 118], ⟨areaIndex (0, 4, 5), true, ((mkRat (105279) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 8⟩), [9, 14, 7, 85, 118], ⟨areaIndex (0, 5, 8), true, ((mkRat (146653) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 9⟩), [32, 117, 30, 10, 51], ⟨areaIndex (3, 6, 9), true, ((mkRat (11691) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [42, 115, 36, 40, 116], ⟨areaIndex (4, 5, 9), true, ((mkRat (8361) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [122, 15, 36, 7, 55], ⟨areaIndex (3, 5, 7), true, ((mkRat (50507) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 8⟩), [36, 45, 124, 80, 65], ⟨areaIndex (4, 5, 6), true, ((mkRat (184621) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [38, 45, 39, 80, 106], ⟨areaIndex (6, 7, 8), true, ((mkRat (144007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [32, 120, 42, 10, 108], ⟨areaIndex (3, 7, 9), true, ((mkRat (96689) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [30, 119, 39, 93, 98, 16, 56], ⟨areaIndex (3, 6, 8), true, ((mkRat (186363) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [45, 93, 133, 15, 123, 16, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (25459) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [14, 98, 45, 6, 126, 30, 91], ⟨areaIndex (0, 6, 8), true, ((mkRat (94111) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [16, 32, 120, 30, 111, 97, 51], ⟨areaIndex (6, 7, 9), true, ((mkRat (109813) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [9, 42, 20, 97, 10, 41, 56], ⟨areaIndex (3, 8, 9), true, ((mkRat (171951) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [134, 7, 14], ⟨areaIndex (0, 3, 6), true, ((mkRat (62659) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [129, 7, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (97007) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [127, 54, 111], ⟨areaIndex (0, 3, 6), false, ((mkRat (549863) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [16, 135, 131], ⟨areaIndex (0, 7, 8), true, ((mkRat (425229) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [16, 111, 136], ⟨areaIndex (0, 7, 9), true, ((mkRat (194213) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [30, 134, 130], ⟨areaIndex (3, 4, 5), true, ((mkRat (101229) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [32, 132, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (189689) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 137, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (357951) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [134, 133, 45], ⟨areaIndex (3, 5, 8), true, ((mkRat (203329) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [43, 128, 107], ⟨areaIndex (4, 5, 8), true, ((mkRat (365049) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [42, 40, 136], ⟨areaIndex (4, 6, 7), true, ((mkRat (295813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [51, 143, 125, 7, 51], ⟨areaIndex (0, 4, 5), false, ((mkRat (98293) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [51, 30, 110, 138, 10, 32], ⟨areaIndex (3, 6, 9), true, ((mkRat (94683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [140, 134, 14, 7, 6, 110], ⟨areaIndex (0, 4, 5), true, ((mkRat (5269) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 9, true⟩, [140, 134, 14, 7, 10, 111], ⟨areaIndex (0, 5, 9), true, ((mkRat (148771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [140, 134, 14, 7, 67, 30], ⟨areaIndex (4, 5, 6), false, ((mkRat (45131) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [140, 134, 14, 7, 20, 137, 47], ⟨areaIndex (5, 8, 9), true, ((mkRat (106353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [54, 150, 111, 138, 1, 121, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (71847) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [56, 148, 16, 110, 56], ⟨areaIndex (0, 4, 6), false, ((mkRat (110513) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [56, 148, 16, 110, 15, 36], ⟨areaIndex (5, 6, 7), true, ((mkRat (12223) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [56, 42, 142, 75, 56], ⟨areaIndex (0, 4, 9), false, ((mkRat (28747) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [56, 42, 142, 75, 139, 144], ⟨areaIndex (3, 7, 9), true, ((mkRat (19487) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [62, 45, 133, 134, 6, 151, 94], ⟨areaIndex (0, 4, 6), true, ((mkRat (171129) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [62, 45, 133, 134, 10, 152, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (94791) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [116, 136, 42, 40, 130, 36], ⟨areaIndex (4, 5, 9), true, ((mkRat (42043) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [65, 131, 45, 157, 36, 147], ⟨areaIndex (4, 5, 6), true, ((mkRat (37459) 200000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [65, 131, 45, 157, 64, 41], ⟨areaIndex (4, 6, 7), false, ((mkRat (241591) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [51, 7, 151], ⟨areaIndex (3, 4, 5), false, ((mkRat (685621) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [54, 150, 161], ⟨areaIndex (0, 3, 6), false, ((mkRat (544739) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [148, 160, 16], ⟨areaIndex (0, 4, 7), true, ((mkRat (731071) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [16, 161, 136], ⟨areaIndex (0, 7, 9), true, ((mkRat (78479) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [30, 23, 155], ⟨areaIndex (1, 3, 4), true, ((mkRat (164847) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [30, 134, 163], ⟨areaIndex (3, 4, 5), true, ((mkRat (40759) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [32, 159, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (38087) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [43, 162, 154], ⟨areaIndex (4, 5, 8), true, ((mkRat (14701) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [6, 14, 7, 160, 166], ⟨areaIndex (0, 4, 5), true, ((mkRat (26859) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 8⟩), [9, 14, 7, 135, 166], ⟨areaIndex (0, 5, 8), true, ((mkRat (18827) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [10, 14, 7, 161, 166], ⟨areaIndex (0, 5, 9), true, ((mkRat (2357) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [32, 167, 42, 6, 61], ⟨areaIndex (0, 4, 9), true, ((mkRat (219749) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [42, 163, 36, 40, 164], ⟨areaIndex (4, 5, 9), true, ((mkRat (84813) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [170, 15, 36, 7, 149], ⟨areaIndex (3, 5, 7), true, ((mkRat (104227) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 8⟩), [36, 45, 172, 157, 65], ⟨areaIndex (4, 5, 6), true, ((mkRat (187747) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [148, 45, 39, 157, 153], ⟨areaIndex (6, 7, 8), true, ((mkRat (151759) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [32, 168, 42, 10, 158], ⟨areaIndex (3, 7, 9), true, ((mkRat (219663) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [30, 141, 39, 139, 145, 16, 56], ⟨areaIndex (3, 6, 8), true, ((mkRat (48093) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [45, 139, 182, 15, 146, 16, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (133557) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [14, 145, 45, 6, 174, 30, 165], ⟨areaIndex (0, 6, 8), true, ((mkRat (96639) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [16, 32, 168, 30, 161, 171, 51], ⟨areaIndex (6, 7, 9), true, ((mkRat (118607) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [9, 42, 20, 171, 10, 41, 56], ⟨areaIndex (3, 8, 9), true, ((mkRat (174749) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [169, 51, 50], ⟨areaIndex (0, 1, 3), false, ((mkRat (426061) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [51, 7, 173], ⟨areaIndex (3, 4, 5), false, ((mkRat (681509) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [183, 7, 14], ⟨areaIndex (0, 3, 6), true, ((mkRat (319557) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [178, 7, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (197227) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [182, 189, 184], ⟨areaIndex (0, 3, 8), true, ((mkRat (705207) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [43, 176, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (405749) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [16, 161, 185], ⟨areaIndex (0, 7, 9), true, ((mkRat (401189) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [30, 183, 179], ⟨areaIndex (3, 4, 5), true, ((mkRat (12947) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [32, 181, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (405663) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 186, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (360749) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [183, 182, 45], ⟨areaIndex (3, 5, 8), true, ((mkRat (418929) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [43, 177, 154], ⟨areaIndex (4, 5, 8), true, ((mkRat (368979) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [42, 40, 185], ⟨areaIndex (4, 6, 7), true, ((mkRat (304607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [51, 194, 173, 7, 51], ⟨areaIndex (0, 4, 5), false, ((mkRat (482077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [51, 30, 160, 189, 10, 32], ⟨areaIndex (3, 6, 9), true, ((mkRat (11909) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [166, 183, 14, 7, 156, 30], ⟨areaIndex (4, 5, 6), false, ((mkRat (21751) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [166, 183, 14, 7, 20, 186, 47], ⟨areaIndex (5, 8, 9), true, ((mkRat (26739) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [54, 201, 161, 189, 1, 169, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (18391) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [56, 199, 16, 160, 56], ⟨areaIndex (0, 4, 6), false, ((mkRat (543771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [56, 199, 16, 160, 15, 36], ⟨areaIndex (5, 6, 7), true, ((mkRat (98653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [56, 42, 193, 176, 56], ⟨areaIndex (0, 4, 9), false, ((mkRat (447189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [62, 45, 182, 183, 6, 173, 192], ⟨areaIndex (0, 4, 6), true, ((mkRat (86767) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [62, 45, 182, 183, 10, 175, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (190653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [164, 185, 42, 40, 179, 36], ⟨areaIndex (4, 5, 9), true, ((mkRat (169713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [65, 180, 45, 206, 36, 198], ⟨areaIndex (4, 5, 6), true, ((mkRat (47153) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [65, 180, 45, 206, 64, 41], ⟨areaIndex (4, 6, 7), false, ((mkRat (481769) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [54, 201, 209], ⟨areaIndex (0, 3, 6), false, ((mkRat (543079) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [199, 208, 16], ⟨areaIndex (0, 4, 7), true, ((mkRat (29787) 40000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [16, 209, 185], ⟨areaIndex (0, 7, 9), true, ((mkRat (20113) 50000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [30, 23, 204], ⟨areaIndex (1, 3, 4), true, ((mkRat (41641) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [30, 183, 211], ⟨areaIndex (3, 4, 5), true, ((mkRat (415169) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [43, 210, 203], ⟨areaIndex (4, 5, 8), true, ((mkRat (369669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [6, 14, 7, 208, 213], ⟨areaIndex (0, 4, 5), true, ((mkRat (6761) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [10, 14, 7, 209, 213], ⟨areaIndex (0, 5, 9), true, ((mkRat (151493) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [32, 214, 42, 6, 61], ⟨areaIndex (0, 4, 9), true, ((mkRat (55391) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [42, 211, 36, 40, 212], ⟨areaIndex (4, 5, 9), true, ((mkRat (85189) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [217, 15, 36, 7, 200], ⟨areaIndex (3, 5, 7), true, ((mkRat (8559) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [218, 14, 219, 45, 202], ⟨areaIndex (0, 5, 8), true, ((mkRat (156601) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 8⟩), [36, 45, 218, 206, 65], ⟨areaIndex (4, 5, 6), true, ((mkRat (188739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [30, 184, 39, 189, 205], ⟨areaIndex (3, 6, 8), true, ((mkRat (39403) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [199, 45, 39, 206, 202], ⟨areaIndex (6, 7, 8), true, ((mkRat (20061) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [32, 215, 42, 10, 207], ⟨areaIndex (3, 7, 9), true, ((mkRat (14249) 62500))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [45, 190, 226, 15, 197, 16, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (27343) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [216, 5, 6, 21, 1, 27, 187], ⟨areaIndex (2, 4, 5), true, ((mkRat (29303) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [196, 5, 192, 27, 191, 230, 51], ⟨areaIndex (2, 5, 8), true, ((mkRat (176481) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [14, 196, 45, 6, 224, 30, 188], ⟨areaIndex (0, 6, 8), true, ((mkRat (195643) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [16, 32, 215, 30, 209, 195, 51], ⟨areaIndex (6, 7, 9), true, ((mkRat (31181) 250000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [191, 42, 20, 195, 10, 41, 56], ⟨areaIndex (3, 8, 9), true, ((mkRat (35661) 200000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [0, 39, 216, 232, 1, 226, 51], ⟨areaIndex (1, 6, 8), true, ((mkRat (213871) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [216, 51, 50], ⟨areaIndex (0, 1, 3), false, ((mkRat (53043) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [51, 7, 219], ⟨areaIndex (3, 4, 5), false, ((mkRat (680029) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [229, 7, 14], ⟨areaIndex (0, 3, 6), true, ((mkRat (64543) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [223, 7, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (15999) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [226, 238, 232], ⟨areaIndex (0, 3, 8), true, ((mkRat (715373) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [43, 221, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (101891) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [16, 209, 233], ⟨areaIndex (0, 7, 9), true, ((mkRat (408377) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [30, 229, 225], ⟨areaIndex (3, 4, 5), true, ((mkRat (209227) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [32, 228, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (12937) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 234, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (72861) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [229, 226, 45], ⟨areaIndex (3, 5, 8), true, ((mkRat (42673) 100000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [43, 222, 203], ⟨areaIndex (4, 5, 8), true, ((mkRat (185167) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [42, 40, 233], ⟨areaIndex (4, 6, 7), true, ((mkRat (77681) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [51, 243, 219, 7, 51], ⟨areaIndex (0, 4, 5), false, ((mkRat (477927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [51, 30, 208, 238, 10, 32], ⟨areaIndex (3, 6, 9), true, ((mkRat (95569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [213, 229, 14, 7, 205, 30], ⟨areaIndex (4, 5, 6), false, ((mkRat (341609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [213, 229, 14, 7, 20, 234, 47], ⟨areaIndex (5, 8, 9), true, ((mkRat (13451) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [54, 250, 209, 238, 1, 216, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (2316) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [56, 248, 16, 208, 56], ⟨areaIndex (0, 4, 6), false, ((mkRat (268827) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [56, 248, 16, 208, 15, 36], ⟨areaIndex (5, 6, 7), true, ((mkRat (49629) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [56, 42, 242, 221, 56], ⟨areaIndex (0, 4, 9), false, ((mkRat (440001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [60, 226, 235, 23, 21, 27, 231], ⟨areaIndex (2, 5, 6), true, ((mkRat (51049) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [62, 45, 226, 229, 6, 219, 241], ⟨areaIndex (0, 4, 6), true, ((mkRat (349293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [62, 45, 226, 229, 10, 220, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (191229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [212, 233, 42, 40, 225, 36], ⟨areaIndex (4, 5, 9), true, ((mkRat (85201) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [65, 227, 45, 255, 36, 247], ⟨areaIndex (4, 5, 6), true, ((mkRat (1183) 6250))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [65, 227, 45, 255, 64, 41], ⟨areaIndex (4, 6, 7), false, ((mkRat (96157) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [54, 250, 259], ⟨areaIndex (0, 3, 6), false, ((mkRat (271103) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [248, 258, 16], ⟨areaIndex (0, 4, 7), true, ((mkRat (753017) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [16, 259, 233], ⟨areaIndex (0, 7, 9), true, ((mkRat (408953) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [30, 23, 253], ⟨areaIndex (1, 3, 4), true, ((mkRat (20889) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [30, 229, 261], ⟨areaIndex (3, 4, 5), true, ((mkRat (83799) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [43, 260, 252], ⟨areaIndex (4, 5, 8), true, ((mkRat (37101) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [6, 14, 7, 258, 263], ⟨areaIndex (0, 4, 5), true, ((mkRat (108541) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [10, 14, 7, 259, 263], ⟨areaIndex (0, 5, 9), true, ((mkRat (30367) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [32, 264, 42, 6, 61], ⟨areaIndex (0, 4, 9), true, ((mkRat (222677) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [267, 15, 36, 7, 249], ⟨areaIndex (3, 5, 7), true, ((mkRat (108289) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [268, 14, 269, 45, 251], ⟨areaIndex (0, 5, 8), true, ((mkRat (80051) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [30, 232, 39, 238, 254], ⟨areaIndex (3, 6, 8), true, ((mkRat (25163) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [248, 45, 39, 255, 251], ⟨areaIndex (6, 7, 8), true, ((mkRat (82829) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [32, 265, 42, 10, 256], ⟨areaIndex (3, 7, 9), true, ((mkRat (233123) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [45, 239, 274, 15, 246, 16, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (69549) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [45, 264, 39, 15, 268, 16, 59], ⟨areaIndex (4, 5, 6), true, ((mkRat (189841) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [266, 5, 6, 21, 1, 27, 236], ⟨areaIndex (2, 4, 5), true, ((mkRat (36807) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 4 6 8), [39, 5, 232, 279, 241, 257, 254], ⟨areaIndex (2, 5, 8), true, ((mkRat (179227) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [14, 245, 45, 6, 273, 30, 237], ⟨areaIndex (0, 6, 8), true, ((mkRat (98517) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [16, 32, 265, 30, 259, 244, 51], ⟨areaIndex (6, 7, 9), true, ((mkRat (63599) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [240, 42, 20, 244, 10, 41, 56], ⟨areaIndex (3, 8, 9), true, ((mkRat (180131) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [0, 39, 266, 281, 1, 274, 51], ⟨areaIndex (1, 6, 8), true, ((mkRat (214961) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [266, 51, 50], ⟨areaIndex (0, 1, 3), false, ((mkRat (105949) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [51, 7, 269], ⟨areaIndex (3, 4, 5), false, ((mkRat (679299) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [277, 7, 14], ⟨areaIndex (0, 3, 6), true, ((mkRat (162549) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [272, 7, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (201289) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [274, 287, 281], ⟨areaIndex (0, 3, 8), true, ((mkRat (180859) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [43, 271, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (408677) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [16, 259, 282], ⟨areaIndex (0, 7, 9), true, ((mkRat (411427) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [30, 277, 278], ⟨areaIndex (3, 4, 5), true, ((mkRat (421939) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [32, 276, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (419123) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 283, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (366131) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [277, 274, 45], ⟨areaIndex (3, 5, 8), true, ((mkRat (216701) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [42, 40, 282], ⟨areaIndex (4, 6, 7), true, ((mkRat (156599) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [51, 292, 269, 7, 51], ⟨areaIndex (0, 4, 5), false, ((mkRat (237221) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [51, 30, 258, 287, 10, 32], ⟨areaIndex (3, 6, 9), true, ((mkRat (95793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [263, 277, 14, 7, 254, 30], ⟨areaIndex (4, 5, 6), false, ((mkRat (67453) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [263, 277, 14, 7, 20, 283, 47], ⟨areaIndex (5, 8, 9), true, ((mkRat (13493) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [54, 298, 259, 287, 1, 266, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (148643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [56, 296, 16, 258, 56], ⟨areaIndex (0, 4, 6), false, ((mkRat (26759) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [56, 296, 16, 258, 15, 36], ⟨areaIndex (5, 6, 7), true, ((mkRat (49751) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [56, 42, 291, 271, 56], ⟨areaIndex (0, 4, 9), false, ((mkRat (436951) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [60, 274, 284, 23, 21, 27, 280], ⟨areaIndex (2, 5, 6), true, ((mkRat (102397) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [62, 45, 274, 277, 6, 269, 290], ⟨areaIndex (0, 4, 6), true, ((mkRat (175333) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [62, 45, 274, 277, 10, 270, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (38339) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [262, 282, 42, 40, 278, 36], ⟨areaIndex (4, 5, 9), true, ((mkRat (42741) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [65, 275, 45, 303, 64, 41], ⟨areaIndex (4, 6, 7), false, ((mkRat (120097) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [54, 298, 307], ⟨areaIndex (0, 3, 6), false, ((mkRat (135379) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [296, 306, 16], ⟨areaIndex (0, 4, 7), true, ((mkRat (11826) 15625))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [16, 307, 282], ⟨areaIndex (0, 7, 9), true, ((mkRat (411893) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [30, 23, 301], ⟨areaIndex (1, 3, 4), true, ((mkRat (334643) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [43, 308, 300], ⟨areaIndex (4, 5, 8), true, ((mkRat (92977) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [6, 14, 7, 306, 310], ⟨areaIndex (0, 4, 5), true, ((mkRat (43519) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [10, 14, 7, 307, 310], ⟨areaIndex (0, 5, 9), true, ((mkRat (152109) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [32, 311, 42, 6, 61], ⟨areaIndex (0, 4, 9), true, ((mkRat (22319) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [292, 15, 36, 7, 297], ⟨areaIndex (3, 5, 7), true, ((mkRat (109373) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [314, 14, 315, 45, 299], ⟨areaIndex (0, 5, 8), true, ((mkRat (81277) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [30, 281, 39, 287, 302], ⟨areaIndex (3, 6, 8), true, ((mkRat (203719) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [296, 45, 39, 303, 299], ⟨areaIndex (6, 7, 8), true, ((mkRat (6747) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [32, 312, 42, 10, 304], ⟨areaIndex (3, 7, 9), true, ((mkRat (14711) 62500))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [45, 288, 320, 15, 295, 16, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (3517) 25000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [45, 311, 39, 15, 314, 16, 59], ⟨areaIndex (4, 5, 6), true, ((mkRat (190483) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [313, 5, 6, 21, 1, 27, 285], ⟨areaIndex (2, 4, 5), true, ((mkRat (29493) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 4 6 8), [39, 5, 281, 325, 290, 305, 302], ⟨areaIndex (2, 5, 8), true, ((mkRat (90483) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [14, 294, 45, 6, 319, 30, 286], ⟨areaIndex (0, 6, 8), true, ((mkRat (24729) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [16, 32, 312, 30, 307, 293, 51], ⟨areaIndex (6, 7, 9), true, ((mkRat (25733) 200000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [289, 42, 20, 293, 10, 41, 56], ⟨areaIndex (3, 8, 9), true, ((mkRat (45359) 250000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [0, 39, 313, 327, 1, 320, 51], ⟨areaIndex (1, 6, 8), true, ((mkRat (215541) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [313, 51, 50], ⟨areaIndex (0, 1, 3), false, ((mkRat (847173) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [51, 7, 315], ⟨areaIndex (3, 4, 5), false, ((mkRat (339393) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [323, 7, 14], ⟨areaIndex (0, 3, 6), true, ((mkRat (8167) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [318, 7, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (202373) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [320, 333, 327], ⟨areaIndex (0, 3, 8), true, ((mkRat (728231) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [43, 317, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (40919) 100000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [16, 307, 328], ⟨areaIndex (0, 7, 9), true, ((mkRat (5167) 12500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [32, 322, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (6584) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 329, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (91859) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [323, 320, 45], ⟨areaIndex (3, 5, 8), true, ((mkRat (437399) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [42, 40, 328], ⟨areaIndex (4, 6, 7), true, ((mkRat (62933) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [51, 30, 306, 333, 10, 32], ⟨areaIndex (3, 6, 9), true, ((mkRat (47971) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [310, 323, 14, 7, 302, 30], ⟨areaIndex (4, 5, 6), false, ((mkRat (67077) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [310, 323, 14, 7, 20, 329, 47], ⟨areaIndex (5, 8, 9), true, ((mkRat (27047) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [54, 342, 307, 333, 1, 313, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (37219) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [56, 341, 16, 306, 56], ⟨areaIndex (0, 4, 6), false, ((mkRat (533713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [56, 341, 16, 306, 15, 36], ⟨areaIndex (5, 6, 7), true, ((mkRat (99647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [56, 42, 337, 317, 56], ⟨areaIndex (0, 4, 9), false, ((mkRat (217509) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [60, 320, 330, 23, 21, 27, 326], ⟨areaIndex (2, 5, 6), true, ((mkRat (51293) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [62, 45, 320, 323, 6, 315, 336], ⟨areaIndex (0, 4, 6), true, ((mkRat (351551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [62, 45, 320, 323, 10, 316, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (11999) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [309, 328, 42, 40, 324, 36], ⟨areaIndex (4, 5, 9), true, ((mkRat (17123) 100000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [65, 321, 45, 347, 64, 41], ⟨areaIndex (4, 6, 7), false, ((mkRat (480153) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [54, 342, 351], ⟨areaIndex (0, 3, 6), false, ((mkRat (270539) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [341, 350, 16], ⟨areaIndex (0, 4, 7), true, ((mkRat (47451) 62500))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [16, 351, 328], ⟨areaIndex (0, 7, 9), true, ((mkRat (413649) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [30, 23, 345], ⟨areaIndex (1, 3, 4), true, ((mkRat (83719) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [43, 352, 344], ⟨areaIndex (4, 5, 8), true, ((mkRat (186209) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [6, 14, 7, 350, 354], ⟨areaIndex (0, 4, 5), true, ((mkRat (217923) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [32, 355, 42, 6, 61], ⟨areaIndex (0, 4, 9), true, ((mkRat (13969) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [358, 14, 359, 45, 343], ⟨areaIndex (0, 5, 8), true, ((mkRat (163697) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [30, 327, 39, 333, 346], ⟨areaIndex (3, 6, 8), true, ((mkRat (41049) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [341, 45, 39, 347, 343], ⟨areaIndex (6, 7, 8), true, ((mkRat (42537) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [32, 356, 42, 10, 348], ⟨areaIndex (3, 7, 9), true, ((mkRat (236797) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 7⟩), [42, 351, 40, 356, 348], ⟨areaIndex (6, 7, 9), true, ((mkRat (64737) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [45, 334, 362, 15, 340, 16, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (3543) 25000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [45, 355, 39, 15, 358, 16, 59], ⟨areaIndex (4, 5, 6), true, ((mkRat (19087) 100000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [357, 5, 6, 21, 1, 27, 331], ⟨areaIndex (2, 4, 5), true, ((mkRat (147563) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 4 6 8), [39, 5, 327, 368, 336, 349, 346], ⟨areaIndex (2, 5, 8), true, ((mkRat (45491) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [14, 339, 45, 6, 361, 30, 332], ⟨areaIndex (0, 6, 8), true, ((mkRat (49579) 250000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [335, 42, 20, 338, 10, 41, 56], ⟨areaIndex (3, 8, 9), true, ((mkRat (45533) 250000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [0, 39, 357, 370, 1, 362, 51], ⟨areaIndex (1, 6, 8), true, ((mkRat (43179) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [357, 51, 50], ⟨areaIndex (0, 1, 3), false, ((mkRat (42347) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [366, 7, 14], ⟨areaIndex (0, 3, 6), true, ((mkRat (8193) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [362, 53, 370], ⟨areaIndex (0, 3, 6), false, ((mkRat (539799) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [362, 374, 370], ⟨areaIndex (0, 3, 8), true, ((mkRat (731281) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [43, 360, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (12797) 31250))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [16, 351, 365], ⟨areaIndex (0, 7, 9), true, ((mkRat (207229) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [32, 364, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (422797) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 371, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (92033) 250000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [42, 40, 365], ⟨areaIndex (4, 6, 7), true, ((mkRat (157737) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [51, 30, 350, 374, 10, 32], ⟨areaIndex (3, 6, 9), true, ((mkRat (96039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [375, 366, 14, 7, 6, 350], ⟨areaIndex (0, 4, 5), true, ((mkRat (218439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 9, true⟩, [375, 366, 14, 7, 10, 351], ⟨areaIndex (0, 5, 9), true, ((mkRat (76321) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [375, 366, 14, 7, 346, 30], ⟨areaIndex (4, 5, 6), false, ((mkRat (83447) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [375, 366, 14, 7, 20, 371, 47], ⟨areaIndex (5, 8, 9), true, ((mkRat (27089) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [54, 382, 351, 374, 1, 357, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (74507) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [56, 381, 16, 350, 56], ⟨areaIndex (0, 4, 6), false, ((mkRat (66613) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 8, false⟩, [56, 381, 16, 350, 377, 59], ⟨areaIndex (0, 6, 8), false, ((mkRat (87157) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [56, 381, 16, 350, 15, 36], ⟨areaIndex (5, 6, 7), true, ((mkRat (99727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [56, 42, 378, 360, 56], ⟨areaIndex (0, 4, 9), false, ((mkRat (1356) 3125))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [60, 362, 372, 23, 21, 27, 369], ⟨areaIndex (2, 5, 6), true, ((mkRat (20539) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [62, 45, 362, 366, 6, 383, 377], ⟨areaIndex (0, 4, 6), true, ((mkRat (352461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [62, 45, 362, 366, 10, 384, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (96137) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [353, 365, 42, 40, 367, 36], ⟨areaIndex (4, 5, 9), true, ((mkRat (42847) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [65, 363, 45, 390, 64, 41], ⟨areaIndex (4, 6, 7), false, ((mkRat (480023) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [51, 7, 383], ⟨areaIndex (3, 4, 5), false, ((mkRat (338971) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [381, 393, 16], ⟨areaIndex (0, 4, 7), true, ((mkRat (152187) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [16, 394, 365], ⟨areaIndex (0, 7, 9), true, ((mkRat (103687) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [30, 23, 387], ⟨areaIndex (1, 3, 4), true, ((mkRat (167507) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [43, 395, 386], ⟨areaIndex (4, 5, 8), true, ((mkRat (46593) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [6, 14, 7, 393, 375], ⟨areaIndex (0, 4, 5), true, ((mkRat (54649) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [32, 398, 42, 6, 61], ⟨areaIndex (0, 4, 9), true, ((mkRat (223733) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [401, 14, 402, 45, 385], ⟨areaIndex (0, 5, 8), true, ((mkRat (164759) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [30, 370, 39, 374, 388], ⟨areaIndex (3, 6, 8), true, ((mkRat (41237) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 8⟩), [405, 14, 374, 45, 389], ⟨areaIndex (3, 5, 6), true, ((mkRat (17803) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [381, 45, 39, 390, 385], ⟨areaIndex (6, 7, 8), true, ((mkRat (34251) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [32, 399, 42, 10, 391], ⟨areaIndex (3, 7, 9), true, ((mkRat (3713) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 7⟩), [42, 394, 40, 399, 391], ⟨areaIndex (6, 7, 9), true, ((mkRat (1301) 10000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [45, 398, 39, 15, 401, 16, 59], ⟨areaIndex (4, 5, 6), true, ((mkRat (191147) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [400, 5, 6, 21, 1, 27, 373], ⟨areaIndex (2, 4, 5), true, ((mkRat (147619) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 4 6 8), [39, 5, 370, 411, 377, 392, 388], ⟨areaIndex (2, 5, 8), true, ((mkRat (182539) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [14, 380, 45, 6, 404, 30, 397], ⟨areaIndex (0, 6, 8), true, ((mkRat (39761) 200000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [376, 42, 20, 379, 10, 41, 56], ⟨areaIndex (3, 8, 9), true, ((mkRat (91287) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [0, 39, 400, 413, 1, 405, 51], ⟨areaIndex (1, 6, 8), true, ((mkRat (216177) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [400, 51, 50], ⟨areaIndex (0, 1, 3), false, ((mkRat (423401) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [411, 5, 402], ⟨areaIndex (0, 2, 4), true, ((mkRat (91843) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [406, 7, 14], ⟨areaIndex (0, 3, 6), true, ((mkRat (41053) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [53, 7, 404], ⟨areaIndex (3, 5, 8), false, ((mkRat (685601) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [405, 53, 413], ⟨areaIndex (0, 3, 6), false, ((mkRat (53837) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [405, 418, 413], ⟨areaIndex (0, 3, 8), true, ((mkRat (366707) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [43, 403, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (409733) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [16, 394, 409], ⟨areaIndex (0, 7, 9), true, ((mkRat (207687) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [32, 408, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (26477) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 414, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (184287) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [42, 40, 409], ⟨areaIndex (4, 6, 7), true, ((mkRat (3161) 10000))⟩⟩,
    ⟨.relation (.contact 0), [417], ⟨areaIndex (0, 1, 3), true, ((mkRat (91843) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [51, 30, 393, 418, 10, 32], ⟨areaIndex (3, 6, 9), true, ((mkRat (19221) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [420, 406, 14, 7, 6, 393], ⟨areaIndex (0, 4, 5), true, ((mkRat (27397) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 9, true⟩, [420, 406, 14, 7, 10, 394], ⟨areaIndex (0, 5, 9), true, ((mkRat (76549) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [420, 406, 14, 7, 388, 30], ⟨areaIndex (4, 5, 6), false, ((mkRat (41591) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [420, 406, 14, 7, 20, 414, 47], ⟨areaIndex (5, 8, 9), true, ((mkRat (108473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [54, 428, 394, 418, 1, 400, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (149131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [56, 426, 16, 393, 56], ⟨areaIndex (0, 4, 6), false, ((mkRat (266139) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 8, false⟩, [56, 426, 16, 393, 422, 59], ⟨areaIndex (0, 6, 8), false, ((mkRat (348149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [56, 426, 16, 393, 15, 36], ⟨areaIndex (5, 6, 7), true, ((mkRat (99789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [56, 42, 423, 403, 56], ⟨areaIndex (0, 4, 9), false, ((mkRat (108251) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [60, 405, 415, 23, 21, 27, 412], ⟨areaIndex (2, 5, 6), true, ((mkRat (51379) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [419, 45, 405, 406, 6, 429, 422], ⟨areaIndex (0, 4, 6), true, ((mkRat (353329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [419, 45, 405, 406, 10, 430, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (192597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [396, 409, 42, 40, 410, 36], ⟨areaIndex (4, 5, 9), true, ((mkRat (171489) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [65, 407, 45, 436, 64, 41], ⟨areaIndex (4, 6, 7), false, ((mkRat (239961) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [51, 7, 429], ⟨areaIndex (3, 4, 5), false, ((mkRat (135441) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [426, 439, 16], ⟨areaIndex (0, 4, 7), true, ((mkRat (762429) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [16, 440, 409], ⟨areaIndex (0, 7, 9), true, ((mkRat (415697) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [30, 23, 433], ⟨areaIndex (1, 3, 4), true, ((mkRat (335131) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [43, 441, 432], ⟨areaIndex (4, 5, 8), true, ((mkRat (186481) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [6, 14, 7, 439, 420], ⟨areaIndex (0, 4, 5), true, ((mkRat (109663) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [32, 444, 42, 6, 61], ⟨areaIndex (0, 4, 9), true, ((mkRat (55983) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [447, 14, 448, 45, 431], ⟨areaIndex (0, 5, 8), true, ((mkRat (41387) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [30, 413, 39, 418, 434], ⟨areaIndex (3, 6, 8), true, ((mkRat (103441) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 8⟩), [451, 14, 418, 45, 435], ⟨areaIndex (3, 5, 6), true, ((mkRat (71497) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 7⟩), [42, 440, 40, 445, 437], ⟨areaIndex (6, 7, 9), true, ((mkRat (16331) 125000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [45, 444, 39, 15, 447, 16, 59], ⟨areaIndex (4, 5, 6), true, ((mkRat (191379) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [446, 5, 6, 21, 1, 27, 416], ⟨areaIndex (2, 4, 5), true, ((mkRat (18457) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 4 6 8), [39, 5, 413, 455, 422, 438, 434], ⟨areaIndex (2, 5, 8), true, ((mkRat (45749) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [14, 425, 45, 6, 450, 30, 443], ⟨areaIndex (0, 6, 8), true, ((mkRat (19919) 100000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [421, 42, 20, 424, 10, 41, 56], ⟨areaIndex (3, 8, 9), true, ((mkRat (182867) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [427, 39, 446, 457, 1, 451, 51], ⟨areaIndex (1, 6, 8), true, ((mkRat (216413) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [446, 51, 50], ⟨areaIndex (0, 1, 3), false, ((mkRat (169337) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [452, 7, 14], ⟨areaIndex (0, 3, 6), true, ((mkRat (164497) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [53, 7, 450], ⟨areaIndex (3, 5, 8), false, ((mkRat (171203) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [451, 53, 457], ⟨areaIndex (0, 3, 6), false, ((mkRat (67161) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [43, 449, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (102483) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [16, 440, 453], ⟨areaIndex (0, 7, 9), true, ((mkRat (83249) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 458, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (368867) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [42, 40, 453], ⟨areaIndex (4, 6, 7), true, ((mkRat (39581) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [51, 30, 439, 461, 10, 32], ⟨areaIndex (3, 6, 9), true, ((mkRat (96159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [463, 452, 14, 7, 6, 439], ⟨areaIndex (0, 4, 5), true, ((mkRat (27471) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 9, true⟩, [463, 452, 14, 7, 10, 440], ⟨areaIndex (0, 5, 9), true, ((mkRat (76731) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [463, 452, 14, 7, 434, 30], ⟨areaIndex (4, 5, 6), false, ((mkRat (66383) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [463, 452, 14, 7, 20, 458, 47], ⟨areaIndex (5, 8, 9), true, ((mkRat (21711) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [54, 468, 440, 461, 1, 446, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (37313) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [56, 467, 16, 439, 56], ⟨areaIndex (0, 4, 6), false, ((mkRat (53173) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 8, false⟩, [56, 467, 16, 439, 464, 59], ⟨areaIndex (0, 6, 8), false, ((mkRat (347729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [56, 42, 465, 449, 56], ⟨areaIndex (0, 4, 9), false, ((mkRat (432133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [60, 451, 459, 23, 21, 27, 456], ⟨areaIndex (2, 5, 6), true, ((mkRat (12851) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [462, 45, 451, 452, 6, 469, 464], ⟨areaIndex (0, 4, 6), true, ((mkRat (44259) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [462, 45, 451, 452, 10, 470, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (192883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [442, 453, 42, 40, 454, 36], ⟨areaIndex (4, 5, 9), true, ((mkRat (17157) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [477, 5, 14], ⟨areaIndex (0, 2, 6), true, ((mkRat (36101) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [51, 7, 469], ⟨areaIndex (3, 4, 5), false, ((mkRat (676613) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [467, 478, 16], ⟨areaIndex (0, 4, 7), true, ((mkRat (19093) 25000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [16, 479, 453], ⟨areaIndex (0, 7, 9), true, ((mkRat (416531) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [30, 23, 473], ⟨areaIndex (1, 3, 4), true, ((mkRat (83813) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [43, 480, 472], ⟨areaIndex (4, 5, 8), true, ((mkRat (597) 1600))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [6, 14, 7, 478, 463], ⟨areaIndex (0, 4, 5), true, ((mkRat (219897) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [32, 483, 42, 6, 61], ⟨areaIndex (0, 4, 9), true, ((mkRat (28013) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [486, 14, 487, 45, 471], ⟨areaIndex (0, 5, 8), true, ((mkRat (2077) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [30, 457, 39, 461, 474], ⟨areaIndex (3, 6, 8), true, ((mkRat (103731) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 8⟩), [490, 14, 461, 45, 475], ⟨areaIndex (3, 5, 6), true, ((mkRat (71737) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [32, 484, 42, 10, 476], ⟨areaIndex (3, 7, 9), true, ((mkRat (238999) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 7⟩), [42, 479, 40, 484, 476], ⟨areaIndex (6, 7, 9), true, ((mkRat (8197) 62500))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [485, 5, 6, 21, 1, 27, 460], ⟨areaIndex (2, 4, 5), true, ((mkRat (147689) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [14, 466, 45, 6, 489, 30, 482], ⟨areaIndex (0, 6, 8), true, ((mkRat (199489) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [485, 51, 50], ⟨areaIndex (0, 1, 3), false, ((mkRat (211641) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [494, 5, 487], ⟨areaIndex (0, 2, 4), true, ((mkRat (230293) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [491, 7, 14], ⟨areaIndex (0, 3, 6), true, ((mkRat (164737) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [490, 53, 495], ⟨areaIndex (0, 3, 6), false, ((mkRat (536409) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [490, 498, 495], ⟨areaIndex (0, 3, 8), true, ((mkRat (29457) 40000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [16, 479, 493], ⟨areaIndex (0, 7, 9), true, ((mkRat (83407) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [32, 492, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (424999) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [491, 490, 45], ⟨areaIndex (3, 5, 8), true, ((mkRat (13873) 31250))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [42, 40, 493], ⟨areaIndex (4, 6, 7), true, ((mkRat (9911) 31250))⟩⟩,
    ⟨.relation (.contact 0), [497], ⟨areaIndex (0, 1, 3), true, ((mkRat (230293) 500000))⟩⟩,
    ⟨.relation (.contact 0), [496], ⟨areaIndex (0, 2, 4), false, ((mkRat (211641) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [499, 491, 14, 7, 6, 478], ⟨areaIndex (0, 4, 5), true, ((mkRat (220257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [56, 504, 16, 478, 56], ⟨areaIndex (0, 4, 6), false, ((mkRat (265613) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [56, 42, 501, 488, 56], ⟨areaIndex (0, 4, 9), false, ((mkRat (431343) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 497 (0, 2, 4) true, [((mkRat (-230293) 500000), []), (1, [1])]⟩,
    ⟨.endpoint 506 (0, 2, 4) true, [((mkRat (211641) 250000), []), (-1, [1])]⟩,
    ⟨.endpoint 500 (0, 3, 8) true, [((mkRat (-29457) 40000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 505 (0, 1, 3) false, [((mkRat (-230293) 500000), []), (1, [0])]⟩,
    ⟨.endpoint 496 (0, 1, 3) false, [((mkRat (211641) 250000), []), (-1, [0])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 35 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 502 (3, 4, 7) false, [((mkRat (-1424999) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 485 (1, 3, 4) true, [((mkRat (166187) 250000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 41 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 481 (0, 2, 6) true, [((mkRat (-36101) 125000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 39 (4, 6, 8) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 32 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 42 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 14 (0, 5, 6) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.endpoint 45 (5, 6, 8) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [4, 11]), (-1, [5, 6]), (1, [5, 10]), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 7 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 498 (0, 3, 6) true, [((mkRat (-164737) 500000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 10 (0, 3, 9) true, [((mkRat (-347) 500), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 507 (0, 4, 5) false, [((mkRat (-220257) 1000000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 508 (0, 4, 6) false, [((mkRat (265613) 500000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 509 (0, 4, 9) false, [((mkRat (431343) 1000000), []), (1, [3, 13]), (-1, [12])]⟩,
    ⟨.endpoint 503 (3, 5, 8) false, [((mkRat (-13873) 31250), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 36 (4, 5, 7) true, [((mkRat (-347) 500), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 504 (4, 6, 7) true, [((mkRat (-9911) 31250), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩],
    [⟨0, 1, true, ((mkRat (230293) 500000))⟩,
    ⟨1, 1, false, ((mkRat (211641) 250000))⟩,
    ⟨2, 11, true, ((mkRat (158613) 200000))⟩,
    ⟨3, 0, true, ((mkRat (230293) 500000))⟩,
    ⟨4, 0, false, ((mkRat (211641) 250000))⟩,
    ⟨5, 3, true, ((mkRat (21971) 200000))⟩,
    ⟨6, 10, false, ((mkRat (880211) 1000000))⟩,
    ⟨7, 9, true, ((mkRat (72699) 125000))⟩,
    ⟨8, 0, false, ((mkRat (814693) 1000000))⟩,
    ⟨9, 9, false, ((mkRat (879277) 1000000))⟩,
    ⟨10, 1, true, ((mkRat (475533) 1000000))⟩,
    ⟨11, 10, true, ((mkRat (551879) 1000000))⟩,
    ⟨12, 12, true, ((mkRat (174117) 500000))⟩,
    ⟨13, 13, false, ((mkRat (431597) 500000))⟩,
    ⟨14, 4, true, ((mkRat (2327) 10000))⟩,
    ⟨15, 6, true, ((mkRat (207303) 500000))⟩,
    ⟨16, 5, true, ((mkRat (58617) 500000))⟩,
    ⟨17, 7, true, ((mkRat (93163) 250000))⟩,
    ⟨18, 13, true, ((mkRat (365133) 500000))⟩,
    ⟨19, 4, true, ((mkRat (46627) 200000))⟩,
    ⟨20, 6, false, ((mkRat (65939) 100000))⟩,
    ⟨21, 12, false, ((mkRat (1227) 2000))⟩,
    ⟨22, 4, false, ((mkRat (502707) 1000000))⟩,
    ⟨23, 3, false, ((mkRat (105389) 500000))⟩,
    ⟨23, 5, false, ((mkRat (203633) 1000000))⟩,
    ⟨23, 8, true, ((mkRat (912879) 1000000))⟩,
    ⟨24, 7, false, ((mkRat (602377) 1000000))⟩,
    ⟨25, 0, true, ((mkRat (475533) 1000000))⟩,
    ⟨25, 1, false, ((mkRat (814693) 1000000))⟩,
    ⟨26, 2, false, ((mkRat (195553) 500000))⟩,
    ⟨27, 2, true, ((mkRat (114153) 1000000))⟩,
    ⟨2, 11, true, ((mkRat (799423) 1000000))⟩,
    ⟨5, 3, true, ((mkRat (114153) 1000000))⟩,
    ⟨6, 10, false, ((mkRat (219613) 250000))⟩,
    ⟨7, 9, true, ((mkRat (296959) 500000))⟩,
    ⟨8, 0, false, ((mkRat (202949) 250000))⟩,
    ⟨9, 9, false, ((mkRat (10979) 12500))⟩,
    ⟨10, 1, true, ((mkRat (479447) 1000000))⟩,
    ⟨11, 10, true, ((mkRat (279441) 500000))⟩,
    ⟨12, 12, true, ((mkRat (355943) 1000000))⟩,
    ⟨13, 13, false, ((mkRat (215451) 250000))⟩,
    ⟨14, 4, true, ((mkRat (117539) 500000))⟩,
    ⟨15, 6, true, ((mkRat (420581) 1000000))⟩,
    ⟨16, 5, true, ((mkRat (59917) 500000))⟩,
    ⟨17, 7, true, ((mkRat (94371) 250000))⟩,
    ⟨18, 13, true, ((mkRat (734631) 1000000))⟩,
    ⟨20, 6, false, ((mkRat (329097) 500000))⟩,
    ⟨21, 12, false, ((mkRat (612993) 1000000))⟩,
    ⟨22, 4, false, ((mkRat (249039) 500000))⟩,
    ⟨23, 3, false, ((mkRat (51933) 250000))⟩,
    ⟨23, 5, false, ((mkRat (199959) 1000000))⟩,
    ⟨23, 8, true, ((mkRat (459679) 500000))⟩,
    ⟨24, 7, false, ((mkRat (37493) 62500))⟩,
    ⟨25, 0, true, ((mkRat (479447) 1000000))⟩,
    ⟨25, 1, false, ((mkRat (202949) 250000))⟩,
    ⟨26, 2, false, ((mkRat (48519) 125000))⟩,
    ⟨27, 2, true, ((mkRat (358) 3125))⟩,
    ⟨2, 11, true, ((mkRat (16009) 20000))⟩,
    ⟨5, 3, true, ((mkRat (358) 3125))⟩,
    ⟨6, 10, false, ((mkRat (175647) 200000))⟩,
    ⟨7, 9, true, ((mkRat (297273) 500000))⟩,
    ⟨8, 0, false, ((mkRat (809007) 1000000))⟩,
    ⟨9, 9, false, ((mkRat (878221) 1000000))⟩,
    ⟨10, 1, true, ((mkRat (120359) 250000))⟩,
    ⟨11, 10, true, ((mkRat (562741) 1000000))⟩,
    ⟨12, 12, true, ((mkRat (89447) 250000))⟩,
    ⟨13, 13, false, ((mkRat (215379) 250000))⟩,
    ⟨14, 4, true, ((mkRat (59761) 250000))⟩,
    ⟨15, 6, true, ((mkRat (213557) 500000))⟩,
    ⟨16, 5, true, ((mkRat (1881) 15625))⟩,
    ⟨17, 7, true, ((mkRat (94601) 250000))⟩,
    ⟨18, 13, true, ((mkRat (183747) 250000))⟩,
    ⟨20, 6, false, ((mkRat (327921) 500000))⟩,
    ⟨21, 12, false, ((mkRat (152577) 250000))⟩,
    ⟨22, 4, false, ((mkRat (248913) 500000))⟩,
    ⟨23, 3, false, ((mkRat (51629) 250000))⟩,
    ⟨23, 5, false, ((mkRat (12443) 62500))⟩,
    ⟨23, 8, true, ((mkRat (460387) 500000))⟩,
    ⟨24, 7, false, ((mkRat (149707) 250000))⟩,
    ⟨25, 0, true, ((mkRat (120359) 250000))⟩,
    ⟨25, 1, false, ((mkRat (809007) 1000000))⟩,
    ⟨26, 2, false, ((mkRat (387871) 1000000))⟩],
    [((mkRat (120359) 250000), (mkRat (809007) 1000000)), ((mkRat (120359) 250000), (mkRat (809007) 1000000)), ((mkRat (358) 3125), (mkRat (387871) 1000000)), ((mkRat (358) 3125), (mkRat (51629) 250000)), ((mkRat (59761) 250000), (mkRat (248913) 500000)), ((mkRat (1881) 15625), (mkRat (12443) 62500)), ((mkRat (213557) 500000), (mkRat (327921) 500000)), ((mkRat (94601) 250000), (mkRat (149707) 250000)), ((mkRat (460387) 500000), 1), ((mkRat (297273) 500000), (mkRat (878221) 1000000)), ((mkRat (562741) 1000000), (mkRat (175647) 200000)), ((mkRat (16009) 20000), 1), ((mkRat (89447) 250000), (mkRat (152577) 250000)), ((mkRat (183747) 250000), (mkRat (215379) 250000))]⟩⟩

def bittt_node_rpmppmpppmppStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-62010953809) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-124566806433) 250000000000)),
    .box (0, 4, 5) false ((mkRat (-3092642853) 15625000000)),
    .box (0, 4, 6) false ((mkRat (-18965402297) 62500000000)),
    .box (0, 4, 9) false ((mkRat (-11241947609) 62500000000)),
    .box (0, 5, 8) true ((mkRat (-412418003) 25000000000)),
    .box (0, 5, 9) true ((mkRat (-3386842023) 62500000000)),
    .box (0, 6, 9) true ((mkRat (6443231799) 125000000000)),
    .box (0, 7, 9) true ((mkRat (-35193134661) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-229571107383) 1000000000000)),
    .box (1, 3, 5) false ((mkRat (-12463448553) 125000000000)),
    .box (1, 3, 9) true ((mkRat (-299446903) 3906250000)),
    .box (1, 5, 6) true ((mkRat (-1441861709) 31250000000)),
    .box (1, 5, 7) true ((mkRat (-8969280131) 31250000000)),
    .box (1, 5, 8) true ((mkRat (-58786794621) 250000000000)),
    .box (1, 5, 9) true ((mkRat (-10101925657) 62500000000)),
    .box (1, 6, 7) true ((mkRat (3454056773) 50000000000)),
    .box (1, 6, 8) true ((mkRat (-8289395619) 250000000000)),
    .box (1, 6, 9) true ((mkRat (-13327377527) 500000000000)),
    .box (2, 4, 5) true ((mkRat (1397353267) 15625000000)),
    .box (2, 4, 9) false ((mkRat (2098836223) 250000000000)),
    .box (2, 5, 6) false ((mkRat (2578706157) 125000000000)),
    .box (2, 5, 7) false ((mkRat (-19247611801) 500000000000)),
    .box (2, 5, 8) false ((mkRat (20631809) 3125000000)),
    .box (2, 5, 9) false ((mkRat (4842135033) 125000000000)),
    .box (2, 6, 7) false ((mkRat (-6540122413) 500000000000)),
    .box (2, 7, 9) true ((mkRat (-4005661989) 20000000000)),
    .box (2, 8, 9) true ((mkRat (3455690033) 50000000000)),
    .box (3, 4, 5) true ((mkRat (-577813241) 1562500000)),
    .box (3, 5, 8) false ((mkRat (-230173608741) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (-123940178597) 500000000000)),
    .box (3, 6, 8) false ((mkRat (-3037998651) 125000000000)),
    .box (4, 5, 7) true ((mkRat (-113486249639) 250000000000)),
    .box (4, 5, 9) true ((mkRat (-5494364293) 125000000000)),
    .box (4, 6, 7) true ((mkRat (-5198276539) 50000000000)),
    .box (4, 6, 9) true ((mkRat (7298836391) 125000000000)),
    .box (5, 7, 9) true ((mkRat (-14150184111) 125000000000)),
    .box (6, 7, 9) true ((mkRat (-8016812179) 500000000000)),
    .box (6, 8, 9) true ((mkRat (2047194983) 31250000000)),
    .support ⟨(0, 5, 6), [], 8, ((0, 6, 8), true)⟩ 7 8 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), true)⟩ 7 8 true,
    .support ⟨(4, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (120359) 250000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (25703506963) 125000000000))),
    (.floor (0, 1, 8) false, ((mkRat (67730944019) 250000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (229974608141) 250000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 4, 5) false, ((mkRat (3092642853) 15625000000))),
    (.floor (0, 4, 6) false, ((mkRat (18965402297) 62500000000))),
    (.floor (0, 4, 7) false, ((mkRat (184851827991) 250000000000))),
    (.floor (0, 4, 9) false, ((mkRat (11241947609) 62500000000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 4, 6) false, ((mkRat (52826945221) 500000000000))),
    (.floor (1, 4, 7) false, ((mkRat (80783795079) 500000000000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (577813241) 1562500000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (654492326049) 1000000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (809007) 1000000))),
    (.cap (0, 2, 5) true .box, ((mkRat (10066474101) 62500000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (9637461) 9765625))),
    (.cap (0, 3, 6) true .box, ((mkRat (53700959) 97656250))),
    (.cap (0, 3, 8) true .box, ((mkRat (1461769361) 1562500000))),
    (.cap (0, 3, 9) true .box, ((mkRat (641037349) 781250000))),
    (.cap (0, 4, 5) false .box, ((mkRat (756304389) 1562500000))),
    (.cap (0, 4, 7) false .box, ((mkRat (728038133) 781250000))),
    (.cap (0, 4, 8) false .box, ((mkRat (98316931) 125000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (411021699) 781250000))),
    (.cap (0, 7, 8) true .box, ((mkRat (332712294707) 500000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (42038367193) 50000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (2113049987) 3125000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (84523549) 125000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (2103349129) 3125000000))),
    (.cap (3, 5, 9) false .box, ((mkRat (35383192733) 62500000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (190921913501) 250000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (6192701669) 20000000000))),
    (.cap (5, 7, 8) true .box, ((mkRat (257932127991) 500000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [50, 7, 11], ⟨areaIndex (3, 4, 5), false, ((mkRat (695947) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [55, 36, 17], ⟨areaIndex (0, 4, 6), false, ((mkRat (559889) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [41, 14, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (365871) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [31, 23, 24], ⟨areaIndex (1, 3, 4), true, ((mkRat (291653) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [64, 36, 42], ⟨areaIndex (4, 5, 6), false, ((mkRat (48961) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 6⟩), [7, 2, 0, 15, 51], ⟨areaIndex (0, 1, 5), true, ((mkRat (116197) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [6, 15, 7, 12, 51], ⟨areaIndex (0, 4, 5), true, ((mkRat (103447) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 8⟩), [9, 15, 7, 18, 51], ⟨areaIndex (0, 5, 8), true, ((mkRat (133099) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [10, 15, 7, 19, 51], ⟨areaIndex (0, 5, 9), true, ((mkRat (133099) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [33, 13, 40, 6, 57], ⟨areaIndex (3, 4, 7), true, ((mkRat (58663) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [33, 13, 40, 6, 60], ⟨areaIndex (0, 4, 9), true, ((mkRat (228217) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 7, 8⟩), [39, 73, 35, 69, 55], ⟨areaIndex (4, 5, 8), true, ((mkRat (916) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [33, 35, 30, 40, 60], ⟨areaIndex (4, 5, 9), true, ((mkRat (146313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 6⟩), [27, 15, 29, 7, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (53699) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [30, 16, 35, 7, 54], ⟨areaIndex (3, 5, 7), true, ((mkRat (204393) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [36, 43, 37, 42, 71], ⟨areaIndex (6, 7, 8), true, ((mkRat (16561) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 5, 6⟩), [35, 17, 36, 16, 55], ⟨areaIndex (5, 6, 7), true, ((mkRat (48551) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 20, 40, 10, 57], ⟨areaIndex (3, 7, 9), true, ((mkRat (171997) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [43, 13, 37, 16, 78, 17, 58], ⟨areaIndex (4, 5, 6), true, ((mkRat (183299) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [15, 32, 43, 6, 74, 31, 67], ⟨areaIndex (0, 6, 8), true, ((mkRat (35599) 200000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 5 8), [72, 39, 74, 25, 3, 35, 55], ⟨areaIndex (1, 5, 8), true, ((mkRat (47287) 200000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [9, 40, 21, 76, 10, 39, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (16779) 100000))⟩⟩,
    ⟨.relation (.six 4 7 0 5 8 9), [74, 40, 21, 35, 75, 39, 55], ⟨areaIndex (5, 8, 9), true, ((mkRat (3833) 40000))⟩⟩,
    ⟨.relation (.six 5 8 0 3 6 9), [8, 89, 34, 74, 10, 43, 62], ⟨areaIndex (0, 6, 9), true, ((mkRat (154003) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 1 3 4 6), [70, 43, 31, 87, 23, 78, 62], ⟨areaIndex (1, 4, 6), true, ((mkRat (28367) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 5 7), [73, 46, 35, 21, 16, 41, 55], ⟨areaIndex (5, 8, 9), true, ((mkRat (99187) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [50, 7, 73], ⟨areaIndex (3, 4, 5), false, ((mkRat (686983) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [80, 7, 15], ⟨areaIndex (0, 3, 6), true, ((mkRat (146699) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [81, 7, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (390393) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [41, 77, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (414217) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [17, 86, 82], ⟨areaIndex (0, 7, 8), true, ((mkRat (403483) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [17, 90, 44], ⟨areaIndex (0, 7, 9), true, ((mkRat (340003) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 23, 91], ⟨areaIndex (1, 3, 4), true, ((mkRat (74867) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 84, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (357997) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 88, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (35379) 100000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [64, 85, 83], ⟨areaIndex (4, 6, 7), false, ((mkRat (483287) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [41, 79, 92], ⟨areaIndex (4, 5, 8), true, ((mkRat (677) 2000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [47, 22, 5, 72, 94, 23, 28], ⟨areaIndex (3, 5, 6), true, ((mkRat (4859) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [50, 31, 12, 94, 9, 101], ⟨areaIndex (3, 6, 8), true, ((mkRat (170581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [50, 31, 12, 94, 10, 33], ⟨areaIndex (3, 6, 9), true, ((mkRat (93049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 9, true⟩, [51, 104, 15, 7, 10, 90], ⟨areaIndex (0, 5, 9), true, ((mkRat (17927) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [51, 104, 15, 7, 1, 99, 91], ⟨areaIndex (1, 4, 5), true, ((mkRat (131379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [51, 104, 15, 7, 68, 31], ⟨areaIndex (4, 5, 6), false, ((mkRat (177391) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [51, 104, 15, 7, 21, 88, 45], ⟨areaIndex (5, 8, 9), true, ((mkRat (6603) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 40, 98, 77, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (249443) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 5, 6, false⟩, [56, 41, 21, 77, 15, 85, 43], ⟨areaIndex (5, 6, 9), true, ((mkRat (25919) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [62, 43, 105, 104, 6, 73, 96], ⟨areaIndex (0, 4, 6), true, ((mkRat (85707) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [62, 43, 105, 104, 10, 107, 21], ⟨areaIndex (0, 6, 9), true, ((mkRat (94409) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 1, 4, true⟩, [63, 112, 106, 104, 99, 108, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (68559) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [102, 44, 40, 38, 85, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (8441) 50000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [66, 82, 43, 83, 35, 103], ⟨areaIndex (4, 5, 6), true, ((mkRat (18883) 100000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [66, 82, 43, 83, 64, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (92951) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 6) 5), [104, 7, 15], ⟨areaIndex (0, 3, 6), true, ((mkRat (12299) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [53, 106, 114], ⟨areaIndex (0, 3, 6), false, ((mkRat (538661) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [17, 114, 44], ⟨areaIndex (0, 7, 9), true, ((mkRat (187409) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [31, 23, 115], ⟨areaIndex (1, 3, 4), true, ((mkRat (161559) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [31, 104, 117], ⟨areaIndex (3, 4, 5), true, ((mkRat (80661) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 6), [104, 105, 43], ⟨areaIndex (3, 5, 8), true, ((mkRat (12033) 31250))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [41, 116, 110], ⟨areaIndex (4, 5, 8), true, ((mkRat (91867) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [6, 15, 7, 113, 120], ⟨areaIndex (0, 4, 5), true, ((mkRat (21801) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 9⟩), [33, 119, 31, 10, 50], ⟨areaIndex (3, 6, 9), true, ((mkRat (151) 1600))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [123, 16, 35, 7, 54], ⟨areaIndex (3, 5, 7), true, ((mkRat (21083) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [125, 15, 126, 43, 109], ⟨areaIndex (0, 5, 8), true, ((mkRat (2398) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 8⟩), [35, 43, 125, 83, 66], ⟨areaIndex (4, 5, 6), true, ((mkRat (194283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [36, 43, 37, 83, 109], ⟨areaIndex (6, 7, 8), true, ((mkRat (29899) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 121, 40, 10, 111], ⟨areaIndex (3, 7, 9), true, ((mkRat (49811) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [31, 97, 37, 95, 101, 17, 55], ⟨areaIndex (3, 6, 8), true, ((mkRat (96227) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [43, 95, 133, 16, 124, 17, 58], ⟨areaIndex (3, 5, 6), true, ((mkRat (67637) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [15, 101, 43, 6, 129, 31, 93], ⟨areaIndex (0, 6, 8), true, ((mkRat (193201) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [17, 33, 121, 31, 114, 100, 50], ⟨areaIndex (6, 7, 9), true, ((mkRat (5629) 50000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [9, 40, 21, 100, 10, 39, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (34849) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [134, 7, 15], ⟨areaIndex (0, 3, 6), true, ((mkRat (160637) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [128, 7, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (39683) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [133, 138, 135], ⟨areaIndex (0, 3, 8), true, ((mkRat (706929) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [127, 53, 114], ⟨areaIndex (0, 3, 6), false, ((mkRat (107467) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [17, 114, 136], ⟨areaIndex (0, 7, 9), true, ((mkRat (197199) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 132, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (96311) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 137, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (72049) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [134, 133, 43], ⟨areaIndex (3, 5, 8), true, ((mkRat (52591) 125000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [40, 38, 136], ⟨areaIndex (4, 6, 7), true, ((mkRat (14929) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [50, 31, 113, 138, 10, 33], ⟨areaIndex (3, 6, 9), true, ((mkRat (23919) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [141, 134, 15, 7, 6, 113], ⟨areaIndex (0, 4, 5), true, ((mkRat (54637) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 9, true⟩, [141, 134, 15, 7, 10, 114], ⟨areaIndex (0, 5, 9), true, ((mkRat (76397) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [141, 134, 15, 7, 68, 31], ⟨areaIndex (4, 5, 6), false, ((mkRat (174993) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [141, 134, 15, 7, 21, 137, 45], ⟨areaIndex (5, 8, 9), true, ((mkRat (107061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [53, 147, 114, 138, 1, 122, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (72977) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [55, 146, 17, 113, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (540309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [55, 146, 17, 113, 16, 35], ⟨areaIndex (5, 6, 7), true, ((mkRat (6191) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 40, 142, 77, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (444491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [55, 40, 142, 77, 139, 143], ⟨areaIndex (3, 7, 9), true, ((mkRat (202647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [62, 43, 133, 134, 6, 148, 96], ⟨areaIndex (0, 4, 6), true, ((mkRat (17739) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [62, 43, 133, 134, 10, 149, 21], ⟨areaIndex (0, 6, 9), true, ((mkRat (96569) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [118, 136, 40, 38, 130, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (711) 4000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [66, 131, 43, 154, 64, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (46151) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [50, 7, 148], ⟨areaIndex (3, 4, 5), false, ((mkRat (675329) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [53, 147, 158], ⟨areaIndex (0, 3, 6), false, ((mkRat (265857) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [146, 157, 17], ⟨areaIndex (0, 4, 7), true, ((mkRat (18659) 25000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [17, 158, 136], ⟨areaIndex (0, 7, 9), true, ((mkRat (199359) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [31, 23, 152], ⟨areaIndex (1, 3, 4), true, ((mkRat (165977) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 156, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (388647) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [41, 159, 151], ⟨areaIndex (4, 5, 8), true, ((mkRat (377811) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [6, 15, 7, 157, 162], ⟨areaIndex (0, 4, 5), true, ((mkRat (55737) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [10, 15, 7, 158, 162], ⟨areaIndex (0, 5, 9), true, ((mkRat (31033) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [33, 163, 40, 6, 60], ⟨areaIndex (0, 4, 9), true, ((mkRat (114587) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [167, 15, 168, 43, 150], ⟨areaIndex (0, 5, 8), true, ((mkRat (39909) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 8⟩), [35, 43, 167, 154, 66], ⟨areaIndex (4, 5, 6), true, ((mkRat (197661) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [31, 135, 37, 138, 153], ⟨areaIndex (3, 6, 8), true, ((mkRat (199151) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [146, 43, 37, 154, 150], ⟨areaIndex (6, 7, 8), true, ((mkRat (31661) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 164, 40, 10, 155], ⟨areaIndex (3, 7, 9), true, ((mkRat (228627) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 7⟩), [40, 158, 38, 164, 155], ⟨areaIndex (6, 7, 9), true, ((mkRat (15479) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [43, 139, 173, 16, 145, 17, 58], ⟨areaIndex (3, 5, 6), true, ((mkRat (28419) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [165, 5, 6, 22, 1, 27, 48], ⟨areaIndex (2, 4, 5), true, ((mkRat (77299) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [144, 5, 96, 27, 140, 178, 50], ⟨areaIndex (2, 5, 8), true, ((mkRat (7349) 40000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [15, 144, 43, 6, 171, 31, 161], ⟨areaIndex (0, 6, 8), true, ((mkRat (3098) 15625))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [140, 40, 21, 166, 10, 39, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (89297) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [0, 37, 165, 180, 1, 173, 50], ⟨areaIndex (1, 6, 8), true, ((mkRat (110783) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [50, 7, 168], ⟨areaIndex (3, 4, 5), false, ((mkRat (670929) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [177, 7, 15], ⟨areaIndex (0, 3, 6), true, ((mkRat (65619) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [173, 184, 180], ⟨areaIndex (0, 3, 8), true, ((mkRat (362759) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [41, 170, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (207587) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [17, 180, 174], ⟨areaIndex (0, 7, 8), true, ((mkRat (449577) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [17, 158, 176], ⟨areaIndex (0, 7, 9), true, ((mkRat (40997) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 175, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (414627) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 181, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (182297) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [40, 38, 176], ⟨areaIndex (4, 6, 7), true, ((mkRat (38729) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [50, 31, 157, 184, 10, 33], ⟨areaIndex (3, 6, 9), true, ((mkRat (48159) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [162, 177, 15, 7, 153, 31], ⟨areaIndex (4, 5, 6), false, ((mkRat (335037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [162, 177, 15, 7, 21, 181, 45], ⟨areaIndex (5, 8, 9), true, ((mkRat (10797) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [53, 192, 158, 184, 1, 165, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (29849) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [55, 191, 17, 157, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (529057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 8, false⟩, [55, 191, 17, 157, 186, 58], ⟨areaIndex (0, 6, 8), false, ((mkRat (168173) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [55, 191, 17, 157, 16, 35], ⟨areaIndex (5, 6, 7), true, ((mkRat (100179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 7, 8, false⟩, [55, 191, 17, 157, 187, 39], ⟨areaIndex (6, 7, 8), true, ((mkRat (31751) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 40, 188, 170, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (428919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [59, 173, 182, 23, 22, 27, 179], ⟨areaIndex (2, 5, 6), true, ((mkRat (20607) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [62, 43, 173, 177, 6, 168, 186], ⟨areaIndex (0, 4, 6), true, ((mkRat (359829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [62, 43, 173, 177, 10, 169, 21], ⟨areaIndex (0, 6, 9), true, ((mkRat (38887) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [160, 176, 40, 38, 172, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (1123) 6250))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [66, 199, 43, 198, 64, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (91929) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [53, 192, 203], ⟨areaIndex (0, 3, 6), false, ((mkRat (21191) 40000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [191, 202, 17], ⟨areaIndex (0, 4, 7), true, ((mkRat (762661) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [17, 203, 176], ⟨areaIndex (0, 7, 9), true, ((mkRat (411267) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [31, 23, 195], ⟨areaIndex (1, 3, 4), true, ((mkRat (67049) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [41, 204, 194], ⟨areaIndex (4, 5, 8), true, ((mkRat (7613) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [6, 15, 7, 202, 206], ⟨areaIndex (0, 4, 5), true, ((mkRat (224651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [33, 207, 40, 6, 60], ⟨areaIndex (0, 4, 9), true, ((mkRat (28927) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [210, 15, 211, 43, 193], ⟨areaIndex (0, 5, 8), true, ((mkRat (8401) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 8⟩), [35, 43, 210, 198, 66], ⟨areaIndex (4, 5, 6), true, ((mkRat (39807) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [31, 180, 37, 184, 196], ⟨areaIndex (3, 6, 8), true, ((mkRat (1663) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 8⟩), [215, 15, 184, 43, 197], ⟨areaIndex (3, 5, 6), true, ((mkRat (37049) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [191, 43, 37, 198, 193], ⟨areaIndex (6, 7, 8), true, ((mkRat (169427) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 208, 40, 10, 200], ⟨areaIndex (3, 7, 9), true, ((mkRat (7489) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 7⟩), [40, 203, 38, 208, 200], ⟨areaIndex (6, 7, 9), true, ((mkRat (13133) 100000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [209, 5, 6, 22, 1, 27, 48], ⟨areaIndex (2, 4, 5), true, ((mkRat (4843) 31250))⟩⟩,
    ⟨.relation (.six 2 5 0 4 6 8), [37, 5, 180, 220, 186, 201, 196], ⟨areaIndex (2, 5, 8), true, ((mkRat (187979) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [15, 190, 43, 6, 213, 31, 183], ⟨areaIndex (0, 6, 8), true, ((mkRat (100669) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [185, 40, 21, 189, 10, 39, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (91521) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [0, 37, 209, 222, 1, 215, 50], ⟨areaIndex (1, 6, 8), true, ((mkRat (224091) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [216, 7, 15], ⟨areaIndex (0, 3, 6), true, ((mkRat (83549) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [215, 52, 222], ⟨areaIndex (0, 3, 6), false, ((mkRat (6579) 12500))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [215, 225, 222], ⟨areaIndex (0, 3, 8), true, ((mkRat (743409) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [41, 212, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (52177) 125000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [17, 203, 219], ⟨areaIndex (0, 7, 9), true, ((mkRat (83753) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 218, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (26603) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 223, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (184521) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [40, 38, 219], ⟨areaIndex (4, 6, 7), true, ((mkRat (31733) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [50, 31, 202, 225, 10, 33], ⟨areaIndex (3, 6, 9), true, ((mkRat (96893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [226, 216, 15, 7, 6, 202], ⟨areaIndex (0, 4, 5), true, ((mkRat (113063) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 9, true⟩, [226, 216, 15, 7, 10, 203], ⟨areaIndex (0, 5, 9), true, ((mkRat (31397) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [226, 216, 15, 7, 196, 31], ⟨areaIndex (4, 5, 6), false, ((mkRat (325657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [226, 216, 15, 7, 21, 223, 45], ⟨areaIndex (5, 8, 9), true, ((mkRat (10891) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [53, 233, 203, 225, 1, 209, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (150403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [55, 232, 17, 202, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (521559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 8, false⟩, [55, 232, 17, 202, 228, 58], ⟨areaIndex (0, 6, 8), false, ((mkRat (20673) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [55, 232, 17, 202, 16, 35], ⟨areaIndex (5, 6, 7), true, ((mkRat (1577) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 40, 229, 212, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (105031) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [59, 215, 224, 23, 22, 27, 221], ⟨areaIndex (2, 5, 6), true, ((mkRat (20701) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [62, 43, 215, 216, 6, 234, 228], ⟨areaIndex (0, 4, 6), true, ((mkRat (45513) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [62, 43, 215, 216, 10, 235, 21], ⟨areaIndex (0, 6, 9), true, ((mkRat (195803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [205, 219, 40, 38, 214, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (180687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [66, 217, 43, 241, 64, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (458401) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [50, 7, 234], ⟨areaIndex (3, 4, 5), false, ((mkRat (667751) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [232, 244, 17], ⟨areaIndex (0, 4, 7), true, ((mkRat (387217) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [17, 245, 219], ⟨areaIndex (0, 7, 9), true, ((mkRat (420133) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [31, 23, 238], ⟨areaIndex (1, 3, 4), true, ((mkRat (336403) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [41, 246, 237], ⟨areaIndex (4, 5, 8), true, ((mkRat (382597) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [6, 15, 7, 244, 226], ⟨areaIndex (0, 4, 5), true, ((mkRat (226881) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [33, 249, 40, 6, 60], ⟨areaIndex (0, 4, 9), true, ((mkRat (46607) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [252, 15, 253, 43, 236], ⟨areaIndex (0, 5, 8), true, ((mkRat (43513) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [31, 222, 37, 225, 239], ⟨areaIndex (3, 6, 8), true, ((mkRat (214673) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 8⟩), [256, 15, 225, 43, 240], ⟨areaIndex (3, 5, 6), true, ((mkRat (77161) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [232, 43, 37, 241, 236], ⟨areaIndex (6, 7, 8), true, ((mkRat (17709) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 250, 40, 10, 242], ⟨areaIndex (3, 7, 9), true, ((mkRat (61657) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 7⟩), [40, 245, 38, 250, 242], ⟨areaIndex (6, 7, 9), true, ((mkRat (27269) 200000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [43, 249, 37, 16, 252, 17, 58], ⟨areaIndex (4, 5, 6), true, ((mkRat (2007) 10000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [251, 5, 6, 22, 1, 27, 48], ⟨areaIndex (2, 4, 5), true, ((mkRat (155109) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 4 6 8), [37, 5, 222, 262, 228, 243, 239], ⟨areaIndex (2, 5, 8), true, ((mkRat (192463) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [15, 231, 43, 6, 255, 31, 248], ⟨areaIndex (0, 6, 8), true, ((mkRat (50939) 250000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [227, 40, 21, 230, 10, 39, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (23241) 125000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [0, 37, 251, 264, 1, 256, 50], ⟨areaIndex (1, 6, 8), true, ((mkRat (3528) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [257, 7, 15], ⟨areaIndex (0, 3, 6), true, ((mkRat (170161) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [52, 7, 255], ⟨areaIndex (3, 5, 8), false, ((mkRat (668481) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [256, 52, 264], ⟨areaIndex (0, 3, 6), false, ((mkRat (32319) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [256, 267, 264], ⟨areaIndex (0, 3, 8), true, ((mkRat (758751) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [41, 254, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (83807) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [17, 245, 260], ⟨areaIndex (0, 7, 9), true, ((mkRat (106287) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 259, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (108157) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 265, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (46491) 125000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [40, 38, 260], ⟨areaIndex (4, 6, 7), true, ((mkRat (64469) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [50, 31, 244, 267, 10, 33], ⟨areaIndex (3, 6, 9), true, ((mkRat (97471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [269, 257, 15, 7, 6, 244], ⟨areaIndex (0, 4, 5), true, ((mkRat (57731) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 9, true⟩, [269, 257, 15, 7, 10, 245], ⟨areaIndex (0, 5, 9), true, ((mkRat (160029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [269, 257, 15, 7, 239, 31], ⟨areaIndex (4, 5, 6), false, ((mkRat (317231) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [269, 257, 15, 7, 21, 265, 45], ⟨areaIndex (5, 8, 9), true, ((mkRat (6857) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [53, 276, 245, 267, 1, 251, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (151083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [55, 275, 17, 244, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (8071) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 8, false⟩, [55, 275, 17, 244, 271, 58], ⟨areaIndex (0, 6, 8), false, ((mkRat (13081) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [55, 275, 17, 244, 16, 35], ⟨areaIndex (5, 6, 7), true, ((mkRat (25357) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 40, 272, 254, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (413741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [59, 256, 266, 23, 22, 27, 263], ⟨areaIndex (2, 5, 6), true, ((mkRat (104001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [268, 43, 256, 257, 6, 277, 271], ⟨areaIndex (0, 4, 6), true, ((mkRat (370201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [268, 43, 256, 257, 10, 278, 21], ⟨areaIndex (0, 6, 9), true, ((mkRat (198137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [247, 260, 40, 38, 261, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (36303) 200000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [66, 258, 43, 284, 64, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (457571) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [50, 7, 277], ⟨areaIndex (3, 4, 5), false, ((mkRat (662953) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [275, 287, 17], ⟨areaIndex (0, 4, 7), true, ((mkRat (392773) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [17, 288, 260], ⟨areaIndex (0, 7, 9), true, ((mkRat (213741) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [31, 23, 281], ⟨areaIndex (1, 3, 4), true, ((mkRat (337083) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [41, 289, 280], ⟨areaIndex (4, 5, 8), true, ((mkRat (384227) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [6, 15, 7, 287, 269], ⟨areaIndex (0, 4, 5), true, ((mkRat (232021) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 6, 7, 9⟩), [40, 287, 38, 292, 290], ⟨areaIndex (0, 4, 9), true, ((mkRat (117451) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [295, 15, 296, 43, 279], ⟨areaIndex (0, 5, 8), true, ((mkRat (9033) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [31, 264, 37, 267, 282], ⟨areaIndex (3, 6, 8), true, ((mkRat (110251) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 8⟩), [299, 15, 267, 43, 283], ⟨areaIndex (3, 5, 6), true, ((mkRat (2492) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [275, 43, 37, 284, 279], ⟨areaIndex (6, 7, 8), true, ((mkRat (183703) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 293, 40, 10, 285], ⟨areaIndex (3, 7, 9), true, ((mkRat (63021) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 7⟩), [40, 288, 38, 293, 285], ⟨areaIndex (6, 7, 9), true, ((mkRat (9) 64))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [43, 292, 37, 16, 295, 17, 58], ⟨areaIndex (4, 5, 6), true, ((mkRat (202481) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [294, 5, 6, 22, 1, 27, 48], ⟨areaIndex (2, 4, 5), true, ((mkRat (38797) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 4 6 8), [37, 5, 264, 305, 271, 286, 282], ⟨areaIndex (2, 5, 8), true, ((mkRat (39163) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [15, 274, 43, 6, 298, 31, 291], ⟨areaIndex (0, 6, 8), true, ((mkRat (103281) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [270, 40, 21, 273, 10, 39, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (37631) 200000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [0, 37, 294, 307, 1, 299, 50], ⟨areaIndex (1, 6, 8), true, ((mkRat (2843) 12500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [300, 7, 15], ⟨areaIndex (0, 3, 6), true, ((mkRat (21593) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [52, 7, 298], ⟨areaIndex (3, 5, 8), false, ((mkRat (661873) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [299, 52, 307], ⟨areaIndex (0, 3, 6), false, ((mkRat (508469) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [299, 310, 307], ⟨areaIndex (0, 3, 8), true, ((mkRat (96569) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [41, 297, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (210451) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [17, 288, 303], ⟨areaIndex (0, 7, 9), true, ((mkRat (215881) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 302, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (109521) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 308, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (74831) 200000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [40, 38, 303], ⟨areaIndex (4, 6, 7), true, ((mkRat (2613) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [50, 31, 287, 310, 10, 33], ⟨areaIndex (3, 6, 9), true, ((mkRat (97957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [312, 300, 15, 7, 6, 287], ⟨areaIndex (0, 4, 5), true, ((mkRat (235961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 9, true⟩, [312, 300, 15, 7, 10, 288], ⟨areaIndex (0, 5, 9), true, ((mkRat (163173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [312, 300, 15, 7, 282, 31], ⟨areaIndex (4, 5, 6), false, ((mkRat (310581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [312, 300, 15, 7, 21, 308, 45], ⟨areaIndex (5, 8, 9), true, ((mkRat (27601) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [53, 319, 288, 310, 1, 294, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (151939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [55, 318, 17, 287, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (64033) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 8, false⟩, [55, 318, 17, 287, 314, 58], ⟨areaIndex (0, 6, 8), false, ((mkRat (323783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [55, 318, 17, 287, 16, 35], ⟨areaIndex (5, 6, 7), true, ((mkRat (20371) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 40, 315, 297, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (407127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [59, 299, 309, 23, 22, 27, 306], ⟨areaIndex (2, 5, 6), true, ((mkRat (26093) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [311, 43, 299, 300, 6, 320, 314], ⟨areaIndex (0, 4, 6), true, ((mkRat (3013) 8000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [311, 43, 299, 300, 10, 321, 21], ⟨areaIndex (0, 6, 9), true, ((mkRat (25103) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 4, true⟩, [290, 303, 40, 38, 330, 292], ⟨areaIndex (0, 4, 9), true, ((mkRat (236207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [290, 303, 40, 38, 304, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (182207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [66, 301, 43, 327, 64, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (228431) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [50, 7, 320], ⟨areaIndex (3, 4, 5), false, ((mkRat (164479) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [318, 330, 17], ⟨areaIndex (0, 4, 7), true, ((mkRat (637) 800))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [41, 332, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (422207) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [17, 331, 303], ⟨areaIndex (0, 7, 9), true, ((mkRat (434449) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [31, 23, 324], ⟨areaIndex (1, 3, 4), true, ((mkRat (337939) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [41, 333, 323], ⟨areaIndex (4, 5, 8), true, ((mkRat (385611) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [6, 15, 7, 330, 312], ⟨areaIndex (0, 4, 5), true, ((mkRat (14821) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 6, 7, 9⟩), [40, 330, 38, 336, 334], ⟨areaIndex (0, 4, 9), true, ((mkRat (238753) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [340, 15, 341, 43, 322], ⟨areaIndex (0, 5, 8), true, ((mkRat (93237) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [31, 307, 37, 310, 325], ⟨areaIndex (3, 6, 8), true, ((mkRat (225667) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 9⟩), [31, 331, 38, 310, 325], ⟨areaIndex (3, 6, 9), true, ((mkRat (99181) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 8⟩), [344, 15, 310, 43, 326], ⟨areaIndex (3, 5, 6), true, ((mkRat (41013) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [318, 43, 37, 327, 322], ⟨areaIndex (6, 7, 8), true, ((mkRat (94651) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 338, 40, 10, 328], ⟨areaIndex (3, 7, 9), true, ((mkRat (257771) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 7⟩), [40, 331, 38, 338, 328], ⟨areaIndex (6, 7, 9), true, ((mkRat (29023) 200000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [43, 336, 37, 16, 340, 17, 58], ⟨areaIndex (4, 5, 6), true, ((mkRat (20417) 100000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [339, 5, 6, 22, 1, 27, 48], ⟨areaIndex (2, 4, 5), true, ((mkRat (77643) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 4 6 8), [37, 5, 307, 351, 337, 329, 325], ⟨areaIndex (2, 5, 8), true, ((mkRat (199291) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [15, 317, 43, 6, 343, 31, 335], ⟨areaIndex (0, 6, 8), true, ((mkRat (654) 3125))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [313, 40, 21, 316, 10, 39, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (190077) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [0, 37, 339, 353, 1, 344, 50], ⟨areaIndex (1, 6, 8), true, ((mkRat (229037) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [351, 5, 341], ⟨areaIndex (0, 2, 4), true, ((mkRat (242711) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [346, 7, 15], ⟨areaIndex (0, 3, 6), true, ((mkRat (87513) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [52, 7, 343], ⟨areaIndex (3, 5, 8), false, ((mkRat (656059) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [344, 52, 353], ⟨areaIndex (0, 3, 6), false, ((mkRat (250293) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [344, 357, 353], ⟨areaIndex (0, 3, 8), true, ((mkRat (784999) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [41, 342, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (424753) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [17, 353, 347], ⟨areaIndex (0, 7, 8), true, ((mkRat (245791) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [17, 331, 349], ⟨areaIndex (0, 7, 9), true, ((mkRat (438939) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 348, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (443771) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 354, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (376077) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [40, 38, 349], ⟨areaIndex (4, 6, 7), true, ((mkRat (66223) 200000))⟩⟩,
    ⟨.relation (.contact 0), [356], ⟨areaIndex (0, 1, 3), true, ((mkRat (242711) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [359, 346, 15, 7, 6, 330], ⟨areaIndex (0, 4, 5), true, ((mkRat (240871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 9, true⟩, [359, 346, 15, 7, 10, 331], ⟨areaIndex (0, 5, 9), true, ((mkRat (83121) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [359, 346, 15, 7, 325, 31], ⟨areaIndex (4, 5, 6), false, ((mkRat (38081) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [359, 346, 15, 7, 21, 354, 45], ⟨areaIndex (5, 8, 9), true, ((mkRat (22207) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [53, 345, 331, 357, 1, 339, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (38237) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [55, 366, 17, 330, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (253887) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 8, false⟩, [55, 366, 17, 330, 361, 58], ⟨areaIndex (0, 6, 8), false, ((mkRat (5003) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 40, 363, 342, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (7999) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [59, 344, 355, 23, 22, 27, 352], ⟨areaIndex (2, 5, 6), true, ((mkRat (104757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [358, 43, 344, 346, 6, 368, 361], ⟨areaIndex (0, 4, 6), true, ((mkRat (383107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [358, 43, 344, 346, 10, 369, 21], ⟨areaIndex (0, 6, 9), true, ((mkRat (50847) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 4, true⟩, [334, 349, 40, 38, 377, 336], ⟨areaIndex (0, 4, 9), true, ((mkRat (30009) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [334, 349, 40, 38, 350, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (182833) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [50, 7, 368], ⟨areaIndex (3, 4, 5), false, ((mkRat (326503) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [366, 377, 17], ⟨areaIndex (0, 4, 7), true, ((mkRat (403611) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [55, 377, 17], ⟨areaIndex (4, 6, 7), false, ((mkRat (227891) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [41, 379, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (53259) 125000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [17, 378, 349], ⟨areaIndex (0, 7, 9), true, ((mkRat (441503) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [31, 23, 372], ⟨areaIndex (1, 3, 4), true, ((mkRat (84737) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [41, 380, 371], ⟨areaIndex (4, 5, 8), true, ((mkRat (96717) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [6, 15, 7, 377, 359], ⟨areaIndex (0, 4, 5), true, ((mkRat (9683) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 6, 7, 9⟩), [40, 377, 38, 382, 383], ⟨areaIndex (0, 4, 9), true, ((mkRat (759) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [387, 15, 388, 43, 370], ⟨areaIndex (0, 5, 8), true, ((mkRat (191997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [31, 353, 37, 357, 373], ⟨areaIndex (3, 6, 8), true, ((mkRat (57667) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 9⟩), [31, 378, 38, 357, 373], ⟨areaIndex (3, 6, 9), true, ((mkRat (101363) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 8⟩), [391, 15, 357, 43, 374], ⟨areaIndex (3, 5, 6), true, ((mkRat (16867) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 385, 40, 10, 375], ⟨areaIndex (3, 7, 9), true, ((mkRat (264037) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 7⟩), [40, 378, 38, 385, 375], ⟨areaIndex (6, 7, 9), true, ((mkRat (29991) 200000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [43, 382, 37, 16, 387, 17, 58], ⟨areaIndex (4, 5, 6), true, ((mkRat (205879) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [386, 5, 6, 22, 1, 27, 48], ⟨areaIndex (2, 4, 5), true, ((mkRat (77701) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 4 6 8), [37, 5, 353, 397, 384, 376, 373], ⟨areaIndex (2, 5, 8), true, ((mkRat (4061) 20000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [15, 365, 43, 6, 390, 31, 381], ⟨areaIndex (0, 6, 8), true, ((mkRat (105957) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [360, 40, 21, 364, 10, 39, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (191887) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [367, 37, 386, 399, 1, 391, 50], ⟨areaIndex (1, 6, 8), true, ((mkRat (115877) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [397, 5, 388], ⟨areaIndex (0, 2, 4), true, ((mkRat (490477) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [393, 7, 15], ⟨areaIndex (0, 3, 6), true, ((mkRat (35467) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [52, 7, 390], ⟨areaIndex (3, 5, 8), false, ((mkRat (81317) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [391, 52, 399], ⟨areaIndex (0, 3, 6), false, ((mkRat (492951) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [391, 403, 399], ⟨areaIndex (0, 3, 8), true, ((mkRat (199313) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 8)), [65, 55, 362], ⟨areaIndex (0, 4, 8), false, ((mkRat (374971) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [41, 389, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (5361) 12500))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [17, 378, 395], ⟨areaIndex (0, 7, 9), true, ((mkRat (446343) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 394, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (450037) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 400, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (377887) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [40, 38, 395], ⟨areaIndex (4, 6, 7), true, ((mkRat (67191) 200000))⟩⟩,
    ⟨.relation (.contact 0), [402], ⟨areaIndex (0, 1, 3), true, ((mkRat (490477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [405, 393, 15, 7, 6, 377], ⟨areaIndex (0, 4, 5), true, ((mkRat (3841) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 9, true⟩, [405, 393, 15, 7, 10, 378], ⟨areaIndex (0, 5, 9), true, ((mkRat (1693) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [405, 393, 15, 7, 373, 31], ⟨areaIndex (4, 5, 6), false, ((mkRat (74659) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [405, 393, 15, 7, 21, 400, 45], ⟨areaIndex (5, 8, 9), true, ((mkRat (22331) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 4, 8, false⟩, [52, 391, 399, 403, 407, 61], ⟨areaIndex (4, 6, 8), false, ((mkRat (17957) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [53, 392, 378, 403, 1, 386, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (38491) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [55, 412, 17, 377, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (251467) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 8, false⟩, [55, 412, 17, 377, 408, 58], ⟨areaIndex (0, 6, 8), false, ((mkRat (79081) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [55, 412, 17, 377, 16, 35], ⟨areaIndex (5, 6, 7), true, ((mkRat (51393) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 40, 409, 389, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (196273) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [59, 391, 401, 23, 22, 27, 398], ⟨areaIndex (2, 5, 6), true, ((mkRat (26293) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [404, 43, 391, 393, 6, 414, 408], ⟨areaIndex (0, 4, 6), true, ((mkRat (389651) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [404, 43, 391, 393, 10, 415, 21], ⟨areaIndex (0, 6, 9), true, ((mkRat (51493) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 4, 7, false⟩, [64, 422, 412, 396, 64], ⟨areaIndex (4, 6, 7), false, ((mkRat (455023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 4, true⟩, [427, 395, 40, 38, 425, 382], ⟨areaIndex (0, 4, 9), true, ((mkRat (244623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [427, 395, 40, 38, 396, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (91961) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [50, 7, 414], ⟨areaIndex (3, 4, 5), false, ((mkRat (648053) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [412, 425, 17], ⟨areaIndex (0, 4, 7), true, ((mkRat (409303) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [55, 425, 17], ⟨areaIndex (4, 6, 7), false, ((mkRat (224619) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [41, 428, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (430623) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [17, 426, 395], ⟨areaIndex (0, 7, 9), true, ((mkRat (448927) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [31, 23, 419], ⟨areaIndex (1, 3, 4), true, ((mkRat (84991) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [41, 429, 417], ⟨areaIndex (4, 5, 8), true, ((mkRat (388577) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [6, 15, 7, 425, 405], ⟨areaIndex (0, 4, 5), true, ((mkRat (247059) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 6, 7, 9⟩), [40, 425, 38, 431, 432], ⟨areaIndex (0, 4, 9), true, ((mkRat (25013) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [436, 15, 437, 43, 416], ⟨areaIndex (0, 5, 8), true, ((mkRat (197947) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [31, 399, 37, 403, 420], ⟨areaIndex (3, 6, 8), true, ((mkRat (235937) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 9⟩), [31, 426, 38, 403, 420], ⟨areaIndex (3, 6, 9), true, ((mkRat (103671) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 8⟩), [440, 15, 403, 43, 421], ⟨areaIndex (3, 5, 6), true, ((mkRat (173639) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 434, 40, 10, 423], ⟨areaIndex (3, 7, 9), true, ((mkRat (33847) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 7⟩), [40, 426, 38, 434, 423], ⟨areaIndex (6, 7, 9), true, ((mkRat (31031) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [435, 5, 6, 22, 1, 27, 48], ⟨areaIndex (2, 4, 5), true, ((mkRat (155519) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 4 6 8), [37, 5, 399, 445, 433, 424, 420], ⟨areaIndex (2, 5, 8), true, ((mkRat (20717) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [15, 411, 43, 6, 439, 31, 430], ⟨areaIndex (0, 6, 8), true, ((mkRat (214647) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [406, 40, 21, 410, 10, 39, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (38747) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [6, 43, 411, 15, 433, 442, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (26117) 125000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [413, 37, 435, 447, 1, 440, 50], ⟨areaIndex (1, 6, 8), true, ((mkRat (234839) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [442, 7, 15], ⟨areaIndex (0, 3, 6), true, ((mkRat (359639) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [52, 7, 439], ⟨areaIndex (3, 5, 8), false, ((mkRat (322293) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [440, 52, 447], ⟨areaIndex (0, 3, 6), false, ((mkRat (484949) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [440, 451, 447], ⟨areaIndex (0, 3, 8), true, ((mkRat (810223) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [418, 420, 447], ⟨areaIndex (0, 4, 8), false, ((mkRat (184303) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [41, 438, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (43613) 100000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [17, 426, 444], ⟨areaIndex (0, 7, 9), true, ((mkRat (454127) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 443, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (57097) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 448, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (75947) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [442, 440, 43], ⟨areaIndex (3, 5, 8), true, ((mkRat (31411) 62500))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [40, 38, 444], ⟨areaIndex (4, 6, 7), true, ((mkRat (68231) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [453, 442, 15, 7, 6, 425], ⟨areaIndex (0, 4, 5), true, ((mkRat (50227) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 9, true⟩, [453, 442, 15, 7, 10, 426], ⟨areaIndex (0, 5, 9), true, ((mkRat (17259) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [453, 442, 15, 7, 420, 31], ⟨areaIndex (4, 5, 6), false, ((mkRat (146101) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [453, 442, 15, 7, 21, 448, 45], ⟨areaIndex (5, 8, 9), true, ((mkRat (56159) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [52, 460, 439, 7, 50, 459], ⟨areaIndex (3, 4, 5), false, ((mkRat (642213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 4, 8, false⟩, [52, 440, 447, 451, 455, 61], ⟨areaIndex (4, 6, 8), false, ((mkRat (439811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [53, 441, 426, 451, 1, 435, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (154993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [55, 461, 17, 425, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (248867) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 8, false⟩, [55, 461, 17, 425, 456, 58], ⟨areaIndex (0, 6, 8), false, ((mkRat (19493) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [55, 461, 17, 425, 16, 35], ⟨areaIndex (5, 6, 7), true, ((mkRat (20661) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 40, 457, 438, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (192381) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [59, 440, 450, 23, 22, 27, 446], ⟨areaIndex (2, 5, 6), true, ((mkRat (26407) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [452, 43, 440, 442, 6, 462, 456], ⟨areaIndex (0, 4, 6), true, ((mkRat (397457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [452, 43, 440, 442, 10, 463, 21], ⟨areaIndex (0, 6, 9), true, ((mkRat (208843) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 4, true⟩, [432, 444, 40, 38, 474, 431], ⟨areaIndex (0, 4, 9), true, ((mkRat (50349) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [432, 444, 40, 38, 449, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (186923) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [473, 5, 15], ⟨areaIndex (0, 2, 6), true, ((mkRat (72907) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [461, 474, 17], ⟨areaIndex (0, 4, 7), true, ((mkRat (207903) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [55, 474, 17], ⟨areaIndex (4, 6, 7), false, ((mkRat (55179) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [41, 476, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (87549) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [17, 475, 444], ⟨areaIndex (0, 7, 9), true, ((mkRat (228499) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [31, 23, 468], ⟨areaIndex (1, 3, 4), true, ((mkRat (340993) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [41, 477, 465], ⟨areaIndex (4, 5, 8), true, ((mkRat (392241) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [6, 15, 7, 474, 453], ⟨areaIndex (0, 4, 5), true, ((mkRat (31579) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 6, 7, 9⟩), [40, 474, 38, 479, 480], ⟨areaIndex (0, 4, 9), true, ((mkRat (258937) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [40, 449, 35, 38, 480], ⟨areaIndex (4, 5, 9), true, ((mkRat (47557) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [484, 15, 485, 43, 464], ⟨areaIndex (0, 5, 8), true, ((mkRat (41049) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [31, 447, 37, 451, 469], ⟨areaIndex (3, 6, 8), true, ((mkRat (120849) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 8⟩), [489, 15, 451, 43, 470], ⟨areaIndex (3, 5, 6), true, ((mkRat (179309) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 8⟩), [37, 15, 474, 43, 464], ⟨areaIndex (0, 6, 8), true, ((mkRat (215297) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [461, 43, 37, 471, 464], ⟨areaIndex (6, 7, 8), true, ((mkRat (207217) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 482, 40, 10, 472], ⟨areaIndex (3, 7, 9), true, ((mkRat (55641) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 7⟩), [40, 475, 38, 482, 472], ⟨areaIndex (6, 7, 9), true, ((mkRat (160939) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [483, 5, 6, 22, 1, 27, 48], ⟨areaIndex (2, 4, 5), true, ((mkRat (155637) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 4 6 8), [37, 5, 491, 495, 481, 473, 469], ⟨areaIndex (2, 5, 8), true, ((mkRat (53087) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [15, 459, 43, 6, 488, 31, 466], ⟨areaIndex (0, 6, 8), true, ((mkRat (54481) 250000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [454, 40, 21, 458, 10, 39, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (97851) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [6, 43, 459, 15, 481, 490, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (42619) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [495, 5, 485], ⟨areaIndex (0, 2, 4), true, ((mkRat (501269) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [496, 5, 488], ⟨areaIndex (0, 2, 8), true, ((mkRat (510593) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [490, 7, 15], ⟨areaIndex (0, 3, 6), true, ((mkRat (365309) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [52, 7, 488], ⟨areaIndex (3, 5, 8), false, ((mkRat (79661) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [489, 52, 497], ⟨areaIndex (0, 3, 6), false, ((mkRat (475911) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [489, 502, 497], ⟨areaIndex (0, 3, 8), true, ((mkRat (824931) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [467, 469, 497], ⟨areaIndex (0, 4, 8), false, ((mkRat (719621) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [41, 486, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (444937) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [17, 497, 492], ⟨areaIndex (0, 7, 8), true, ((mkRat (518141) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [17, 475, 494], ⟨areaIndex (0, 7, 9), true, ((mkRat (231391) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [31, 490, 499], ⟨areaIndex (3, 4, 5), true, ((mkRat (121351) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 493, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (92841) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [490, 489, 43], ⟨areaIndex (3, 5, 8), true, ((mkRat (514007) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [41, 487, 465], ⟨areaIndex (4, 5, 8), true, ((mkRat (197773) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [40, 38, 494], ⟨areaIndex (4, 6, 7), true, ((mkRat (346939) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [471, 43, 492], ⟨areaIndex (5, 7, 8), true, ((mkRat (201761) 500000))⟩⟩,
    ⟨.relation (.contact 0), [500], ⟨areaIndex (0, 1, 3), true, ((mkRat (501269) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [50, 510, 485, 7, 50], ⟨areaIndex (0, 4, 5), false, ((mkRat (408473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [504, 490, 15, 7, 6, 474], ⟨areaIndex (0, 4, 5), true, ((mkRat (25743) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [55, 514, 17, 474, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (9839) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 40, 509, 486, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (376107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 5, 6, false⟩, [506, 41, 21, 486, 15, 499, 43], ⟨areaIndex (5, 6, 9), true, ((mkRat (2713) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [503, 43, 489, 490, 6, 518, 507], ⟨areaIndex (0, 4, 6), true, ((mkRat (203431) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 501 (0, 2, 8) true, [((mkRat (-510593) 1000000), []), (1, [1, 11])]⟩,
    ⟨.endpoint 505 (0, 3, 8) true, [((mkRat (-824931) 1000000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 516 (0, 1, 3) false, [((mkRat (-501269) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 508 (0, 7, 8) true, [((mkRat (-518141) 1000000), []), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 511 (3, 4, 7) false, [((mkRat (-292841) 200000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 483 (1, 3, 4) true, [((mkRat (659007) 1000000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 515 (5, 7, 8) true, [((mkRat (-201761) 500000), []), (1, [4, 9]), (-1, [4, 11]), (-1, [5, 8]), (1, [5, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 513 (4, 5, 8) true, [((mkRat (-197773) 500000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 37 (4, 6, 8) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 41 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 33 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 498 (3, 8, 9) true, [((mkRat (-97851) 500000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 15 (0, 5, 6) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.endpoint 499 (4, 5, 6) true, [((mkRat (-42619) 200000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 43 (5, 6, 8) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [4, 11]), (-1, [5, 6]), (1, [5, 10]), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 521 (5, 6, 9) true, [((mkRat (-2713) 25000), []), (1, [4, 7]), (-1, [4, 13]), (-1, [5, 6]), (1, [5, 12]), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.endpoint 7 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 502 (0, 3, 6) true, [((mkRat (-365309) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 10 (0, 3, 9) true, [((mkRat (-347) 500), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 518 (0, 4, 5) false, [((mkRat (-25743) 100000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 517 (0, 4, 5) false, [((mkRat (408473) 1000000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 522 (0, 4, 6) false, [((mkRat (-203431) 500000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 519 (0, 4, 6) false, [((mkRat (9839) 20000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 520 (0, 4, 9) false, [((mkRat (376107) 1000000), []), (1, [3, 13]), (-1, [12])]⟩,
    ⟨.endpoint 488 (0, 5, 8) true, [((mkRat (-41049) 200000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 512 (3, 5, 8) false, [((mkRat (-514007) 1000000), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 35 (4, 5, 7) true, [((mkRat (-347) 500), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 514 (4, 6, 7) true, [((mkRat (-346939) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.endpoint 478 (0, 2, 6) true, [((mkRat (-72907) 250000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 45 (6, 8, 9) true, [((mkRat (-93) 1000), []), (1, [6, 11]), (-1, [6, 13]), (-1, [7, 10]), (1, [7, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 40 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 38 (4, 6, 9) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [3, 13]), (-1, [6]), (1, [6, 13]), (-1, [7, 12]), (1, [12])]⟩],
    [⟨0, 2, true, ((mkRat (22991) 200000))⟩,
    ⟨1, 1, true, ((mkRat (510593) 1000000))⟩,
    ⟨2, 2, false, ((mkRat (311101) 1000000))⟩,
    ⟨2, 11, true, ((mkRat (44481) 50000))⟩,
    ⟨3, 0, true, ((mkRat (501269) 1000000))⟩,
    ⟨4, 9, false, ((mkRat (53517) 62500))⟩,
    ⟨4, 10, false, ((mkRat (405233) 500000))⟩,
    ⟨5, 3, true, ((mkRat (22991) 200000))⟩,
    ⟨6, 9, true, ((mkRat (639453) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (160121) 200000))⟩,
    ⟨8, 10, false, ((mkRat (751167) 1000000))⟩,
    ⟨9, 10, true, ((mkRat (112927) 200000))⟩,
    ⟨10, 7, false, ((mkRat (561467) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (853823) 1000000))⟩,
    ⟨12, 12, true, ((mkRat (366211) 1000000))⟩,
    ⟨13, 12, false, ((mkRat (120911) 200000))⟩,
    ⟨14, 4, true, ((mkRat (128607) 500000))⟩,
    ⟨15, 6, true, ((mkRat (428137) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (5527) 12500))⟩,
    ⟨17, 6, true, ((mkRat (443519) 1000000))⟩,
    ⟨18, 5, true, ((mkRat (15321) 125000))⟩,
    ⟨19, 7, true, ((mkRat (416293) 1000000))⟩,
    ⟨20, 13, true, ((mkRat (736097) 1000000))⟩,
    ⟨21, 4, true, ((mkRat (271519) 1000000))⟩,
    ⟨22, 4, false, ((mkRat (112397) 250000))⟩,
    ⟨23, 6, true, ((mkRat (113679) 250000))⟩,
    ⟨24, 6, false, ((mkRat (303951) 500000))⟩,
    ⟨25, 12, false, ((mkRat (138109) 250000))⟩,
    ⟨26, 4, true, ((mkRat (274451) 1000000))⟩,
    ⟨27, 4, false, ((mkRat (417091) 1000000))⟩,
    ⟨28, 3, false, ((mkRat (39249) 200000))⟩,
    ⟨28, 5, false, ((mkRat (94979) 500000))⟩,
    ⟨28, 8, true, ((mkRat (37281) 40000))⟩,
    ⟨29, 7, false, ((mkRat (552823) 1000000))⟩,
    ⟨30, 0, true, ((mkRat (510593) 1000000))⟩,
    ⟨30, 1, false, ((mkRat (160121) 200000))⟩,
    ⟨0, 2, true, ((mkRat (58081) 500000))⟩,
    ⟨2, 2, false, ((mkRat (310057) 1000000))⟩,
    ⟨2, 11, true, ((mkRat (22263) 25000))⟩,
    ⟨4, 9, false, ((mkRat (4267) 5000))⟩,
    ⟨5, 3, true, ((mkRat (58081) 500000))⟩,
    ⟨6, 9, true, ((mkRat (641377) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (791549) 1000000))⟩,
    ⟨8, 10, false, ((mkRat (361873) 500000))⟩,
    ⟨9, 10, true, ((mkRat (566961) 1000000))⟩,
    ⟨31, 1, true, ((mkRat (21101) 40000))⟩,
    ⟨10, 7, false, ((mkRat (108161) 200000))⟩,
    ⟨10, 10, true, ((mkRat (594141) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (169387) 200000))⟩,
    ⟨12, 12, true, ((mkRat (374449) 1000000))⟩,
    ⟨14, 4, true, ((mkRat (137511) 500000))⟩,
    ⟨16, 6, true, ((mkRat (119749) 250000))⟩,
    ⟨18, 5, true, ((mkRat (124947) 1000000))⟩,
    ⟨19, 7, true, ((mkRat (8419) 20000))⟩,
    ⟨20, 13, true, ((mkRat (92187) 125000))⟩,
    ⟨24, 6, false, ((mkRat (598081) 1000000))⟩,
    ⟨25, 12, false, ((mkRat (271157) 500000))⟩,
    ⟨26, 4, true, ((mkRat (279481) 1000000))⟩,
    ⟨27, 4, false, ((mkRat (103923) 250000))⟩,
    ⟨28, 3, false, ((mkRat (1923) 10000))⟩,
    ⟨28, 5, false, ((mkRat (187699) 1000000))⟩,
    ⟨28, 8, true, ((mkRat (468309) 500000))⟩,
    ⟨32, 12, false, ((mkRat (529921) 1000000))⟩,
    ⟨30, 0, true, ((mkRat (21101) 40000))⟩,
    ⟨30, 1, false, ((mkRat (791549) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (117491) 1000000))⟩,
    ⟨2, 2, false, ((mkRat (14733) 50000))⟩,
    ⟨2, 11, true, ((mkRat (894737) 1000000))⟩,
    ⟨4, 9, false, ((mkRat (405509) 500000))⟩,
    ⟨4, 11, true, ((mkRat (899209) 1000000))⟩,
    ⟨5, 3, true, ((mkRat (117491) 1000000))⟩,
    ⟨6, 2, false, ((mkRat (285013) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (80437) 125000))⟩,
    ⟨7, 0, false, ((mkRat (787933) 1000000))⟩,
    ⟨8, 10, false, ((mkRat (11206) 15625))⟩,
    ⟨8, 11, true, ((mkRat (911447) 1000000))⟩,
    ⟨31, 1, true, ((mkRat (539247) 1000000))⟩,
    ⟨10, 7, false, ((mkRat (267381) 500000))⟩,
    ⟨10, 10, true, ((mkRat (299657) 500000))⟩,
    ⟨11, 13, false, ((mkRat (844921) 1000000))⟩,
    ⟨12, 12, true, ((mkRat (377951) 1000000))⟩,
    ⟨33, 13, false, ((mkRat (841421) 1000000))⟩,
    ⟨14, 4, true, ((mkRat (142913) 500000))⟩,
    ⟨16, 6, true, ((mkRat (490333) 1000000))⟩,
    ⟨18, 5, true, ((mkRat (126581) 1000000))⟩,
    ⟨19, 7, true, ((mkRat (211459) 500000))⟩,
    ⟨20, 13, true, ((mkRat (147681) 200000))⟩,
    ⟨24, 6, false, ((mkRat (118957) 200000))⟩,
    ⟨27, 4, false, ((mkRat (414649) 1000000))⟩,
    ⟨28, 3, false, ((mkRat (183221) 1000000))⟩,
    ⟨28, 5, false, ((mkRat (177559) 1000000))⟩,
    ⟨28, 8, true, ((mkRat (237123) 250000))⟩,
    ⟨29, 7, false, ((mkRat (527031) 1000000))⟩,
    ⟨34, 12, true, ((mkRat (381101) 1000000))⟩,
    ⟨32, 12, false, ((mkRat (261197) 500000))⟩,
    ⟨30, 0, true, ((mkRat (539247) 1000000))⟩,
    ⟨30, 1, false, ((mkRat (787933) 1000000))⟩],
    [((mkRat (539247) 1000000), (mkRat (787933) 1000000)), ((mkRat (539247) 1000000), (mkRat (787933) 1000000)), ((mkRat (117491) 1000000), (mkRat (285013) 1000000)), ((mkRat (117491) 1000000), (mkRat (183221) 1000000)), ((mkRat (142913) 500000), (mkRat (414649) 1000000)), ((mkRat (126581) 1000000), (mkRat (177559) 1000000)), ((mkRat (490333) 1000000), (mkRat (118957) 200000)), ((mkRat (211459) 500000), (mkRat (527031) 1000000)), ((mkRat (237123) 250000), 1), ((mkRat (80437) 125000), (mkRat (405509) 500000)), ((mkRat (299657) 500000), (mkRat (11206) 15625)), ((mkRat (911447) 1000000), 1), ((mkRat (381101) 1000000), (mkRat (261197) 500000)), ((mkRat (147681) 200000), (mkRat (841421) 1000000))]⟩⟩

def bittt_node_rpmppmpppmppEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-50679308559) 200000000000)),
    .box (0, 3, 9) true ((mkRat (-294757959439) 500000000000)),
    .box (0, 4, 5) false ((mkRat (-253293462461) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-393769853149) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-226935002959) 1000000000000)),
    .box (0, 5, 8) true ((mkRat (-66586388183) 500000000000)),
    .box (0, 5, 9) true ((mkRat (-29574897821) 250000000000)),
    .box (0, 6, 8) true ((mkRat (-68934341147) 1000000000000)),
    .box (0, 6, 9) true ((mkRat (-86746506651) 1000000000000)),
    .box (0, 7, 9) true ((mkRat (-34587537271) 125000000000)),
    .box (1, 2, 9) true ((mkRat (-261257308609) 1000000000000)),
    .box (1, 3, 5) false ((mkRat (-46701824089) 250000000000)),
    .box (1, 3, 9) true ((mkRat (-3553382873) 25000000000)),
    .box (1, 5, 6) true ((mkRat (-129111858583) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-37285524917) 100000000000)),
    .box (1, 5, 8) true ((mkRat (-1262301247) 3906250000)),
    .box (1, 5, 9) true ((mkRat (-48691048249) 250000000000)),
    .box (1, 6, 7) true ((mkRat (-62703503189) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-23727895303) 125000000000)),
    .box (1, 6, 9) true ((mkRat (-34985750811) 500000000000)),
    .box (1, 7, 9) true ((mkRat (6158746549) 100000000000)),
    .box (1, 8, 9) false ((mkRat (9358570727) 125000000000)),
    .box (2, 4, 5) true ((mkRat (-12427856599) 250000000000)),
    .box (2, 4, 6) false ((mkRat (2616025649) 62500000000)),
    .box (2, 4, 9) false ((mkRat (-992259109) 25000000000)),
    .box (2, 5, 6) false ((mkRat (-22004808019) 500000000000)),
    .box (2, 5, 7) false ((mkRat (-131980955953) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-121167814233) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-1997610643) 31250000000)),
    .box (2, 6, 7) false ((mkRat (-64017379613) 500000000000)),
    .box (2, 6, 8) false ((mkRat (15067292247) 500000000000)),
    .box (2, 7, 9) true ((mkRat (-289430852739) 1000000000000)),
    .box (2, 8, 9) true ((mkRat (-29857194713) 500000000000)),
    .box (3, 4, 5) true ((mkRat (-463566975047) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-198536739399) 500000000000)),
    .box (3, 5, 9) false ((mkRat (-79178533929) 250000000000)),
    .box (3, 6, 8) false ((mkRat (-78433614481) 500000000000)),
    .box (3, 6, 9) false ((mkRat (37204599) 20000000000)),
    .box (4, 5, 7) true ((mkRat (-546885238799) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-5110210871) 50000000000)),
    .box (4, 6, 7) true ((mkRat (-215225247343) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (703598943) 50000000000)),
    .box (5, 7, 9) true ((mkRat (-55449361681) 250000000000)),
    .box (5, 8, 9) true ((mkRat (468618291) 25000000000)),
    .box (6, 7, 9) true ((mkRat (-83195481233) 1000000000000)),
    .box (6, 8, 9) true ((mkRat (-1574378157) 200000000000)),
    .capacity ⟨(0, 2, 9), [5], 6, ((2, 6, 9), true)⟩ true ((mkRat (662983372793) 1000000000000))],
   .capacity (2, 4, 8) false [6, 9] ((mkRat (599693) 1000000))⟩

def bittt_node_rpmppmpppmppStage0Input : Box := [((mkRat (229577) 500000), (mkRat (911899) 1000000)), ((mkRat (229577) 500000), (mkRat (892941) 1000000)), ((mkRat (104143) 1000000), (mkRat (79291) 200000)), ((mkRat (50983) 500000), (mkRat (105513) 500000)), ((mkRat (116077) 500000), (mkRat (63733) 125000)), ((mkRat (117177) 1000000), (mkRat (104939) 500000)), ((mkRat (412427) 1000000), (mkRat (41383) 62500)), ((mkRat (368813) 1000000), (mkRat (121467) 200000)), ((mkRat (452851) 500000), 1), ((mkRat (574921) 1000000), (mkRat (880503) 1000000)), ((mkRat (543869) 1000000), (mkRat (440111) 500000)), ((mkRat (78531) 100000), 1), ((mkRat (341497) 1000000), (mkRat (123539) 200000)), ((mkRat (182391) 250000), (mkRat (108071) 125000))]

def bittt_node_rpmppmpppmppStage0Facts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))

def bittt_node_rpmppmpppmppStage0SignData1 : List SignStep := (bittt_node_rpmppmpppmppStage0.signs.drop 0).take 8
def bittt_node_rpmppmpppmppStage0Facts1 : List SFact := bittt_node_rpmppmpppmppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmppStage0Facts0
theorem bittt_node_rpmppmpppmppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts0 bittt_node_rpmppmpppmppStage0SignData1 = some bittt_node_rpmppmpppmppStage0Facts1 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage0SignData2 : List SignStep := (bittt_node_rpmppmpppmppStage0.signs.drop 8).take 8
def bittt_node_rpmppmpppmppStage0Facts2 : List SFact := bittt_node_rpmppmpppmppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmppStage0Facts1
theorem bittt_node_rpmppmpppmppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts1 bittt_node_rpmppmpppmppStage0SignData2 = some bittt_node_rpmppmpppmppStage0Facts2 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage0SignData3 : List SignStep := (bittt_node_rpmppmpppmppStage0.signs.drop 16).take 8
def bittt_node_rpmppmpppmppStage0Facts3 : List SFact := bittt_node_rpmppmpppmppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmppStage0Facts2
theorem bittt_node_rpmppmpppmppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts2 bittt_node_rpmppmpppmppStage0SignData3 = some bittt_node_rpmppmpppmppStage0Facts3 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage0SignData4 : List SignStep := (bittt_node_rpmppmpppmppStage0.signs.drop 24).take 8
def bittt_node_rpmppmpppmppStage0Facts4 : List SFact := bittt_node_rpmppmpppmppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmppStage0Facts3
theorem bittt_node_rpmppmpppmppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts3 bittt_node_rpmppmpppmppStage0SignData4 = some bittt_node_rpmppmpppmppStage0Facts4 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage0SignData5 : List SignStep := (bittt_node_rpmppmpppmppStage0.signs.drop 32).take 8
def bittt_node_rpmppmpppmppStage0Facts5 : List SFact := bittt_node_rpmppmpppmppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmppStage0Facts4
theorem bittt_node_rpmppmpppmppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts4 bittt_node_rpmppmpppmppStage0SignData5 = some bittt_node_rpmppmpppmppStage0Facts5 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage0SignData6 : List SignStep := (bittt_node_rpmppmpppmppStage0.signs.drop 40).take 1
def bittt_node_rpmppmpppmppStage0Facts6 : List SFact := bittt_node_rpmppmpppmppStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmppStage0Facts5
theorem bittt_node_rpmppmpppmppStage0Signs6_checked :
    replaySigns .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts5 bittt_node_rpmppmpppmppStage0SignData6 = some bittt_node_rpmppmpppmppStage0Facts6 := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts0 bittt_node_rpmppmpppmppStage0.signs = some bittt_node_rpmppmpppmppStage0Facts6 := by
  let chunks := bittt_node_rpmppmpppmppStage0SignData1 ++ (bittt_node_rpmppmpppmppStage0SignData2 ++ (bittt_node_rpmppmpppmppStage0SignData3 ++ (bittt_node_rpmppmpppmppStage0SignData4 ++ (bittt_node_rpmppmpppmppStage0SignData5 ++ (bittt_node_rpmppmpppmppStage0SignData6)))))
  have hSteps : chunks = bittt_node_rpmppmpppmppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts0 steps = some bittt_node_rpmppmpppmppStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rpmppmpppmppStage0Signs1_checked (replaySigns_compose bittt_node_rpmppmpppmppStage0Signs2_checked (replaySigns_compose bittt_node_rpmppmpppmppStage0Signs3_checked (replaySigns_compose bittt_node_rpmppmpppmppStage0Signs4_checked (replaySigns_compose bittt_node_rpmppmpppmppStage0Signs5_checked (bittt_node_rpmppmpppmppStage0Signs6_checked))))))

theorem bittt_node_rpmppmpppmppStage0Seeds0_checked :
    (listSlice bittt_node_rpmppmpppmppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Seeds1_checked :
    (listSlice bittt_node_rpmppmpppmppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Seeds2_checked :
    (listSlice bittt_node_rpmppmpppmppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Seeds3_checked :
    (listSlice bittt_node_rpmppmpppmppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Seeds4_checked :
    (listSlice bittt_node_rpmppmpppmppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Seeds5_checked :
    (listSlice bittt_node_rpmppmpppmppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Seeds6_checked :
    (listSlice bittt_node_rpmppmpppmppStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Seeds7_checked :
    (listSlice bittt_node_rpmppmpppmppStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Seeds8_checked :
    (listSlice bittt_node_rpmppmpppmppStage0.area.seeds (64,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Seeds_checked : bittt_node_rpmppmpppmppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmpppmppStage0Seeds0_checked, bittt_node_rpmppmpppmppStage0Seeds1_checked, bittt_node_rpmppmpppmppStage0Seeds2_checked, bittt_node_rpmppmpppmppStage0Seeds3_checked, bittt_node_rpmppmpppmppStage0Seeds4_checked, bittt_node_rpmppmpppmppStage0Seeds5_checked, bittt_node_rpmppmpppmppStage0Seeds6_checked, bittt_node_rpmppmpppmppStage0Seeds7_checked, bittt_node_rpmppmpppmppStage0Seeds8_checked]

def bittt_node_rpmppmpppmppStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (229577) 500000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (94683753379) 500000000000))⟩,
    ⟨18, true, ((mkRat (124859813413) 500000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (91633768717) 100000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (46966071293) 250000000000))⟩,
    ⟨46, true, ((mkRat (28426352429) 100000000000))⟩,
    ⟨47, true, ((mkRat (359946486961) 500000000000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (172069070781) 500000000000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (814272004959) 1000000000000))⟩,
    ⟨14, false, ((mkRat (96217199187) 500000000000))⟩,
    ⟨34, false, ((mkRat (494690477431) 500000000000))⟩,
    ⟨36, false, ((mkRat (564383614939) 1000000000000))⟩,
    ⟨38, false, ((mkRat (943359850733) 1000000000000))⟩,
    ⟨39, false, ((mkRat (829003477929) 1000000000000))⟩,
    ⟨45, false, ((mkRat (248957965009) 500000000000))⟩,
    ⟨47, false, ((mkRat (470688802657) 500000000000))⟩,
    ⟨48, false, ((mkRat (40007354027) 50000000000))⟩,
    ⟨49, false, ((mkRat (67913034647) 125000000000))⟩,
    ⟨78, false, ((mkRat (687318290651) 1000000000000))⟩,
    ⟨138, false, ((mkRat (426667246221) 500000000000))⟩,
    ⟨347, false, ((mkRat (8714970953) 12500000000))⟩,
    ⟨358, false, ((mkRat (68631902757) 100000000000))⟩,
    ⟨359, false, ((mkRat (28945316559) 50000000000))⟩,
    ⟨457, false, ((mkRat (388623997273) 500000000000))⟩,
    ⟨578, false, ((mkRat (267593219149) 500000000000))⟩,
    ⟨345, false, ((mkRat (708517) 1000000))⟩,
    ⟨46, false, ((mkRat (284689) 500000))⟩,
    ⟨456, false, ((mkRat (6332) 15625))⟩,
    ⟨15, true, ((mkRat (6679) 62500))⟩,
    ⟨45, true, ((mkRat (49459) 250000))⟩,
    ⟨37, true, ((mkRat (76403) 250000))⟩,
    ⟨58, true, ((mkRat (129683) 1000000))⟩,
    ⟨59, true, ((mkRat (129683) 1000000))⟩,
    ⟨347, true, ((mkRat (280081) 1000000))⟩,
    ⟨49, true, ((mkRat (109129) 500000))⟩,
    ⟨459, true, ((mkRat (69239) 500000))⟩,
    ⟨357, true, ((mkRat (193901) 1000000))⟩,
    ⟨368, true, ((mkRat (75951) 500000))⟩,
    ⟨678, true, ((mkRat (64027) 500000))⟩,
    ⟨567, true, ((mkRat (24031) 250000))⟩,
    ⟨379, true, ((mkRat (166553) 1000000))⟩,
    ⟨356, true, ((mkRat (12457) 125000))⟩,
    ⟨456, true, ((mkRat (172909) 1000000))⟩,
    ⟨158, true, ((mkRat (212829) 1000000))⟩,
    ⟨68, true, ((mkRat (86961) 500000))⟩,
    ⟨389, true, ((mkRat (20599) 125000))⟩,
    ⟨589, true, ((mkRat (11773) 125000))⟩,
    ⟨69, true, ((mkRat (1499) 10000))⟩,
    ⟨146, true, ((mkRat (104451) 1000000))⟩,
    ⟨589, true, ((mkRat (97293) 1000000))⟩,
    ⟨345, false, ((mkRat (139709) 200000))⟩,
    ⟨36, true, ((mkRat (35707) 125000))⟩,
    ⟨37, true, ((mkRat (379901) 1000000))⟩,
    ⟨48, true, ((mkRat (202129) 500000))⟩,
    ⟨79, true, ((mkRat (3359) 10000))⟩,
    ⟨134, true, ((mkRat (290451) 1000000))⟩,
    ⟨347, true, ((mkRat (352553) 1000000))⟩,
    ⟨348, true, ((mkRat (43849) 125000))⟩,
    ⟨467, false, ((mkRat (101643) 200000))⟩,
    ⟨458, true, ((mkRat (328771) 1000000))⟩,
    ⟨578, true, ((mkRat (158589) 500000))⟩,
    ⟨356, true, ((mkRat (115003) 1000000))⟩,
    ⟨368, true, ((mkRat (41629) 250000))⟩,
    ⟨59, true, ((mkRat (139059) 1000000))⟩,
    ⟨145, true, ((mkRat (127423) 1000000))⟩,
    ⟨456, false, ((mkRat (45801) 125000))⟩,
    ⟨589, true, ((mkRat (104829) 1000000))⟩,
    ⟨49, false, ((mkRat (256239) 500000))⟩,
    ⟨569, true, ((mkRat (102287) 1000000))⟩,
    ⟨46, true, ((mkRat (164893) 500000))⟩,
    ⟨69, true, ((mkRat (185613) 1000000))⟩,
    ⟨146, true, ((mkRat (133417) 1000000))⟩,
    ⟨678, true, ((mkRat (129013) 1000000))⟩,
    ⟨459, true, ((mkRat (79319) 500000))⟩,
    ⟨456, true, ((mkRat (179647) 1000000))⟩,
    ⟨467, false, ((mkRat (485881) 1000000))⟩,
    ⟨36, true, ((mkRat (301003) 1000000))⟩,
    ⟨36, false, ((mkRat (550391) 1000000))⟩,
    ⟨78, true, ((mkRat (79187) 200000))⟩,
    ⟨79, true, ((mkRat (371613) 1000000))⟩,
    ⟨134, true, ((mkRat (319417) 1000000))⟩,
    ⟨345, true, ((mkRat (7753) 20000))⟩,
    ⟨358, true, ((mkRat (374519) 1000000))⟩,
    ⟨458, true, ((mkRat (356467) 1000000))⟩,
    ⟨45, true, ((mkRat (105279) 500000))⟩,
    ⟨58, true, ((mkRat (146653) 1000000))⟩,
    ⟨369, true, ((mkRat (11691) 125000))⟩,
    ⟨459, true, ((mkRat (8361) 50000))⟩,
    ⟨357, true, ((mkRat (50507) 250000))⟩,
    ⟨456, true, ((mkRat (184621) 1000000))⟩,
    ⟨678, true, ((mkRat (144007) 1000000))⟩,
    ⟨379, true, ((mkRat (96689) 500000))⟩,
    ⟨368, true, ((mkRat (186363) 1000000))⟩,
    ⟨356, true, ((mkRat (25459) 200000))⟩,
    ⟨68, true, ((mkRat (94111) 500000))⟩,
    ⟨679, true, ((mkRat (109813) 1000000))⟩,
    ⟨389, true, ((mkRat (171951) 1000000))⟩,
    ⟨36, true, ((mkRat (62659) 200000))⟩,
    ⟨37, true, ((mkRat (97007) 250000))⟩,
    ⟨36, false, ((mkRat (549863) 1000000))⟩,
    ⟨78, true, ((mkRat (425229) 1000000))⟩,
    ⟨79, true, ((mkRat (194213) 500000))⟩,
    ⟨345, true, ((mkRat (101229) 250000))⟩,
    ⟨347, true, ((mkRat (189689) 500000))⟩,
    ⟨348, true, ((mkRat (357951) 1000000))⟩,
    ⟨358, true, ((mkRat (203329) 500000))⟩,
    ⟨458, true, ((mkRat (365049) 1000000))⟩,
    ⟨467, true, ((mkRat (295813) 1000000))⟩,
    ⟨45, false, ((mkRat (98293) 200000))⟩,
    ⟨369, true, ((mkRat (94683) 1000000))⟩,
    ⟨45, true, ((mkRat (5269) 25000))⟩,
    ⟨59, true, ((mkRat (148771) 1000000))⟩,
    ⟨456, false, ((mkRat (45131) 125000))⟩,
    ⟨589, true, ((mkRat (106353) 1000000))⟩,
    ⟨146, true, ((mkRat (71847) 500000))⟩,
    ⟨46, false, ((mkRat (110513) 200000))⟩,
    ⟨567, true, ((mkRat (12223) 125000))⟩,
    ⟨49, false, ((mkRat (28747) 62500))⟩,
    ⟨379, true, ((mkRat (19487) 100000))⟩,
    ⟨46, true, ((mkRat (171129) 500000))⟩,
    ⟨69, true, ((mkRat (94791) 500000))⟩,
    ⟨459, true, ((mkRat (42043) 250000))⟩,
    ⟨456, true, ((mkRat (37459) 200000))⟩,
    ⟨467, false, ((mkRat (241591) 500000))⟩,
    ⟨345, false, ((mkRat (685621) 1000000))⟩,
    ⟨36, false, ((mkRat (544739) 1000000))⟩,
    ⟨47, true, ((mkRat (731071) 1000000))⟩,
    ⟨79, true, ((mkRat (78479) 200000))⟩,
    ⟨134, true, ((mkRat (164847) 500000))⟩,
    ⟨345, true, ((mkRat (40759) 100000))⟩,
    ⟨347, true, ((mkRat (38087) 100000))⟩,
    ⟨458, true, ((mkRat (14701) 40000))⟩,
    ⟨45, true, ((mkRat (26859) 125000))⟩,
    ⟨58, true, ((mkRat (18827) 125000))⟩,
    ⟨59, true, ((mkRat (2357) 15625))⟩,
    ⟨49, true, ((mkRat (219749) 1000000))⟩,
    ⟨459, true, ((mkRat (84813) 500000))⟩,
    ⟨357, true, ((mkRat (104227) 500000))⟩,
    ⟨456, true, ((mkRat (187747) 1000000))⟩,
    ⟨678, true, ((mkRat (151759) 1000000))⟩,
    ⟨379, true, ((mkRat (219663) 1000000))⟩,
    ⟨368, true, ((mkRat (48093) 250000))⟩,
    ⟨356, true, ((mkRat (133557) 1000000))⟩,
    ⟨68, true, ((mkRat (96639) 500000))⟩,
    ⟨679, true, ((mkRat (118607) 1000000))⟩,
    ⟨389, true, ((mkRat (174749) 1000000))⟩,
    ⟨13, false, ((mkRat (426061) 500000))⟩,
    ⟨345, false, ((mkRat (681509) 1000000))⟩,
    ⟨36, true, ((mkRat (319557) 1000000))⟩,
    ⟨37, true, ((mkRat (197227) 500000))⟩,
    ⟨38, true, ((mkRat (705207) 1000000))⟩,
    ⟨48, true, ((mkRat (405749) 1000000))⟩,
    ⟨79, true, ((mkRat (401189) 1000000))⟩,
    ⟨345, true, ((mkRat (12947) 31250))⟩,
    ⟨347, true, ((mkRat (405663) 1000000))⟩,
    ⟨348, true, ((mkRat (360749) 1000000))⟩,
    ⟨358, true, ((mkRat (418929) 1000000))⟩,
    ⟨458, true, ((mkRat (368979) 1000000))⟩,
    ⟨467, true, ((mkRat (304607) 1000000))⟩,
    ⟨45, false, ((mkRat (482077) 1000000))⟩,
    ⟨369, true, ((mkRat (11909) 125000))⟩,
    ⟨456, false, ((mkRat (21751) 62500))⟩,
    ⟨589, true, ((mkRat (26739) 250000))⟩,
    ⟨146, true, ((mkRat (18391) 125000))⟩,
    ⟨46, false, ((mkRat (543771) 1000000))⟩,
    ⟨567, true, ((mkRat (98653) 1000000))⟩,
    ⟨49, false, ((mkRat (447189) 1000000))⟩,
    ⟨46, true, ((mkRat (86767) 250000))⟩,
    ⟨69, true, ((mkRat (190653) 1000000))⟩,
    ⟨459, true, ((mkRat (169713) 1000000))⟩,
    ⟨456, true, ((mkRat (47153) 250000))⟩,
    ⟨467, false, ((mkRat (481769) 1000000))⟩,
    ⟨36, false, ((mkRat (543079) 1000000))⟩,
    ⟨47, true, ((mkRat (29787) 40000))⟩,
    ⟨79, true, ((mkRat (20113) 50000))⟩,
    ⟨134, true, ((mkRat (41641) 125000))⟩,
    ⟨345, true, ((mkRat (415169) 1000000))⟩,
    ⟨458, true, ((mkRat (369669) 1000000))⟩,
    ⟨45, true, ((mkRat (6761) 31250))⟩,
    ⟨59, true, ((mkRat (151493) 1000000))⟩,
    ⟨49, true, ((mkRat (55391) 250000))⟩,
    ⟨459, true, ((mkRat (85189) 500000))⟩,
    ⟨357, true, ((mkRat (8559) 40000))⟩,
    ⟨58, true, ((mkRat (156601) 1000000))⟩,
    ⟨456, true, ((mkRat (188739) 1000000))⟩,
    ⟨368, true, ((mkRat (39403) 200000))⟩,
    ⟨678, true, ((mkRat (20061) 125000))⟩,
    ⟨379, true, ((mkRat (14249) 62500))⟩,
    ⟨356, true, ((mkRat (27343) 200000))⟩,
    ⟨245, true, ((mkRat (29303) 200000))⟩,
    ⟨258, true, ((mkRat (176481) 1000000))⟩,
    ⟨68, true, ((mkRat (195643) 1000000))⟩,
    ⟨679, true, ((mkRat (31181) 250000))⟩,
    ⟨389, true, ((mkRat (35661) 200000))⟩,
    ⟨168, true, ((mkRat (213871) 1000000))⟩,
    ⟨13, false, ((mkRat (53043) 62500))⟩,
    ⟨345, false, ((mkRat (680029) 1000000))⟩,
    ⟨36, true, ((mkRat (64543) 200000))⟩,
    ⟨37, true, ((mkRat (15999) 40000))⟩,
    ⟨38, true, ((mkRat (715373) 1000000))⟩,
    ⟨48, true, ((mkRat (101891) 250000))⟩,
    ⟨79, true, ((mkRat (408377) 1000000))⟩,
    ⟨345, true, ((mkRat (209227) 500000))⟩,
    ⟨347, true, ((mkRat (12937) 31250))⟩,
    ⟨348, true, ((mkRat (72861) 200000))⟩,
    ⟨358, true, ((mkRat (42673) 100000))⟩,
    ⟨458, true, ((mkRat (185167) 500000))⟩,
    ⟨467, true, ((mkRat (77681) 250000))⟩,
    ⟨45, false, ((mkRat (477927) 1000000))⟩,
    ⟨369, true, ((mkRat (95569) 1000000))⟩,
    ⟨456, false, ((mkRat (341609) 1000000))⟩,
    ⟨589, true, ((mkRat (13451) 125000))⟩,
    ⟨146, true, ((mkRat (2316) 15625))⟩,
    ⟨46, false, ((mkRat (268827) 500000))⟩,
    ⟨567, true, ((mkRat (49629) 500000))⟩,
    ⟨49, false, ((mkRat (440001) 1000000))⟩,
    ⟨256, true, ((mkRat (51049) 500000))⟩,
    ⟨46, true, ((mkRat (349293) 1000000))⟩,
    ⟨69, true, ((mkRat (191229) 1000000))⟩,
    ⟨459, true, ((mkRat (85201) 500000))⟩,
    ⟨456, true, ((mkRat (1183) 6250))⟩,
    ⟨467, false, ((mkRat (96157) 200000))⟩,
    ⟨36, false, ((mkRat (271103) 500000))⟩,
    ⟨47, true, ((mkRat (753017) 1000000))⟩,
    ⟨79, true, ((mkRat (408953) 1000000))⟩,
    ⟨134, true, ((mkRat (20889) 62500))⟩,
    ⟨345, true, ((mkRat (83799) 200000))⟩,
    ⟨458, true, ((mkRat (37101) 100000))⟩,
    ⟨45, true, ((mkRat (108541) 500000))⟩,
    ⟨59, true, ((mkRat (30367) 200000))⟩,
    ⟨49, true, ((mkRat (222677) 1000000))⟩,
    ⟨357, true, ((mkRat (108289) 500000))⟩,
    ⟨58, true, ((mkRat (80051) 500000))⟩,
    ⟨368, true, ((mkRat (25163) 125000))⟩,
    ⟨678, true, ((mkRat (82829) 500000))⟩,
    ⟨379, true, ((mkRat (233123) 1000000))⟩,
    ⟨356, true, ((mkRat (69549) 500000))⟩,
    ⟨456, true, ((mkRat (189841) 1000000))⟩,
    ⟨245, true, ((mkRat (36807) 250000))⟩,
    ⟨258, true, ((mkRat (179227) 1000000))⟩,
    ⟨68, true, ((mkRat (98517) 500000))⟩,
    ⟨679, true, ((mkRat (63599) 500000))⟩,
    ⟨389, true, ((mkRat (180131) 1000000))⟩,
    ⟨168, true, ((mkRat (214961) 1000000))⟩,
    ⟨13, false, ((mkRat (105949) 125000))⟩,
    ⟨345, false, ((mkRat (679299) 1000000))⟩,
    ⟨36, true, ((mkRat (162549) 500000))⟩,
    ⟨37, true, ((mkRat (201289) 500000))⟩,
    ⟨38, true, ((mkRat (180859) 250000))⟩,
    ⟨48, true, ((mkRat (408677) 1000000))⟩,
    ⟨79, true, ((mkRat (411427) 1000000))⟩,
    ⟨345, true, ((mkRat (421939) 1000000))⟩,
    ⟨347, true, ((mkRat (419123) 1000000))⟩,
    ⟨348, true, ((mkRat (366131) 1000000))⟩,
    ⟨358, true, ((mkRat (216701) 500000))⟩,
    ⟨467, true, ((mkRat (156599) 500000))⟩,
    ⟨45, false, ((mkRat (237221) 500000))⟩,
    ⟨369, true, ((mkRat (95793) 1000000))⟩,
    ⟨456, false, ((mkRat (67453) 200000))⟩,
    ⟨589, true, ((mkRat (13493) 125000))⟩,
    ⟨146, true, ((mkRat (148643) 1000000))⟩,
    ⟨46, false, ((mkRat (26759) 50000))⟩,
    ⟨567, true, ((mkRat (49751) 500000))⟩,
    ⟨49, false, ((mkRat (436951) 1000000))⟩,
    ⟨256, true, ((mkRat (102397) 1000000))⟩,
    ⟨46, true, ((mkRat (175333) 500000))⟩,
    ⟨69, true, ((mkRat (38339) 200000))⟩,
    ⟨459, true, ((mkRat (42741) 250000))⟩,
    ⟨467, false, ((mkRat (120097) 250000))⟩,
    ⟨36, false, ((mkRat (135379) 250000))⟩,
    ⟨47, true, ((mkRat (11826) 15625))⟩,
    ⟨79, true, ((mkRat (411893) 1000000))⟩,
    ⟨134, true, ((mkRat (334643) 1000000))⟩,
    ⟨458, true, ((mkRat (92977) 250000))⟩,
    ⟨45, true, ((mkRat (43519) 200000))⟩,
    ⟨59, true, ((mkRat (152109) 1000000))⟩,
    ⟨49, true, ((mkRat (22319) 100000))⟩,
    ⟨357, true, ((mkRat (109373) 500000))⟩,
    ⟨58, true, ((mkRat (81277) 500000))⟩,
    ⟨368, true, ((mkRat (203719) 1000000))⟩,
    ⟨678, true, ((mkRat (6747) 40000))⟩,
    ⟨379, true, ((mkRat (14711) 62500))⟩,
    ⟨356, true, ((mkRat (3517) 25000))⟩,
    ⟨456, true, ((mkRat (190483) 1000000))⟩,
    ⟨245, true, ((mkRat (29493) 200000))⟩,
    ⟨258, true, ((mkRat (90483) 500000))⟩,
    ⟨68, true, ((mkRat (24729) 125000))⟩,
    ⟨679, true, ((mkRat (25733) 200000))⟩,
    ⟨389, true, ((mkRat (45359) 250000))⟩,
    ⟨168, true, ((mkRat (215541) 1000000))⟩,
    ⟨13, false, ((mkRat (847173) 1000000))⟩,
    ⟨345, false, ((mkRat (339393) 500000))⟩,
    ⟨36, true, ((mkRat (8167) 25000))⟩,
    ⟨37, true, ((mkRat (202373) 500000))⟩,
    ⟨38, true, ((mkRat (728231) 1000000))⟩,
    ⟨48, true, ((mkRat (40919) 100000))⟩,
    ⟨79, true, ((mkRat (5167) 12500))⟩,
    ⟨347, true, ((mkRat (6584) 15625))⟩,
    ⟨348, true, ((mkRat (91859) 250000))⟩,
    ⟨358, true, ((mkRat (437399) 1000000))⟩,
    ⟨467, true, ((mkRat (62933) 200000))⟩,
    ⟨369, true, ((mkRat (47971) 500000))⟩,
    ⟨456, false, ((mkRat (67077) 200000))⟩,
    ⟨589, true, ((mkRat (27047) 250000))⟩,
    ⟨146, true, ((mkRat (37219) 250000))⟩,
    ⟨46, false, ((mkRat (533713) 1000000))⟩,
    ⟨567, true, ((mkRat (99647) 1000000))⟩,
    ⟨49, false, ((mkRat (217509) 500000))⟩,
    ⟨256, true, ((mkRat (51293) 500000))⟩,
    ⟨46, true, ((mkRat (351551) 1000000))⟩,
    ⟨69, true, ((mkRat (11999) 62500))⟩,
    ⟨459, true, ((mkRat (17123) 100000))⟩,
    ⟨467, false, ((mkRat (480153) 1000000))⟩,
    ⟨36, false, ((mkRat (270539) 500000))⟩,
    ⟨47, true, ((mkRat (47451) 62500))⟩,
    ⟨79, true, ((mkRat (413649) 1000000))⟩,
    ⟨134, true, ((mkRat (83719) 250000))⟩,
    ⟨458, true, ((mkRat (186209) 500000))⟩,
    ⟨45, true, ((mkRat (217923) 1000000))⟩,
    ⟨49, true, ((mkRat (13969) 62500))⟩,
    ⟨58, true, ((mkRat (163697) 1000000))⟩,
    ⟨368, true, ((mkRat (41049) 200000))⟩,
    ⟨678, true, ((mkRat (42537) 250000))⟩,
    ⟨379, true, ((mkRat (236797) 1000000))⟩,
    ⟨679, true, ((mkRat (64737) 500000))⟩,
    ⟨356, true, ((mkRat (3543) 25000))⟩,
    ⟨456, true, ((mkRat (19087) 100000))⟩,
    ⟨245, true, ((mkRat (147563) 1000000))⟩,
    ⟨258, true, ((mkRat (45491) 250000))⟩,
    ⟨68, true, ((mkRat (49579) 250000))⟩,
    ⟨389, true, ((mkRat (45533) 250000))⟩,
    ⟨168, true, ((mkRat (43179) 200000))⟩,
    ⟨13, false, ((mkRat (42347) 50000))⟩,
    ⟨36, true, ((mkRat (8193) 25000))⟩,
    ⟨36, false, ((mkRat (539799) 1000000))⟩,
    ⟨38, true, ((mkRat (731281) 1000000))⟩,
    ⟨48, true, ((mkRat (12797) 31250))⟩,
    ⟨79, true, ((mkRat (207229) 500000))⟩,
    ⟨347, true, ((mkRat (422797) 1000000))⟩,
    ⟨348, true, ((mkRat (92033) 250000))⟩,
    ⟨467, true, ((mkRat (157737) 500000))⟩,
    ⟨369, true, ((mkRat (96039) 1000000))⟩,
    ⟨45, true, ((mkRat (218439) 1000000))⟩,
    ⟨59, true, ((mkRat (76321) 500000))⟩,
    ⟨456, false, ((mkRat (83447) 250000))⟩,
    ⟨589, true, ((mkRat (27089) 250000))⟩,
    ⟨146, true, ((mkRat (74507) 500000))⟩,
    ⟨46, false, ((mkRat (66613) 125000))⟩,
    ⟨68, false, ((mkRat (87157) 250000))⟩,
    ⟨567, true, ((mkRat (99727) 1000000))⟩,
    ⟨49, false, ((mkRat (1356) 3125))⟩,
    ⟨256, true, ((mkRat (20539) 200000))⟩,
    ⟨46, true, ((mkRat (352461) 1000000))⟩,
    ⟨69, true, ((mkRat (96137) 500000))⟩,
    ⟨459, true, ((mkRat (42847) 250000))⟩,
    ⟨467, false, ((mkRat (480023) 1000000))⟩,
    ⟨345, false, ((mkRat (338971) 500000))⟩,
    ⟨47, true, ((mkRat (152187) 200000))⟩,
    ⟨79, true, ((mkRat (103687) 250000))⟩,
    ⟨134, true, ((mkRat (167507) 500000))⟩,
    ⟨458, true, ((mkRat (46593) 125000))⟩,
    ⟨45, true, ((mkRat (54649) 250000))⟩,
    ⟨49, true, ((mkRat (223733) 1000000))⟩,
    ⟨58, true, ((mkRat (164759) 1000000))⟩,
    ⟨368, true, ((mkRat (41237) 200000))⟩,
    ⟨356, true, ((mkRat (17803) 125000))⟩,
    ⟨678, true, ((mkRat (34251) 200000))⟩,
    ⟨379, true, ((mkRat (3713) 15625))⟩,
    ⟨679, true, ((mkRat (1301) 10000))⟩,
    ⟨456, true, ((mkRat (191147) 1000000))⟩,
    ⟨245, true, ((mkRat (147619) 1000000))⟩,
    ⟨258, true, ((mkRat (182539) 1000000))⟩,
    ⟨68, true, ((mkRat (39761) 200000))⟩,
    ⟨389, true, ((mkRat (91287) 500000))⟩,
    ⟨168, true, ((mkRat (216177) 1000000))⟩,
    ⟨13, false, ((mkRat (423401) 500000))⟩,
    ⟨24, true, ((mkRat (91843) 200000))⟩,
    ⟨36, true, ((mkRat (41053) 125000))⟩,
    ⟨358, false, ((mkRat (685601) 1000000))⟩,
    ⟨36, false, ((mkRat (53837) 100000))⟩,
    ⟨38, true, ((mkRat (366707) 500000))⟩,
    ⟨48, true, ((mkRat (409733) 1000000))⟩,
    ⟨79, true, ((mkRat (207687) 500000))⟩,
    ⟨347, true, ((mkRat (26477) 62500))⟩,
    ⟨348, true, ((mkRat (184287) 500000))⟩,
    ⟨467, true, ((mkRat (3161) 10000))⟩,
    ⟨13, true, ((mkRat (91843) 200000))⟩,
    ⟨369, true, ((mkRat (19221) 200000))⟩,
    ⟨45, true, ((mkRat (27397) 125000))⟩,
    ⟨59, true, ((mkRat (76549) 500000))⟩,
    ⟨456, false, ((mkRat (41591) 125000))⟩,
    ⟨589, true, ((mkRat (108473) 1000000))⟩,
    ⟨146, true, ((mkRat (149131) 1000000))⟩,
    ⟨46, false, ((mkRat (266139) 500000))⟩,
    ⟨68, false, ((mkRat (348149) 1000000))⟩,
    ⟨567, true, ((mkRat (99789) 1000000))⟩,
    ⟨49, false, ((mkRat (108251) 250000))⟩,
    ⟨256, true, ((mkRat (51379) 500000))⟩,
    ⟨46, true, ((mkRat (353329) 1000000))⟩,
    ⟨69, true, ((mkRat (192597) 1000000))⟩,
    ⟨459, true, ((mkRat (171489) 1000000))⟩,
    ⟨467, false, ((mkRat (239961) 500000))⟩,
    ⟨345, false, ((mkRat (135441) 200000))⟩,
    ⟨47, true, ((mkRat (762429) 1000000))⟩,
    ⟨79, true, ((mkRat (415697) 1000000))⟩,
    ⟨134, true, ((mkRat (335131) 1000000))⟩,
    ⟨458, true, ((mkRat (186481) 500000))⟩,
    ⟨45, true, ((mkRat (109663) 500000))⟩,
    ⟨49, true, ((mkRat (55983) 250000))⟩,
    ⟨58, true, ((mkRat (41387) 250000))⟩,
    ⟨368, true, ((mkRat (103441) 500000))⟩,
    ⟨356, true, ((mkRat (71497) 500000))⟩,
    ⟨679, true, ((mkRat (16331) 125000))⟩,
    ⟨456, true, ((mkRat (191379) 1000000))⟩,
    ⟨245, true, ((mkRat (18457) 125000))⟩,
    ⟨258, true, ((mkRat (45749) 250000))⟩,
    ⟨68, true, ((mkRat (19919) 100000))⟩,
    ⟨389, true, ((mkRat (182867) 1000000))⟩,
    ⟨168, true, ((mkRat (216413) 1000000))⟩,
    ⟨13, false, ((mkRat (169337) 200000))⟩,
    ⟨36, true, ((mkRat (164497) 500000))⟩,
    ⟨358, false, ((mkRat (171203) 250000))⟩,
    ⟨36, false, ((mkRat (67161) 125000))⟩,
    ⟨48, true, ((mkRat (102483) 250000))⟩,
    ⟨79, true, ((mkRat (83249) 200000))⟩,
    ⟨348, true, ((mkRat (368867) 1000000))⟩,
    ⟨467, true, ((mkRat (39581) 125000))⟩,
    ⟨369, true, ((mkRat (96159) 1000000))⟩,
    ⟨45, true, ((mkRat (27471) 125000))⟩,
    ⟨59, true, ((mkRat (76731) 500000))⟩,
    ⟨456, false, ((mkRat (66383) 200000))⟩,
    ⟨589, true, ((mkRat (21711) 200000))⟩,
    ⟨146, true, ((mkRat (37313) 250000))⟩,
    ⟨46, false, ((mkRat (53173) 100000))⟩,
    ⟨68, false, ((mkRat (347729) 1000000))⟩,
    ⟨49, false, ((mkRat (432133) 1000000))⟩,
    ⟨256, true, ((mkRat (12851) 125000))⟩,
    ⟨46, true, ((mkRat (44259) 125000))⟩,
    ⟨69, true, ((mkRat (192883) 1000000))⟩,
    ⟨459, true, ((mkRat (17157) 100000))⟩,
    ⟨26, true, ((mkRat (36101) 125000))⟩,
    ⟨345, false, ((mkRat (676613) 1000000))⟩,
    ⟨47, true, ((mkRat (19093) 25000))⟩,
    ⟨79, true, ((mkRat (416531) 1000000))⟩,
    ⟨134, true, ((mkRat (83813) 250000))⟩,
    ⟨458, true, ((mkRat (597) 1600))⟩,
    ⟨45, true, ((mkRat (219897) 1000000))⟩,
    ⟨49, true, ((mkRat (28013) 125000))⟩,
    ⟨58, true, ((mkRat (2077) 12500))⟩,
    ⟨368, true, ((mkRat (103731) 500000))⟩,
    ⟨356, true, ((mkRat (71737) 500000))⟩,
    ⟨379, true, ((mkRat (238999) 1000000))⟩,
    ⟨679, true, ((mkRat (8197) 62500))⟩,
    ⟨245, true, ((mkRat (147689) 1000000))⟩,
    ⟨68, true, ((mkRat (199489) 1000000))⟩,
    ⟨13, false, ((mkRat (211641) 250000))⟩,
    ⟨24, true, ((mkRat (230293) 500000))⟩,
    ⟨36, true, ((mkRat (164737) 500000))⟩,
    ⟨36, false, ((mkRat (536409) 1000000))⟩,
    ⟨38, true, ((mkRat (29457) 40000))⟩,
    ⟨79, true, ((mkRat (83407) 200000))⟩,
    ⟨347, true, ((mkRat (424999) 1000000))⟩,
    ⟨358, true, ((mkRat (13873) 31250))⟩,
    ⟨467, true, ((mkRat (9911) 31250))⟩,
    ⟨13, true, ((mkRat (230293) 500000))⟩,
    ⟨24, false, ((mkRat (211641) 250000))⟩,
    ⟨45, true, ((mkRat (220257) 1000000))⟩,
    ⟨46, false, ((mkRat (265613) 500000))⟩,
    ⟨49, false, ((mkRat (431343) 1000000))⟩]
theorem bittt_node_rpmppmpppmppStage0Records_eq : bittt_node_rpmppmpppmppStage0Records = bittt_node_rpmppmpppmppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmppmpppmppStage0Area0_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area1_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area2_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area3_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area4_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area5_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area6_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area7_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area8_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area9_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area10_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area11_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area12_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area13_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area14_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area15_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area16_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area17_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area18_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area19_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area20_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area21_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area22_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area23_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area24_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area25_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area26_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area27_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area28_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area29_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area30_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area31_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area32_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area33_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area34_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area35_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area36_checked :
    bittt_node_rpmppmpppmppStage0.area.checkSlice .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Area_checked :
    bittt_node_rpmppmpppmppStage0.area.check .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmppmpppmppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12)] bittt_node_rpmppmpppmppStage0Records_eq (by decide +kernel) bittt_node_rpmppmpppmppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmpppmppStage0Area0_checked, bittt_node_rpmppmpppmppStage0Area1_checked, bittt_node_rpmppmpppmppStage0Area2_checked, bittt_node_rpmppmpppmppStage0Area3_checked, bittt_node_rpmppmpppmppStage0Area4_checked, bittt_node_rpmppmpppmppStage0Area5_checked, bittt_node_rpmppmpppmppStage0Area6_checked, bittt_node_rpmppmpppmppStage0Area7_checked, bittt_node_rpmppmpppmppStage0Area8_checked, bittt_node_rpmppmpppmppStage0Area9_checked, bittt_node_rpmppmpppmppStage0Area10_checked, bittt_node_rpmppmpppmppStage0Area11_checked, bittt_node_rpmppmpppmppStage0Area12_checked, bittt_node_rpmppmpppmppStage0Area13_checked, bittt_node_rpmppmpppmppStage0Area14_checked, bittt_node_rpmppmpppmppStage0Area15_checked, bittt_node_rpmppmpppmppStage0Area16_checked, bittt_node_rpmppmpppmppStage0Area17_checked, bittt_node_rpmppmpppmppStage0Area18_checked, bittt_node_rpmppmpppmppStage0Area19_checked, bittt_node_rpmppmpppmppStage0Area20_checked, bittt_node_rpmppmpppmppStage0Area21_checked, bittt_node_rpmppmpppmppStage0Area22_checked, bittt_node_rpmppmpppmppStage0Area23_checked, bittt_node_rpmppmpppmppStage0Area24_checked, bittt_node_rpmppmpppmppStage0Area25_checked, bittt_node_rpmppmpppmppStage0Area26_checked, bittt_node_rpmppmpppmppStage0Area27_checked, bittt_node_rpmppmpppmppStage0Area28_checked, bittt_node_rpmppmpppmppStage0Area29_checked, bittt_node_rpmppmpppmppStage0Area30_checked, bittt_node_rpmppmpppmppStage0Area31_checked, bittt_node_rpmppmpppmppStage0Area32_checked, bittt_node_rpmppmpppmppStage0Area33_checked, bittt_node_rpmppmpppmppStage0Area34_checked, bittt_node_rpmppmpppmppStage0Area35_checked, bittt_node_rpmppmpppmppStage0Area36_checked]

theorem bittt_node_rpmppmpppmppStage0Factors0_checked :
    (listSlice bittt_node_rpmppmpppmppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Factors1_checked :
    (listSlice bittt_node_rpmppmpppmppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Factors2_checked :
    (listSlice bittt_node_rpmppmpppmppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Factors3_checked :
    (listSlice bittt_node_rpmppmpppmppStage0.coordinate.factors (24,4)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Factors_checked : bittt_node_rpmppmpppmppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmpppmppStage0Factors0_checked, bittt_node_rpmppmpppmppStage0Factors1_checked, bittt_node_rpmppmpppmppStage0Factors2_checked, bittt_node_rpmppmpppmppStage0Factors3_checked]

def bittt_node_rpmppmpppmppStage0CutData1 : List Cut := (bittt_node_rpmppmpppmppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmppmpppmppStage0CutBox1 : Box := [((mkRat (230293) 500000), (mkRat (211641) 250000)), ((mkRat (230293) 500000), (mkRat (211641) 250000)), ((mkRat (104143) 1000000), (mkRat (79291) 200000)), ((mkRat (50983) 500000), (mkRat (105513) 500000)), ((mkRat (116077) 500000), (mkRat (63733) 125000)), ((mkRat (117177) 1000000), (mkRat (104939) 500000)), ((mkRat (412427) 1000000), (mkRat (41383) 62500)), ((mkRat (368813) 1000000), (mkRat (121467) 200000)), ((mkRat (452851) 500000), 1), ((mkRat (574921) 1000000), (mkRat (880503) 1000000)), ((mkRat (543869) 1000000), (mkRat (440111) 500000)), ((mkRat (158613) 200000), 1), ((mkRat (341497) 1000000), (mkRat (123539) 200000)), ((mkRat (182391) 250000), (mkRat (108071) 125000))]
theorem bittt_node_rpmppmpppmppStage0Cut1_checked : fastRefineBox (bittt_node_rpmppmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0CutData1 = some bittt_node_rpmppmpppmppStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage0CutData2 : List Cut := (bittt_node_rpmppmpppmppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmppmpppmppStage0CutBox2 : Box := [((mkRat (230293) 500000), (mkRat (814693) 1000000)), ((mkRat (230293) 500000), (mkRat (211641) 250000)), ((mkRat (104143) 1000000), (mkRat (79291) 200000)), ((mkRat (21971) 200000), (mkRat (105513) 500000)), ((mkRat (116077) 500000), (mkRat (63733) 125000)), ((mkRat (117177) 1000000), (mkRat (104939) 500000)), ((mkRat (412427) 1000000), (mkRat (41383) 62500)), ((mkRat (368813) 1000000), (mkRat (121467) 200000)), ((mkRat (452851) 500000), 1), ((mkRat (72699) 125000), (mkRat (879277) 1000000)), ((mkRat (543869) 1000000), (mkRat (880211) 1000000)), ((mkRat (158613) 200000), 1), ((mkRat (341497) 1000000), (mkRat (123539) 200000)), ((mkRat (182391) 250000), (mkRat (108071) 125000))]
theorem bittt_node_rpmppmpppmppStage0Cut2_checked : fastRefineBox (bittt_node_rpmppmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage0CutBox1 bittt_node_rpmppmpppmppStage0CutData2 = some bittt_node_rpmppmpppmppStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage0CutData3 : List Cut := (bittt_node_rpmppmpppmppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmppmpppmppStage0CutBox3 : Box := [((mkRat (230293) 500000), (mkRat (814693) 1000000)), ((mkRat (475533) 1000000), (mkRat (211641) 250000)), ((mkRat (104143) 1000000), (mkRat (79291) 200000)), ((mkRat (21971) 200000), (mkRat (105513) 500000)), ((mkRat (2327) 10000), (mkRat (63733) 125000)), ((mkRat (117177) 1000000), (mkRat (104939) 500000)), ((mkRat (412427) 1000000), (mkRat (41383) 62500)), ((mkRat (368813) 1000000), (mkRat (121467) 200000)), ((mkRat (452851) 500000), 1), ((mkRat (72699) 125000), (mkRat (879277) 1000000)), ((mkRat (551879) 1000000), (mkRat (880211) 1000000)), ((mkRat (158613) 200000), 1), ((mkRat (174117) 500000), (mkRat (123539) 200000)), ((mkRat (182391) 250000), (mkRat (431597) 500000))]
theorem bittt_node_rpmppmpppmppStage0Cut3_checked : fastRefineBox (bittt_node_rpmppmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage0CutBox2 bittt_node_rpmppmpppmppStage0CutData3 = some bittt_node_rpmppmpppmppStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage0CutData4 : List Cut := (bittt_node_rpmppmpppmppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmppmpppmppStage0CutBox4 : Box := [((mkRat (230293) 500000), (mkRat (814693) 1000000)), ((mkRat (475533) 1000000), (mkRat (211641) 250000)), ((mkRat (104143) 1000000), (mkRat (79291) 200000)), ((mkRat (21971) 200000), (mkRat (105513) 500000)), ((mkRat (46627) 200000), (mkRat (63733) 125000)), ((mkRat (58617) 500000), (mkRat (104939) 500000)), ((mkRat (207303) 500000), (mkRat (41383) 62500)), ((mkRat (93163) 250000), (mkRat (121467) 200000)), ((mkRat (452851) 500000), 1), ((mkRat (72699) 125000), (mkRat (879277) 1000000)), ((mkRat (551879) 1000000), (mkRat (880211) 1000000)), ((mkRat (158613) 200000), 1), ((mkRat (174117) 500000), (mkRat (123539) 200000)), ((mkRat (365133) 500000), (mkRat (431597) 500000))]
theorem bittt_node_rpmppmpppmppStage0Cut4_checked : fastRefineBox (bittt_node_rpmppmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage0CutBox3 bittt_node_rpmppmpppmppStage0CutData4 = some bittt_node_rpmppmpppmppStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage0CutData5 : List Cut := (bittt_node_rpmppmpppmppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmppmpppmppStage0CutBox5 : Box := [((mkRat (230293) 500000), (mkRat (814693) 1000000)), ((mkRat (475533) 1000000), (mkRat (211641) 250000)), ((mkRat (104143) 1000000), (mkRat (79291) 200000)), ((mkRat (21971) 200000), (mkRat (105389) 500000)), ((mkRat (46627) 200000), (mkRat (502707) 1000000)), ((mkRat (58617) 500000), (mkRat (203633) 1000000)), ((mkRat (207303) 500000), (mkRat (65939) 100000)), ((mkRat (93163) 250000), (mkRat (121467) 200000)), ((mkRat (452851) 500000), 1), ((mkRat (72699) 125000), (mkRat (879277) 1000000)), ((mkRat (551879) 1000000), (mkRat (880211) 1000000)), ((mkRat (158613) 200000), 1), ((mkRat (174117) 500000), (mkRat (1227) 2000)), ((mkRat (365133) 500000), (mkRat (431597) 500000))]
theorem bittt_node_rpmppmpppmppStage0Cut5_checked : fastRefineBox (bittt_node_rpmppmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage0CutBox4 bittt_node_rpmppmpppmppStage0CutData5 = some bittt_node_rpmppmpppmppStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage0CutData6 : List Cut := (bittt_node_rpmppmpppmppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmppmpppmppStage0CutBox6 : Box := [((mkRat (475533) 1000000), (mkRat (814693) 1000000)), ((mkRat (475533) 1000000), (mkRat (814693) 1000000)), ((mkRat (104143) 1000000), (mkRat (195553) 500000)), ((mkRat (21971) 200000), (mkRat (105389) 500000)), ((mkRat (46627) 200000), (mkRat (502707) 1000000)), ((mkRat (58617) 500000), (mkRat (203633) 1000000)), ((mkRat (207303) 500000), (mkRat (65939) 100000)), ((mkRat (93163) 250000), (mkRat (602377) 1000000)), ((mkRat (912879) 1000000), 1), ((mkRat (72699) 125000), (mkRat (879277) 1000000)), ((mkRat (551879) 1000000), (mkRat (880211) 1000000)), ((mkRat (158613) 200000), 1), ((mkRat (174117) 500000), (mkRat (1227) 2000)), ((mkRat (365133) 500000), (mkRat (431597) 500000))]
theorem bittt_node_rpmppmpppmppStage0Cut6_checked : fastRefineBox (bittt_node_rpmppmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage0CutBox5 bittt_node_rpmppmpppmppStage0CutData6 = some bittt_node_rpmppmpppmppStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage0CutData7 : List Cut := (bittt_node_rpmppmpppmppStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmppmpppmppStage0CutBox7 : Box := [((mkRat (475533) 1000000), (mkRat (814693) 1000000)), ((mkRat (475533) 1000000), (mkRat (814693) 1000000)), ((mkRat (114153) 1000000), (mkRat (195553) 500000)), ((mkRat (114153) 1000000), (mkRat (105389) 500000)), ((mkRat (46627) 200000), (mkRat (502707) 1000000)), ((mkRat (58617) 500000), (mkRat (203633) 1000000)), ((mkRat (207303) 500000), (mkRat (65939) 100000)), ((mkRat (93163) 250000), (mkRat (602377) 1000000)), ((mkRat (912879) 1000000), 1), ((mkRat (296959) 500000), (mkRat (879277) 1000000)), ((mkRat (551879) 1000000), (mkRat (219613) 250000)), ((mkRat (799423) 1000000), 1), ((mkRat (174117) 500000), (mkRat (1227) 2000)), ((mkRat (365133) 500000), (mkRat (431597) 500000))]
theorem bittt_node_rpmppmpppmppStage0Cut7_checked : fastRefineBox (bittt_node_rpmppmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage0CutBox6 bittt_node_rpmppmpppmppStage0CutData7 = some bittt_node_rpmppmpppmppStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage0CutData8 : List Cut := (bittt_node_rpmppmpppmppStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmppmpppmppStage0CutBox8 : Box := [((mkRat (475533) 1000000), (mkRat (202949) 250000)), ((mkRat (479447) 1000000), (mkRat (814693) 1000000)), ((mkRat (114153) 1000000), (mkRat (195553) 500000)), ((mkRat (114153) 1000000), (mkRat (105389) 500000)), ((mkRat (46627) 200000), (mkRat (502707) 1000000)), ((mkRat (58617) 500000), (mkRat (203633) 1000000)), ((mkRat (207303) 500000), (mkRat (65939) 100000)), ((mkRat (93163) 250000), (mkRat (602377) 1000000)), ((mkRat (912879) 1000000), 1), ((mkRat (296959) 500000), (mkRat (10979) 12500)), ((mkRat (279441) 500000), (mkRat (219613) 250000)), ((mkRat (799423) 1000000), 1), ((mkRat (355943) 1000000), (mkRat (1227) 2000)), ((mkRat (365133) 500000), (mkRat (431597) 500000))]
theorem bittt_node_rpmppmpppmppStage0Cut8_checked : fastRefineBox (bittt_node_rpmppmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage0CutBox7 bittt_node_rpmppmpppmppStage0CutData8 = some bittt_node_rpmppmpppmppStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage0CutData9 : List Cut := (bittt_node_rpmppmpppmppStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmppmpppmppStage0CutBox9 : Box := [((mkRat (475533) 1000000), (mkRat (202949) 250000)), ((mkRat (479447) 1000000), (mkRat (814693) 1000000)), ((mkRat (114153) 1000000), (mkRat (195553) 500000)), ((mkRat (114153) 1000000), (mkRat (105389) 500000)), ((mkRat (117539) 500000), (mkRat (502707) 1000000)), ((mkRat (59917) 500000), (mkRat (203633) 1000000)), ((mkRat (420581) 1000000), (mkRat (65939) 100000)), ((mkRat (94371) 250000), (mkRat (602377) 1000000)), ((mkRat (912879) 1000000), 1), ((mkRat (296959) 500000), (mkRat (10979) 12500)), ((mkRat (279441) 500000), (mkRat (219613) 250000)), ((mkRat (799423) 1000000), 1), ((mkRat (355943) 1000000), (mkRat (1227) 2000)), ((mkRat (365133) 500000), (mkRat (215451) 250000))]
theorem bittt_node_rpmppmpppmppStage0Cut9_checked : fastRefineBox (bittt_node_rpmppmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage0CutBox8 bittt_node_rpmppmpppmppStage0CutData9 = some bittt_node_rpmppmpppmppStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage0CutData10 : List Cut := (bittt_node_rpmppmpppmppStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmppmpppmppStage0CutBox10 : Box := [((mkRat (475533) 1000000), (mkRat (202949) 250000)), ((mkRat (479447) 1000000), (mkRat (814693) 1000000)), ((mkRat (114153) 1000000), (mkRat (195553) 500000)), ((mkRat (114153) 1000000), (mkRat (51933) 250000)), ((mkRat (117539) 500000), (mkRat (249039) 500000)), ((mkRat (59917) 500000), (mkRat (203633) 1000000)), ((mkRat (420581) 1000000), (mkRat (329097) 500000)), ((mkRat (94371) 250000), (mkRat (602377) 1000000)), ((mkRat (912879) 1000000), 1), ((mkRat (296959) 500000), (mkRat (10979) 12500)), ((mkRat (279441) 500000), (mkRat (219613) 250000)), ((mkRat (799423) 1000000), 1), ((mkRat (355943) 1000000), (mkRat (612993) 1000000)), ((mkRat (734631) 1000000), (mkRat (215451) 250000))]
theorem bittt_node_rpmppmpppmppStage0Cut10_checked : fastRefineBox (bittt_node_rpmppmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage0CutBox9 bittt_node_rpmppmpppmppStage0CutData10 = some bittt_node_rpmppmpppmppStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage0CutData11 : List Cut := (bittt_node_rpmppmpppmppStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmppmpppmppStage0CutBox11 : Box := [((mkRat (479447) 1000000), (mkRat (202949) 250000)), ((mkRat (479447) 1000000), (mkRat (202949) 250000)), ((mkRat (114153) 1000000), (mkRat (195553) 500000)), ((mkRat (114153) 1000000), (mkRat (51933) 250000)), ((mkRat (117539) 500000), (mkRat (249039) 500000)), ((mkRat (59917) 500000), (mkRat (199959) 1000000)), ((mkRat (420581) 1000000), (mkRat (329097) 500000)), ((mkRat (94371) 250000), (mkRat (37493) 62500)), ((mkRat (459679) 500000), 1), ((mkRat (296959) 500000), (mkRat (10979) 12500)), ((mkRat (279441) 500000), (mkRat (219613) 250000)), ((mkRat (799423) 1000000), 1), ((mkRat (355943) 1000000), (mkRat (612993) 1000000)), ((mkRat (734631) 1000000), (mkRat (215451) 250000))]
theorem bittt_node_rpmppmpppmppStage0Cut11_checked : fastRefineBox (bittt_node_rpmppmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage0CutBox10 bittt_node_rpmppmpppmppStage0CutData11 = some bittt_node_rpmppmpppmppStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage0CutData12 : List Cut := (bittt_node_rpmppmpppmppStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmppmpppmppStage0CutBox12 : Box := [((mkRat (479447) 1000000), (mkRat (202949) 250000)), ((mkRat (479447) 1000000), (mkRat (202949) 250000)), ((mkRat (358) 3125), (mkRat (48519) 125000)), ((mkRat (358) 3125), (mkRat (51933) 250000)), ((mkRat (117539) 500000), (mkRat (249039) 500000)), ((mkRat (59917) 500000), (mkRat (199959) 1000000)), ((mkRat (420581) 1000000), (mkRat (329097) 500000)), ((mkRat (94371) 250000), (mkRat (37493) 62500)), ((mkRat (459679) 500000), 1), ((mkRat (296959) 500000), (mkRat (10979) 12500)), ((mkRat (279441) 500000), (mkRat (175647) 200000)), ((mkRat (16009) 20000), 1), ((mkRat (355943) 1000000), (mkRat (612993) 1000000)), ((mkRat (734631) 1000000), (mkRat (215451) 250000))]
theorem bittt_node_rpmppmpppmppStage0Cut12_checked : fastRefineBox (bittt_node_rpmppmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage0CutBox11 bittt_node_rpmppmpppmppStage0CutData12 = some bittt_node_rpmppmpppmppStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage0CutData13 : List Cut := (bittt_node_rpmppmpppmppStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmppmpppmppStage0CutBox13 : Box := [((mkRat (479447) 1000000), (mkRat (809007) 1000000)), ((mkRat (120359) 250000), (mkRat (202949) 250000)), ((mkRat (358) 3125), (mkRat (48519) 125000)), ((mkRat (358) 3125), (mkRat (51933) 250000)), ((mkRat (117539) 500000), (mkRat (249039) 500000)), ((mkRat (59917) 500000), (mkRat (199959) 1000000)), ((mkRat (420581) 1000000), (mkRat (329097) 500000)), ((mkRat (94371) 250000), (mkRat (37493) 62500)), ((mkRat (459679) 500000), 1), ((mkRat (297273) 500000), (mkRat (878221) 1000000)), ((mkRat (562741) 1000000), (mkRat (175647) 200000)), ((mkRat (16009) 20000), 1), ((mkRat (355943) 1000000), (mkRat (612993) 1000000)), ((mkRat (734631) 1000000), (mkRat (215451) 250000))]
theorem bittt_node_rpmppmpppmppStage0Cut13_checked : fastRefineBox (bittt_node_rpmppmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage0CutBox12 bittt_node_rpmppmpppmppStage0CutData13 = some bittt_node_rpmppmpppmppStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage0CutData14 : List Cut := (bittt_node_rpmppmpppmppStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmppmpppmppStage0CutBox14 : Box := [((mkRat (479447) 1000000), (mkRat (809007) 1000000)), ((mkRat (120359) 250000), (mkRat (202949) 250000)), ((mkRat (358) 3125), (mkRat (48519) 125000)), ((mkRat (358) 3125), (mkRat (51933) 250000)), ((mkRat (59761) 250000), (mkRat (249039) 500000)), ((mkRat (1881) 15625), (mkRat (199959) 1000000)), ((mkRat (213557) 500000), (mkRat (329097) 500000)), ((mkRat (94371) 250000), (mkRat (37493) 62500)), ((mkRat (459679) 500000), 1), ((mkRat (297273) 500000), (mkRat (878221) 1000000)), ((mkRat (562741) 1000000), (mkRat (175647) 200000)), ((mkRat (16009) 20000), 1), ((mkRat (89447) 250000), (mkRat (612993) 1000000)), ((mkRat (734631) 1000000), (mkRat (215379) 250000))]
theorem bittt_node_rpmppmpppmppStage0Cut14_checked : fastRefineBox (bittt_node_rpmppmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage0CutBox13 bittt_node_rpmppmpppmppStage0CutData14 = some bittt_node_rpmppmpppmppStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage0CutData15 : List Cut := (bittt_node_rpmppmpppmppStage0.coordinate.updates.drop 70).take 5
def bittt_node_rpmppmpppmppStage0CutBox15 : Box := [((mkRat (479447) 1000000), (mkRat (809007) 1000000)), ((mkRat (120359) 250000), (mkRat (202949) 250000)), ((mkRat (358) 3125), (mkRat (48519) 125000)), ((mkRat (358) 3125), (mkRat (51933) 250000)), ((mkRat (59761) 250000), (mkRat (248913) 500000)), ((mkRat (1881) 15625), (mkRat (199959) 1000000)), ((mkRat (213557) 500000), (mkRat (327921) 500000)), ((mkRat (94601) 250000), (mkRat (37493) 62500)), ((mkRat (459679) 500000), 1), ((mkRat (297273) 500000), (mkRat (878221) 1000000)), ((mkRat (562741) 1000000), (mkRat (175647) 200000)), ((mkRat (16009) 20000), 1), ((mkRat (89447) 250000), (mkRat (152577) 250000)), ((mkRat (183747) 250000), (mkRat (215379) 250000))]
theorem bittt_node_rpmppmpppmppStage0Cut15_checked : fastRefineBox (bittt_node_rpmppmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage0CutBox14 bittt_node_rpmppmpppmppStage0CutData15 = some bittt_node_rpmppmpppmppStage0CutBox15 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage0CutData16 : List Cut := (bittt_node_rpmppmpppmppStage0.coordinate.updates.drop 75).take 5
def bittt_node_rpmppmpppmppStage0CutBox16 : Box := [((mkRat (120359) 250000), (mkRat (809007) 1000000)), ((mkRat (120359) 250000), (mkRat (202949) 250000)), ((mkRat (358) 3125), (mkRat (48519) 125000)), ((mkRat (358) 3125), (mkRat (51629) 250000)), ((mkRat (59761) 250000), (mkRat (248913) 500000)), ((mkRat (1881) 15625), (mkRat (12443) 62500)), ((mkRat (213557) 500000), (mkRat (327921) 500000)), ((mkRat (94601) 250000), (mkRat (149707) 250000)), ((mkRat (460387) 500000), 1), ((mkRat (297273) 500000), (mkRat (878221) 1000000)), ((mkRat (562741) 1000000), (mkRat (175647) 200000)), ((mkRat (16009) 20000), 1), ((mkRat (89447) 250000), (mkRat (152577) 250000)), ((mkRat (183747) 250000), (mkRat (215379) 250000))]
theorem bittt_node_rpmppmpppmppStage0Cut16_checked : fastRefineBox (bittt_node_rpmppmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage0CutBox15 bittt_node_rpmppmpppmppStage0CutData16 = some bittt_node_rpmppmpppmppStage0CutBox16 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage0CutData17 : List Cut := (bittt_node_rpmppmpppmppStage0.coordinate.updates.drop 80).take 2
def bittt_node_rpmppmpppmppStage0CutBox17 : Box := [((mkRat (120359) 250000), (mkRat (809007) 1000000)), ((mkRat (120359) 250000), (mkRat (809007) 1000000)), ((mkRat (358) 3125), (mkRat (387871) 1000000)), ((mkRat (358) 3125), (mkRat (51629) 250000)), ((mkRat (59761) 250000), (mkRat (248913) 500000)), ((mkRat (1881) 15625), (mkRat (12443) 62500)), ((mkRat (213557) 500000), (mkRat (327921) 500000)), ((mkRat (94601) 250000), (mkRat (149707) 250000)), ((mkRat (460387) 500000), 1), ((mkRat (297273) 500000), (mkRat (878221) 1000000)), ((mkRat (562741) 1000000), (mkRat (175647) 200000)), ((mkRat (16009) 20000), 1), ((mkRat (89447) 250000), (mkRat (152577) 250000)), ((mkRat (183747) 250000), (mkRat (215379) 250000))]
theorem bittt_node_rpmppmpppmppStage0Cut17_checked : fastRefineBox (bittt_node_rpmppmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage0CutBox16 bittt_node_rpmppmpppmppStage0CutData17 = some bittt_node_rpmppmpppmppStage0CutBox17 := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmppmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0.coordinate.updates = some bittt_node_rpmppmpppmppStage0.coordinate.final := by
  let chunks := bittt_node_rpmppmpppmppStage0CutData1 ++ (bittt_node_rpmppmpppmppStage0CutData2 ++ (bittt_node_rpmppmpppmppStage0CutData3 ++ (bittt_node_rpmppmpppmppStage0CutData4 ++ (bittt_node_rpmppmpppmppStage0CutData5 ++ (bittt_node_rpmppmpppmppStage0CutData6 ++ (bittt_node_rpmppmpppmppStage0CutData7 ++ (bittt_node_rpmppmpppmppStage0CutData8 ++ (bittt_node_rpmppmpppmppStage0CutData9 ++ (bittt_node_rpmppmpppmppStage0CutData10 ++ (bittt_node_rpmppmpppmppStage0CutData11 ++ (bittt_node_rpmppmpppmppStage0CutData12 ++ (bittt_node_rpmppmpppmppStage0CutData13 ++ (bittt_node_rpmppmpppmppStage0CutData14 ++ (bittt_node_rpmppmpppmppStage0CutData15 ++ (bittt_node_rpmppmpppmppStage0CutData16 ++ (bittt_node_rpmppmpppmppStage0CutData17))))))))))))))))
  have hUpdates : chunks = bittt_node_rpmppmpppmppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmppmpppmppStage0CutBox17 = bittt_node_rpmppmpppmppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmppmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage0Input updates = some bittt_node_rpmppmpppmppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmppmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmppmpppmppStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmppmpppmppStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmppmpppmppStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmppmpppmppStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmppmpppmppStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmppmpppmppStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmppmpppmppStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmppmpppmppStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmppmpppmppStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmppmpppmppStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmppmpppmppStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmppmpppmppStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmppmpppmppStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmppmpppmppStage0Cut14_checked (fastRefineBox_compose bittt_node_rpmppmpppmppStage0Cut15_checked (fastRefineBox_compose bittt_node_rpmppmpppmppStage0Cut16_checked (bittt_node_rpmppmpppmppStage0Cut17_checked))))))))))))))))))

theorem bittt_node_rpmppmpppmppStage0Coordinate_checked :
    bittt_node_rpmppmpppmppStage0.coordinate.check .bittt bittt_node_rpmppmpppmppStage0Input bittt_node_rpmppmpppmppStage0Facts6 bittt_node_rpmppmpppmppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmppmpppmppStage0Factors_checked bittt_node_rpmppmpppmppStage0Cuts_checked

theorem bittt_node_rpmppmpppmppStage0_checked : bittt_node_rpmppmpppmppStage0.check .bittt bittt_node_rpmppmpppmppStage0Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmppmpppmppStage0Signs_checked bittt_node_rpmppmpppmppStage0Area_checked (bittt_node_rpmppmpppmppStage0Records_eq ▸ bittt_node_rpmppmpppmppStage0Coordinate_checked)

def bittt_node_rpmppmpppmppStage1Input : Box := [((mkRat (120359) 250000), (mkRat (809007) 1000000)), ((mkRat (120359) 250000), (mkRat (809007) 1000000)), ((mkRat (358) 3125), (mkRat (387871) 1000000)), ((mkRat (358) 3125), (mkRat (51629) 250000)), ((mkRat (59761) 250000), (mkRat (248913) 500000)), ((mkRat (1881) 15625), (mkRat (12443) 62500)), ((mkRat (213557) 500000), (mkRat (327921) 500000)), ((mkRat (94601) 250000), (mkRat (149707) 250000)), ((mkRat (460387) 500000), 1), ((mkRat (297273) 500000), (mkRat (878221) 1000000)), ((mkRat (562741) 1000000), (mkRat (175647) 200000)), ((mkRat (16009) 20000), 1), ((mkRat (89447) 250000), (mkRat (152577) 250000)), ((mkRat (183747) 250000), (mkRat (215379) 250000))]

def bittt_node_rpmppmpppmppStage1Facts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))

def bittt_node_rpmppmpppmppStage1SignData1 : List SignStep := (bittt_node_rpmppmpppmppStage1.signs.drop 0).take 8
def bittt_node_rpmppmpppmppStage1Facts1 : List SFact := bittt_node_rpmppmpppmppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmppStage1Facts0
theorem bittt_node_rpmppmpppmppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts0 bittt_node_rpmppmpppmppStage1SignData1 = some bittt_node_rpmppmpppmppStage1Facts1 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage1SignData2 : List SignStep := (bittt_node_rpmppmpppmppStage1.signs.drop 8).take 8
def bittt_node_rpmppmpppmppStage1Facts2 : List SFact := bittt_node_rpmppmpppmppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmppStage1Facts1
theorem bittt_node_rpmppmpppmppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts1 bittt_node_rpmppmpppmppStage1SignData2 = some bittt_node_rpmppmpppmppStage1Facts2 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage1SignData3 : List SignStep := (bittt_node_rpmppmpppmppStage1.signs.drop 16).take 8
def bittt_node_rpmppmpppmppStage1Facts3 : List SFact := bittt_node_rpmppmpppmppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmppStage1Facts2
theorem bittt_node_rpmppmpppmppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts2 bittt_node_rpmppmpppmppStage1SignData3 = some bittt_node_rpmppmpppmppStage1Facts3 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage1SignData4 : List SignStep := (bittt_node_rpmppmpppmppStage1.signs.drop 24).take 8
def bittt_node_rpmppmpppmppStage1Facts4 : List SFact := bittt_node_rpmppmpppmppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmppStage1Facts3
theorem bittt_node_rpmppmpppmppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts3 bittt_node_rpmppmpppmppStage1SignData4 = some bittt_node_rpmppmpppmppStage1Facts4 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage1SignData5 : List SignStep := (bittt_node_rpmppmpppmppStage1.signs.drop 32).take 8
def bittt_node_rpmppmpppmppStage1Facts5 : List SFact := bittt_node_rpmppmpppmppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmppStage1Facts4
theorem bittt_node_rpmppmpppmppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts4 bittt_node_rpmppmpppmppStage1SignData5 = some bittt_node_rpmppmpppmppStage1Facts5 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage1SignData6 : List SignStep := (bittt_node_rpmppmpppmppStage1.signs.drop 40).take 2
def bittt_node_rpmppmpppmppStage1Facts6 : List SFact := bittt_node_rpmppmpppmppStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmppStage1Facts5
theorem bittt_node_rpmppmpppmppStage1Signs6_checked :
    replaySigns .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts5 bittt_node_rpmppmpppmppStage1SignData6 = some bittt_node_rpmppmpppmppStage1Facts6 := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts0 bittt_node_rpmppmpppmppStage1.signs = some bittt_node_rpmppmpppmppStage1Facts6 := by
  let chunks := bittt_node_rpmppmpppmppStage1SignData1 ++ (bittt_node_rpmppmpppmppStage1SignData2 ++ (bittt_node_rpmppmpppmppStage1SignData3 ++ (bittt_node_rpmppmpppmppStage1SignData4 ++ (bittt_node_rpmppmpppmppStage1SignData5 ++ (bittt_node_rpmppmpppmppStage1SignData6)))))
  have hSteps : chunks = bittt_node_rpmppmpppmppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts0 steps = some bittt_node_rpmppmpppmppStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rpmppmpppmppStage1Signs1_checked (replaySigns_compose bittt_node_rpmppmpppmppStage1Signs2_checked (replaySigns_compose bittt_node_rpmppmpppmppStage1Signs3_checked (replaySigns_compose bittt_node_rpmppmpppmppStage1Signs4_checked (replaySigns_compose bittt_node_rpmppmpppmppStage1Signs5_checked (bittt_node_rpmppmpppmppStage1Signs6_checked))))))

theorem bittt_node_rpmppmpppmppStage1Seeds0_checked :
    (listSlice bittt_node_rpmppmpppmppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Seeds1_checked :
    (listSlice bittt_node_rpmppmpppmppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Seeds2_checked :
    (listSlice bittt_node_rpmppmpppmppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Seeds3_checked :
    (listSlice bittt_node_rpmppmpppmppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Seeds4_checked :
    (listSlice bittt_node_rpmppmpppmppStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Seeds5_checked :
    (listSlice bittt_node_rpmppmpppmppStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Seeds6_checked :
    (listSlice bittt_node_rpmppmpppmppStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Seeds7_checked :
    (listSlice bittt_node_rpmppmpppmppStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Seeds8_checked :
    (listSlice bittt_node_rpmppmpppmppStage1.area.seeds (64,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Seeds_checked : bittt_node_rpmppmpppmppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmpppmppStage1Seeds0_checked, bittt_node_rpmppmpppmppStage1Seeds1_checked, bittt_node_rpmppmpppmppStage1Seeds2_checked, bittt_node_rpmppmpppmppStage1Seeds3_checked, bittt_node_rpmppmpppmppStage1Seeds4_checked, bittt_node_rpmppmpppmppStage1Seeds5_checked, bittt_node_rpmppmpppmppStage1Seeds6_checked, bittt_node_rpmppmpppmppStage1Seeds7_checked, bittt_node_rpmppmpppmppStage1Seeds8_checked]

def bittt_node_rpmppmpppmppStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (120359) 250000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (25703506963) 125000000000))⟩,
    ⟨18, true, ((mkRat (67730944019) 250000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (229974608141) 250000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (3092642853) 15625000000))⟩,
    ⟨46, true, ((mkRat (18965402297) 62500000000))⟩,
    ⟨47, true, ((mkRat (184851827991) 250000000000))⟩,
    ⟨49, true, ((mkRat (11241947609) 62500000000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (52826945221) 500000000000))⟩,
    ⟨147, true, ((mkRat (80783795079) 500000000000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (577813241) 1562500000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (654492326049) 1000000000000))⟩,
    ⟨13, false, ((mkRat (809007) 1000000))⟩,
    ⟨25, false, ((mkRat (10066474101) 62500000000))⟩,
    ⟨34, false, ((mkRat (9637461) 9765625))⟩,
    ⟨36, false, ((mkRat (53700959) 97656250))⟩,
    ⟨38, false, ((mkRat (1461769361) 1562500000))⟩,
    ⟨39, false, ((mkRat (641037349) 781250000))⟩,
    ⟨45, false, ((mkRat (756304389) 1562500000))⟩,
    ⟨47, false, ((mkRat (728038133) 781250000))⟩,
    ⟨48, false, ((mkRat (98316931) 125000000))⟩,
    ⟨49, false, ((mkRat (411021699) 781250000))⟩,
    ⟨78, false, ((mkRat (332712294707) 500000000000))⟩,
    ⟨138, false, ((mkRat (42038367193) 50000000000))⟩,
    ⟨347, false, ((mkRat (2113049987) 3125000000))⟩,
    ⟨348, false, ((mkRat (84523549) 125000000))⟩,
    ⟨358, false, ((mkRat (2103349129) 3125000000))⟩,
    ⟨359, false, ((mkRat (35383192733) 62500000000))⟩,
    ⟨457, false, ((mkRat (190921913501) 250000000000))⟩,
    ⟨478, false, ((mkRat (6192701669) 20000000000))⟩,
    ⟨578, false, ((mkRat (257932127991) 500000000000))⟩,
    ⟨345, false, ((mkRat (695947) 1000000))⟩,
    ⟨46, false, ((mkRat (559889) 1000000))⟩,
    ⟨48, true, ((mkRat (365871) 1000000))⟩,
    ⟨134, true, ((mkRat (291653) 1000000))⟩,
    ⟨456, false, ((mkRat (48961) 125000))⟩,
    ⟨15, true, ((mkRat (116197) 1000000))⟩,
    ⟨45, true, ((mkRat (103447) 500000))⟩,
    ⟨58, true, ((mkRat (133099) 1000000))⟩,
    ⟨59, true, ((mkRat (133099) 1000000))⟩,
    ⟨347, true, ((mkRat (58663) 200000))⟩,
    ⟨49, true, ((mkRat (228217) 1000000))⟩,
    ⟨458, true, ((mkRat (916) 3125))⟩,
    ⟨459, true, ((mkRat (146313) 1000000))⟩,
    ⟨356, true, ((mkRat (53699) 500000))⟩,
    ⟨357, true, ((mkRat (204393) 1000000))⟩,
    ⟨678, true, ((mkRat (16561) 125000))⟩,
    ⟨567, true, ((mkRat (48551) 500000))⟩,
    ⟨379, true, ((mkRat (171997) 1000000))⟩,
    ⟨456, true, ((mkRat (183299) 1000000))⟩,
    ⟨68, true, ((mkRat (35599) 200000))⟩,
    ⟨158, true, ((mkRat (47287) 200000))⟩,
    ⟨389, true, ((mkRat (16779) 100000))⟩,
    ⟨589, true, ((mkRat (3833) 40000))⟩,
    ⟨69, true, ((mkRat (154003) 1000000))⟩,
    ⟨146, true, ((mkRat (28367) 250000))⟩,
    ⟨589, true, ((mkRat (99187) 1000000))⟩,
    ⟨345, false, ((mkRat (686983) 1000000))⟩,
    ⟨36, true, ((mkRat (146699) 500000))⟩,
    ⟨37, true, ((mkRat (390393) 1000000))⟩,
    ⟨48, true, ((mkRat (414217) 1000000))⟩,
    ⟨78, true, ((mkRat (403483) 1000000))⟩,
    ⟨79, true, ((mkRat (340003) 1000000))⟩,
    ⟨134, true, ((mkRat (74867) 250000))⟩,
    ⟨347, true, ((mkRat (357997) 1000000))⟩,
    ⟨348, true, ((mkRat (35379) 100000))⟩,
    ⟨467, false, ((mkRat (483287) 1000000))⟩,
    ⟨458, true, ((mkRat (677) 2000))⟩,
    ⟨356, true, ((mkRat (4859) 40000))⟩,
    ⟨368, true, ((mkRat (170581) 1000000))⟩,
    ⟨369, true, ((mkRat (93049) 1000000))⟩,
    ⟨59, true, ((mkRat (17927) 125000))⟩,
    ⟨145, true, ((mkRat (131379) 1000000))⟩,
    ⟨456, false, ((mkRat (177391) 500000))⟩,
    ⟨589, true, ((mkRat (6603) 62500))⟩,
    ⟨49, false, ((mkRat (249443) 500000))⟩,
    ⟨569, true, ((mkRat (25919) 250000))⟩,
    ⟨46, true, ((mkRat (85707) 250000))⟩,
    ⟨69, true, ((mkRat (94409) 500000))⟩,
    ⟨146, true, ((mkRat (68559) 500000))⟩,
    ⟨459, true, ((mkRat (8441) 50000))⟩,
    ⟨456, true, ((mkRat (18883) 100000))⟩,
    ⟨467, false, ((mkRat (92951) 200000))⟩,
    ⟨36, true, ((mkRat (12299) 40000))⟩,
    ⟨36, false, ((mkRat (538661) 1000000))⟩,
    ⟨79, true, ((mkRat (187409) 500000))⟩,
    ⟨134, true, ((mkRat (161559) 500000))⟩,
    ⟨345, true, ((mkRat (80661) 200000))⟩,
    ⟨358, true, ((mkRat (12033) 31250))⟩,
    ⟨458, true, ((mkRat (91867) 250000))⟩,
    ⟨45, true, ((mkRat (21801) 100000))⟩,
    ⟨369, true, ((mkRat (151) 1600))⟩,
    ⟨357, true, ((mkRat (21083) 100000))⟩,
    ⟨58, true, ((mkRat (2398) 15625))⟩,
    ⟨456, true, ((mkRat (194283) 1000000))⟩,
    ⟨678, true, ((mkRat (29899) 200000))⟩,
    ⟨379, true, ((mkRat (49811) 250000))⟩,
    ⟨368, true, ((mkRat (96227) 500000))⟩,
    ⟨356, true, ((mkRat (67637) 500000))⟩,
    ⟨68, true, ((mkRat (193201) 1000000))⟩,
    ⟨679, true, ((mkRat (5629) 50000))⟩,
    ⟨389, true, ((mkRat (34849) 200000))⟩,
    ⟨36, true, ((mkRat (160637) 500000))⟩,
    ⟨37, true, ((mkRat (39683) 100000))⟩,
    ⟨38, true, ((mkRat (706929) 1000000))⟩,
    ⟨36, false, ((mkRat (107467) 200000))⟩,
    ⟨79, true, ((mkRat (197199) 500000))⟩,
    ⟨347, true, ((mkRat (96311) 250000))⟩,
    ⟨348, true, ((mkRat (72049) 200000))⟩,
    ⟨358, true, ((mkRat (52591) 125000))⟩,
    ⟨467, true, ((mkRat (14929) 50000))⟩,
    ⟨369, true, ((mkRat (23919) 250000))⟩,
    ⟨45, true, ((mkRat (54637) 250000))⟩,
    ⟨59, true, ((mkRat (76397) 500000))⟩,
    ⟨456, false, ((mkRat (174993) 500000))⟩,
    ⟨589, true, ((mkRat (107061) 1000000))⟩,
    ⟨146, true, ((mkRat (72977) 500000))⟩,
    ⟨46, false, ((mkRat (540309) 1000000))⟩,
    ⟨567, true, ((mkRat (6191) 62500))⟩,
    ⟨49, false, ((mkRat (444491) 1000000))⟩,
    ⟨379, true, ((mkRat (202647) 1000000))⟩,
    ⟨46, true, ((mkRat (17739) 50000))⟩,
    ⟨69, true, ((mkRat (96569) 500000))⟩,
    ⟨459, true, ((mkRat (711) 4000))⟩,
    ⟨467, false, ((mkRat (46151) 100000))⟩,
    ⟨345, false, ((mkRat (675329) 1000000))⟩,
    ⟨36, false, ((mkRat (265857) 500000))⟩,
    ⟨47, true, ((mkRat (18659) 25000))⟩,
    ⟨79, true, ((mkRat (199359) 500000))⟩,
    ⟨134, true, ((mkRat (165977) 500000))⟩,
    ⟨347, true, ((mkRat (388647) 1000000))⟩,
    ⟨458, true, ((mkRat (377811) 1000000))⟩,
    ⟨45, true, ((mkRat (55737) 250000))⟩,
    ⟨59, true, ((mkRat (31033) 200000))⟩,
    ⟨49, true, ((mkRat (114587) 500000))⟩,
    ⟨58, true, ((mkRat (39909) 250000))⟩,
    ⟨456, true, ((mkRat (197661) 1000000))⟩,
    ⟨368, true, ((mkRat (199151) 1000000))⟩,
    ⟨678, true, ((mkRat (31661) 200000))⟩,
    ⟨379, true, ((mkRat (228627) 1000000))⟩,
    ⟨679, true, ((mkRat (15479) 125000))⟩,
    ⟨356, true, ((mkRat (28419) 200000))⟩,
    ⟨245, true, ((mkRat (77299) 500000))⟩,
    ⟨258, true, ((mkRat (7349) 40000))⟩,
    ⟨68, true, ((mkRat (3098) 15625))⟩,
    ⟨389, true, ((mkRat (89297) 500000))⟩,
    ⟨168, true, ((mkRat (110783) 500000))⟩,
    ⟨345, false, ((mkRat (670929) 1000000))⟩,
    ⟨36, true, ((mkRat (65619) 200000))⟩,
    ⟨38, true, ((mkRat (362759) 500000))⟩,
    ⟨48, true, ((mkRat (207587) 500000))⟩,
    ⟨78, true, ((mkRat (449577) 1000000))⟩,
    ⟨79, true, ((mkRat (40997) 100000))⟩,
    ⟨347, true, ((mkRat (414627) 1000000))⟩,
    ⟨348, true, ((mkRat (182297) 500000))⟩,
    ⟨467, true, ((mkRat (38729) 125000))⟩,
    ⟨369, true, ((mkRat (48159) 500000))⟩,
    ⟨456, false, ((mkRat (335037) 1000000))⟩,
    ⟨589, true, ((mkRat (10797) 100000))⟩,
    ⟨146, true, ((mkRat (29849) 200000))⟩,
    ⟨46, false, ((mkRat (529057) 1000000))⟩,
    ⟨68, false, ((mkRat (168173) 500000))⟩,
    ⟨567, true, ((mkRat (100179) 1000000))⟩,
    ⟨678, true, ((mkRat (31751) 200000))⟩,
    ⟨49, false, ((mkRat (428919) 1000000))⟩,
    ⟨256, true, ((mkRat (20607) 200000))⟩,
    ⟨46, true, ((mkRat (359829) 1000000))⟩,
    ⟨69, true, ((mkRat (38887) 200000))⟩,
    ⟨459, true, ((mkRat (1123) 6250))⟩,
    ⟨467, false, ((mkRat (91929) 200000))⟩,
    ⟨36, false, ((mkRat (21191) 40000))⟩,
    ⟨47, true, ((mkRat (762661) 1000000))⟩,
    ⟨79, true, ((mkRat (411267) 1000000))⟩,
    ⟨134, true, ((mkRat (67049) 200000))⟩,
    ⟨458, true, ((mkRat (7613) 20000))⟩,
    ⟨45, true, ((mkRat (224651) 1000000))⟩,
    ⟨49, true, ((mkRat (28927) 125000))⟩,
    ⟨58, true, ((mkRat (8401) 50000))⟩,
    ⟨456, true, ((mkRat (39807) 200000))⟩,
    ⟨368, true, ((mkRat (1663) 8000))⟩,
    ⟨356, true, ((mkRat (37049) 250000))⟩,
    ⟨678, true, ((mkRat (169427) 1000000))⟩,
    ⟨379, true, ((mkRat (7489) 31250))⟩,
    ⟨679, true, ((mkRat (13133) 100000))⟩,
    ⟨245, true, ((mkRat (4843) 31250))⟩,
    ⟨258, true, ((mkRat (187979) 1000000))⟩,
    ⟨68, true, ((mkRat (100669) 500000))⟩,
    ⟨389, true, ((mkRat (91521) 500000))⟩,
    ⟨168, true, ((mkRat (224091) 1000000))⟩,
    ⟨36, true, ((mkRat (83549) 250000))⟩,
    ⟨36, false, ((mkRat (6579) 12500))⟩,
    ⟨38, true, ((mkRat (743409) 1000000))⟩,
    ⟨48, true, ((mkRat (52177) 125000))⟩,
    ⟨79, true, ((mkRat (83753) 200000))⟩,
    ⟨347, true, ((mkRat (26603) 62500))⟩,
    ⟨348, true, ((mkRat (184521) 500000))⟩,
    ⟨467, true, ((mkRat (31733) 100000))⟩,
    ⟨369, true, ((mkRat (96893) 1000000))⟩,
    ⟨45, true, ((mkRat (113063) 500000))⟩,
    ⟨59, true, ((mkRat (31397) 200000))⟩,
    ⟨456, false, ((mkRat (325657) 1000000))⟩,
    ⟨589, true, ((mkRat (10891) 100000))⟩,
    ⟨146, true, ((mkRat (150403) 1000000))⟩,
    ⟨46, false, ((mkRat (521559) 1000000))⟩,
    ⟨68, false, ((mkRat (20673) 62500))⟩,
    ⟨567, true, ((mkRat (1577) 15625))⟩,
    ⟨49, false, ((mkRat (105031) 250000))⟩,
    ⟨256, true, ((mkRat (20701) 200000))⟩,
    ⟨46, true, ((mkRat (45513) 125000))⟩,
    ⟨69, true, ((mkRat (195803) 1000000))⟩,
    ⟨459, true, ((mkRat (180687) 1000000))⟩,
    ⟨467, false, ((mkRat (458401) 1000000))⟩,
    ⟨345, false, ((mkRat (667751) 1000000))⟩,
    ⟨47, true, ((mkRat (387217) 500000))⟩,
    ⟨79, true, ((mkRat (420133) 1000000))⟩,
    ⟨134, true, ((mkRat (336403) 1000000))⟩,
    ⟨458, true, ((mkRat (382597) 1000000))⟩,
    ⟨45, true, ((mkRat (226881) 1000000))⟩,
    ⟨49, true, ((mkRat (46607) 200000))⟩,
    ⟨58, true, ((mkRat (43513) 250000))⟩,
    ⟨368, true, ((mkRat (214673) 1000000))⟩,
    ⟨356, true, ((mkRat (77161) 500000))⟩,
    ⟨678, true, ((mkRat (17709) 100000))⟩,
    ⟨379, true, ((mkRat (61657) 250000))⟩,
    ⟨679, true, ((mkRat (27269) 200000))⟩,
    ⟨456, true, ((mkRat (2007) 10000))⟩,
    ⟨245, true, ((mkRat (155109) 1000000))⟩,
    ⟨258, true, ((mkRat (192463) 1000000))⟩,
    ⟨68, true, ((mkRat (50939) 250000))⟩,
    ⟨389, true, ((mkRat (23241) 125000))⟩,
    ⟨168, true, ((mkRat (3528) 15625))⟩,
    ⟨36, true, ((mkRat (170161) 500000))⟩,
    ⟨358, false, ((mkRat (668481) 1000000))⟩,
    ⟨36, false, ((mkRat (32319) 62500))⟩,
    ⟨38, true, ((mkRat (758751) 1000000))⟩,
    ⟨48, true, ((mkRat (83807) 200000))⟩,
    ⟨79, true, ((mkRat (106287) 250000))⟩,
    ⟨347, true, ((mkRat (108157) 250000))⟩,
    ⟨348, true, ((mkRat (46491) 125000))⟩,
    ⟨467, true, ((mkRat (64469) 200000))⟩,
    ⟨369, true, ((mkRat (97471) 1000000))⟩,
    ⟨45, true, ((mkRat (57731) 250000))⟩,
    ⟨59, true, ((mkRat (160029) 1000000))⟩,
    ⟨456, false, ((mkRat (317231) 1000000))⟩,
    ⟨589, true, ((mkRat (6857) 62500))⟩,
    ⟨146, true, ((mkRat (151083) 1000000))⟩,
    ⟨46, false, ((mkRat (8071) 15625))⟩,
    ⟨68, false, ((mkRat (13081) 40000))⟩,
    ⟨567, true, ((mkRat (25357) 250000))⟩,
    ⟨49, false, ((mkRat (413741) 1000000))⟩,
    ⟨256, true, ((mkRat (104001) 1000000))⟩,
    ⟨46, true, ((mkRat (370201) 1000000))⟩,
    ⟨69, true, ((mkRat (198137) 1000000))⟩,
    ⟨459, true, ((mkRat (36303) 200000))⟩,
    ⟨467, false, ((mkRat (457571) 1000000))⟩,
    ⟨345, false, ((mkRat (662953) 1000000))⟩,
    ⟨47, true, ((mkRat (392773) 500000))⟩,
    ⟨79, true, ((mkRat (213741) 500000))⟩,
    ⟨134, true, ((mkRat (337083) 1000000))⟩,
    ⟨458, true, ((mkRat (384227) 1000000))⟩,
    ⟨45, true, ((mkRat (232021) 1000000))⟩,
    ⟨49, true, ((mkRat (117451) 500000))⟩,
    ⟨58, true, ((mkRat (9033) 50000))⟩,
    ⟨368, true, ((mkRat (110251) 500000))⟩,
    ⟨356, true, ((mkRat (2492) 15625))⟩,
    ⟨678, true, ((mkRat (183703) 1000000))⟩,
    ⟨379, true, ((mkRat (63021) 250000))⟩,
    ⟨679, true, ((mkRat (9) 64))⟩,
    ⟨456, true, ((mkRat (202481) 1000000))⟩,
    ⟨245, true, ((mkRat (38797) 250000))⟩,
    ⟨258, true, ((mkRat (39163) 200000))⟩,
    ⟨68, true, ((mkRat (103281) 500000))⟩,
    ⟨389, true, ((mkRat (37631) 200000))⟩,
    ⟨168, true, ((mkRat (2843) 12500))⟩,
    ⟨36, true, ((mkRat (21593) 62500))⟩,
    ⟨358, false, ((mkRat (661873) 1000000))⟩,
    ⟨36, false, ((mkRat (508469) 1000000))⟩,
    ⟨38, true, ((mkRat (96569) 125000))⟩,
    ⟨48, true, ((mkRat (210451) 500000))⟩,
    ⟨79, true, ((mkRat (215881) 500000))⟩,
    ⟨347, true, ((mkRat (109521) 250000))⟩,
    ⟨348, true, ((mkRat (74831) 200000))⟩,
    ⟨467, true, ((mkRat (2613) 8000))⟩,
    ⟨369, true, ((mkRat (97957) 1000000))⟩,
    ⟨45, true, ((mkRat (235961) 1000000))⟩,
    ⟨59, true, ((mkRat (163173) 1000000))⟩,
    ⟨456, false, ((mkRat (310581) 1000000))⟩,
    ⟨589, true, ((mkRat (27601) 250000))⟩,
    ⟨146, true, ((mkRat (151939) 1000000))⟩,
    ⟨46, false, ((mkRat (64033) 125000))⟩,
    ⟨68, false, ((mkRat (323783) 1000000))⟩,
    ⟨567, true, ((mkRat (20371) 200000))⟩,
    ⟨49, false, ((mkRat (407127) 1000000))⟩,
    ⟨256, true, ((mkRat (26093) 250000))⟩,
    ⟨46, true, ((mkRat (3013) 8000))⟩,
    ⟨69, true, ((mkRat (25103) 125000))⟩,
    ⟨49, true, ((mkRat (236207) 1000000))⟩,
    ⟨459, true, ((mkRat (182207) 1000000))⟩,
    ⟨467, false, ((mkRat (228431) 500000))⟩,
    ⟨345, false, ((mkRat (164479) 250000))⟩,
    ⟨47, true, ((mkRat (637) 800))⟩,
    ⟨48, true, ((mkRat (422207) 1000000))⟩,
    ⟨79, true, ((mkRat (434449) 1000000))⟩,
    ⟨134, true, ((mkRat (337939) 1000000))⟩,
    ⟨458, true, ((mkRat (385611) 1000000))⟩,
    ⟨45, true, ((mkRat (14821) 62500))⟩,
    ⟨49, true, ((mkRat (238753) 1000000))⟩,
    ⟨58, true, ((mkRat (93237) 500000))⟩,
    ⟨368, true, ((mkRat (225667) 1000000))⟩,
    ⟨369, true, ((mkRat (99181) 1000000))⟩,
    ⟨356, true, ((mkRat (41013) 250000))⟩,
    ⟨678, true, ((mkRat (94651) 500000))⟩,
    ⟨379, true, ((mkRat (257771) 1000000))⟩,
    ⟨679, true, ((mkRat (29023) 200000))⟩,
    ⟨456, true, ((mkRat (20417) 100000))⟩,
    ⟨245, true, ((mkRat (77643) 500000))⟩,
    ⟨258, true, ((mkRat (199291) 1000000))⟩,
    ⟨68, true, ((mkRat (654) 3125))⟩,
    ⟨389, true, ((mkRat (190077) 1000000))⟩,
    ⟨168, true, ((mkRat (229037) 1000000))⟩,
    ⟨24, true, ((mkRat (242711) 500000))⟩,
    ⟨36, true, ((mkRat (87513) 250000))⟩,
    ⟨358, false, ((mkRat (656059) 1000000))⟩,
    ⟨36, false, ((mkRat (250293) 500000))⟩,
    ⟨38, true, ((mkRat (784999) 1000000))⟩,
    ⟨48, true, ((mkRat (424753) 1000000))⟩,
    ⟨78, true, ((mkRat (245791) 500000))⟩,
    ⟨79, true, ((mkRat (438939) 1000000))⟩,
    ⟨347, true, ((mkRat (443771) 1000000))⟩,
    ⟨348, true, ((mkRat (376077) 1000000))⟩,
    ⟨467, true, ((mkRat (66223) 200000))⟩,
    ⟨13, true, ((mkRat (242711) 500000))⟩,
    ⟨45, true, ((mkRat (240871) 1000000))⟩,
    ⟨59, true, ((mkRat (83121) 500000))⟩,
    ⟨456, false, ((mkRat (38081) 125000))⟩,
    ⟨589, true, ((mkRat (22207) 200000))⟩,
    ⟨146, true, ((mkRat (38237) 250000))⟩,
    ⟨46, false, ((mkRat (253887) 500000))⟩,
    ⟨68, false, ((mkRat (5003) 15625))⟩,
    ⟨49, false, ((mkRat (7999) 20000))⟩,
    ⟨256, true, ((mkRat (104757) 1000000))⟩,
    ⟨46, true, ((mkRat (383107) 1000000))⟩,
    ⟨69, true, ((mkRat (50847) 250000))⟩,
    ⟨49, true, ((mkRat (30009) 125000))⟩,
    ⟨459, true, ((mkRat (182833) 1000000))⟩,
    ⟨345, false, ((mkRat (326503) 500000))⟩,
    ⟨47, true, ((mkRat (403611) 500000))⟩,
    ⟨467, false, ((mkRat (227891) 500000))⟩,
    ⟨48, true, ((mkRat (53259) 125000))⟩,
    ⟨79, true, ((mkRat (441503) 1000000))⟩,
    ⟨134, true, ((mkRat (84737) 250000))⟩,
    ⟨458, true, ((mkRat (96717) 250000))⟩,
    ⟨45, true, ((mkRat (9683) 40000))⟩,
    ⟨49, true, ((mkRat (759) 3125))⟩,
    ⟨58, true, ((mkRat (191997) 1000000))⟩,
    ⟨368, true, ((mkRat (57667) 250000))⟩,
    ⟨369, true, ((mkRat (101363) 1000000))⟩,
    ⟨356, true, ((mkRat (16867) 100000))⟩,
    ⟨379, true, ((mkRat (264037) 1000000))⟩,
    ⟨679, true, ((mkRat (29991) 200000))⟩,
    ⟨456, true, ((mkRat (205879) 1000000))⟩,
    ⟨245, true, ((mkRat (77701) 500000))⟩,
    ⟨258, true, ((mkRat (4061) 20000))⟩,
    ⟨68, true, ((mkRat (105957) 500000))⟩,
    ⟨389, true, ((mkRat (191887) 1000000))⟩,
    ⟨168, true, ((mkRat (115877) 500000))⟩,
    ⟨24, true, ((mkRat (490477) 1000000))⟩,
    ⟨36, true, ((mkRat (35467) 100000))⟩,
    ⟨358, false, ((mkRat (81317) 125000))⟩,
    ⟨36, false, ((mkRat (492951) 1000000))⟩,
    ⟨38, true, ((mkRat (199313) 250000))⟩,
    ⟨48, false, ((mkRat (374971) 500000))⟩,
    ⟨48, true, ((mkRat (5361) 12500))⟩,
    ⟨79, true, ((mkRat (446343) 1000000))⟩,
    ⟨347, true, ((mkRat (450037) 1000000))⟩,
    ⟨348, true, ((mkRat (377887) 1000000))⟩,
    ⟨467, true, ((mkRat (67191) 200000))⟩,
    ⟨13, true, ((mkRat (490477) 1000000))⟩,
    ⟨45, true, ((mkRat (3841) 15625))⟩,
    ⟨59, true, ((mkRat (1693) 10000))⟩,
    ⟨456, false, ((mkRat (74659) 250000))⟩,
    ⟨589, true, ((mkRat (22331) 200000))⟩,
    ⟨468, false, ((mkRat (17957) 40000))⟩,
    ⟨146, true, ((mkRat (38491) 250000))⟩,
    ⟨46, false, ((mkRat (251467) 500000))⟩,
    ⟨68, false, ((mkRat (79081) 250000))⟩,
    ⟨567, true, ((mkRat (51393) 500000))⟩,
    ⟨49, false, ((mkRat (196273) 500000))⟩,
    ⟨256, true, ((mkRat (26293) 250000))⟩,
    ⟨46, true, ((mkRat (389651) 1000000))⟩,
    ⟨69, true, ((mkRat (51493) 250000))⟩,
    ⟨467, false, ((mkRat (455023) 1000000))⟩,
    ⟨49, true, ((mkRat (244623) 1000000))⟩,
    ⟨459, true, ((mkRat (91961) 500000))⟩,
    ⟨345, false, ((mkRat (648053) 1000000))⟩,
    ⟨47, true, ((mkRat (409303) 500000))⟩,
    ⟨467, false, ((mkRat (224619) 500000))⟩,
    ⟨48, true, ((mkRat (430623) 1000000))⟩,
    ⟨79, true, ((mkRat (448927) 1000000))⟩,
    ⟨134, true, ((mkRat (84991) 250000))⟩,
    ⟨458, true, ((mkRat (388577) 1000000))⟩,
    ⟨45, true, ((mkRat (247059) 1000000))⟩,
    ⟨49, true, ((mkRat (25013) 100000))⟩,
    ⟨58, true, ((mkRat (197947) 1000000))⟩,
    ⟨368, true, ((mkRat (235937) 1000000))⟩,
    ⟨369, true, ((mkRat (103671) 1000000))⟩,
    ⟨356, true, ((mkRat (173639) 1000000))⟩,
    ⟨379, true, ((mkRat (33847) 125000))⟩,
    ⟨679, true, ((mkRat (31031) 200000))⟩,
    ⟨245, true, ((mkRat (155519) 1000000))⟩,
    ⟨258, true, ((mkRat (20717) 100000))⟩,
    ⟨68, true, ((mkRat (214647) 1000000))⟩,
    ⟨389, true, ((mkRat (38747) 200000))⟩,
    ⟨456, true, ((mkRat (26117) 125000))⟩,
    ⟨168, true, ((mkRat (234839) 1000000))⟩,
    ⟨36, true, ((mkRat (359639) 1000000))⟩,
    ⟨358, false, ((mkRat (322293) 500000))⟩,
    ⟨36, false, ((mkRat (484949) 1000000))⟩,
    ⟨38, true, ((mkRat (810223) 1000000))⟩,
    ⟨48, false, ((mkRat (184303) 250000))⟩,
    ⟨48, true, ((mkRat (43613) 100000))⟩,
    ⟨79, true, ((mkRat (454127) 1000000))⟩,
    ⟨347, true, ((mkRat (57097) 125000))⟩,
    ⟨348, true, ((mkRat (75947) 200000))⟩,
    ⟨358, true, ((mkRat (31411) 62500))⟩,
    ⟨467, true, ((mkRat (68231) 200000))⟩,
    ⟨45, true, ((mkRat (50227) 200000))⟩,
    ⟨59, true, ((mkRat (17259) 100000))⟩,
    ⟨456, false, ((mkRat (146101) 500000))⟩,
    ⟨589, true, ((mkRat (56159) 500000))⟩,
    ⟨345, false, ((mkRat (642213) 1000000))⟩,
    ⟨468, false, ((mkRat (439811) 1000000))⟩,
    ⟨146, true, ((mkRat (154993) 1000000))⟩,
    ⟨46, false, ((mkRat (248867) 500000))⟩,
    ⟨68, false, ((mkRat (19493) 62500))⟩,
    ⟨567, true, ((mkRat (20661) 200000))⟩,
    ⟨49, false, ((mkRat (192381) 500000))⟩,
    ⟨256, true, ((mkRat (26407) 250000))⟩,
    ⟨46, true, ((mkRat (397457) 1000000))⟩,
    ⟨69, true, ((mkRat (208843) 1000000))⟩,
    ⟨49, true, ((mkRat (50349) 200000))⟩,
    ⟨459, true, ((mkRat (186923) 1000000))⟩,
    ⟨26, true, ((mkRat (72907) 250000))⟩,
    ⟨47, true, ((mkRat (207903) 250000))⟩,
    ⟨467, false, ((mkRat (55179) 125000))⟩,
    ⟨48, true, ((mkRat (87549) 200000))⟩,
    ⟨79, true, ((mkRat (228499) 500000))⟩,
    ⟨134, true, ((mkRat (340993) 1000000))⟩,
    ⟨458, true, ((mkRat (392241) 1000000))⟩,
    ⟨45, true, ((mkRat (31579) 125000))⟩,
    ⟨49, true, ((mkRat (258937) 1000000))⟩,
    ⟨459, true, ((mkRat (47557) 250000))⟩,
    ⟨58, true, ((mkRat (41049) 200000))⟩,
    ⟨368, true, ((mkRat (120849) 500000))⟩,
    ⟨356, true, ((mkRat (179309) 1000000))⟩,
    ⟨68, true, ((mkRat (215297) 1000000))⟩,
    ⟨678, true, ((mkRat (207217) 1000000))⟩,
    ⟨379, true, ((mkRat (55641) 200000))⟩,
    ⟨679, true, ((mkRat (160939) 1000000))⟩,
    ⟨245, true, ((mkRat (155637) 1000000))⟩,
    ⟨258, true, ((mkRat (53087) 250000))⟩,
    ⟨68, true, ((mkRat (54481) 250000))⟩,
    ⟨389, true, ((mkRat (97851) 500000))⟩,
    ⟨456, true, ((mkRat (42619) 200000))⟩,
    ⟨24, true, ((mkRat (501269) 1000000))⟩,
    ⟨28, true, ((mkRat (510593) 1000000))⟩,
    ⟨36, true, ((mkRat (365309) 1000000))⟩,
    ⟨358, false, ((mkRat (79661) 125000))⟩,
    ⟨36, false, ((mkRat (475911) 1000000))⟩,
    ⟨38, true, ((mkRat (824931) 1000000))⟩,
    ⟨48, false, ((mkRat (719621) 1000000))⟩,
    ⟨48, true, ((mkRat (444937) 1000000))⟩,
    ⟨78, true, ((mkRat (518141) 1000000))⟩,
    ⟨79, true, ((mkRat (231391) 500000))⟩,
    ⟨345, true, ((mkRat (121351) 250000))⟩,
    ⟨347, true, ((mkRat (92841) 200000))⟩,
    ⟨358, true, ((mkRat (514007) 1000000))⟩,
    ⟨458, true, ((mkRat (197773) 500000))⟩,
    ⟨467, true, ((mkRat (346939) 1000000))⟩,
    ⟨578, true, ((mkRat (201761) 500000))⟩,
    ⟨13, true, ((mkRat (501269) 1000000))⟩,
    ⟨45, false, ((mkRat (408473) 1000000))⟩,
    ⟨45, true, ((mkRat (25743) 100000))⟩,
    ⟨46, false, ((mkRat (9839) 20000))⟩,
    ⟨49, false, ((mkRat (376107) 1000000))⟩,
    ⟨569, true, ((mkRat (2713) 25000))⟩,
    ⟨46, true, ((mkRat (203431) 500000))⟩]
theorem bittt_node_rpmppmpppmppStage1Records_eq : bittt_node_rpmppmpppmppStage1Records = bittt_node_rpmppmpppmppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmppmpppmppStage1Area0_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area1_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area2_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area3_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area4_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area5_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area6_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area7_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area8_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area9_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area10_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area11_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area12_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area13_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area14_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area15_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area16_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area17_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area18_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area19_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area20_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area21_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area22_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area23_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area24_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area25_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area26_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area27_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area28_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area29_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area30_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area31_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area32_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area33_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area34_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area35_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area36_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area37_checked :
    bittt_node_rpmppmpppmppStage1.area.checkSlice .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Area_checked :
    bittt_node_rpmppmpppmppStage1.area.check .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmppmpppmppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12)] bittt_node_rpmppmpppmppStage1Records_eq (by decide +kernel) bittt_node_rpmppmpppmppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmpppmppStage1Area0_checked, bittt_node_rpmppmpppmppStage1Area1_checked, bittt_node_rpmppmpppmppStage1Area2_checked, bittt_node_rpmppmpppmppStage1Area3_checked, bittt_node_rpmppmpppmppStage1Area4_checked, bittt_node_rpmppmpppmppStage1Area5_checked, bittt_node_rpmppmpppmppStage1Area6_checked, bittt_node_rpmppmpppmppStage1Area7_checked, bittt_node_rpmppmpppmppStage1Area8_checked, bittt_node_rpmppmpppmppStage1Area9_checked, bittt_node_rpmppmpppmppStage1Area10_checked, bittt_node_rpmppmpppmppStage1Area11_checked, bittt_node_rpmppmpppmppStage1Area12_checked, bittt_node_rpmppmpppmppStage1Area13_checked, bittt_node_rpmppmpppmppStage1Area14_checked, bittt_node_rpmppmpppmppStage1Area15_checked, bittt_node_rpmppmpppmppStage1Area16_checked, bittt_node_rpmppmpppmppStage1Area17_checked, bittt_node_rpmppmpppmppStage1Area18_checked, bittt_node_rpmppmpppmppStage1Area19_checked, bittt_node_rpmppmpppmppStage1Area20_checked, bittt_node_rpmppmpppmppStage1Area21_checked, bittt_node_rpmppmpppmppStage1Area22_checked, bittt_node_rpmppmpppmppStage1Area23_checked, bittt_node_rpmppmpppmppStage1Area24_checked, bittt_node_rpmppmpppmppStage1Area25_checked, bittt_node_rpmppmpppmppStage1Area26_checked, bittt_node_rpmppmpppmppStage1Area27_checked, bittt_node_rpmppmpppmppStage1Area28_checked, bittt_node_rpmppmpppmppStage1Area29_checked, bittt_node_rpmppmpppmppStage1Area30_checked, bittt_node_rpmppmpppmppStage1Area31_checked, bittt_node_rpmppmpppmppStage1Area32_checked, bittt_node_rpmppmpppmppStage1Area33_checked, bittt_node_rpmppmpppmppStage1Area34_checked, bittt_node_rpmppmpppmppStage1Area35_checked, bittt_node_rpmppmpppmppStage1Area36_checked, bittt_node_rpmppmpppmppStage1Area37_checked]

theorem bittt_node_rpmppmpppmppStage1Factors0_checked :
    (listSlice bittt_node_rpmppmpppmppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Factors1_checked :
    (listSlice bittt_node_rpmppmpppmppStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Factors2_checked :
    (listSlice bittt_node_rpmppmpppmppStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Factors3_checked :
    (listSlice bittt_node_rpmppmpppmppStage1.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Factors4_checked :
    (listSlice bittt_node_rpmppmpppmppStage1.coordinate.factors (32,3)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Factors_checked : bittt_node_rpmppmpppmppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmpppmppStage1Factors0_checked, bittt_node_rpmppmpppmppStage1Factors1_checked, bittt_node_rpmppmpppmppStage1Factors2_checked, bittt_node_rpmppmpppmppStage1Factors3_checked, bittt_node_rpmppmpppmppStage1Factors4_checked]

def bittt_node_rpmppmpppmppStage1CutData1 : List Cut := (bittt_node_rpmppmpppmppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmppmpppmppStage1CutBox1 : Box := [((mkRat (501269) 1000000), (mkRat (809007) 1000000)), ((mkRat (510593) 1000000), (mkRat (809007) 1000000)), ((mkRat (22991) 200000), (mkRat (311101) 1000000)), ((mkRat (358) 3125), (mkRat (51629) 250000)), ((mkRat (59761) 250000), (mkRat (248913) 500000)), ((mkRat (1881) 15625), (mkRat (12443) 62500)), ((mkRat (213557) 500000), (mkRat (327921) 500000)), ((mkRat (94601) 250000), (mkRat (149707) 250000)), ((mkRat (460387) 500000), 1), ((mkRat (297273) 500000), (mkRat (878221) 1000000)), ((mkRat (562741) 1000000), (mkRat (175647) 200000)), ((mkRat (44481) 50000), 1), ((mkRat (89447) 250000), (mkRat (152577) 250000)), ((mkRat (183747) 250000), (mkRat (215379) 250000))]
theorem bittt_node_rpmppmpppmppStage1Cut1_checked : fastRefineBox (bittt_node_rpmppmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1CutData1 = some bittt_node_rpmppmpppmppStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage1CutData2 : List Cut := (bittt_node_rpmppmpppmppStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmppmpppmppStage1CutBox2 : Box := [((mkRat (501269) 1000000), (mkRat (160121) 200000)), ((mkRat (510593) 1000000), (mkRat (809007) 1000000)), ((mkRat (22991) 200000), (mkRat (311101) 1000000)), ((mkRat (22991) 200000), (mkRat (51629) 250000)), ((mkRat (59761) 250000), (mkRat (248913) 500000)), ((mkRat (1881) 15625), (mkRat (12443) 62500)), ((mkRat (213557) 500000), (mkRat (327921) 500000)), ((mkRat (94601) 250000), (mkRat (149707) 250000)), ((mkRat (460387) 500000), 1), ((mkRat (639453) 1000000), (mkRat (53517) 62500)), ((mkRat (562741) 1000000), (mkRat (405233) 500000)), ((mkRat (44481) 50000), 1), ((mkRat (89447) 250000), (mkRat (152577) 250000)), ((mkRat (183747) 250000), (mkRat (215379) 250000))]
theorem bittt_node_rpmppmpppmppStage1Cut2_checked : fastRefineBox (bittt_node_rpmppmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage1CutBox1 bittt_node_rpmppmpppmppStage1CutData2 = some bittt_node_rpmppmpppmppStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage1CutData3 : List Cut := (bittt_node_rpmppmpppmppStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmppmpppmppStage1CutBox3 : Box := [((mkRat (501269) 1000000), (mkRat (160121) 200000)), ((mkRat (510593) 1000000), (mkRat (809007) 1000000)), ((mkRat (22991) 200000), (mkRat (311101) 1000000)), ((mkRat (22991) 200000), (mkRat (51629) 250000)), ((mkRat (59761) 250000), (mkRat (248913) 500000)), ((mkRat (1881) 15625), (mkRat (12443) 62500)), ((mkRat (213557) 500000), (mkRat (327921) 500000)), ((mkRat (94601) 250000), (mkRat (561467) 1000000)), ((mkRat (460387) 500000), 1), ((mkRat (639453) 1000000), (mkRat (53517) 62500)), ((mkRat (112927) 200000), (mkRat (751167) 1000000)), ((mkRat (44481) 50000), 1), ((mkRat (366211) 1000000), (mkRat (152577) 250000)), ((mkRat (183747) 250000), (mkRat (853823) 1000000))]
theorem bittt_node_rpmppmpppmppStage1Cut3_checked : fastRefineBox (bittt_node_rpmppmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage1CutBox2 bittt_node_rpmppmpppmppStage1CutData3 = some bittt_node_rpmppmpppmppStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage1CutData4 : List Cut := (bittt_node_rpmppmpppmppStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmppmpppmppStage1CutBox4 : Box := [((mkRat (501269) 1000000), (mkRat (160121) 200000)), ((mkRat (510593) 1000000), (mkRat (809007) 1000000)), ((mkRat (22991) 200000), (mkRat (311101) 1000000)), ((mkRat (22991) 200000), (mkRat (51629) 250000)), ((mkRat (128607) 500000), (mkRat (248913) 500000)), ((mkRat (1881) 15625), (mkRat (12443) 62500)), ((mkRat (443519) 1000000), (mkRat (327921) 500000)), ((mkRat (94601) 250000), (mkRat (561467) 1000000)), ((mkRat (460387) 500000), 1), ((mkRat (639453) 1000000), (mkRat (53517) 62500)), ((mkRat (112927) 200000), (mkRat (751167) 1000000)), ((mkRat (44481) 50000), 1), ((mkRat (366211) 1000000), (mkRat (120911) 200000)), ((mkRat (183747) 250000), (mkRat (853823) 1000000))]
theorem bittt_node_rpmppmpppmppStage1Cut4_checked : fastRefineBox (bittt_node_rpmppmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage1CutBox3 bittt_node_rpmppmpppmppStage1CutData4 = some bittt_node_rpmppmpppmppStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage1CutData5 : List Cut := (bittt_node_rpmppmpppmppStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmppmpppmppStage1CutBox5 : Box := [((mkRat (501269) 1000000), (mkRat (160121) 200000)), ((mkRat (510593) 1000000), (mkRat (809007) 1000000)), ((mkRat (22991) 200000), (mkRat (311101) 1000000)), ((mkRat (22991) 200000), (mkRat (51629) 250000)), ((mkRat (271519) 1000000), (mkRat (112397) 250000)), ((mkRat (15321) 125000), (mkRat (12443) 62500)), ((mkRat (443519) 1000000), (mkRat (327921) 500000)), ((mkRat (416293) 1000000), (mkRat (561467) 1000000)), ((mkRat (460387) 500000), 1), ((mkRat (639453) 1000000), (mkRat (53517) 62500)), ((mkRat (112927) 200000), (mkRat (751167) 1000000)), ((mkRat (44481) 50000), 1), ((mkRat (366211) 1000000), (mkRat (120911) 200000)), ((mkRat (736097) 1000000), (mkRat (853823) 1000000))]
theorem bittt_node_rpmppmpppmppStage1Cut5_checked : fastRefineBox (bittt_node_rpmppmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage1CutBox4 bittt_node_rpmppmpppmppStage1CutData5 = some bittt_node_rpmppmpppmppStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage1CutData6 : List Cut := (bittt_node_rpmppmpppmppStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmppmpppmppStage1CutBox6 : Box := [((mkRat (501269) 1000000), (mkRat (160121) 200000)), ((mkRat (510593) 1000000), (mkRat (809007) 1000000)), ((mkRat (22991) 200000), (mkRat (311101) 1000000)), ((mkRat (22991) 200000), (mkRat (51629) 250000)), ((mkRat (274451) 1000000), (mkRat (417091) 1000000)), ((mkRat (15321) 125000), (mkRat (12443) 62500)), ((mkRat (113679) 250000), (mkRat (303951) 500000)), ((mkRat (416293) 1000000), (mkRat (561467) 1000000)), ((mkRat (460387) 500000), 1), ((mkRat (639453) 1000000), (mkRat (53517) 62500)), ((mkRat (112927) 200000), (mkRat (751167) 1000000)), ((mkRat (44481) 50000), 1), ((mkRat (366211) 1000000), (mkRat (138109) 250000)), ((mkRat (736097) 1000000), (mkRat (853823) 1000000))]
theorem bittt_node_rpmppmpppmppStage1Cut6_checked : fastRefineBox (bittt_node_rpmppmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage1CutBox5 bittt_node_rpmppmpppmppStage1CutData6 = some bittt_node_rpmppmpppmppStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage1CutData7 : List Cut := (bittt_node_rpmppmpppmppStage1.coordinate.updates.drop 30).take 5
def bittt_node_rpmppmpppmppStage1CutBox7 : Box := [((mkRat (510593) 1000000), (mkRat (160121) 200000)), ((mkRat (510593) 1000000), (mkRat (809007) 1000000)), ((mkRat (22991) 200000), (mkRat (311101) 1000000)), ((mkRat (22991) 200000), (mkRat (39249) 200000)), ((mkRat (274451) 1000000), (mkRat (417091) 1000000)), ((mkRat (15321) 125000), (mkRat (94979) 500000)), ((mkRat (113679) 250000), (mkRat (303951) 500000)), ((mkRat (416293) 1000000), (mkRat (552823) 1000000)), ((mkRat (37281) 40000), 1), ((mkRat (639453) 1000000), (mkRat (53517) 62500)), ((mkRat (112927) 200000), (mkRat (751167) 1000000)), ((mkRat (44481) 50000), 1), ((mkRat (366211) 1000000), (mkRat (138109) 250000)), ((mkRat (736097) 1000000), (mkRat (853823) 1000000))]
theorem bittt_node_rpmppmpppmppStage1Cut7_checked : fastRefineBox (bittt_node_rpmppmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage1CutBox6 bittt_node_rpmppmpppmppStage1CutData7 = some bittt_node_rpmppmpppmppStage1CutBox7 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage1CutData8 : List Cut := (bittt_node_rpmppmpppmppStage1.coordinate.updates.drop 35).take 5
def bittt_node_rpmppmpppmppStage1CutBox8 : Box := [((mkRat (510593) 1000000), (mkRat (160121) 200000)), ((mkRat (510593) 1000000), (mkRat (160121) 200000)), ((mkRat (58081) 500000), (mkRat (310057) 1000000)), ((mkRat (22991) 200000), (mkRat (39249) 200000)), ((mkRat (274451) 1000000), (mkRat (417091) 1000000)), ((mkRat (15321) 125000), (mkRat (94979) 500000)), ((mkRat (113679) 250000), (mkRat (303951) 500000)), ((mkRat (416293) 1000000), (mkRat (552823) 1000000)), ((mkRat (37281) 40000), 1), ((mkRat (639453) 1000000), (mkRat (4267) 5000)), ((mkRat (112927) 200000), (mkRat (751167) 1000000)), ((mkRat (22263) 25000), 1), ((mkRat (366211) 1000000), (mkRat (138109) 250000)), ((mkRat (736097) 1000000), (mkRat (853823) 1000000))]
theorem bittt_node_rpmppmpppmppStage1Cut8_checked : fastRefineBox (bittt_node_rpmppmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage1CutBox7 bittt_node_rpmppmpppmppStage1CutData8 = some bittt_node_rpmppmpppmppStage1CutBox8 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage1CutData9 : List Cut := (bittt_node_rpmppmpppmppStage1.coordinate.updates.drop 40).take 5
def bittt_node_rpmppmpppmppStage1CutBox9 : Box := [((mkRat (510593) 1000000), (mkRat (791549) 1000000)), ((mkRat (510593) 1000000), (mkRat (160121) 200000)), ((mkRat (58081) 500000), (mkRat (310057) 1000000)), ((mkRat (58081) 500000), (mkRat (39249) 200000)), ((mkRat (274451) 1000000), (mkRat (417091) 1000000)), ((mkRat (15321) 125000), (mkRat (94979) 500000)), ((mkRat (113679) 250000), (mkRat (303951) 500000)), ((mkRat (416293) 1000000), (mkRat (552823) 1000000)), ((mkRat (37281) 40000), 1), ((mkRat (641377) 1000000), (mkRat (4267) 5000)), ((mkRat (566961) 1000000), (mkRat (361873) 500000)), ((mkRat (22263) 25000), 1), ((mkRat (366211) 1000000), (mkRat (138109) 250000)), ((mkRat (736097) 1000000), (mkRat (853823) 1000000))]
theorem bittt_node_rpmppmpppmppStage1Cut9_checked : fastRefineBox (bittt_node_rpmppmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage1CutBox8 bittt_node_rpmppmpppmppStage1CutData9 = some bittt_node_rpmppmpppmppStage1CutBox9 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage1CutData10 : List Cut := (bittt_node_rpmppmpppmppStage1.coordinate.updates.drop 45).take 5
def bittt_node_rpmppmpppmppStage1CutBox10 : Box := [((mkRat (510593) 1000000), (mkRat (791549) 1000000)), ((mkRat (21101) 40000), (mkRat (160121) 200000)), ((mkRat (58081) 500000), (mkRat (310057) 1000000)), ((mkRat (58081) 500000), (mkRat (39249) 200000)), ((mkRat (274451) 1000000), (mkRat (417091) 1000000)), ((mkRat (15321) 125000), (mkRat (94979) 500000)), ((mkRat (113679) 250000), (mkRat (303951) 500000)), ((mkRat (416293) 1000000), (mkRat (108161) 200000)), ((mkRat (37281) 40000), 1), ((mkRat (641377) 1000000), (mkRat (4267) 5000)), ((mkRat (594141) 1000000), (mkRat (361873) 500000)), ((mkRat (22263) 25000), 1), ((mkRat (374449) 1000000), (mkRat (138109) 250000)), ((mkRat (736097) 1000000), (mkRat (169387) 200000))]
theorem bittt_node_rpmppmpppmppStage1Cut10_checked : fastRefineBox (bittt_node_rpmppmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage1CutBox9 bittt_node_rpmppmpppmppStage1CutData10 = some bittt_node_rpmppmpppmppStage1CutBox10 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage1CutData11 : List Cut := (bittt_node_rpmppmpppmppStage1.coordinate.updates.drop 50).take 5
def bittt_node_rpmppmpppmppStage1CutBox11 : Box := [((mkRat (510593) 1000000), (mkRat (791549) 1000000)), ((mkRat (21101) 40000), (mkRat (160121) 200000)), ((mkRat (58081) 500000), (mkRat (310057) 1000000)), ((mkRat (58081) 500000), (mkRat (39249) 200000)), ((mkRat (137511) 500000), (mkRat (417091) 1000000)), ((mkRat (124947) 1000000), (mkRat (94979) 500000)), ((mkRat (119749) 250000), (mkRat (303951) 500000)), ((mkRat (8419) 20000), (mkRat (108161) 200000)), ((mkRat (37281) 40000), 1), ((mkRat (641377) 1000000), (mkRat (4267) 5000)), ((mkRat (594141) 1000000), (mkRat (361873) 500000)), ((mkRat (22263) 25000), 1), ((mkRat (374449) 1000000), (mkRat (138109) 250000)), ((mkRat (92187) 125000), (mkRat (169387) 200000))]
theorem bittt_node_rpmppmpppmppStage1Cut11_checked : fastRefineBox (bittt_node_rpmppmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage1CutBox10 bittt_node_rpmppmpppmppStage1CutData11 = some bittt_node_rpmppmpppmppStage1CutBox11 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage1CutData12 : List Cut := (bittt_node_rpmppmpppmppStage1.coordinate.updates.drop 55).take 5
def bittt_node_rpmppmpppmppStage1CutBox12 : Box := [((mkRat (510593) 1000000), (mkRat (791549) 1000000)), ((mkRat (21101) 40000), (mkRat (160121) 200000)), ((mkRat (58081) 500000), (mkRat (310057) 1000000)), ((mkRat (58081) 500000), (mkRat (1923) 10000)), ((mkRat (279481) 1000000), (mkRat (103923) 250000)), ((mkRat (124947) 1000000), (mkRat (94979) 500000)), ((mkRat (119749) 250000), (mkRat (598081) 1000000)), ((mkRat (8419) 20000), (mkRat (108161) 200000)), ((mkRat (37281) 40000), 1), ((mkRat (641377) 1000000), (mkRat (4267) 5000)), ((mkRat (594141) 1000000), (mkRat (361873) 500000)), ((mkRat (22263) 25000), 1), ((mkRat (374449) 1000000), (mkRat (271157) 500000)), ((mkRat (92187) 125000), (mkRat (169387) 200000))]
theorem bittt_node_rpmppmpppmppStage1Cut12_checked : fastRefineBox (bittt_node_rpmppmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage1CutBox11 bittt_node_rpmppmpppmppStage1CutData12 = some bittt_node_rpmppmpppmppStage1CutBox12 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage1CutData13 : List Cut := (bittt_node_rpmppmpppmppStage1.coordinate.updates.drop 60).take 5
def bittt_node_rpmppmpppmppStage1CutBox13 : Box := [((mkRat (21101) 40000), (mkRat (791549) 1000000)), ((mkRat (21101) 40000), (mkRat (791549) 1000000)), ((mkRat (58081) 500000), (mkRat (310057) 1000000)), ((mkRat (58081) 500000), (mkRat (1923) 10000)), ((mkRat (279481) 1000000), (mkRat (103923) 250000)), ((mkRat (124947) 1000000), (mkRat (187699) 1000000)), ((mkRat (119749) 250000), (mkRat (598081) 1000000)), ((mkRat (8419) 20000), (mkRat (108161) 200000)), ((mkRat (468309) 500000), 1), ((mkRat (641377) 1000000), (mkRat (4267) 5000)), ((mkRat (594141) 1000000), (mkRat (361873) 500000)), ((mkRat (22263) 25000), 1), ((mkRat (374449) 1000000), (mkRat (529921) 1000000)), ((mkRat (92187) 125000), (mkRat (169387) 200000))]
theorem bittt_node_rpmppmpppmppStage1Cut13_checked : fastRefineBox (bittt_node_rpmppmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage1CutBox12 bittt_node_rpmppmpppmppStage1CutData13 = some bittt_node_rpmppmpppmppStage1CutBox13 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage1CutData14 : List Cut := (bittt_node_rpmppmpppmppStage1.coordinate.updates.drop 65).take 5
def bittt_node_rpmppmpppmppStage1CutBox14 : Box := [((mkRat (21101) 40000), (mkRat (791549) 1000000)), ((mkRat (21101) 40000), (mkRat (791549) 1000000)), ((mkRat (117491) 1000000), (mkRat (14733) 50000)), ((mkRat (58081) 500000), (mkRat (1923) 10000)), ((mkRat (279481) 1000000), (mkRat (103923) 250000)), ((mkRat (124947) 1000000), (mkRat (187699) 1000000)), ((mkRat (119749) 250000), (mkRat (598081) 1000000)), ((mkRat (8419) 20000), (mkRat (108161) 200000)), ((mkRat (468309) 500000), 1), ((mkRat (641377) 1000000), (mkRat (405509) 500000)), ((mkRat (594141) 1000000), (mkRat (361873) 500000)), ((mkRat (899209) 1000000), 1), ((mkRat (374449) 1000000), (mkRat (529921) 1000000)), ((mkRat (92187) 125000), (mkRat (169387) 200000))]
theorem bittt_node_rpmppmpppmppStage1Cut14_checked : fastRefineBox (bittt_node_rpmppmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage1CutBox13 bittt_node_rpmppmpppmppStage1CutData14 = some bittt_node_rpmppmpppmppStage1CutBox14 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage1CutData15 : List Cut := (bittt_node_rpmppmpppmppStage1.coordinate.updates.drop 70).take 5
def bittt_node_rpmppmpppmppStage1CutBox15 : Box := [((mkRat (21101) 40000), (mkRat (787933) 1000000)), ((mkRat (21101) 40000), (mkRat (791549) 1000000)), ((mkRat (117491) 1000000), (mkRat (285013) 1000000)), ((mkRat (117491) 1000000), (mkRat (1923) 10000)), ((mkRat (279481) 1000000), (mkRat (103923) 250000)), ((mkRat (124947) 1000000), (mkRat (187699) 1000000)), ((mkRat (119749) 250000), (mkRat (598081) 1000000)), ((mkRat (8419) 20000), (mkRat (108161) 200000)), ((mkRat (468309) 500000), 1), ((mkRat (80437) 125000), (mkRat (405509) 500000)), ((mkRat (594141) 1000000), (mkRat (11206) 15625)), ((mkRat (899209) 1000000), 1), ((mkRat (374449) 1000000), (mkRat (529921) 1000000)), ((mkRat (92187) 125000), (mkRat (169387) 200000))]
theorem bittt_node_rpmppmpppmppStage1Cut15_checked : fastRefineBox (bittt_node_rpmppmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage1CutBox14 bittt_node_rpmppmpppmppStage1CutData15 = some bittt_node_rpmppmpppmppStage1CutBox15 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage1CutData16 : List Cut := (bittt_node_rpmppmpppmppStage1.coordinate.updates.drop 75).take 5
def bittt_node_rpmppmpppmppStage1CutBox16 : Box := [((mkRat (21101) 40000), (mkRat (787933) 1000000)), ((mkRat (539247) 1000000), (mkRat (791549) 1000000)), ((mkRat (117491) 1000000), (mkRat (285013) 1000000)), ((mkRat (117491) 1000000), (mkRat (1923) 10000)), ((mkRat (279481) 1000000), (mkRat (103923) 250000)), ((mkRat (124947) 1000000), (mkRat (187699) 1000000)), ((mkRat (119749) 250000), (mkRat (598081) 1000000)), ((mkRat (8419) 20000), (mkRat (267381) 500000)), ((mkRat (468309) 500000), 1), ((mkRat (80437) 125000), (mkRat (405509) 500000)), ((mkRat (299657) 500000), (mkRat (11206) 15625)), ((mkRat (911447) 1000000), 1), ((mkRat (374449) 1000000), (mkRat (529921) 1000000)), ((mkRat (92187) 125000), (mkRat (844921) 1000000))]
theorem bittt_node_rpmppmpppmppStage1Cut16_checked : fastRefineBox (bittt_node_rpmppmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage1CutBox15 bittt_node_rpmppmpppmppStage1CutData16 = some bittt_node_rpmppmpppmppStage1CutBox16 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage1CutData17 : List Cut := (bittt_node_rpmppmpppmppStage1.coordinate.updates.drop 80).take 5
def bittt_node_rpmppmpppmppStage1CutBox17 : Box := [((mkRat (21101) 40000), (mkRat (787933) 1000000)), ((mkRat (539247) 1000000), (mkRat (791549) 1000000)), ((mkRat (117491) 1000000), (mkRat (285013) 1000000)), ((mkRat (117491) 1000000), (mkRat (1923) 10000)), ((mkRat (142913) 500000), (mkRat (103923) 250000)), ((mkRat (126581) 1000000), (mkRat (187699) 1000000)), ((mkRat (490333) 1000000), (mkRat (598081) 1000000)), ((mkRat (8419) 20000), (mkRat (267381) 500000)), ((mkRat (468309) 500000), 1), ((mkRat (80437) 125000), (mkRat (405509) 500000)), ((mkRat (299657) 500000), (mkRat (11206) 15625)), ((mkRat (911447) 1000000), 1), ((mkRat (377951) 1000000), (mkRat (529921) 1000000)), ((mkRat (92187) 125000), (mkRat (841421) 1000000))]
theorem bittt_node_rpmppmpppmppStage1Cut17_checked : fastRefineBox (bittt_node_rpmppmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage1CutBox16 bittt_node_rpmppmpppmppStage1CutData17 = some bittt_node_rpmppmpppmppStage1CutBox17 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage1CutData18 : List Cut := (bittt_node_rpmppmpppmppStage1.coordinate.updates.drop 85).take 5
def bittt_node_rpmppmpppmppStage1CutBox18 : Box := [((mkRat (21101) 40000), (mkRat (787933) 1000000)), ((mkRat (539247) 1000000), (mkRat (791549) 1000000)), ((mkRat (117491) 1000000), (mkRat (285013) 1000000)), ((mkRat (117491) 1000000), (mkRat (183221) 1000000)), ((mkRat (142913) 500000), (mkRat (414649) 1000000)), ((mkRat (126581) 1000000), (mkRat (187699) 1000000)), ((mkRat (490333) 1000000), (mkRat (118957) 200000)), ((mkRat (211459) 500000), (mkRat (267381) 500000)), ((mkRat (468309) 500000), 1), ((mkRat (80437) 125000), (mkRat (405509) 500000)), ((mkRat (299657) 500000), (mkRat (11206) 15625)), ((mkRat (911447) 1000000), 1), ((mkRat (377951) 1000000), (mkRat (529921) 1000000)), ((mkRat (147681) 200000), (mkRat (841421) 1000000))]
theorem bittt_node_rpmppmpppmppStage1Cut18_checked : fastRefineBox (bittt_node_rpmppmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage1CutBox17 bittt_node_rpmppmpppmppStage1CutData18 = some bittt_node_rpmppmpppmppStage1CutBox18 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage1CutData19 : List Cut := (bittt_node_rpmppmpppmppStage1.coordinate.updates.drop 90).take 5
def bittt_node_rpmppmpppmppStage1CutBox19 : Box := [((mkRat (21101) 40000), (mkRat (787933) 1000000)), ((mkRat (539247) 1000000), (mkRat (791549) 1000000)), ((mkRat (117491) 1000000), (mkRat (285013) 1000000)), ((mkRat (117491) 1000000), (mkRat (183221) 1000000)), ((mkRat (142913) 500000), (mkRat (414649) 1000000)), ((mkRat (126581) 1000000), (mkRat (177559) 1000000)), ((mkRat (490333) 1000000), (mkRat (118957) 200000)), ((mkRat (211459) 500000), (mkRat (527031) 1000000)), ((mkRat (237123) 250000), 1), ((mkRat (80437) 125000), (mkRat (405509) 500000)), ((mkRat (299657) 500000), (mkRat (11206) 15625)), ((mkRat (911447) 1000000), 1), ((mkRat (381101) 1000000), (mkRat (261197) 500000)), ((mkRat (147681) 200000), (mkRat (841421) 1000000))]
theorem bittt_node_rpmppmpppmppStage1Cut19_checked : fastRefineBox (bittt_node_rpmppmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage1CutBox18 bittt_node_rpmppmpppmppStage1CutData19 = some bittt_node_rpmppmpppmppStage1CutBox19 := by
  decide +kernel

def bittt_node_rpmppmpppmppStage1CutData20 : List Cut := (bittt_node_rpmppmpppmppStage1.coordinate.updates.drop 95).take 2
def bittt_node_rpmppmpppmppStage1CutBox20 : Box := [((mkRat (539247) 1000000), (mkRat (787933) 1000000)), ((mkRat (539247) 1000000), (mkRat (787933) 1000000)), ((mkRat (117491) 1000000), (mkRat (285013) 1000000)), ((mkRat (117491) 1000000), (mkRat (183221) 1000000)), ((mkRat (142913) 500000), (mkRat (414649) 1000000)), ((mkRat (126581) 1000000), (mkRat (177559) 1000000)), ((mkRat (490333) 1000000), (mkRat (118957) 200000)), ((mkRat (211459) 500000), (mkRat (527031) 1000000)), ((mkRat (237123) 250000), 1), ((mkRat (80437) 125000), (mkRat (405509) 500000)), ((mkRat (299657) 500000), (mkRat (11206) 15625)), ((mkRat (911447) 1000000), 1), ((mkRat (381101) 1000000), (mkRat (261197) 500000)), ((mkRat (147681) 200000), (mkRat (841421) 1000000))]
theorem bittt_node_rpmppmpppmppStage1Cut20_checked : fastRefineBox (bittt_node_rpmppmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage1CutBox19 bittt_node_rpmppmpppmppStage1CutData20 = some bittt_node_rpmppmpppmppStage1CutBox20 := by
  decide +kernel

theorem bittt_node_rpmppmpppmppStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmppmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1.coordinate.updates = some bittt_node_rpmppmpppmppStage1.coordinate.final := by
  let chunks := bittt_node_rpmppmpppmppStage1CutData1 ++ (bittt_node_rpmppmpppmppStage1CutData2 ++ (bittt_node_rpmppmpppmppStage1CutData3 ++ (bittt_node_rpmppmpppmppStage1CutData4 ++ (bittt_node_rpmppmpppmppStage1CutData5 ++ (bittt_node_rpmppmpppmppStage1CutData6 ++ (bittt_node_rpmppmpppmppStage1CutData7 ++ (bittt_node_rpmppmpppmppStage1CutData8 ++ (bittt_node_rpmppmpppmppStage1CutData9 ++ (bittt_node_rpmppmpppmppStage1CutData10 ++ (bittt_node_rpmppmpppmppStage1CutData11 ++ (bittt_node_rpmppmpppmppStage1CutData12 ++ (bittt_node_rpmppmpppmppStage1CutData13 ++ (bittt_node_rpmppmpppmppStage1CutData14 ++ (bittt_node_rpmppmpppmppStage1CutData15 ++ (bittt_node_rpmppmpppmppStage1CutData16 ++ (bittt_node_rpmppmpppmppStage1CutData17 ++ (bittt_node_rpmppmpppmppStage1CutData18 ++ (bittt_node_rpmppmpppmppStage1CutData19 ++ (bittt_node_rpmppmpppmppStage1CutData20)))))))))))))))))))
  have hUpdates : chunks = bittt_node_rpmppmpppmppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmppmpppmppStage1CutBox20 = bittt_node_rpmppmpppmppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmppmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage1Input updates = some bittt_node_rpmppmpppmppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmppmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmppmpppmppStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmppmpppmppStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmppmpppmppStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmppmpppmppStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmppmpppmppStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmppmpppmppStage1Cut6_checked (fastRefineBox_compose bittt_node_rpmppmpppmppStage1Cut7_checked (fastRefineBox_compose bittt_node_rpmppmpppmppStage1Cut8_checked (fastRefineBox_compose bittt_node_rpmppmpppmppStage1Cut9_checked (fastRefineBox_compose bittt_node_rpmppmpppmppStage1Cut10_checked (fastRefineBox_compose bittt_node_rpmppmpppmppStage1Cut11_checked (fastRefineBox_compose bittt_node_rpmppmpppmppStage1Cut12_checked (fastRefineBox_compose bittt_node_rpmppmpppmppStage1Cut13_checked (fastRefineBox_compose bittt_node_rpmppmpppmppStage1Cut14_checked (fastRefineBox_compose bittt_node_rpmppmpppmppStage1Cut15_checked (fastRefineBox_compose bittt_node_rpmppmpppmppStage1Cut16_checked (fastRefineBox_compose bittt_node_rpmppmpppmppStage1Cut17_checked (fastRefineBox_compose bittt_node_rpmppmpppmppStage1Cut18_checked (fastRefineBox_compose bittt_node_rpmppmpppmppStage1Cut19_checked (bittt_node_rpmppmpppmppStage1Cut20_checked)))))))))))))))))))))

theorem bittt_node_rpmppmpppmppStage1Coordinate_checked :
    bittt_node_rpmppmpppmppStage1.coordinate.check .bittt bittt_node_rpmppmpppmppStage1Input bittt_node_rpmppmpppmppStage1Facts6 bittt_node_rpmppmpppmppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmppmpppmppStage1Factors_checked bittt_node_rpmppmpppmppStage1Cuts_checked

theorem bittt_node_rpmppmpppmppStage1_checked : bittt_node_rpmppmpppmppStage1.check .bittt bittt_node_rpmppmpppmppStage1Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmppmpppmppStage1Signs_checked bittt_node_rpmppmpppmppStage1Area_checked (bittt_node_rpmppmpppmppStage1Records_eq ▸ bittt_node_rpmppmpppmppStage1Coordinate_checked)

def bittt_node_rpmppmpppmppEndInput : Box := [((mkRat (539247) 1000000), (mkRat (787933) 1000000)), ((mkRat (539247) 1000000), (mkRat (787933) 1000000)), ((mkRat (117491) 1000000), (mkRat (285013) 1000000)), ((mkRat (117491) 1000000), (mkRat (183221) 1000000)), ((mkRat (142913) 500000), (mkRat (414649) 1000000)), ((mkRat (126581) 1000000), (mkRat (177559) 1000000)), ((mkRat (490333) 1000000), (mkRat (118957) 200000)), ((mkRat (211459) 500000), (mkRat (527031) 1000000)), ((mkRat (237123) 250000), 1), ((mkRat (80437) 125000), (mkRat (405509) 500000)), ((mkRat (299657) 500000), (mkRat (11206) 15625)), ((mkRat (911447) 1000000), 1), ((mkRat (381101) 1000000), (mkRat (261197) 500000)), ((mkRat (147681) 200000), (mkRat (841421) 1000000))]

def bittt_node_rpmppmpppmppEndFacts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))

def bittt_node_rpmppmpppmppEndSignData1 : List SignStep := (bittt_node_rpmppmpppmppEnd.signs.drop 0).take 8
def bittt_node_rpmppmpppmppEndFacts1 : List SFact := bittt_node_rpmppmpppmppEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmppEndFacts0
theorem bittt_node_rpmppmpppmppEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmppmpppmppEndInput bittt_node_rpmppmpppmppEndFacts0 bittt_node_rpmppmpppmppEndSignData1 = some bittt_node_rpmppmpppmppEndFacts1 := by
  decide +kernel

def bittt_node_rpmppmpppmppEndSignData2 : List SignStep := (bittt_node_rpmppmpppmppEnd.signs.drop 8).take 8
def bittt_node_rpmppmpppmppEndFacts2 : List SFact := bittt_node_rpmppmpppmppEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmppEndFacts1
theorem bittt_node_rpmppmpppmppEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmppmpppmppEndInput bittt_node_rpmppmpppmppEndFacts1 bittt_node_rpmppmpppmppEndSignData2 = some bittt_node_rpmppmpppmppEndFacts2 := by
  decide +kernel

def bittt_node_rpmppmpppmppEndSignData3 : List SignStep := (bittt_node_rpmppmpppmppEnd.signs.drop 16).take 8
def bittt_node_rpmppmpppmppEndFacts3 : List SFact := bittt_node_rpmppmpppmppEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmppEndFacts2
theorem bittt_node_rpmppmpppmppEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmppmpppmppEndInput bittt_node_rpmppmpppmppEndFacts2 bittt_node_rpmppmpppmppEndSignData3 = some bittt_node_rpmppmpppmppEndFacts3 := by
  decide +kernel

def bittt_node_rpmppmpppmppEndSignData4 : List SignStep := (bittt_node_rpmppmpppmppEnd.signs.drop 24).take 8
def bittt_node_rpmppmpppmppEndFacts4 : List SFact := bittt_node_rpmppmpppmppEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmppEndFacts3
theorem bittt_node_rpmppmpppmppEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmppmpppmppEndInput bittt_node_rpmppmpppmppEndFacts3 bittt_node_rpmppmpppmppEndSignData4 = some bittt_node_rpmppmpppmppEndFacts4 := by
  decide +kernel

def bittt_node_rpmppmpppmppEndSignData5 : List SignStep := (bittt_node_rpmppmpppmppEnd.signs.drop 32).take 8
def bittt_node_rpmppmpppmppEndFacts5 : List SFact := bittt_node_rpmppmpppmppEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmppEndFacts4
theorem bittt_node_rpmppmpppmppEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmppmpppmppEndInput bittt_node_rpmppmpppmppEndFacts4 bittt_node_rpmppmpppmppEndSignData5 = some bittt_node_rpmppmpppmppEndFacts5 := by
  decide +kernel

def bittt_node_rpmppmpppmppEndSignData6 : List SignStep := (bittt_node_rpmppmpppmppEnd.signs.drop 40).take 7
def bittt_node_rpmppmpppmppEndFacts6 : List SFact := bittt_node_rpmppmpppmppEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmppEndFacts5
theorem bittt_node_rpmppmpppmppEndSigns6_checked :
    replaySigns .bittt bittt_node_rpmppmpppmppEndInput bittt_node_rpmppmpppmppEndFacts5 bittt_node_rpmppmpppmppEndSignData6 = some bittt_node_rpmppmpppmppEndFacts6 := by
  decide +kernel

theorem bittt_node_rpmppmpppmppEndSigns_checked :
    replaySigns .bittt bittt_node_rpmppmpppmppEndInput bittt_node_rpmppmpppmppEndFacts0 bittt_node_rpmppmpppmppEnd.signs = some bittt_node_rpmppmpppmppEndFacts6 := by
  let chunks := bittt_node_rpmppmpppmppEndSignData1 ++ (bittt_node_rpmppmpppmppEndSignData2 ++ (bittt_node_rpmppmpppmppEndSignData3 ++ (bittt_node_rpmppmpppmppEndSignData4 ++ (bittt_node_rpmppmpppmppEndSignData5 ++ (bittt_node_rpmppmpppmppEndSignData6)))))
  have hSteps : chunks = bittt_node_rpmppmpppmppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmppmpppmppEndInput bittt_node_rpmppmpppmppEndFacts0 steps = some bittt_node_rpmppmpppmppEndFacts6)
    hSteps (replaySigns_compose bittt_node_rpmppmpppmppEndSigns1_checked (replaySigns_compose bittt_node_rpmppmpppmppEndSigns2_checked (replaySigns_compose bittt_node_rpmppmpppmppEndSigns3_checked (replaySigns_compose bittt_node_rpmppmpppmppEndSigns4_checked (replaySigns_compose bittt_node_rpmppmpppmppEndSigns5_checked (bittt_node_rpmppmpppmppEndSigns6_checked))))))

theorem bittt_node_rpmppmpppmppEnd_checked : bittt_node_rpmppmpppmppEnd.check .bittt bittt_node_rpmppmpppmppEndInput (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rpmppmpppmppEndSigns_checked
  decide +kernel

def bittt_node_rpmppmpppmpp : Branch :=
  .refine bittt_node_rpmppmpppmppStage0 (.refine bittt_node_rpmppmpppmppStage1 (.geometry bittt_node_rpmppmpppmppEnd))

theorem bittt_node_rpmppmpppmpp_checked : bittt_node_rpmppmpppmpp.check .bittt [((mkRat (229577) 500000), (mkRat (911899) 1000000)), ((mkRat (229577) 500000), (mkRat (892941) 1000000)), ((mkRat (104143) 1000000), (mkRat (79291) 200000)), ((mkRat (50983) 500000), (mkRat (105513) 500000)), ((mkRat (116077) 500000), (mkRat (63733) 125000)), ((mkRat (117177) 1000000), (mkRat (104939) 500000)), ((mkRat (412427) 1000000), (mkRat (41383) 62500)), ((mkRat (368813) 1000000), (mkRat (121467) 200000)), ((mkRat (452851) 500000), 1), ((mkRat (574921) 1000000), (mkRat (880503) 1000000)), ((mkRat (543869) 1000000), (mkRat (440111) 500000)), ((mkRat (78531) 100000), 1), ((mkRat (341497) 1000000), (mkRat (123539) 200000)), ((mkRat (182391) 250000), (mkRat (108071) 125000))] (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) = true := by
  change bittt_node_rpmppmpppmppStage0.check .bittt bittt_node_rpmppmpppmppStage0Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) && (bittt_node_rpmppmpppmppStage1.check .bittt bittt_node_rpmppmpppmppStage1Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) && (bittt_node_rpmppmpppmppEnd.check .bittt bittt_node_rpmppmpppmppEndInput (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true
  rw [bittt_node_rpmppmpppmppStage0_checked, bittt_node_rpmppmpppmppStage1_checked, bittt_node_rpmppmpppmppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
