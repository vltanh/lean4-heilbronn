module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmppmpppmpm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmppmpppmpmEnd : AreaLeaf :=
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
    .support ⟨(1, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true],
    ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (91633768717) 100000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 7) true [5], ((mkRat (279) 1000))),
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
    (.floor (1, 3, 4) true, ((mkRat (17582345363) 125000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (172069070781) 500000000000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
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
    (.cost (5, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (911899) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (494690477431) 500000000000))),
    (.cap (0, 3, 6) true .box, ((mkRat (564383614939) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (393090238307) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (943359850733) 1000000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (829003477929) 1000000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (248957965009) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (470688802657) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (40007354027) 50000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (67913034647) 125000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (687318290651) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (8714970953) 12500000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (7451561507) 12500000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (68631902757) 100000000000))),
    (.cap (3, 5, 9) false .box, ((mkRat (28945316559) 50000000000))),
    (.cap (3, 7, 8) true .box, ((mkRat (8853046579) 25000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (388623997273) 500000000000))),
    (.cap (4, 6, 8) true .box, ((mkRat (30701566867) 62500000000))),
    (.cap (5, 7, 8) true .box, ((mkRat (267593219149) 500000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [42, 3, 8], ⟨areaIndex (3, 4, 5), false, ((mkRat (708517) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [48, 28, 13], ⟨areaIndex (0, 4, 6), false, ((mkRat (284689) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [5, 1, 10, 0, 42], ⟨areaIndex (0, 1, 7), true, ((mkRat (531193) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [2, 11, 3, 9, 43], ⟨areaIndex (0, 4, 5), true, ((mkRat (49459) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 8⟩), [6, 11, 3, 14, 43], ⟨areaIndex (0, 5, 8), true, ((mkRat (129683) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [7, 11, 3, 15, 43], ⟨areaIndex (0, 5, 9), true, ((mkRat (129683) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [18, 4, 19, 2, 41], ⟨areaIndex (3, 4, 6), true, ((mkRat (136487) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 9⟩), [24, 4, 66, 7, 42], ⟨areaIndex (3, 6, 9), true, ((mkRat (30491) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [24, 1, 21, 2, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (172773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [24, 10, 32, 2, 50], ⟨areaIndex (3, 4, 7), true, ((mkRat (280081) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [24, 10, 32, 2, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (109129) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [24, 26, 22, 32, 52], ⟨areaIndex (4, 5, 9), true, ((mkRat (69239) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [22, 12, 26, 3, 47], ⟨areaIndex (3, 5, 7), true, ((mkRat (193901) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 8⟩), [26, 35, 27, 34, 59], ⟨areaIndex (4, 5, 6), true, ((mkRat (169079) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [66, 11, 73, 4, 61], ⟨areaIndex (3, 5, 6), true, ((mkRat (105143) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 5, 6⟩), [26, 13, 28, 12, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (24031) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [24, 16, 32, 7, 50], ⟨areaIndex (3, 7, 9), true, ((mkRat (166553) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [35, 10, 29, 12, 27, 13, 51], ⟨areaIndex (4, 5, 6), true, ((mkRat (172909) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [11, 23, 35, 2, 64, 66, 60], ⟨areaIndex (0, 6, 8), true, ((mkRat (181881) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 9), [11, 24, 36, 2, 65, 66, 60], ⟨areaIndex (0, 6, 9), true, ((mkRat (157467) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 7 8), [75, 23, 37, 66, 35, 69, 60], ⟨areaIndex (6, 7, 8), true, ((mkRat (128361) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 7 9), [75, 24, 38, 66, 36, 69, 60], ⟨areaIndex (6, 7, 9), true, ((mkRat (51563) 500000))⟩⟩,
    ⟨.relation (.six 4 5 0 1 3 6), [0, 77, 19, 63, 4, 20, 60], ⟨areaIndex (0, 1, 6), true, ((mkRat (46391) 200000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [6, 32, 17, 69, 7, 31, 48], ⟨areaIndex (3, 8, 9), true, ((mkRat (20599) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 8 9), [83, 11, 17, 74, 7, 35, 45], ⟨areaIndex (5, 6, 9), true, ((mkRat (23757) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 5 7), [63, 40, 26, 17, 12, 33, 48], ⟨areaIndex (5, 8, 9), true, ((mkRat (97293) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [74, 3, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (291143) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [72, 3, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (379901) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [67, 46, 79], ⟨areaIndex (0, 3, 6), false, ((mkRat (549573) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [33, 70, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (202129) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [13, 79, 81], ⟨areaIndex (0, 7, 9), true, ((mkRat (353593) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [66, 74, 77], ⟨areaIndex (3, 4, 5), true, ((mkRat (414539) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 76, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (352553) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 83, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (43849) 125000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [74, 67, 84], ⟨areaIndex (3, 5, 9), true, ((mkRat (64427) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [33, 71, 85], ⟨areaIndex (4, 5, 8), true, ((mkRat (328771) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [32, 30, 81], ⟨areaIndex (4, 6, 7), true, ((mkRat (144563) 500000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [75, 35, 80], ⟨areaIndex (5, 7, 8), true, ((mkRat (63497) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, false⟩, [41, 19, 86, 82, 1, 42], ⟨areaIndex (0, 4, 6), false, ((mkRat (271453) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [41, 19, 86, 82, 2, 68], ⟨areaIndex (3, 4, 6), true, ((mkRat (74307) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [41, 19, 86, 82, 70, 21, 24], ⟨areaIndex (4, 6, 9), true, ((mkRat (52887) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [42, 91, 63, 3, 42], ⟨areaIndex (0, 4, 5), false, ((mkRat (240921) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [42, 99, 9, 86, 6, 93], ⟨areaIndex (3, 6, 8), true, ((mkRat (207471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [42, 99, 9, 86, 7, 24], ⟨areaIndex (3, 6, 9), true, ((mkRat (32903) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 1, true⟩, [88, 74, 11, 3, 0, 82], ⟨areaIndex (0, 1, 5), true, ((mkRat (39173) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [88, 74, 11, 3, 2, 9], ⟨areaIndex (0, 4, 5), true, ((mkRat (6349) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 9, true⟩, [88, 74, 11, 3, 7, 79], ⟨areaIndex (0, 5, 9), true, ((mkRat (144087) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [88, 74, 11, 3, 98, 99], ⟨areaIndex (4, 5, 6), false, ((mkRat (167007) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [88, 74, 11, 3, 17, 83, 39], ⟨areaIndex (5, 8, 9), true, ((mkRat (26287) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [45, 102, 78, 86, 2, 89], ⟨areaIndex (0, 4, 6), true, ((mkRat (150717) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [46, 94, 106, 3, 1, 68, 21], ⟨areaIndex (1, 4, 5), true, ((mkRat (21373) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [48, 96, 13, 109, 12, 26], ⟨areaIndex (5, 6, 7), true, ((mkRat (24281) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [48, 32, 90, 70, 48], ⟨areaIndex (0, 4, 9), false, ((mkRat (98957) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [48, 32, 90, 70, 87, 92], ⟨areaIndex (3, 7, 9), true, ((mkRat (84977) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 5, 6, false⟩, [49, 33, 17, 70, 11, 77, 35], ⟨areaIndex (5, 6, 9), true, ((mkRat (102287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [52, 32, 113, 24, 0, 1, 62], ⟨areaIndex (0, 1, 9), true, ((mkRat (231619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [54, 35, 102, 74, 7, 106, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (94941) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 1, true⟩, [55, 114, 103, 74, 0, 104, 115], ⟨areaIndex (0, 1, 6), true, ((mkRat (265237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [55, 114, 103, 74, 2, 105, 70], ⟨areaIndex (0, 4, 6), true, ((mkRat (165959) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 1, 4, true⟩, [55, 114, 103, 74, 68, 110, 21], ⟨areaIndex (1, 4, 6), true, ((mkRat (110247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 7, 8, false⟩, [55, 114, 103, 74, 25, 97, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (28807) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 4, 7, false⟩, [57, 111, 96, 77, 57], ⟨areaIndex (4, 6, 7), false, ((mkRat (101443) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [121, 81, 32, 100, 77, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (176429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 7, true⟩, [59, 120, 35, 111, 53, 56], ⟨areaIndex (3, 6, 7), false, ((mkRat (224309) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [59, 120, 35, 111, 26, 95], ⟨areaIndex (4, 5, 6), true, ((mkRat (180261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [59, 120, 35, 111, 57, 31], ⟨areaIndex (4, 6, 7), false, ((mkRat (96851) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [42, 3, 105], ⟨areaIndex (3, 4, 5), false, ((mkRat (693213) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [46, 103, 116], ⟨areaIndex (0, 3, 6), false, ((mkRat (50751) 100000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [13, 78, 120], ⟨areaIndex (0, 7, 8), true, ((mkRat (104729) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [13, 116, 81], ⟨areaIndex (0, 7, 9), true, ((mkRat (48251) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [99, 74, 124], ⟨areaIndex (3, 4, 5), true, ((mkRat (217009) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [24, 113, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (177977) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 6), [74, 102, 35], ⟨areaIndex (3, 5, 8), true, ((mkRat (202807) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [33, 122, 108], ⟨areaIndex (4, 5, 8), true, ((mkRat (374577) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [32, 100, 81], ⟨areaIndex (4, 6, 7), true, ((mkRat (3019) 10000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [33, 100, 39], ⟨areaIndex (4, 6, 8), true, ((mkRat (145887) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [2, 11, 3, 118, 127], ⟨areaIndex (0, 4, 5), true, ((mkRat (228739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [24, 1, 21, 2, 112], ⟨areaIndex (1, 3, 4), true, ((mkRat (37943) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 6, 7, 9⟩), [32, 118, 100, 10, 125], ⟨areaIndex (0, 4, 9), true, ((mkRat (220987) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [32, 124, 26, 100, 125], ⟨areaIndex (4, 5, 9), true, ((mkRat (93103) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [130, 12, 26, 3, 101], ⟨areaIndex (3, 5, 7), true, ((mkRat (217717) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [133, 11, 136, 35, 107], ⟨areaIndex (0, 5, 8), true, ((mkRat (83991) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 8⟩), [26, 35, 133, 111, 59], ⟨areaIndex (4, 5, 6), true, ((mkRat (94287) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [24, 129, 32, 7, 112], ⟨areaIndex (3, 7, 9), true, ((mkRat (101499) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [99, 128, 135, 87, 93, 13, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (27317) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [35, 87, 144, 12, 132, 13, 51], ⟨areaIndex (3, 5, 6), true, ((mkRat (8491) 62500))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [131, 117, 10, 19, 87, 119, 42], ⟨areaIndex (1, 6, 7), true, ((mkRat (102713) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [11, 93, 35, 2, 141, 99, 126], ⟨areaIndex (0, 6, 8), true, ((mkRat (25751) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [13, 93, 128, 99, 147, 131, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (34003) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [13, 24, 129, 99, 116, 131, 42], ⟨areaIndex (6, 7, 9), true, ((mkRat (67519) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [6, 32, 17, 131, 7, 31, 48], ⟨areaIndex (3, 8, 9), true, ((mkRat (172287) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 142, 137, 11, 1, 145, 42], ⟨areaIndex (1, 5, 6), true, ((mkRat (81439) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [146, 117, 13], ⟨areaIndex (0, 1, 7), true, ((mkRat (563663) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [42, 3, 136], ⟨areaIndex (3, 4, 5), false, ((mkRat (333821) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [145, 3, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (5029) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [140, 3, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (403717) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [144, 154, 147], ⟨areaIndex (0, 3, 8), true, ((mkRat (933) 1250))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [45, 154, 147], ⟨areaIndex (3, 6, 8), false, ((mkRat (51937) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [134, 118, 13], ⟨areaIndex (0, 4, 7), true, ((mkRat (363409) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [33, 138, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (406987) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [13, 147, 148], ⟨areaIndex (0, 7, 8), true, ((mkRat (469023) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [13, 116, 149], ⟨areaIndex (0, 7, 9), true, ((mkRat (1306) 3125))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [99, 145, 142], ⟨areaIndex (3, 4, 5), true, ((mkRat (118261) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 143, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (194499) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 150, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (358287) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [33, 139, 108], ⟨areaIndex (4, 5, 8), true, ((mkRat (192177) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [32, 100, 149], ⟨areaIndex (4, 6, 7), true, ((mkRat (83453) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, false⟩, [41, 19, 154, 117, 1, 42], ⟨areaIndex (0, 4, 6), false, ((mkRat (126613) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [41, 19, 154, 117, 2, 137], ⟨areaIndex (3, 4, 6), true, ((mkRat (40103) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [42, 162, 136, 3, 42], ⟨areaIndex (0, 4, 5), false, ((mkRat (423337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 3, false⟩, [42, 162, 136, 3, 41, 137], ⟨areaIndex (1, 3, 5), false, ((mkRat (149381) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 3, true⟩, [42, 168, 118, 154, 42], ⟨areaIndex (0, 3, 6), false, ((mkRat (497051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [42, 168, 118, 154, 156, 164], ⟨areaIndex (3, 6, 8), true, ((mkRat (237571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [42, 168, 118, 154, 7, 24], ⟨areaIndex (3, 6, 9), true, ((mkRat (71387) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 1, true⟩, [171, 145, 11, 3, 0, 117], ⟨areaIndex (0, 1, 5), true, ((mkRat (44869) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [171, 145, 11, 3, 2, 118], ⟨areaIndex (0, 4, 5), true, ((mkRat (233553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 9, true⟩, [171, 145, 11, 3, 7, 116], ⟨areaIndex (0, 5, 9), true, ((mkRat (165377) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 3, 7, true⟩, [171, 145, 11, 3, 44, 123], ⟨areaIndex (3, 5, 7), false, ((mkRat (23037) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 3, 8, true⟩, [171, 145, 11, 3, 45, 157], ⟨areaIndex (3, 5, 8), false, ((mkRat (668089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [171, 145, 11, 3, 167, 168], ⟨areaIndex (4, 5, 6), false, ((mkRat (286921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 8, 9, false⟩, [171, 145, 11, 3, 17, 150, 39], ⟨areaIndex (5, 8, 9), true, ((mkRat (53917) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [45, 172, 147, 154, 2, 159], ⟨areaIndex (0, 4, 6), true, ((mkRat (338963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [48, 166, 13, 181, 12, 26], ⟨areaIndex (5, 6, 7), true, ((mkRat (50769) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 7, 8, false⟩, [48, 166, 13, 181, 160, 31], ⟨areaIndex (6, 7, 8), true, ((mkRat (87751) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [48, 32, 161, 138, 48], ⟨areaIndex (0, 4, 9), false, ((mkRat (215229) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [48, 32, 161, 138, 155, 163], ⟨areaIndex (3, 7, 9), true, ((mkRat (212577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 5, 6, false⟩, [49, 33, 17, 138, 11, 142, 35], ⟨areaIndex (5, 6, 9), true, ((mkRat (26027) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [170, 145, 151, 19, 21, 24, 139], ⟨areaIndex (4, 6, 9), true, ((mkRat (53753) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [52, 32, 185, 24, 0, 1, 152], ⟨areaIndex (0, 1, 9), true, ((mkRat (4719) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 5, false⟩, [52, 32, 185, 24, 153, 177], ⟨areaIndex (3, 5, 9), false, ((mkRat (566351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [178, 35, 172, 145, 2, 175, 159], ⟨areaIndex (0, 4, 6), true, ((mkRat (181933) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 9, true⟩, [178, 35, 172, 145, 7, 176, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (101199) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 1, true⟩, [189, 186, 173, 145, 0, 174, 188], ⟨areaIndex (0, 1, 6), true, ((mkRat (287603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 4, true⟩, [125, 149, 32, 187, 190, 158], ⟨areaIndex (0, 4, 9), true, ((mkRat (46247) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 6, true⟩, [125, 149, 32, 187, 167, 13], ⟨areaIndex (0, 6, 9), false, ((mkRat (27611) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [125, 149, 32, 187, 142, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (38057) 200000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 7, true⟩, [59, 183, 35, 182, 177, 56], ⟨areaIndex (3, 6, 7), false, ((mkRat (86753) 200000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [59, 183, 35, 182, 26, 165], ⟨areaIndex (4, 5, 6), true, ((mkRat (96759) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [59, 183, 35, 182, 57, 31], ⟨areaIndex (4, 6, 7), false, ((mkRat (238539) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [19, 154, 192], ⟨areaIndex (0, 1, 3), true, ((mkRat (702459) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [42, 3, 175], ⟨areaIndex (3, 4, 5), false, ((mkRat (165707) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [42, 168, 190], ⟨areaIndex (0, 3, 6), false, ((mkRat (465103) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [172, 154, 147], ⟨areaIndex (0, 3, 8), true, ((mkRat (153087) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [166, 190, 13], ⟨areaIndex (0, 4, 7), true, ((mkRat (395339) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [33, 193, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (83447) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [13, 191, 149], ⟨areaIndex (0, 7, 9), true, ((mkRat (107609) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [168, 145, 197], ⟨areaIndex (3, 4, 5), true, ((mkRat (244893) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [24, 185, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (398577) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 6), [145, 172, 35], ⟨areaIndex (3, 5, 8), true, ((mkRat (466427) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [33, 195, 180], ⟨areaIndex (4, 5, 8), true, ((mkRat (391119) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [32, 187, 149], ⟨areaIndex (4, 6, 7), true, ((mkRat (41943) 125000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [33, 187, 39], ⟨areaIndex (4, 6, 8), true, ((mkRat (146753) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [2, 11, 3, 190, 201], ⟨areaIndex (0, 4, 5), true, ((mkRat (15999) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [24, 1, 21, 2, 184], ⟨areaIndex (1, 3, 4), true, ((mkRat (109033) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 6, 7, 9⟩), [32, 190, 187, 203, 198], ⟨areaIndex (0, 4, 9), true, ((mkRat (15569) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [32, 197, 26, 187, 198], ⟨areaIndex (4, 5, 9), true, ((mkRat (194111) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [206, 12, 26, 3, 169], ⟨areaIndex (3, 5, 7), true, ((mkRat (260057) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [209, 11, 212, 35, 179], ⟨areaIndex (0, 5, 8), true, ((mkRat (104873) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [168, 147, 211, 154, 167], ⟨areaIndex (3, 6, 8), true, ((mkRat (3934) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 9⟩), [173, 11, 154, 186, 194], ⟨areaIndex (3, 5, 6), true, ((mkRat (84723) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 5, 6⟩), [26, 13, 210, 12, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (10171) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [24, 205, 32, 7, 184], ⟨areaIndex (3, 7, 9), true, ((mkRat (242933) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [35, 203, 211, 12, 209, 13, 51], ⟨areaIndex (4, 5, 6), true, ((mkRat (199621) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [11, 164, 35, 2, 217, 168, 200], ⟨areaIndex (0, 6, 8), true, ((mkRat (287) 1250))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [13, 24, 205, 168, 191, 207, 42], ⟨areaIndex (6, 7, 9), true, ((mkRat (160067) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [202, 32, 17, 207, 7, 31, 48], ⟨areaIndex (3, 8, 9), true, ((mkRat (36711) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [199, 222, 213, 11, 1, 219, 42], ⟨areaIndex (1, 5, 6), true, ((mkRat (44539) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [2, 35, 164, 11, 204, 219, 45], ⟨areaIndex (4, 5, 6), true, ((mkRat (1003) 5000))⟩⟩,
    ⟨.relation (.six 5 8 0 1 3 4), [199, 209, 213, 217, 1, 208, 42], ⟨areaIndex (1, 5, 8), true, ((mkRat (183883) 500000))⟩⟩,
    ⟨.relation (.six 5 8 0 1 3 6), [199, 35, 19, 217, 154, 228, 178], ⟨areaIndex (0, 1, 6), true, ((mkRat (60831) 200000))⟩⟩,
    ⟨.relation (.six 5 8 0 3 4 6), [2, 35, 168, 217, 154, 209, 178], ⟨areaIndex (0, 4, 6), true, ((mkRat (183171) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [219, 3, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (177723) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [216, 3, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (446057) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [218, 231, 223], ⟨areaIndex (0, 3, 8), true, ((mkRat (418411) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [173, 231, 191], ⟨areaIndex (0, 3, 9), true, ((mkRat (350309) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [58, 167, 223], ⟨areaIndex (0, 4, 8), false, ((mkRat (384039) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [33, 214, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (13597) 31250))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [13, 191, 224], ⟨areaIndex (0, 7, 9), true, ((mkRat (91093) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 221, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (428933) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 225, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (73911) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [219, 218, 35], ⟨areaIndex (3, 5, 8), true, ((mkRat (257111) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [32, 187, 224], ⟨areaIndex (4, 6, 7), true, ((mkRat (360573) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [220, 186, 224], ⟨areaIndex (5, 7, 9), true, ((mkRat (73177) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [41, 19, 231, 229, 2, 213], ⟨areaIndex (3, 4, 6), true, ((mkRat (178451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 3, true⟩, [42, 243, 230, 231, 42], ⟨areaIndex (0, 3, 6), false, ((mkRat (111147) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 4, false⟩, [42, 243, 230, 231, 42], ⟨areaIndex (0, 4, 6), false, ((mkRat (113871) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 1, 3, false⟩, [42, 243, 230, 231, 41, 213], ⟨areaIndex (1, 3, 6), false, ((mkRat (33659) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [42, 243, 230, 231, 233, 239], ⟨areaIndex (3, 6, 8), true, ((mkRat (283701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [42, 243, 230, 231, 234, 24], ⟨areaIndex (3, 6, 9), true, ((mkRat (159779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 8, true⟩, [244, 219, 11, 3, 233, 223], ⟨areaIndex (0, 5, 8), true, ((mkRat (55769) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 3, false⟩, [244, 219, 11, 3, 41, 246], ⟨areaIndex (1, 3, 5), false, ((mkRat (565597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 3, 7, true⟩, [244, 219, 11, 3, 44, 196], ⟨areaIndex (3, 5, 7), false, ((mkRat (548007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [244, 219, 11, 3, 245, 243], ⟨areaIndex (4, 5, 6), false, ((mkRat (227597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [45, 240, 249, 3, 42, 239], ⟨areaIndex (3, 4, 5), false, ((mkRat (310727) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [45, 247, 223, 231, 2, 236], ⟨areaIndex (0, 4, 6), true, ((mkRat (96741) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 4, 7, false⟩, [48, 241, 13, 254, 48], ⟨areaIndex (4, 6, 7), false, ((mkRat (230707) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [48, 241, 13, 254, 12, 26], ⟨areaIndex (5, 6, 7), true, ((mkRat (52091) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [48, 32, 237, 214, 232, 238], ⟨areaIndex (3, 7, 9), true, ((mkRat (62899) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 5, 6, false⟩, [235, 33, 17, 214, 11, 227, 35], ⟨areaIndex (5, 6, 9), true, ((mkRat (26507) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [250, 219, 226, 19, 21, 24, 215], ⟨areaIndex (4, 6, 9), true, ((mkRat (877) 8000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 5, false⟩, [52, 32, 257, 24, 253, 251], ⟨areaIndex (3, 5, 9), false, ((mkRat (528761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 7, 9, false⟩, [260, 258, 248, 219, 257, 242], ⟨areaIndex (6, 7, 9), true, ((mkRat (40253) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 5, 6, true⟩, [255, 261, 32, 259, 252, 256], ⟨areaIndex (5, 6, 9), false, ((mkRat (102899) 1000000))⟩⟩]⟩, .interval 258 262⟩

def bittt_node_rpmppmpppmpmEndInput : Box := [((mkRat (229577) 500000), (mkRat (911899) 1000000)), ((mkRat (229577) 500000), (mkRat (892941) 1000000)), ((mkRat (104143) 1000000), (mkRat (79291) 200000)), ((mkRat (50983) 500000), (mkRat (105513) 500000)), ((mkRat (116077) 500000), (mkRat (63733) 125000)), ((mkRat (117177) 1000000), (mkRat (104939) 500000)), ((mkRat (412427) 1000000), (mkRat (41383) 62500)), ((mkRat (368813) 1000000), (mkRat (121467) 200000)), ((mkRat (452851) 500000), 1), ((mkRat (574921) 1000000), (mkRat (880503) 1000000)), ((mkRat (543869) 1000000), (mkRat (440111) 500000)), ((mkRat (78531) 100000), 1), ((mkRat (341497) 1000000), (mkRat (123539) 200000)), ((mkRat (182391) 250000), (mkRat (108071) 125000))]

def bittt_node_rpmppmpppmpmEndFacts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))

def bittt_node_rpmppmpppmpmEndSignData1 : List SignStep := (bittt_node_rpmppmpppmpmEnd.signs.drop 0).take 8
def bittt_node_rpmppmpppmpmEndFacts1 : List SFact := bittt_node_rpmppmpppmpmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmpmEndFacts0
theorem bittt_node_rpmppmpppmpmEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts0 bittt_node_rpmppmpppmpmEndSignData1 = some bittt_node_rpmppmpppmpmEndFacts1 := by
  decide +kernel

def bittt_node_rpmppmpppmpmEndSignData2 : List SignStep := (bittt_node_rpmppmpppmpmEnd.signs.drop 8).take 8
def bittt_node_rpmppmpppmpmEndFacts2 : List SFact := bittt_node_rpmppmpppmpmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmpmEndFacts1
theorem bittt_node_rpmppmpppmpmEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts1 bittt_node_rpmppmpppmpmEndSignData2 = some bittt_node_rpmppmpppmpmEndFacts2 := by
  decide +kernel

def bittt_node_rpmppmpppmpmEndSignData3 : List SignStep := (bittt_node_rpmppmpppmpmEnd.signs.drop 16).take 8
def bittt_node_rpmppmpppmpmEndFacts3 : List SFact := bittt_node_rpmppmpppmpmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmpmEndFacts2
theorem bittt_node_rpmppmpppmpmEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts2 bittt_node_rpmppmpppmpmEndSignData3 = some bittt_node_rpmppmpppmpmEndFacts3 := by
  decide +kernel

def bittt_node_rpmppmpppmpmEndSignData4 : List SignStep := (bittt_node_rpmppmpppmpmEnd.signs.drop 24).take 8
def bittt_node_rpmppmpppmpmEndFacts4 : List SFact := bittt_node_rpmppmpppmpmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmpmEndFacts3
theorem bittt_node_rpmppmpppmpmEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts3 bittt_node_rpmppmpppmpmEndSignData4 = some bittt_node_rpmppmpppmpmEndFacts4 := by
  decide +kernel

def bittt_node_rpmppmpppmpmEndSignData5 : List SignStep := (bittt_node_rpmppmpppmpmEnd.signs.drop 32).take 8
def bittt_node_rpmppmpppmpmEndFacts5 : List SFact := bittt_node_rpmppmpppmpmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmpmEndFacts4
theorem bittt_node_rpmppmpppmpmEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts4 bittt_node_rpmppmpppmpmEndSignData5 = some bittt_node_rpmppmpppmpmEndFacts5 := by
  decide +kernel

def bittt_node_rpmppmpppmpmEndSignData6 : List SignStep := (bittt_node_rpmppmpppmpmEnd.signs.drop 40).take 2
def bittt_node_rpmppmpppmpmEndFacts6 : List SFact := bittt_node_rpmppmpppmpmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmpmEndFacts5
theorem bittt_node_rpmppmpppmpmEndSigns6_checked :
    replaySigns .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts5 bittt_node_rpmppmpppmpmEndSignData6 = some bittt_node_rpmppmpppmpmEndFacts6 := by
  decide +kernel

theorem bittt_node_rpmppmpppmpmEndSigns_checked :
    replaySigns .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts0 bittt_node_rpmppmpppmpmEnd.signs = some bittt_node_rpmppmpppmpmEndFacts6 := by
  let chunks := bittt_node_rpmppmpppmpmEndSignData1 ++ (bittt_node_rpmppmpppmpmEndSignData2 ++ (bittt_node_rpmppmpppmpmEndSignData3 ++ (bittt_node_rpmppmpppmpmEndSignData4 ++ (bittt_node_rpmppmpppmpmEndSignData5 ++ (bittt_node_rpmppmpppmpmEndSignData6)))))
  have hSteps : chunks = bittt_node_rpmppmpppmpmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts0 steps = some bittt_node_rpmppmpppmpmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rpmppmpppmpmEndSigns1_checked (replaySigns_compose bittt_node_rpmppmpppmpmEndSigns2_checked (replaySigns_compose bittt_node_rpmppmpppmpmEndSigns3_checked (replaySigns_compose bittt_node_rpmppmpppmpmEndSigns4_checked (replaySigns_compose bittt_node_rpmppmpppmpmEndSigns5_checked (bittt_node_rpmppmpppmpmEndSigns6_checked))))))

theorem bittt_node_rpmppmpppmpmEndSeeds0_checked :
    (listSlice bittt_node_rpmppmpppmpmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpmEndSeeds1_checked :
    (listSlice bittt_node_rpmppmpppmpmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpmEndSeeds2_checked :
    (listSlice bittt_node_rpmppmpppmpmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpmEndSeeds3_checked :
    (listSlice bittt_node_rpmppmpppmpmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpmEndSeeds4_checked :
    (listSlice bittt_node_rpmppmpppmpmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpmEndSeeds5_checked :
    (listSlice bittt_node_rpmppmpppmpmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpmEndSeeds6_checked :
    (listSlice bittt_node_rpmppmpppmpmEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpmEndSeeds7_checked :
    (listSlice bittt_node_rpmppmpppmpmEnd.area.seeds (56,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpmEndSeeds_checked : bittt_node_rpmppmpppmpmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmpppmpmEndSeeds0_checked, bittt_node_rpmppmpppmpmEndSeeds1_checked, bittt_node_rpmppmpppmpmEndSeeds2_checked, bittt_node_rpmppmpppmpmEndSeeds3_checked, bittt_node_rpmppmpppmpmEndSeeds4_checked, bittt_node_rpmppmpppmpmEndSeeds5_checked, bittt_node_rpmppmpppmpmEndSeeds6_checked, bittt_node_rpmppmpppmpmEndSeeds7_checked]

def bittt_node_rpmppmpppmpmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (91633768717) 100000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (279) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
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
    ⟨134, true, ((mkRat (17582345363) 125000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (172069070781) 500000000000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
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
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (279) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (911899) 1000000))⟩,
    ⟨34, false, ((mkRat (494690477431) 500000000000))⟩,
    ⟨36, false, ((mkRat (564383614939) 1000000000000))⟩,
    ⟨37, false, ((mkRat (393090238307) 500000000000))⟩,
    ⟨38, false, ((mkRat (943359850733) 1000000000000))⟩,
    ⟨39, false, ((mkRat (829003477929) 1000000000000))⟩,
    ⟨45, false, ((mkRat (248957965009) 500000000000))⟩,
    ⟨47, false, ((mkRat (470688802657) 500000000000))⟩,
    ⟨48, false, ((mkRat (40007354027) 50000000000))⟩,
    ⟨49, false, ((mkRat (67913034647) 125000000000))⟩,
    ⟨78, false, ((mkRat (687318290651) 1000000000000))⟩,
    ⟨347, false, ((mkRat (8714970953) 12500000000))⟩,
    ⟨357, false, ((mkRat (7451561507) 12500000000))⟩,
    ⟨358, false, ((mkRat (68631902757) 100000000000))⟩,
    ⟨359, false, ((mkRat (28945316559) 50000000000))⟩,
    ⟨378, false, ((mkRat (8853046579) 25000000000))⟩,
    ⟨457, false, ((mkRat (388623997273) 500000000000))⟩,
    ⟨468, false, ((mkRat (30701566867) 62500000000))⟩,
    ⟨578, false, ((mkRat (267593219149) 500000000000))⟩,
    ⟨345, false, ((mkRat (708517) 1000000))⟩,
    ⟨46, false, ((mkRat (284689) 500000))⟩,
    ⟨17, true, ((mkRat (531193) 1000000))⟩,
    ⟨45, true, ((mkRat (49459) 250000))⟩,
    ⟨58, true, ((mkRat (129683) 1000000))⟩,
    ⟨59, true, ((mkRat (129683) 1000000))⟩,
    ⟨346, true, ((mkRat (136487) 1000000))⟩,
    ⟨369, true, ((mkRat (30491) 250000))⟩,
    ⟨134, true, ((mkRat (172773) 1000000))⟩,
    ⟨347, true, ((mkRat (280081) 1000000))⟩,
    ⟨49, true, ((mkRat (109129) 500000))⟩,
    ⟨459, true, ((mkRat (69239) 500000))⟩,
    ⟨357, true, ((mkRat (193901) 1000000))⟩,
    ⟨456, true, ((mkRat (169079) 1000000))⟩,
    ⟨356, true, ((mkRat (105143) 1000000))⟩,
    ⟨567, true, ((mkRat (24031) 250000))⟩,
    ⟨379, true, ((mkRat (166553) 1000000))⟩,
    ⟨456, true, ((mkRat (172909) 1000000))⟩,
    ⟨68, true, ((mkRat (181881) 1000000))⟩,
    ⟨69, true, ((mkRat (157467) 1000000))⟩,
    ⟨678, true, ((mkRat (128361) 1000000))⟩,
    ⟨679, true, ((mkRat (51563) 500000))⟩,
    ⟨16, true, ((mkRat (46391) 200000))⟩,
    ⟨389, true, ((mkRat (20599) 125000))⟩,
    ⟨569, true, ((mkRat (23757) 250000))⟩,
    ⟨589, true, ((mkRat (97293) 1000000))⟩,
    ⟨36, true, ((mkRat (291143) 1000000))⟩,
    ⟨37, true, ((mkRat (379901) 1000000))⟩,
    ⟨36, false, ((mkRat (549573) 1000000))⟩,
    ⟨48, true, ((mkRat (202129) 500000))⟩,
    ⟨79, true, ((mkRat (353593) 1000000))⟩,
    ⟨345, true, ((mkRat (414539) 1000000))⟩,
    ⟨347, true, ((mkRat (352553) 1000000))⟩,
    ⟨348, true, ((mkRat (43849) 125000))⟩,
    ⟨359, true, ((mkRat (64427) 200000))⟩,
    ⟨458, true, ((mkRat (328771) 1000000))⟩,
    ⟨467, true, ((mkRat (144563) 500000))⟩,
    ⟨578, true, ((mkRat (63497) 200000))⟩,
    ⟨46, false, ((mkRat (271453) 500000))⟩,
    ⟨346, true, ((mkRat (74307) 500000))⟩,
    ⟨469, true, ((mkRat (52887) 500000))⟩,
    ⟨45, false, ((mkRat (240921) 500000))⟩,
    ⟨368, true, ((mkRat (207471) 1000000))⟩,
    ⟨369, true, ((mkRat (32903) 250000))⟩,
    ⟨15, true, ((mkRat (39173) 250000))⟩,
    ⟨45, true, ((mkRat (6349) 31250))⟩,
    ⟨59, true, ((mkRat (144087) 1000000))⟩,
    ⟨456, false, ((mkRat (167007) 500000))⟩,
    ⟨589, true, ((mkRat (26287) 250000))⟩,
    ⟨46, true, ((mkRat (150717) 500000))⟩,
    ⟨145, true, ((mkRat (21373) 200000))⟩,
    ⟨567, true, ((mkRat (24281) 250000))⟩,
    ⟨49, false, ((mkRat (98957) 200000))⟩,
    ⟨379, true, ((mkRat (84977) 500000))⟩,
    ⟨569, true, ((mkRat (102287) 1000000))⟩,
    ⟨19, true, ((mkRat (231619) 1000000))⟩,
    ⟨69, true, ((mkRat (94941) 500000))⟩,
    ⟨16, true, ((mkRat (265237) 1000000))⟩,
    ⟨46, true, ((mkRat (165959) 500000))⟩,
    ⟨146, true, ((mkRat (110247) 1000000))⟩,
    ⟨678, true, ((mkRat (28807) 200000))⟩,
    ⟨467, false, ((mkRat (101443) 200000))⟩,
    ⟨459, true, ((mkRat (176429) 1000000))⟩,
    ⟨367, false, ((mkRat (224309) 500000))⟩,
    ⟨456, true, ((mkRat (180261) 1000000))⟩,
    ⟨467, false, ((mkRat (96851) 200000))⟩,
    ⟨345, false, ((mkRat (693213) 1000000))⟩,
    ⟨36, false, ((mkRat (50751) 100000))⟩,
    ⟨78, true, ((mkRat (104729) 250000))⟩,
    ⟨79, true, ((mkRat (48251) 125000))⟩,
    ⟨345, true, ((mkRat (217009) 500000))⟩,
    ⟨347, true, ((mkRat (177977) 500000))⟩,
    ⟨358, true, ((mkRat (202807) 500000))⟩,
    ⟨458, true, ((mkRat (374577) 1000000))⟩,
    ⟨467, true, ((mkRat (3019) 10000))⟩,
    ⟨468, true, ((mkRat (145887) 500000))⟩,
    ⟨45, true, ((mkRat (228739) 1000000))⟩,
    ⟨134, true, ((mkRat (37943) 200000))⟩,
    ⟨49, true, ((mkRat (220987) 1000000))⟩,
    ⟨459, true, ((mkRat (93103) 500000))⟩,
    ⟨357, true, ((mkRat (217717) 1000000))⟩,
    ⟨58, true, ((mkRat (83991) 500000))⟩,
    ⟨456, true, ((mkRat (94287) 500000))⟩,
    ⟨379, true, ((mkRat (101499) 500000))⟩,
    ⟨368, true, ((mkRat (27317) 125000))⟩,
    ⟨356, true, ((mkRat (8491) 62500))⟩,
    ⟨167, true, ((mkRat (102713) 500000))⟩,
    ⟨68, true, ((mkRat (25751) 125000))⟩,
    ⟨678, true, ((mkRat (34003) 200000))⟩,
    ⟨679, true, ((mkRat (67519) 500000))⟩,
    ⟨389, true, ((mkRat (172287) 1000000))⟩,
    ⟨156, true, ((mkRat (81439) 500000))⟩,
    ⟨17, true, ((mkRat (563663) 1000000))⟩,
    ⟨345, false, ((mkRat (333821) 500000))⟩,
    ⟨36, true, ((mkRat (5029) 15625))⟩,
    ⟨37, true, ((mkRat (403717) 1000000))⟩,
    ⟨38, true, ((mkRat (933) 1250))⟩,
    ⟨368, false, ((mkRat (51937) 125000))⟩,
    ⟨47, true, ((mkRat (363409) 500000))⟩,
    ⟨48, true, ((mkRat (406987) 1000000))⟩,
    ⟨78, true, ((mkRat (469023) 1000000))⟩,
    ⟨79, true, ((mkRat (1306) 3125))⟩,
    ⟨345, true, ((mkRat (118261) 250000))⟩,
    ⟨347, true, ((mkRat (194499) 500000))⟩,
    ⟨348, true, ((mkRat (358287) 1000000))⟩,
    ⟨458, true, ((mkRat (192177) 500000))⟩,
    ⟨467, true, ((mkRat (83453) 250000))⟩,
    ⟨46, false, ((mkRat (126613) 250000))⟩,
    ⟨346, true, ((mkRat (40103) 250000))⟩,
    ⟨45, false, ((mkRat (423337) 1000000))⟩,
    ⟨135, false, ((mkRat (149381) 250000))⟩,
    ⟨36, false, ((mkRat (497051) 1000000))⟩,
    ⟨368, true, ((mkRat (237571) 1000000))⟩,
    ⟨369, true, ((mkRat (71387) 500000))⟩,
    ⟨15, true, ((mkRat (44869) 250000))⟩,
    ⟨45, true, ((mkRat (233553) 1000000))⟩,
    ⟨59, true, ((mkRat (165377) 1000000))⟩,
    ⟨357, false, ((mkRat (23037) 40000))⟩,
    ⟨358, false, ((mkRat (668089) 1000000))⟩,
    ⟨456, false, ((mkRat (286921) 1000000))⟩,
    ⟨589, true, ((mkRat (53917) 500000))⟩,
    ⟨46, true, ((mkRat (338963) 1000000))⟩,
    ⟨567, true, ((mkRat (50769) 500000))⟩,
    ⟨678, true, ((mkRat (87751) 500000))⟩,
    ⟨49, false, ((mkRat (215229) 500000))⟩,
    ⟨379, true, ((mkRat (212577) 1000000))⟩,
    ⟨569, true, ((mkRat (26027) 250000))⟩,
    ⟨469, true, ((mkRat (53753) 500000))⟩,
    ⟨19, true, ((mkRat (4719) 20000))⟩,
    ⟨359, false, ((mkRat (566351) 1000000))⟩,
    ⟨46, true, ((mkRat (181933) 500000))⟩,
    ⟨69, true, ((mkRat (101199) 500000))⟩,
    ⟨16, true, ((mkRat (287603) 1000000))⟩,
    ⟨49, true, ((mkRat (46247) 200000))⟩,
    ⟨69, false, ((mkRat (27611) 100000))⟩,
    ⟨459, true, ((mkRat (38057) 200000))⟩,
    ⟨367, false, ((mkRat (86753) 200000))⟩,
    ⟨456, true, ((mkRat (96759) 500000))⟩,
    ⟨467, false, ((mkRat (238539) 500000))⟩,
    ⟨13, true, ((mkRat (702459) 1000000))⟩,
    ⟨345, false, ((mkRat (165707) 250000))⟩,
    ⟨36, false, ((mkRat (465103) 1000000))⟩,
    ⟨38, true, ((mkRat (153087) 200000))⟩,
    ⟨47, true, ((mkRat (395339) 500000))⟩,
    ⟨48, true, ((mkRat (83447) 200000))⟩,
    ⟨79, true, ((mkRat (107609) 250000))⟩,
    ⟨345, true, ((mkRat (244893) 500000))⟩,
    ⟨347, true, ((mkRat (398577) 1000000))⟩,
    ⟨358, true, ((mkRat (466427) 1000000))⟩,
    ⟨458, true, ((mkRat (391119) 1000000))⟩,
    ⟨467, true, ((mkRat (41943) 125000))⟩,
    ⟨468, true, ((mkRat (146753) 500000))⟩,
    ⟨45, true, ((mkRat (15999) 62500))⟩,
    ⟨134, true, ((mkRat (109033) 500000))⟩,
    ⟨49, true, ((mkRat (15569) 62500))⟩,
    ⟨459, true, ((mkRat (194111) 1000000))⟩,
    ⟨357, true, ((mkRat (260057) 1000000))⟩,
    ⟨58, true, ((mkRat (104873) 500000))⟩,
    ⟨368, true, ((mkRat (3934) 15625))⟩,
    ⟨356, true, ((mkRat (84723) 500000))⟩,
    ⟨567, true, ((mkRat (10171) 100000))⟩,
    ⟨379, true, ((mkRat (242933) 1000000))⟩,
    ⟨456, true, ((mkRat (199621) 1000000))⟩,
    ⟨68, true, ((mkRat (287) 1250))⟩,
    ⟨679, true, ((mkRat (160067) 1000000))⟩,
    ⟨389, true, ((mkRat (36711) 200000))⟩,
    ⟨156, true, ((mkRat (44539) 250000))⟩,
    ⟨456, true, ((mkRat (1003) 5000))⟩,
    ⟨158, true, ((mkRat (183883) 500000))⟩,
    ⟨16, true, ((mkRat (60831) 200000))⟩,
    ⟨46, true, ((mkRat (183171) 500000))⟩,
    ⟨36, true, ((mkRat (177723) 500000))⟩,
    ⟨37, true, ((mkRat (446057) 1000000))⟩,
    ⟨38, true, ((mkRat (418411) 500000))⟩,
    ⟨39, true, ((mkRat (350309) 500000))⟩,
    ⟨48, false, ((mkRat (384039) 500000))⟩,
    ⟨48, true, ((mkRat (13597) 31250))⟩,
    ⟨79, true, ((mkRat (91093) 200000))⟩,
    ⟨347, true, ((mkRat (428933) 1000000))⟩,
    ⟨348, true, ((mkRat (73911) 200000))⟩,
    ⟨358, true, ((mkRat (257111) 500000))⟩,
    ⟨467, true, ((mkRat (360573) 1000000))⟩,
    ⟨579, true, ((mkRat (73177) 200000))⟩,
    ⟨346, true, ((mkRat (178451) 1000000))⟩,
    ⟨36, false, ((mkRat (111147) 250000))⟩,
    ⟨46, false, ((mkRat (113871) 250000))⟩,
    ⟨136, false, ((mkRat (33659) 200000))⟩,
    ⟨368, true, ((mkRat (283701) 1000000))⟩,
    ⟨369, true, ((mkRat (159779) 1000000))⟩,
    ⟨58, true, ((mkRat (55769) 250000))⟩,
    ⟨135, false, ((mkRat (565597) 1000000))⟩,
    ⟨357, false, ((mkRat (548007) 1000000))⟩,
    ⟨456, false, ((mkRat (227597) 1000000))⟩,
    ⟨345, false, ((mkRat (310727) 500000))⟩,
    ⟨46, true, ((mkRat (96741) 250000))⟩,
    ⟨467, false, ((mkRat (230707) 500000))⟩,
    ⟨567, true, ((mkRat (52091) 500000))⟩,
    ⟨379, true, ((mkRat (62899) 250000))⟩,
    ⟨569, true, ((mkRat (26507) 250000))⟩,
    ⟨469, true, ((mkRat (877) 8000))⟩,
    ⟨359, false, ((mkRat (528761) 1000000))⟩,
    ⟨679, true, ((mkRat (40253) 250000))⟩,
    ⟨569, false, ((mkRat (102899) 1000000))⟩]
theorem bittt_node_rpmppmpppmpmEndRecords_eq : bittt_node_rpmppmpppmpmEndRecords = bittt_node_rpmppmpppmpmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmppmpppmpmEndArea0_checked :
    bittt_node_rpmppmpppmpmEnd.area.checkSlice .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts6 bittt_node_rpmppmpppmpmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpmEndArea1_checked :
    bittt_node_rpmppmpppmpmEnd.area.checkSlice .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts6 bittt_node_rpmppmpppmpmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpmEndArea2_checked :
    bittt_node_rpmppmpppmpmEnd.area.checkSlice .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts6 bittt_node_rpmppmpppmpmEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpmEndArea3_checked :
    bittt_node_rpmppmpppmpmEnd.area.checkSlice .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts6 bittt_node_rpmppmpppmpmEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpmEndArea4_checked :
    bittt_node_rpmppmpppmpmEnd.area.checkSlice .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts6 bittt_node_rpmppmpppmpmEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpmEndArea5_checked :
    bittt_node_rpmppmpppmpmEnd.area.checkSlice .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts6 bittt_node_rpmppmpppmpmEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpmEndArea6_checked :
    bittt_node_rpmppmpppmpmEnd.area.checkSlice .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts6 bittt_node_rpmppmpppmpmEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpmEndArea7_checked :
    bittt_node_rpmppmpppmpmEnd.area.checkSlice .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts6 bittt_node_rpmppmpppmpmEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpmEndArea8_checked :
    bittt_node_rpmppmpppmpmEnd.area.checkSlice .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts6 bittt_node_rpmppmpppmpmEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpmEndArea9_checked :
    bittt_node_rpmppmpppmpmEnd.area.checkSlice .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts6 bittt_node_rpmppmpppmpmEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpmEndArea10_checked :
    bittt_node_rpmppmpppmpmEnd.area.checkSlice .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts6 bittt_node_rpmppmpppmpmEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpmEndArea11_checked :
    bittt_node_rpmppmpppmpmEnd.area.checkSlice .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts6 bittt_node_rpmppmpppmpmEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpmEndArea12_checked :
    bittt_node_rpmppmpppmpmEnd.area.checkSlice .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts6 bittt_node_rpmppmpppmpmEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpmEndArea13_checked :
    bittt_node_rpmppmpppmpmEnd.area.checkSlice .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts6 bittt_node_rpmppmpppmpmEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpmEndArea14_checked :
    bittt_node_rpmppmpppmpmEnd.area.checkSlice .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts6 bittt_node_rpmppmpppmpmEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpmEndArea15_checked :
    bittt_node_rpmppmpppmpmEnd.area.checkSlice .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts6 bittt_node_rpmppmpppmpmEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpmEndArea16_checked :
    bittt_node_rpmppmpppmpmEnd.area.checkSlice .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts6 bittt_node_rpmppmpppmpmEndRecords (192,11) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmpmEndArea_checked :
    bittt_node_rpmppmpppmpmEnd.area.check .bittt bittt_node_rpmppmpppmpmEndInput bittt_node_rpmppmpppmpmEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmppmpppmpmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 11)] bittt_node_rpmppmpppmpmEndRecords_eq (by decide +kernel) bittt_node_rpmppmpppmpmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmpppmpmEndArea0_checked, bittt_node_rpmppmpppmpmEndArea1_checked, bittt_node_rpmppmpppmpmEndArea2_checked, bittt_node_rpmppmpppmpmEndArea3_checked, bittt_node_rpmppmpppmpmEndArea4_checked, bittt_node_rpmppmpppmpmEndArea5_checked, bittt_node_rpmppmpppmpmEndArea6_checked, bittt_node_rpmppmpppmpmEndArea7_checked, bittt_node_rpmppmpppmpmEndArea8_checked, bittt_node_rpmppmpppmpmEndArea9_checked, bittt_node_rpmppmpppmpmEndArea10_checked, bittt_node_rpmppmpppmpmEndArea11_checked, bittt_node_rpmppmpppmpmEndArea12_checked, bittt_node_rpmppmpppmpmEndArea13_checked, bittt_node_rpmppmpppmpmEndArea14_checked, bittt_node_rpmppmpppmpmEndArea15_checked, bittt_node_rpmppmpppmpmEndArea16_checked]

theorem bittt_node_rpmppmpppmpmEnd_checked : bittt_node_rpmppmpppmpmEnd.check .bittt bittt_node_rpmppmpppmpmEndInput (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rpmppmpppmpmEndSigns_checked bittt_node_rpmppmpppmpmEndArea_checked
  rw [← bittt_node_rpmppmpppmpmEndRecords_eq]
  decide +kernel

def bittt_node_rpmppmpppmpm : Branch :=
  .area bittt_node_rpmppmpppmpmEnd

theorem bittt_node_rpmppmpppmpm_checked : bittt_node_rpmppmpppmpm.check .bittt [((mkRat (229577) 500000), (mkRat (911899) 1000000)), ((mkRat (229577) 500000), (mkRat (892941) 1000000)), ((mkRat (104143) 1000000), (mkRat (79291) 200000)), ((mkRat (50983) 500000), (mkRat (105513) 500000)), ((mkRat (116077) 500000), (mkRat (63733) 125000)), ((mkRat (117177) 1000000), (mkRat (104939) 500000)), ((mkRat (412427) 1000000), (mkRat (41383) 62500)), ((mkRat (368813) 1000000), (mkRat (121467) 200000)), ((mkRat (452851) 500000), 1), ((mkRat (574921) 1000000), (mkRat (880503) 1000000)), ((mkRat (543869) 1000000), (mkRat (440111) 500000)), ((mkRat (78531) 100000), 1), ((mkRat (341497) 1000000), (mkRat (123539) 200000)), ((mkRat (182391) 250000), (mkRat (108071) 125000))] (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) = true := by
  change bittt_node_rpmppmpppmpmEnd.check .bittt bittt_node_rpmppmpppmpmEndInput (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) = true
  rw [bittt_node_rpmppmpppmpmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
