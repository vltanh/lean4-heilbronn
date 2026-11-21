module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmmmpmmpp of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rmmmmpmmppEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-24246868421) 125000000000)),
    .box (0, 3, 8) true ((mkRat (-98469104931) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-47346808119) 100000000000)),
    .box (0, 4, 6) false ((mkRat (-1881863291) 125000000000)),
    .box (0, 4, 8) false ((mkRat (-62892683887) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-28132347943) 125000000000)),
    .box (0, 8, 9) true ((mkRat (28351261861) 500000000000)),
    .box (1, 2, 8) true ((mkRat (-179249966073) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-19252866671) 125000000000)),
    .box (1, 3, 8) true ((mkRat (61027863353) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-1277577369) 125000000000)),
    .box (1, 6, 7) true ((mkRat (-6808516407) 200000000000)),
    .box (1, 6, 9) true ((mkRat (3246137973) 62500000000)),
    .box (1, 7, 8) false ((mkRat (-8752651011) 62500000000)),
    .box (2, 4, 8) false ((mkRat (-1187589069) 15625000000)),
    .box (2, 4, 9) false ((mkRat (1471526921) 62500000000)),
    .box (2, 6, 7) false ((mkRat (-2754641127) 50000000000)),
    .box (2, 6, 8) false ((mkRat (-8587974087) 1000000000000)),
    .box (2, 6, 9) false ((mkRat (855342401) 10000000000)),
    .box (2, 7, 9) true ((mkRat (-7237686529) 250000000000)),
    .box (2, 8, 9) true ((mkRat (90647495037) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (78234958307) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (5409457911) 62500000000)),
    .box (4, 6, 8) true ((mkRat (3789884483) 50000000000)),
    .box (4, 6, 9) true ((mkRat (27711549403) 500000000000)),
    .box (6, 8, 9) true ((mkRat (26291739441) 500000000000)),
    .support ⟨(0, 6, 8), [], 7, ((6, 7, 8), false)⟩ 3 7 true,
    .support ⟨(3, 6, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .capacity ⟨(1, 4, 9), [], 8, ((1, 8, 9), true)⟩ false ((mkRat (27978127983) 125000000000)),
    .mesh (1, 2, 7, 8, 6, 9) false],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (146009619) 500000000))),
    (.floor (0, 1, 3) false, ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (28562611) 250000000))),
    (.cost (0, 1, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (420777) 1000000))),
    (.floor (0, 2, 7) true, ((mkRat (373965979527) 1000000000000))),
    (.floor (0, 2, 9) true, ((mkRat (264298870017) 1000000000000))),
    (.floor (0, 3, 4) true, ((mkRat (59448624673) 62500000000))),
    (.floor (0, 3, 7) true, ((mkRat (662949) 1000000))),
    (.floor (0, 3, 9) true, ((mkRat (47346808119) 100000000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 8) false, ((mkRat (62892683887) 125000000000))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 8, 9], ((mkRat (823) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (16048757047) 62500000000))),
    (.floor (2, 3, 7) true, ((mkRat (625160907) 5000000000))),
    (.floor (2, 3, 9) true, ((mkRat (26590800467) 200000000000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) false [9], ((mkRat (279) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (894921) 1000000))),
    (.cap (0, 1, 4) false .box, ((mkRat (24187029867) 125000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (894921) 1000000))),
    (.cap (0, 1, 9) false .box, ((mkRat (122587173501) 200000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (458039357) 2500000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (988133569283) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (898348760731) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (907935172661) 1000000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (53352156429) 62500000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (619838573731) 1000000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (613371114537) 1000000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (12448197) 31250000))),
    (.cap (1, 2, 7) true .box, ((mkRat (4900910503) 5000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (885447) 1000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (285825938661) 1000000000000))),
    (.cap (1, 4, 9) false .box, ((mkRat (27978127983) 125000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (896411) 1000000))),
    (.cap (2, 7, 9) true .box, ((mkRat (2811039213) 5000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (793724430717) 1000000000000))),
    (.cap (3, 6, 7) false .box, ((mkRat (369839701089) 500000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (64858107303) 125000000000)))], #[⟨.relation (.fan (1, 2, 4) 6), [57, 33, 21], ⟨areaIndex (1, 4, 6), false, ((mkRat (212343) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [58, 36, 29], ⟨areaIndex (1, 2, 9), false, ((mkRat (608183) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 6, 7, 9⟩), [4, 16, 3, 18, 49], ⟨areaIndex (0, 6, 7), true, ((mkRat (61317) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 6⟩), [21, 1, 23, 0, 56], ⟨areaIndex (0, 1, 6), true, ((mkRat (149501) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [34, 21, 33, 22, 57], ⟨areaIndex (2, 6, 7), true, ((mkRat (35417) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [37, 41, 38, 39, 66], ⟨areaIndex (3, 4, 8), true, ((mkRat (141059) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [30, 14, 72, 6, 51], ⟨areaIndex (2, 4, 8), true, ((mkRat (38163) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [72, 15, 43, 9, 54], ⟨areaIndex (3, 4, 9), true, ((mkRat (14973) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [30, 26, 37, 20, 62], ⟨areaIndex (1, 3, 4), true, ((mkRat (242641) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [73, 26, 42, 20, 62], ⟨areaIndex (1, 4, 8), true, ((mkRat (13329) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 9⟩), [40, 69, 10, 44, 65], ⟨areaIndex (0, 7, 9), true, ((mkRat (129609) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [37, 29, 40, 26, 59], ⟨areaIndex (4, 7, 9), true, ((mkRat (20439) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 4, 8⟩), [31, 42, 35, 37, 62], ⟨areaIndex (3, 7, 8), true, ((mkRat (22183) 200000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [33, 1, 21, 9, 67, 50, 57], ⟨areaIndex (0, 3, 6), true, ((mkRat (286429) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [75, 69, 25, 10, 23, 13, 48], ⟨areaIndex (3, 4, 6), true, ((mkRat (174263) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 4 8 9), [76, 77, 43, 4, 27, 17, 53], ⟨areaIndex (1, 8, 9), true, ((mkRat (47917) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [19, 16, 23, 8, 21, 11, 49], ⟨areaIndex (2, 3, 6), true, ((mkRat (4821) 31250))⟩⟩,
    ⟨.relation (.six 1 2 0 6 7 9), [44, 0, 77, 21, 16, 22, 68], ⟨areaIndex (0, 6, 7), true, ((mkRat (190321) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [42, 23, 79, 25, 72, 28, 64], ⟨areaIndex (1, 6, 8), true, ((mkRat (95269) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 3 4 7 8), [42, 83, 79, 33, 72, 71, 64], ⟨areaIndex (2, 6, 8), true, ((mkRat (26033) 200000))⟩⟩,
    ⟨.relation (.six 2 7 3 4 8 9), [43, 31, 41, 34, 74, 35, 63], ⟨areaIndex (3, 4, 8), true, ((mkRat (160251) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 7 8), [7, 87, 35, 9, 17, 30, 64], ⟨areaIndex (0, 2, 8), true, ((mkRat (108519) 500000))⟩⟩,
    ⟨.relation (.six 3 4 1 6 7 9), [28, 74, 44, 75, 29, 81, 64], ⟨areaIndex (1, 6, 9), true, ((mkRat (101479) 1000000))⟩⟩,
    ⟨.relation (.six 3 7 1 2 4 6), [33, 24, 25, 31, 21, 37, 57], ⟨areaIndex (3, 6, 7), true, ((mkRat (353243) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [20, 40, 26, 32, 22, 74, 62], ⟨areaIndex (1, 3, 9), true, ((mkRat (238097) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 1 2 3 7), [19, 42, 31, 76, 22, 87, 59], ⟨areaIndex (2, 4, 8), true, ((mkRat (251917) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 6 7), [23, 78, 90, 27, 28, 74, 59], ⟨areaIndex (4, 6, 9), true, ((mkRat (47507) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 2 7), [0, 44, 22, 16, 7, 89, 48], ⟨areaIndex (2, 6, 9), true, ((mkRat (79139) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [9, 44, 37, 16, 10, 93, 53], ⟨areaIndex (3, 6, 9), true, ((mkRat (59473) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 7), [1, 45, 10, 82, 4, 41, 59], ⟨areaIndex (0, 8, 9), true, ((mkRat (3399) 15625))⟩⟩,
    ⟨.relation (.six 8 9 0 1 4 7), [2, 45, 26, 96, 4, 43, 53], ⟨areaIndex (1, 8, 9), true, ((mkRat (51447) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [9, 45, 13, 41, 10, 43, 64], ⟨areaIndex (0, 8, 9), true, ((mkRat (270441) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 3 7), [19, 45, 31, 97, 22, 41, 59], ⟨areaIndex (2, 8, 9), true, ((mkRat (65137) 500000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 4 7), [20, 45, 26, 99, 22, 43, 62], ⟨areaIndex (1, 8, 9), true, ((mkRat (31961) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 7, 8)), [35, 88, 17], ⟨areaIndex (0, 2, 7), true, ((mkRat (201519) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [37, 9, 52], ⟨areaIndex (0, 4, 7), true, ((mkRat (746829) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [37, 9, 53], ⟨areaIndex (0, 3, 7), true, ((mkRat (368621) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [93, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (140507) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [83, 21, 23], ⟨areaIndex (1, 2, 3), true, ((mkRat (21267) 62500))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [86, 21, 85], ⟨areaIndex (1, 2, 8), true, ((mkRat (159217) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [94, 21, 89], ⟨areaIndex (1, 2, 9), true, ((mkRat (352757) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [29, 89, 44], ⟨areaIndex (1, 6, 7), true, ((mkRat (287479) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [29, 100, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (78461) 250000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [35, 99, 45], ⟨areaIndex (2, 7, 9), true, ((mkRat (158137) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [79, 41, 45], ⟨areaIndex (3, 7, 9), true, ((mkRat (59383) 200000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [78, 43, 45], ⟨areaIndex (4, 7, 8), true, ((mkRat (57639) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [46, 23, 80, 70, 104, 27, 74], ⟨areaIndex (4, 6, 9), true, ((mkRat (24403) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 7, false⟩, [49, 89, 16, 70, 101, 22, 110], ⟨areaIndex (2, 6, 7), true, ((mkRat (407523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 1, 4, false⟩, [55, 113, 16, 12, 47, 61], ⟨areaIndex (1, 4, 6), false, ((mkRat (184273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [55, 113, 16, 12, 103, 37, 111], ⟨areaIndex (3, 6, 7), true, ((mkRat (443171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 1, 7, false⟩, [58, 114, 108, 21, 58], ⟨areaIndex (1, 6, 7), false, ((mkRat (23983) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 8, 1, 3, true⟩, [58, 35, 109, 106, 105, 59], ⟨areaIndex (1, 3, 8), false, ((mkRat (204487) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 1, 2, true⟩, [58, 110, 29, 107, 58], ⟨areaIndex (1, 2, 9), false, ((mkRat (570909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [59, 111, 29, 91, 46, 52], ⟨areaIndex (0, 3, 9), false, ((mkRat (160569) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [59, 111, 29, 91, 26, 37], ⟨areaIndex (4, 7, 9), true, ((mkRat (104077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [117, 44, 29, 89, 105, 83, 31], ⟨areaIndex (2, 3, 9), true, ((mkRat (172433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 8, 3, 7, false⟩, [62, 112, 35, 92, 31, 37], ⟨areaIndex (3, 7, 8), true, ((mkRat (56099) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 4, 7, false⟩, [64, 112, 123, 87, 64], ⟨areaIndex (4, 7, 8), false, ((mkRat (130319) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [64, 121, 111, 74, 105, 20, 22], ⟨areaIndex (1, 2, 9), true, ((mkRat (77931) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [64, 121, 111, 74, 23, 25, 108], ⟨areaIndex (1, 6, 9), true, ((mkRat (64843) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [66, 45, 41, 123, 105, 22, 125], ⟨areaIndex (1, 2, 8), true, ((mkRat (437473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [66, 45, 41, 123, 23, 108, 126], ⟨areaIndex (1, 6, 8), true, ((mkRat (13579) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [124, 45, 43, 121, 20, 22, 127], ⟨areaIndex (1, 2, 9), true, ((mkRat (203847) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [124, 45, 43, 121, 25, 108, 128], ⟨areaIndex (1, 6, 9), true, ((mkRat (1703) 12500))⟩⟩,
    ⟨.relation (.mesh (1, 2, 7, 8, 6, 9) false 3), [], ⟨areaIndex (6, 8, 9), false, ((mkRat (93) 625))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 8), [35, 127, 109], ⟨areaIndex (1, 2, 7), true, ((mkRat (844317) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [58, 129, 29], ⟨areaIndex (2, 7, 9), false, ((mkRat (479489) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [29, 130, 44], ⟨areaIndex (1, 6, 7), true, ((mkRat (1007) 3125))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [123, 41, 45], ⟨areaIndex (3, 7, 9), true, ((mkRat (149099) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [121, 43, 45], ⟨areaIndex (4, 7, 8), true, ((mkRat (290077) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 6, 7⟩), [21, 4, 134, 0, 58], ⟨areaIndex (0, 1, 6), true, ((mkRat (161849) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 6, 7⟩), [20, 134, 21, 26, 58], ⟨areaIndex (1, 4, 6), true, ((mkRat (50273) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 8, 9⟩), [20, 100, 127, 27, 119], ⟨areaIndex (1, 4, 8), true, ((mkRat (6687) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [31, 75, 37, 105, 59], ⟨areaIndex (2, 3, 4), true, ((mkRat (150481) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [140, 26, 37, 20, 62], ⟨areaIndex (1, 3, 4), true, ((mkRat (9889) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [37, 29, 135, 26, 59], ⟨areaIndex (4, 7, 9), true, ((mkRat (26053) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 4, 8⟩), [31, 136, 35, 37, 62], ⟨areaIndex (3, 7, 8), true, ((mkRat (5623) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 7, 9⟩), [143, 100, 41, 109, 118], ⟨areaIndex (7, 8, 9), true, ((mkRat (53261) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 6, 7, 8⟩), [98, 44, 16, 144, 131], ⟨areaIndex (0, 7, 9), true, ((mkRat (235601) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 6, 8⟩), [41, 113, 95, 43, 131], ⟨areaIndex (3, 4, 9), true, ((mkRat (224941) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [33, 1, 21, 9, 115, 50, 57], ⟨areaIndex (0, 3, 6), true, ((mkRat (14967) 50000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [105, 84, 23, 101, 21, 103, 48], ⟨areaIndex (2, 3, 6), true, ((mkRat (95431) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [141, 84, 138, 103, 23, 102, 48], ⟨areaIndex (3, 4, 6), true, ((mkRat (213017) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 7 9), [44, 0, 145, 21, 16, 132, 119], ⟨areaIndex (0, 6, 7), true, ((mkRat (44697) 200000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 9), [141, 110, 146, 132, 27, 31, 62], ⟨areaIndex (1, 3, 9), true, ((mkRat (312067) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 8 9), [41, 132, 100, 31, 151, 35, 133], ⟨areaIndex (1, 3, 8), true, ((mkRat (32203) 125000))⟩⟩,
    ⟨.relation (.six 2 7 3 4 8 9), [43, 31, 41, 34, 146, 35, 133], ⟨areaIndex (3, 4, 8), true, ((mkRat (40497) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 7 8), [101, 153, 35, 9, 17, 140, 64], ⟨areaIndex (0, 2, 8), true, ((mkRat (24953) 100000))⟩⟩,
    ⟨.relation (.six 3 4 1 6 7 9), [134, 146, 44, 141, 29, 149, 64], ⟨areaIndex (1, 6, 9), true, ((mkRat (4539) 31250))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [20, 135, 26, 122, 132, 146, 62], ⟨areaIndex (1, 3, 9), true, ((mkRat (322569) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 1 2 3 7), [105, 136, 31, 139, 132, 153, 59], ⟨areaIndex (2, 4, 8), true, ((mkRat (323439) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 6 7), [23, 142, 116, 27, 134, 146, 59], ⟨areaIndex (4, 6, 9), true, ((mkRat (27871) 200000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 2 7), [0, 44, 132, 16, 101, 155, 48], ⟨areaIndex (2, 6, 9), true, ((mkRat (183501) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [9, 44, 37, 16, 103, 158, 53], ⟨areaIndex (3, 6, 9), true, ((mkRat (281671) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [9, 144, 102, 41, 103, 43, 64], ⟨areaIndex (0, 8, 9), true, ((mkRat (15077) 50000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 3 7), [105, 144, 31, 100, 132, 41, 59], ⟨areaIndex (2, 8, 9), true, ((mkRat (36917) 250000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 4 7), [20, 144, 26, 162, 132, 43, 62], ⟨areaIndex (1, 8, 9), true, ((mkRat (136069) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [29, 48, 145], ⟨areaIndex (0, 1, 9), false, ((mkRat (7079) 12500))⟩⟩,
    ⟨.relation (.affine (0, 2, 7, 8)), [35, 154, 17], ⟨areaIndex (0, 2, 7), true, ((mkRat (43553) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [146, 9, 120], ⟨areaIndex (0, 4, 9), true, ((mkRat (373273) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [161, 16, 131], ⟨areaIndex (0, 6, 8), true, ((mkRat (12287) 50000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [148, 21, 23], ⟨areaIndex (1, 2, 3), true, ((mkRat (188431) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [33, 21, 138], ⟨areaIndex (1, 2, 4), true, ((mkRat (143273) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [159, 21, 155], ⟨areaIndex (1, 2, 9), true, ((mkRat (421749) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [135, 156, 29], ⟨areaIndex (1, 3, 7), true, ((mkRat (713767) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [29, 155, 44], ⟨areaIndex (1, 6, 7), true, ((mkRat (20703) 62500))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [29, 163, 144], ⟨areaIndex (1, 7, 8), true, ((mkRat (335591) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [35, 162, 144], ⟨areaIndex (2, 7, 9), true, ((mkRat (34719) 100000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [41, 160, 131], ⟨areaIndex (3, 6, 8), true, ((mkRat (225871) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [143, 41, 144], ⟨areaIndex (3, 7, 9), true, ((mkRat (155991) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [142, 43, 144], ⟨areaIndex (4, 7, 8), true, ((mkRat (151867) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [46, 23, 147, 137, 166, 27, 146], ⟨areaIndex (4, 6, 9), true, ((mkRat (145987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [48, 172, 150, 137, 1, 103], ⟨areaIndex (0, 3, 6), true, ((mkRat (153321) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 7, false⟩, [164, 155, 16, 137, 165, 132, 174], ⟨areaIndex (2, 6, 7), true, ((mkRat (112871) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, true⟩, [164, 155, 16, 137, 17, 173, 144], ⟨areaIndex (6, 7, 8), true, ((mkRat (68351) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [51, 149, 12, 179, 161, 41, 43], ⟨areaIndex (6, 8, 9), true, ((mkRat (34489) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 1, 4, true⟩, [58, 180, 172, 21, 169, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (5283) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 2, 7, true⟩, [58, 180, 172, 21, 58], ⟨areaIndex (2, 6, 7), false, ((mkRat (111187) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 8, 1, 2, true⟩, [58, 35, 173, 127, 58], ⟨areaIndex (1, 2, 8), false, ((mkRat (68949) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 8, 1, 3, true⟩, [58, 35, 173, 127, 168, 59], ⟨areaIndex (1, 3, 8), false, ((mkRat (369251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 8, 2, 4, false⟩, [58, 35, 173, 127, 169, 62], ⟨areaIndex (2, 4, 8), false, ((mkRat (238631) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 8, 3, 4, false⟩, [58, 35, 173, 127, 141, 140, 64], ⟨areaIndex (3, 4, 8), false, ((mkRat (64033) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 8, 4, 7, false⟩, [58, 35, 173, 127, 60, 62], ⟨areaIndex (4, 7, 8), false, ((mkRat (87679) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 1, 2, true⟩, [58, 174, 29, 170, 58], ⟨areaIndex (1, 2, 9), false, ((mkRat (539993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 1, 3, true⟩, [58, 174, 29, 170, 168, 59], ⟨areaIndex (1, 3, 9), false, ((mkRat (90409) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 2, 6, false⟩, [58, 174, 29, 170, 21, 184], ⟨areaIndex (2, 6, 9), false, ((mkRat (273329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [59, 176, 29, 156, 26, 37], ⟨areaIndex (4, 7, 9), true, ((mkRat (105659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 8, 3, 7, false⟩, [62, 177, 35, 157, 31, 37], ⟨areaIndex (3, 7, 8), true, ((mkRat (22873) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [64, 193, 176, 146, 168, 169, 132], ⟨areaIndex (1, 2, 9), true, ((mkRat (1427) 3125))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [64, 193, 176, 146, 23, 183, 172], ⟨areaIndex (1, 6, 9), true, ((mkRat (33099) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [64, 193, 176, 146, 148, 33, 180], ⟨areaIndex (2, 6, 9), true, ((mkRat (207621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 7, true⟩, [64, 193, 176, 146, 64], ⟨areaIndex (3, 7, 9), false, ((mkRat (741) 1600))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [198, 144, 41, 194, 168, 132, 195], ⟨areaIndex (1, 2, 8), true, ((mkRat (7663) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [198, 144, 41, 194, 23, 172, 196], ⟨areaIndex (1, 6, 8), true, ((mkRat (19843) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [198, 144, 41, 194, 148, 180, 197], ⟨areaIndex (2, 6, 8), true, ((mkRat (49467) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [189, 144, 43, 193, 141, 171, 152], ⟨areaIndex (1, 3, 9), true, ((mkRat (174351) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [189, 144, 43, 193, 183, 172, 200], ⟨areaIndex (1, 6, 9), true, ((mkRat (166309) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [33, 21, 183], ⟨areaIndex (1, 2, 4), true, ((mkRat (14583) 50000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 8), [35, 199, 173], ⟨areaIndex (1, 2, 7), true, ((mkRat (919023) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 8), [58, 35, 199], ⟨areaIndex (1, 7, 8), false, ((mkRat (396751) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [58, 195, 29], ⟨areaIndex (2, 7, 9), false, ((mkRat (430543) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [201, 21, 200], ⟨areaIndex (1, 2, 8), true, ((mkRat (499079) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [185, 21, 200], ⟨areaIndex (2, 6, 8), false, ((mkRat (37481) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [185, 201, 21], ⟨areaIndex (1, 6, 8), false, ((mkRat (211257) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [197, 21, 203], ⟨areaIndex (1, 2, 9), true, ((mkRat (46693) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [176, 202, 29], ⟨areaIndex (1, 3, 7), true, ((mkRat (188421) 250000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [29, 203, 44], ⟨areaIndex (1, 6, 7), true, ((mkRat (352309) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 6, 7) 8), [35, 201, 181], ⟨areaIndex (2, 6, 7), true, ((mkRat (477037) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [194, 41, 144], ⟨areaIndex (3, 7, 9), true, ((mkRat (313887) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [193, 178, 44], ⟨areaIndex (4, 6, 7), true, ((mkRat (172323) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [193, 43, 144], ⟨areaIndex (4, 7, 8), true, ((mkRat (305181) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 7⟩), [168, 26, 204, 212, 58], ⟨areaIndex (1, 3, 4), true, ((mkRat (13001) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 8, 9⟩), [204, 163, 208, 27, 190], ⟨areaIndex (1, 4, 8), true, ((mkRat (79723) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 7, 8⟩), [31, 208, 35, 168, 58], ⟨areaIndex (2, 3, 8), true, ((mkRat (99419) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 7⟩), [168, 103, 59, 50, 46], ⟨areaIndex (2, 3, 7), true, ((mkRat (25837) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [221, 218, 37, 168, 59], ⟨areaIndex (2, 3, 4), true, ((mkRat (66663) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [222, 26, 37, 204, 62], ⟨areaIndex (1, 3, 4), true, ((mkRat (260383) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 7, 8, 9⟩), [167, 44, 16, 181, 131], ⟨areaIndex (0, 6, 7), true, ((mkRat (119513) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 4, 7⟩), [33, 213, 216, 21, 184], ⟨areaIndex (1, 4, 6), true, ((mkRat (11659) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 4, 8⟩), [221, 217, 35, 37, 62], ⟨areaIndex (3, 7, 8), true, ((mkRat (115981) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 3, 9⟩), [220, 163, 41, 208, 186], ⟨areaIndex (2, 8, 9), true, ((mkRat (81167) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 9⟩), [227, 219, 43, 208, 187], ⟨areaIndex (1, 8, 9), true, ((mkRat (37871) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 6, 9⟩), [41, 200, 175, 228, 131], ⟨areaIndex (1, 3, 8), true, ((mkRat (8229) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 6, 9⟩), [186, 131, 41, 200, 175], ⟨areaIndex (1, 8, 9), false, ((mkRat (22237) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 7, 9⟩), [226, 228, 41, 173, 186], ⟨areaIndex (7, 8, 9), true, ((mkRat (132103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 6, 9⟩), [43, 200, 219, 182, 230], ⟨areaIndex (4, 6, 8), true, ((mkRat (51659) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 6, 9⟩), [41, 232, 175, 43, 131], ⟨areaIndex (3, 4, 8), true, ((mkRat (67579) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 6, 9⟩), [188, 131, 175, 43, 41], ⟨areaIndex (4, 6, 8), false, ((mkRat (286393) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 8⟩), [227, 27, 43, 211, 230], ⟨areaIndex (2, 4, 9), true, ((mkRat (82241) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 4, 6, 8⟩), [43, 203, 27, 182, 230], ⟨areaIndex (4, 6, 9), true, ((mkRat (79531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 4, 7, 8⟩), [43, 29, 27, 231, 230], ⟨areaIndex (4, 7, 9), true, ((mkRat (58839) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 6, 8⟩), [41, 236, 160, 43, 131], ⟨areaIndex (3, 4, 9), true, ((mkRat (137729) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [168, 224, 23, 165, 21, 103, 48], ⟨areaIndex (2, 3, 6), true, ((mkRat (22253) 100000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 7 8), [217, 168, 226, 204, 233, 205, 64], ⟨areaIndex (1, 2, 8), true, ((mkRat (500507) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 7 9), [237, 168, 215, 204, 238, 205, 64], ⟨areaIndex (1, 2, 9), true, ((mkRat (122539) 250000))⟩⟩,
    ⟨.relation (.six 1 2 3 7 8 9), [226, 241, 231, 168, 41, 205, 185], ⟨areaIndex (3, 7, 9), true, ((mkRat (348269) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 4 7 8 9), [231, 204, 43, 205, 237, 240, 190], ⟨areaIndex (4, 7, 8), true, ((mkRat (169351) 500000))⟩⟩,
    ⟨.relation (.six 1 3 2 4 8 9), [43, 168, 227, 223, 235, 229, 191], ⟨areaIndex (2, 4, 8), true, ((mkRat (25661) 62500))⟩⟩,
    ⟨.relation (.six 1 6 2 3 4 8), [233, 21, 244, 23, 220, 225, 210], ⟨areaIndex (2, 3, 4), true, ((mkRat (354611) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [243, 23, 226, 225, 233, 213, 64], ⟨areaIndex (1, 6, 8), true, ((mkRat (88353) 500000))⟩⟩,
    ⟨.relation (.six 1 7 2 3 4 8), [245, 173, 233, 205, 220, 26, 59], ⟨areaIndex (2, 4, 8), true, ((mkRat (6647) 15625))⟩⟩,
    ⟨.relation (.six 1 7 2 4 8 9), [247, 29, 43, 205, 227, 26, 206], ⟨areaIndex (2, 4, 9), true, ((mkRat (353191) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 2 3 4 8), [245, 228, 233, 241, 220, 27, 187], ⟨areaIndex (1, 3, 9), true, ((mkRat (204773) 500000))⟩⟩,
    ⟨.relation (.six 1 9 2 3 7 8), [221, 228, 35, 249, 220, 29, 190], ⟨areaIndex (3, 7, 8), true, ((mkRat (15487) 125000))⟩⟩,
    ⟨.relation (.six 2 3 1 7 8 9), [231, 168, 228, 221, 29, 220, 206], ⟨areaIndex (2, 3, 9), true, ((mkRat (198109) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 1 3 8 9), [229, 248, 41, 204, 228, 245, 187], ⟨areaIndex (1, 3, 9), true, ((mkRat (412977) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 1 3 8 9), [229, 248, 41, 204, 228, 245, 191], ⟨areaIndex (2, 4, 8), true, ((mkRat (87203) 200000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 9), [238, 21, 27, 239, 252, 33, 192], ⟨areaIndex (1, 3, 4), true, ((mkRat (61991) 200000))⟩⟩,
    ⟨.relation (.six 2 6 1 4 8 9), [43, 21, 228, 33, 27, 201, 192], ⟨areaIndex (1, 4, 8), true, ((mkRat (167341) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 3 4 7 8), [243, 239, 250, 33, 233, 214, 64], ⟨areaIndex (2, 6, 8), true, ((mkRat (135969) 500000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 9), [254, 174, 238, 205, 27, 221, 62], ⟨areaIndex (1, 3, 9), true, ((mkRat (207929) 500000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 8 9), [41, 205, 228, 221, 257, 35, 186], ⟨areaIndex (2, 7, 9), true, ((mkRat (194601) 500000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 8 9), [186, 207, 41, 205, 257, 35, 228], ⟨areaIndex (2, 3, 7), false, ((mkRat (45991) 200000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 4 6), [254, 256, 225, 220, 23, 253, 185], ⟨areaIndex (3, 4, 6), true, ((mkRat (247337) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 4 9), [254, 227, 238, 240, 27, 220, 191], ⟨areaIndex (2, 4, 8), true, ((mkRat (1747) 4000))⟩⟩,
    ⟨.relation (.six 3 4 1 2 7 9), [205, 238, 258, 254, 29, 245, 190], ⟨areaIndex (3, 4, 7), true, ((mkRat (2354) 3125))⟩⟩,
    ⟨.relation (.six 3 4 1 6 7 9), [213, 238, 44, 254, 29, 260, 64], ⟨areaIndex (1, 6, 9), true, ((mkRat (46891) 250000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 8), [204, 175, 261, 23, 255, 239, 185], ⟨areaIndex (3, 4, 6), true, ((mkRat (260579) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 2 4 8 9), [43, 239, 227, 264, 248, 175, 187], ⟨areaIndex (3, 6, 9), true, ((mkRat (299147) 1000000))⟩⟩,
    ⟨.relation (.six 3 7 0 1 2 4), [0, 262, 204, 103, 47, 259, 59], ⟨areaIndex (0, 2, 4), true, ((mkRat (441021) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [204, 242, 26, 251, 205, 238, 191], ⟨areaIndex (2, 4, 7), true, ((mkRat (206369) 250000))⟩⟩,
    ⟨.relation (.six 3 9 1 4 6 8), [225, 41, 246, 238, 255, 265, 191], ⟨areaIndex (4, 6, 8), true, ((mkRat (242403) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 2 4 7 8), [267, 41, 243, 251, 35, 238, 187], ⟨areaIndex (3, 7, 9), true, ((mkRat (355123) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 1 2 3 7), [168, 243, 221, 255, 205, 233, 187], ⟨areaIndex (1, 3, 7), true, ((mkRat (83327) 100000))⟩⟩,
    ⟨.relation (.six 4 8 1 3 7 9), [270, 43, 269, 255, 29, 233, 191], ⟨areaIndex (4, 7, 8), true, ((mkRat (44813) 125000))⟩⟩,
    ⟨.relation (.six 4 8 2 3 6 7), [239, 271, 214, 233, 221, 268, 187], ⟨areaIndex (3, 6, 7), true, ((mkRat (502959) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 1 3 4 9), [254, 44, 238, 213, 27, 272, 191], ⟨areaIndex (4, 6, 7), true, ((mkRat (15277) 40000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 2 4), [204, 167, 266, 246, 47, 209, 234], ⟨areaIndex (0, 1, 2), true, ((mkRat (39973) 125000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 2 7), [48, 192, 274, 44, 205, 16, 263], ⟨areaIndex (0, 2, 7), false, ((mkRat (172473) 250000))⟩⟩,
    ⟨.relation (.six 8 9 3 4 6 7), [264, 231, 273, 41, 272, 43, 131], ⟨areaIndex (3, 4, 7), true, ((mkRat (784391) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 7)), [259, 5, 275], ⟨areaIndex (0, 3, 7), false, ((mkRat (826847) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [276, 277, 53], ⟨areaIndex (0, 3, 4), false, ((mkRat (118799) 125000))⟩⟩]⟩, .interval 9 278⟩

def mmpm_node_rmmmmpmmppEndInput : Box := [((mkRat (347) 500), (mkRat (894921) 1000000)), ((mkRat (420777) 1000000), (mkRat (4057) 5000)), ((mkRat (114553) 1000000), (mkRat (112901) 500000)), ((mkRat (103589) 1000000), (mkRat (27027) 125000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (82313) 500000), (mkRat (127479) 250000)), ((mkRat (61823) 200000), (mkRat (691767) 1000000)), ((mkRat (887373) 1000000), 1), ((mkRat (888751) 1000000), 1), ((mkRat (649913) 1000000), (mkRat (894969) 1000000)), ((mkRat (24939) 62500), (mkRat (678819) 1000000)), ((mkRat (51751) 125000), (mkRat (136981) 200000)), ((mkRat (628121) 1000000), (mkRat (873891) 1000000))]

def mmpm_node_rmmmmpmmppEndFacts0 : List SFact := (Bracket.fact (2, 7, 8) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))))

def mmpm_node_rmmmmpmmppEndSignData1 : List SignStep := (mmpm_node_rmmmmpmmppEnd.signs.drop 0).take 8
def mmpm_node_rmmmmpmmppEndFacts1 : List SFact := mmpm_node_rmmmmpmmppEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmmppEndFacts0
theorem mmpm_node_rmmmmpmmppEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts0 mmpm_node_rmmmmpmmppEndSignData1 = some mmpm_node_rmmmmpmmppEndFacts1 := by
  decide +kernel

def mmpm_node_rmmmmpmmppEndSignData2 : List SignStep := (mmpm_node_rmmmmpmmppEnd.signs.drop 8).take 8
def mmpm_node_rmmmmpmmppEndFacts2 : List SFact := mmpm_node_rmmmmpmmppEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmmppEndFacts1
theorem mmpm_node_rmmmmpmmppEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts1 mmpm_node_rmmmmpmmppEndSignData2 = some mmpm_node_rmmmmpmmppEndFacts2 := by
  decide +kernel

def mmpm_node_rmmmmpmmppEndSignData3 : List SignStep := (mmpm_node_rmmmmpmmppEnd.signs.drop 16).take 8
def mmpm_node_rmmmmpmmppEndFacts3 : List SFact := mmpm_node_rmmmmpmmppEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmmppEndFacts2
theorem mmpm_node_rmmmmpmmppEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts2 mmpm_node_rmmmmpmmppEndSignData3 = some mmpm_node_rmmmmpmmppEndFacts3 := by
  decide +kernel

def mmpm_node_rmmmmpmmppEndSignData4 : List SignStep := (mmpm_node_rmmmmpmmppEnd.signs.drop 24).take 6
def mmpm_node_rmmmmpmmppEndFacts4 : List SFact := mmpm_node_rmmmmpmmppEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmmppEndFacts3
theorem mmpm_node_rmmmmpmmppEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts3 mmpm_node_rmmmmpmmppEndSignData4 = some mmpm_node_rmmmmpmmppEndFacts4 := by
  decide +kernel

theorem mmpm_node_rmmmmpmmppEndSigns_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts0 mmpm_node_rmmmmpmmppEnd.signs = some mmpm_node_rmmmmpmmppEndFacts4 := by
  let chunks := mmpm_node_rmmmmpmmppEndSignData1 ++ (mmpm_node_rmmmmpmmppEndSignData2 ++ (mmpm_node_rmmmmpmmppEndSignData3 ++ (mmpm_node_rmmmmpmmppEndSignData4)))
  have hSteps : chunks = mmpm_node_rmmmmpmmppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts0 steps = some mmpm_node_rmmmmpmmppEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rmmmmpmmppEndSigns1_checked (replaySigns_compose mmpm_node_rmmmmpmmppEndSigns2_checked (replaySigns_compose mmpm_node_rmmmmpmmppEndSigns3_checked (mmpm_node_rmmmmpmmppEndSigns4_checked))))

theorem mmpm_node_rmmmmpmmppEndSeeds0_checked :
    (listSlice mmpm_node_rmmmmpmmppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmppEndSeeds1_checked :
    (listSlice mmpm_node_rmmmmpmmppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmppEndSeeds2_checked :
    (listSlice mmpm_node_rmmmmpmmppEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmppEndSeeds3_checked :
    (listSlice mmpm_node_rmmmmpmmppEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmppEndSeeds4_checked :
    (listSlice mmpm_node_rmmmmpmmppEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmppEndSeeds5_checked :
    (listSlice mmpm_node_rmmmmpmmppEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmppEndSeeds6_checked :
    (listSlice mmpm_node_rmmmmpmmppEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmppEndSeeds7_checked :
    (listSlice mmpm_node_rmmmmpmmppEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmppEndSeeds8_checked :
    (listSlice mmpm_node_rmmmmpmmppEnd.area.seeds (64,3)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmppEndSeeds_checked : mmpm_node_rmmmmpmmppEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpmmppEndSeeds0_checked, mmpm_node_rmmmmpmmppEndSeeds1_checked, mmpm_node_rmmmmpmmppEndSeeds2_checked, mmpm_node_rmmmmpmmppEndSeeds3_checked, mmpm_node_rmmmmpmmppEndSeeds4_checked, mmpm_node_rmmmmpmmppEndSeeds5_checked, mmpm_node_rmmmmpmmppEndSeeds6_checked, mmpm_node_rmmmmpmmppEndSeeds7_checked, mmpm_node_rmmmmpmmppEndSeeds8_checked]

def mmpm_node_rmmmmpmmppEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (146009619) 500000000))⟩,
    ⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (28562611) 250000000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (420777) 1000000))⟩,
    ⟨27, true, ((mkRat (373965979527) 1000000000000))⟩,
    ⟨29, true, ((mkRat (264298870017) 1000000000000))⟩,
    ⟨34, true, ((mkRat (59448624673) 62500000000))⟩,
    ⟨37, true, ((mkRat (662949) 1000000))⟩,
    ⟨39, true, ((mkRat (47346808119) 100000000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (62892683887) 125000000000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (823) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (16048757047) 62500000000))⟩,
    ⟨237, true, ((mkRat (625160907) 5000000000))⟩,
    ⟨239, true, ((mkRat (26590800467) 200000000000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨279, true, ((mkRat (279) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (894921) 1000000))⟩,
    ⟨14, false, ((mkRat (24187029867) 125000000000))⟩,
    ⟨17, false, ((mkRat (894921) 1000000))⟩,
    ⟨19, false, ((mkRat (122587173501) 200000000000))⟩,
    ⟨23, false, ((mkRat (458039357) 2500000000))⟩,
    ⟨34, false, ((mkRat (988133569283) 1000000000000))⟩,
    ⟨37, false, ((mkRat (898348760731) 1000000000000))⟩,
    ⟨47, false, ((mkRat (907935172661) 1000000000000))⟩,
    ⟨48, false, ((mkRat (53352156429) 62500000000))⟩,
    ⟨49, false, ((mkRat (619838573731) 1000000000000))⟩,
    ⟨123, false, ((mkRat (613371114537) 1000000000000))⟩,
    ⟨124, false, ((mkRat (12448197) 31250000))⟩,
    ⟨127, false, ((mkRat (4900910503) 5000000000))⟩,
    ⟨137, false, ((mkRat (885447) 1000000))⟩,
    ⟨147, false, ((mkRat (285825938661) 1000000000000))⟩,
    ⟨149, false, ((mkRat (27978127983) 125000000000))⟩,
    ⟨247, false, ((mkRat (896411) 1000000))⟩,
    ⟨279, false, ((mkRat (2811039213) 5000000000))⟩,
    ⟨347, false, ((mkRat (793724430717) 1000000000000))⟩,
    ⟨367, false, ((mkRat (369839701089) 500000000000))⟩,
    ⟨379, false, ((mkRat (64858107303) 125000000000))⟩,
    ⟨146, false, ((mkRat (212343) 1000000))⟩,
    ⟨129, false, ((mkRat (608183) 1000000))⟩,
    ⟨67, true, ((mkRat (61317) 500000))⟩,
    ⟨16, true, ((mkRat (149501) 1000000))⟩,
    ⟨267, true, ((mkRat (35417) 100000))⟩,
    ⟨348, true, ((mkRat (141059) 1000000))⟩,
    ⟨248, true, ((mkRat (38163) 200000))⟩,
    ⟨349, true, ((mkRat (14973) 100000))⟩,
    ⟨134, true, ((mkRat (242641) 1000000))⟩,
    ⟨148, true, ((mkRat (13329) 125000))⟩,
    ⟨79, true, ((mkRat (129609) 1000000))⟩,
    ⟨479, true, ((mkRat (20439) 200000))⟩,
    ⟨378, true, ((mkRat (22183) 200000))⟩,
    ⟨36, true, ((mkRat (286429) 1000000))⟩,
    ⟨346, true, ((mkRat (174263) 1000000))⟩,
    ⟨189, true, ((mkRat (47917) 500000))⟩,
    ⟨236, true, ((mkRat (4821) 31250))⟩,
    ⟨67, true, ((mkRat (190321) 1000000))⟩,
    ⟨168, true, ((mkRat (95269) 1000000))⟩,
    ⟨268, true, ((mkRat (26033) 200000))⟩,
    ⟨348, true, ((mkRat (160251) 1000000))⟩,
    ⟨28, true, ((mkRat (108519) 500000))⟩,
    ⟨169, true, ((mkRat (101479) 1000000))⟩,
    ⟨367, true, ((mkRat (353243) 1000000))⟩,
    ⟨139, true, ((mkRat (238097) 1000000))⟩,
    ⟨248, true, ((mkRat (251917) 1000000))⟩,
    ⟨469, true, ((mkRat (47507) 500000))⟩,
    ⟨269, true, ((mkRat (79139) 500000))⟩,
    ⟨369, true, ((mkRat (59473) 250000))⟩,
    ⟨89, true, ((mkRat (3399) 15625))⟩,
    ⟨189, true, ((mkRat (51447) 500000))⟩,
    ⟨89, true, ((mkRat (270441) 1000000))⟩,
    ⟨289, true, ((mkRat (65137) 500000))⟩,
    ⟨189, true, ((mkRat (31961) 250000))⟩,
    ⟨27, true, ((mkRat (201519) 500000))⟩,
    ⟨47, true, ((mkRat (746829) 1000000))⟩,
    ⟨37, true, ((mkRat (368621) 500000))⟩,
    ⟨49, true, ((mkRat (140507) 500000))⟩,
    ⟨123, true, ((mkRat (21267) 62500))⟩,
    ⟨128, true, ((mkRat (159217) 500000))⟩,
    ⟨129, true, ((mkRat (352757) 1000000))⟩,
    ⟨167, true, ((mkRat (287479) 1000000))⟩,
    ⟨178, true, ((mkRat (78461) 250000))⟩,
    ⟨279, true, ((mkRat (158137) 500000))⟩,
    ⟨379, true, ((mkRat (59383) 200000))⟩,
    ⟨478, true, ((mkRat (57639) 200000))⟩,
    ⟨469, true, ((mkRat (24403) 200000))⟩,
    ⟨267, true, ((mkRat (407523) 1000000))⟩,
    ⟨146, false, ((mkRat (184273) 1000000))⟩,
    ⟨367, true, ((mkRat (443171) 1000000))⟩,
    ⟨167, false, ((mkRat (23983) 50000))⟩,
    ⟨138, false, ((mkRat (204487) 500000))⟩,
    ⟨129, false, ((mkRat (570909) 1000000))⟩,
    ⟨39, false, ((mkRat (160569) 200000))⟩,
    ⟨479, true, ((mkRat (104077) 1000000))⟩,
    ⟨239, true, ((mkRat (172433) 1000000))⟩,
    ⟨378, true, ((mkRat (56099) 500000))⟩,
    ⟨478, false, ((mkRat (130319) 250000))⟩,
    ⟨129, true, ((mkRat (77931) 200000))⟩,
    ⟨169, true, ((mkRat (64843) 500000))⟩,
    ⟨128, true, ((mkRat (437473) 1000000))⟩,
    ⟨168, true, ((mkRat (13579) 100000))⟩,
    ⟨129, true, ((mkRat (203847) 500000))⟩,
    ⟨169, true, ((mkRat (1703) 12500))⟩,
    ⟨689, false, ((mkRat (93) 625))⟩,
    ⟨127, true, ((mkRat (844317) 1000000))⟩,
    ⟨279, false, ((mkRat (479489) 1000000))⟩,
    ⟨167, true, ((mkRat (1007) 3125))⟩,
    ⟨379, true, ((mkRat (149099) 500000))⟩,
    ⟨478, true, ((mkRat (290077) 1000000))⟩,
    ⟨16, true, ((mkRat (161849) 1000000))⟩,
    ⟨146, true, ((mkRat (50273) 500000))⟩,
    ⟨148, true, ((mkRat (6687) 50000))⟩,
    ⟨234, true, ((mkRat (150481) 500000))⟩,
    ⟨134, true, ((mkRat (9889) 40000))⟩,
    ⟨479, true, ((mkRat (26053) 250000))⟩,
    ⟨378, true, ((mkRat (5623) 50000))⟩,
    ⟨789, true, ((mkRat (53261) 500000))⟩,
    ⟨79, true, ((mkRat (235601) 1000000))⟩,
    ⟨349, true, ((mkRat (224941) 1000000))⟩,
    ⟨36, true, ((mkRat (14967) 50000))⟩,
    ⟨236, true, ((mkRat (95431) 500000))⟩,
    ⟨346, true, ((mkRat (213017) 1000000))⟩,
    ⟨67, true, ((mkRat (44697) 200000))⟩,
    ⟨139, true, ((mkRat (312067) 1000000))⟩,
    ⟨138, true, ((mkRat (32203) 125000))⟩,
    ⟨348, true, ((mkRat (40497) 200000))⟩,
    ⟨28, true, ((mkRat (24953) 100000))⟩,
    ⟨169, true, ((mkRat (4539) 31250))⟩,
    ⟨139, true, ((mkRat (322569) 1000000))⟩,
    ⟨248, true, ((mkRat (323439) 1000000))⟩,
    ⟨469, true, ((mkRat (27871) 200000))⟩,
    ⟨269, true, ((mkRat (183501) 1000000))⟩,
    ⟨369, true, ((mkRat (281671) 1000000))⟩,
    ⟨89, true, ((mkRat (15077) 50000))⟩,
    ⟨289, true, ((mkRat (36917) 250000))⟩,
    ⟨189, true, ((mkRat (136069) 1000000))⟩,
    ⟨19, false, ((mkRat (7079) 12500))⟩,
    ⟨27, true, ((mkRat (43553) 100000))⟩,
    ⟨49, true, ((mkRat (373273) 1000000))⟩,
    ⟨68, true, ((mkRat (12287) 50000))⟩,
    ⟨123, true, ((mkRat (188431) 500000))⟩,
    ⟨124, true, ((mkRat (143273) 500000))⟩,
    ⟨129, true, ((mkRat (421749) 1000000))⟩,
    ⟨137, true, ((mkRat (713767) 1000000))⟩,
    ⟨167, true, ((mkRat (20703) 62500))⟩,
    ⟨178, true, ((mkRat (335591) 1000000))⟩,
    ⟨279, true, ((mkRat (34719) 100000))⟩,
    ⟨368, true, ((mkRat (225871) 1000000))⟩,
    ⟨379, true, ((mkRat (155991) 500000))⟩,
    ⟨478, true, ((mkRat (151867) 500000))⟩,
    ⟨469, true, ((mkRat (145987) 1000000))⟩,
    ⟨36, true, ((mkRat (153321) 500000))⟩,
    ⟨267, true, ((mkRat (112871) 250000))⟩,
    ⟨678, true, ((mkRat (68351) 500000))⟩,
    ⟨689, true, ((mkRat (34489) 250000))⟩,
    ⟨146, true, ((mkRat (5283) 50000))⟩,
    ⟨267, false, ((mkRat (111187) 200000))⟩,
    ⟨128, false, ((mkRat (68949) 125000))⟩,
    ⟨138, false, ((mkRat (369251) 1000000))⟩,
    ⟨248, false, ((mkRat (238631) 500000))⟩,
    ⟨348, false, ((mkRat (64033) 200000))⟩,
    ⟨478, false, ((mkRat (87679) 200000))⟩,
    ⟨129, false, ((mkRat (539993) 1000000))⟩,
    ⟨139, false, ((mkRat (90409) 200000))⟩,
    ⟨269, false, ((mkRat (273329) 1000000))⟩,
    ⟨479, true, ((mkRat (105659) 1000000))⟩,
    ⟨378, true, ((mkRat (22873) 200000))⟩,
    ⟨129, true, ((mkRat (1427) 3125))⟩,
    ⟨169, true, ((mkRat (33099) 200000))⟩,
    ⟨269, true, ((mkRat (207621) 1000000))⟩,
    ⟨379, false, ((mkRat (741) 1600))⟩,
    ⟨128, true, ((mkRat (7663) 15625))⟩,
    ⟨168, true, ((mkRat (19843) 125000))⟩,
    ⟨268, true, ((mkRat (49467) 200000))⟩,
    ⟨139, true, ((mkRat (174351) 500000))⟩,
    ⟨169, true, ((mkRat (166309) 1000000))⟩,
    ⟨124, true, ((mkRat (14583) 50000))⟩,
    ⟨127, true, ((mkRat (919023) 1000000))⟩,
    ⟨178, false, ((mkRat (396751) 1000000))⟩,
    ⟨279, false, ((mkRat (430543) 1000000))⟩,
    ⟨128, true, ((mkRat (499079) 1000000))⟩,
    ⟨268, false, ((mkRat (37481) 125000))⟩,
    ⟨168, false, ((mkRat (211257) 1000000))⟩,
    ⟨129, true, ((mkRat (46693) 100000))⟩,
    ⟨137, true, ((mkRat (188421) 250000))⟩,
    ⟨167, true, ((mkRat (352309) 1000000))⟩,
    ⟨267, true, ((mkRat (477037) 1000000))⟩,
    ⟨379, true, ((mkRat (313887) 1000000))⟩,
    ⟨467, true, ((mkRat (172323) 500000))⟩,
    ⟨478, true, ((mkRat (305181) 1000000))⟩,
    ⟨134, true, ((mkRat (13001) 50000))⟩,
    ⟨148, true, ((mkRat (79723) 500000))⟩,
    ⟨238, true, ((mkRat (99419) 1000000))⟩,
    ⟨237, true, ((mkRat (25837) 200000))⟩,
    ⟨234, true, ((mkRat (66663) 200000))⟩,
    ⟨134, true, ((mkRat (260383) 1000000))⟩,
    ⟨67, true, ((mkRat (119513) 500000))⟩,
    ⟨146, true, ((mkRat (11659) 100000))⟩,
    ⟨378, true, ((mkRat (115981) 1000000))⟩,
    ⟨289, true, ((mkRat (81167) 500000))⟩,
    ⟨189, true, ((mkRat (37871) 250000))⟩,
    ⟨138, true, ((mkRat (8229) 25000))⟩,
    ⟨189, false, ((mkRat (22237) 125000))⟩,
    ⟨789, true, ((mkRat (132103) 1000000))⟩,
    ⟨468, true, ((mkRat (51659) 250000))⟩,
    ⟨348, true, ((mkRat (67579) 250000))⟩,
    ⟨468, false, ((mkRat (286393) 1000000))⟩,
    ⟨249, true, ((mkRat (82241) 250000))⟩,
    ⟨469, true, ((mkRat (79531) 500000))⟩,
    ⟨479, true, ((mkRat (58839) 500000))⟩,
    ⟨349, true, ((mkRat (137729) 500000))⟩,
    ⟨236, true, ((mkRat (22253) 100000))⟩,
    ⟨128, true, ((mkRat (500507) 1000000))⟩,
    ⟨129, true, ((mkRat (122539) 250000))⟩,
    ⟨379, true, ((mkRat (348269) 1000000))⟩,
    ⟨478, true, ((mkRat (169351) 500000))⟩,
    ⟨248, true, ((mkRat (25661) 62500))⟩,
    ⟨234, true, ((mkRat (354611) 1000000))⟩,
    ⟨168, true, ((mkRat (88353) 500000))⟩,
    ⟨248, true, ((mkRat (6647) 15625))⟩,
    ⟨249, true, ((mkRat (353191) 1000000))⟩,
    ⟨139, true, ((mkRat (204773) 500000))⟩,
    ⟨378, true, ((mkRat (15487) 125000))⟩,
    ⟨239, true, ((mkRat (198109) 1000000))⟩,
    ⟨139, true, ((mkRat (412977) 1000000))⟩,
    ⟨248, true, ((mkRat (87203) 200000))⟩,
    ⟨134, true, ((mkRat (61991) 200000))⟩,
    ⟨148, true, ((mkRat (167341) 1000000))⟩,
    ⟨268, true, ((mkRat (135969) 500000))⟩,
    ⟨139, true, ((mkRat (207929) 500000))⟩,
    ⟨279, true, ((mkRat (194601) 500000))⟩,
    ⟨237, false, ((mkRat (45991) 200000))⟩,
    ⟨346, true, ((mkRat (247337) 1000000))⟩,
    ⟨248, true, ((mkRat (1747) 4000))⟩,
    ⟨347, true, ((mkRat (2354) 3125))⟩,
    ⟨169, true, ((mkRat (46891) 250000))⟩,
    ⟨346, true, ((mkRat (260579) 1000000))⟩,
    ⟨369, true, ((mkRat (299147) 1000000))⟩,
    ⟨24, true, ((mkRat (441021) 1000000))⟩,
    ⟨247, true, ((mkRat (206369) 250000))⟩,
    ⟨468, true, ((mkRat (242403) 1000000))⟩,
    ⟨379, true, ((mkRat (355123) 1000000))⟩,
    ⟨137, true, ((mkRat (83327) 100000))⟩,
    ⟨478, true, ((mkRat (44813) 125000))⟩,
    ⟨367, true, ((mkRat (502959) 1000000))⟩,
    ⟨467, true, ((mkRat (15277) 40000))⟩,
    ⟨12, true, ((mkRat (39973) 125000))⟩,
    ⟨27, false, ((mkRat (172473) 250000))⟩,
    ⟨347, true, ((mkRat (784391) 1000000))⟩,
    ⟨37, false, ((mkRat (826847) 1000000))⟩,
    ⟨34, false, ((mkRat (118799) 125000))⟩]
theorem mmpm_node_rmmmmpmmppEndRecords_eq : mmpm_node_rmmmmpmmppEndRecords = mmpm_node_rmmmmpmmppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmmmpmmppEndArea0_checked :
    mmpm_node_rmmmmpmmppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts4 mmpm_node_rmmmmpmmppEndRecords (0,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmppEndArea1_checked :
    mmpm_node_rmmmmpmmppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts4 mmpm_node_rmmmmpmmppEndRecords (12,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmppEndArea2_checked :
    mmpm_node_rmmmmpmmppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts4 mmpm_node_rmmmmpmmppEndRecords (24,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmppEndArea3_checked :
    mmpm_node_rmmmmpmmppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts4 mmpm_node_rmmmmpmmppEndRecords (36,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmppEndArea4_checked :
    mmpm_node_rmmmmpmmppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts4 mmpm_node_rmmmmpmmppEndRecords (48,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmppEndArea5_checked :
    mmpm_node_rmmmmpmmppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts4 mmpm_node_rmmmmpmmppEndRecords (60,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmppEndArea6_checked :
    mmpm_node_rmmmmpmmppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts4 mmpm_node_rmmmmpmmppEndRecords (72,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmppEndArea7_checked :
    mmpm_node_rmmmmpmmppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts4 mmpm_node_rmmmmpmmppEndRecords (84,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmppEndArea8_checked :
    mmpm_node_rmmmmpmmppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts4 mmpm_node_rmmmmpmmppEndRecords (96,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmppEndArea9_checked :
    mmpm_node_rmmmmpmmppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts4 mmpm_node_rmmmmpmmppEndRecords (108,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmppEndArea10_checked :
    mmpm_node_rmmmmpmmppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts4 mmpm_node_rmmmmpmmppEndRecords (120,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmppEndArea11_checked :
    mmpm_node_rmmmmpmmppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts4 mmpm_node_rmmmmpmmppEndRecords (132,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmppEndArea12_checked :
    mmpm_node_rmmmmpmmppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts4 mmpm_node_rmmmmpmmppEndRecords (144,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmppEndArea13_checked :
    mmpm_node_rmmmmpmmppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts4 mmpm_node_rmmmmpmmppEndRecords (156,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmppEndArea14_checked :
    mmpm_node_rmmmmpmmppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts4 mmpm_node_rmmmmpmmppEndRecords (168,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmppEndArea15_checked :
    mmpm_node_rmmmmpmmppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts4 mmpm_node_rmmmmpmmppEndRecords (180,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmppEndArea16_checked :
    mmpm_node_rmmmmpmmppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts4 mmpm_node_rmmmmpmmppEndRecords (192,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmppEndArea17_checked :
    mmpm_node_rmmmmpmmppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts4 mmpm_node_rmmmmpmmppEndRecords (204,8) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmppEndArea_checked :
    mmpm_node_rmmmmpmmppEnd.area.check .mmpm mmpm_node_rmmmmpmmppEndInput mmpm_node_rmmmmpmmppEndFacts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmmmpmmppEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 8)] mmpm_node_rmmmmpmmppEndRecords_eq (by decide +kernel) mmpm_node_rmmmmpmmppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpmmppEndArea0_checked, mmpm_node_rmmmmpmmppEndArea1_checked, mmpm_node_rmmmmpmmppEndArea2_checked, mmpm_node_rmmmmpmmppEndArea3_checked, mmpm_node_rmmmmpmmppEndArea4_checked, mmpm_node_rmmmmpmmppEndArea5_checked, mmpm_node_rmmmmpmmppEndArea6_checked, mmpm_node_rmmmmpmmppEndArea7_checked, mmpm_node_rmmmmpmmppEndArea8_checked, mmpm_node_rmmmmpmmppEndArea9_checked, mmpm_node_rmmmmpmmppEndArea10_checked, mmpm_node_rmmmmpmmppEndArea11_checked, mmpm_node_rmmmmpmmppEndArea12_checked, mmpm_node_rmmmmpmmppEndArea13_checked, mmpm_node_rmmmmpmmppEndArea14_checked, mmpm_node_rmmmmpmmppEndArea15_checked, mmpm_node_rmmmmpmmppEndArea16_checked, mmpm_node_rmmmmpmmppEndArea17_checked]

theorem mmpm_node_rmmmmpmmppEnd_checked : mmpm_node_rmmmmpmmppEnd.check .mmpm mmpm_node_rmmmmpmmppEndInput (Bracket.fact (2, 7, 8) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rmmmmpmmppEndSigns_checked mmpm_node_rmmmmpmmppEndArea_checked
  rw [← mmpm_node_rmmmmpmmppEndRecords_eq]
  decide +kernel

def mmpm_node_rmmmmpmmpp : Branch :=
  .area mmpm_node_rmmmmpmmppEnd

theorem mmpm_node_rmmmmpmmpp_checked : mmpm_node_rmmmmpmmpp.check .mmpm [((mkRat (347) 500), (mkRat (894921) 1000000)), ((mkRat (420777) 1000000), (mkRat (4057) 5000)), ((mkRat (114553) 1000000), (mkRat (112901) 500000)), ((mkRat (103589) 1000000), (mkRat (27027) 125000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (82313) 500000), (mkRat (127479) 250000)), ((mkRat (61823) 200000), (mkRat (691767) 1000000)), ((mkRat (887373) 1000000), 1), ((mkRat (888751) 1000000), 1), ((mkRat (649913) 1000000), (mkRat (894969) 1000000)), ((mkRat (24939) 62500), (mkRat (678819) 1000000)), ((mkRat (51751) 125000), (mkRat (136981) 200000)), ((mkRat (628121) 1000000), (mkRat (873891) 1000000))] (Bracket.fact (2, 7, 8) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))) = true := by
  change mmpm_node_rmmmmpmmppEnd.check .mmpm mmpm_node_rmmmmpmmppEndInput (Bracket.fact (2, 7, 8) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))) = true
  rw [mmpm_node_rmmmmpmmppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
