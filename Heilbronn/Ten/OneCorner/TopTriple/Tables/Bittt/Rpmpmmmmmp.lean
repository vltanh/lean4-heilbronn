module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmmmmmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmmmmpStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-3369885359) 12500000000)),
    .box (0, 3, 9) true ((mkRat (-765645839) 3125000000)),
    .box (0, 4, 5) false ((mkRat (-28747747093) 62500000000)),
    .box (0, 4, 6) false ((mkRat (-231321678053) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-521621043759) 1000000000000)),
    .box (0, 5, 7) true ((mkRat (-1195173441) 7812500000)),
    .box (0, 5, 8) true ((mkRat (-1776991347) 6250000000)),
    .box (0, 5, 9) true ((mkRat (-240515767) 1562500000)),
    .box (0, 6, 9) false ((mkRat (2959570803) 40000000000)),
    .box (0, 8, 9) false ((mkRat (3315707079) 50000000000)),
    .box (1, 2, 9) true ((mkRat (-15413340153) 50000000000)),
    .box (1, 3, 5) false ((mkRat (-307625285301) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-2798387063) 500000000000)),
    .box (1, 5, 6) true ((mkRat (-6257321517) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-6743491059) 15625000000)),
    .box (1, 5, 8) true ((mkRat (-107364308049) 250000000000)),
    .box (1, 5, 9) true ((mkRat (-14415786033) 50000000000)),
    .box (1, 6, 7) true ((mkRat (-3043714799) 125000000000)),
    .box (1, 6, 8) true ((mkRat (-98928868463) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (21219309327) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (-38560309569) 1000000000000)),
    .box (2, 4, 5) true ((mkRat (652392483) 62500000000)),
    .box (2, 4, 9) false ((mkRat (-42184502891) 250000000000)),
    .box (2, 5, 6) false ((mkRat (13251574653) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-8583831141) 125000000000)),
    .box (2, 5, 8) false ((mkRat (-31039918749) 500000000000)),
    .box (2, 5, 9) false ((mkRat (-10735746771) 250000000000)),
    .box (2, 6, 7) false ((mkRat (-48855755951) 250000000000)),
    .box (2, 6, 8) false ((mkRat (-125452739053) 1000000000000)),
    .box (2, 6, 9) false ((mkRat (-76276717887) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (-1170237337) 125000000000)),
    .box (3, 4, 5) true ((mkRat (-96523159003) 250000000000)),
    .box (3, 5, 8) false ((mkRat (-2073127561) 10000000000)),
    .box (3, 5, 9) false ((mkRat (-55425020141) 500000000000)),
    .box (3, 6, 8) false ((mkRat (-26540907739) 200000000000)),
    .box (3, 6, 9) false ((mkRat (-6557502453) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-6380002913) 15625000000)),
    .box (4, 5, 9) true ((mkRat (-13757707451) 62500000000)),
    .box (4, 6, 7) true ((mkRat (-129836449689) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (-16473177279) 500000000000)),
    .box (5, 6, 7) false ((mkRat (-12830938721) 125000000000)),
    .box (5, 7, 9) true ((mkRat (418985597) 6250000000)),
    .box (6, 8, 9) false ((mkRat (6417533147) 200000000000)),
    .capacity ⟨(1, 3, 8), [9], 6, ((1, 3, 6), false)⟩ true ((mkRat (62162147659) 100000000000)),
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (657298110419) 1000000000000))],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (175911) 250000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (2706038913) 7812500000))),
    (.floor (0, 1, 6) false, ((mkRat (31950539019) 125000000000))),
    (.floor (0, 1, 7) false, ((mkRat (3852274989) 6250000000))),
    (.floor (0, 1, 8) false, ((mkRat (23241185409) 50000000000))),
    (.cost (0, 2, 3) true [5], ((mkRat (279) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (175911) 250000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 8) true, ((mkRat (14741165889) 25000000000))),
    (.floor (0, 2, 9) true, ((mkRat (24790961319) 62500000000))),
    (.floor (0, 3, 4) true, ((mkRat (91670792361) 100000000000))),
    (.cost (0, 3, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 3, 6) true, ((mkRat (3369885359) 12500000000))),
    (.floor (0, 3, 8) true, ((mkRat (5073525301) 10000000000))),
    (.floor (0, 4, 5) false, ((mkRat (28747747093) 62500000000))),
    (.floor (0, 4, 6) false, ((mkRat (231321678053) 1000000000000))),
    (.floor (0, 4, 8) false, ((mkRat (225213) 500000))),
    (.floor (0, 4, 9) false, ((mkRat (521621043759) 1000000000000))),
    (.floor (0, 5, 6) true, ((mkRat (4822668671) 31250000000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (39717975543) 250000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (73153951577) 500000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 4, 5) false, ((mkRat (30811986703) 250000000000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 5, 8) true, ((mkRat (107364308049) 250000000000))),
    (.floor (2, 3, 4) true, ((mkRat (312505909567) 1000000000000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (96523159003) 250000000000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.floor (3, 5, 9) false, ((mkRat (55425020141) 500000000000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (226437) 250000))),
    (.cap (0, 1, 7) false .box, ((mkRat (226437) 250000))),
    (.cap (0, 1, 8) false .box, ((mkRat (18891412473) 25000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (8973924747) 25000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (226437) 250000))),
    (.cap (0, 2, 6) true .box, ((mkRat (142148770431) 250000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (967937733541) 1000000000000))),
    (.cap (0, 3, 5) false .box, ((mkRat (14419064139) 100000000000))),
    (.cap (0, 3, 6) true .box, ((mkRat (256891223783) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (158544625013) 200000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (611227634511) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (234087347959) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (74866166783) 100000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (186647451993) 250000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (29425504487) 50000000000))),
    (.cap (1, 3, 5) false .box, ((mkRat (2159340187) 3906250000))),
    (.cap (2, 3, 4) true .box, ((mkRat (53472100891) 100000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (31341674919) 100000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (570592196119) 1000000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (502391590289) 1000000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (210121172919) 500000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (756524392299) 1000000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (657298110419) 1000000000000)))], #[⟨.relation (.fan (0, 2, 6) 5), [34, 8, 19], ⟨areaIndex (0, 2, 6), true, ((mkRat (13613) 40000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [49, 18, 21], ⟨areaIndex (0, 4, 7), true, ((mkRat (707621) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [44, 39, 51], ⟨areaIndex (3, 5, 8), true, ((mkRat (5937) 20000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [73, 44, 51], ⟨areaIndex (3, 5, 9), false, ((mkRat (234243) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [8, 13, 76, 12, 56], ⟨areaIndex (0, 5, 6), true, ((mkRat (158019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [11, 20, 14, 16, 65], ⟨areaIndex (0, 3, 6), true, ((mkRat (67659) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [24, 81, 25, 11, 53], ⟨areaIndex (3, 4, 6), true, ((mkRat (137841) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [37, 0, 24, 14, 59], ⟨areaIndex (1, 3, 8), true, ((mkRat (69877) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [33, 11, 36, 6, 69], ⟨areaIndex (0, 3, 7), true, ((mkRat (305009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 8⟩), [37, 12, 78, 11, 71], ⟨areaIndex (0, 3, 8), true, ((mkRat (52239) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [38, 85, 44, 11, 72], ⟨areaIndex (0, 3, 9), true, ((mkRat (266397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 5, 7, 8⟩), [33, 78, 32, 42, 70], ⟨areaIndex (3, 5, 7), true, ((mkRat (723) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [37, 1, 28, 11, 65], ⟨areaIndex (1, 3, 4), true, ((mkRat (37133) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [82, 15, 45, 11, 71], ⟨areaIndex (0, 4, 6), true, ((mkRat (16283) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 7, 8⟩), [48, 15, 46, 17, 64], ⟨areaIndex (4, 5, 8), true, ((mkRat (379529) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [48, 26, 46, 28, 75], ⟨areaIndex (1, 4, 7), true, ((mkRat (115631) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [87, 15, 46, 12, 71], ⟨areaIndex (0, 5, 7), true, ((mkRat (41273) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [78, 15, 90, 12, 71], ⟨areaIndex (0, 5, 8), true, ((mkRat (150577) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [82, 20, 40, 89, 61], ⟨areaIndex (4, 6, 8), true, ((mkRat (6657) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 5, 9⟩), [44, 30, 83, 51, 73], ⟨areaIndex (1, 8, 9), true, ((mkRat (78447) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 5, 8⟩), [38, 51, 44, 47, 79], ⟨areaIndex (4, 8, 9), true, ((mkRat (36923) 250000))⟩⟩,
    ⟨.relation (.six 0 5 3 4 8 9), [96, 12, 44, 15, 38, 93, 72], ⟨areaIndex (0, 5, 9), true, ((mkRat (168233) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 4 5 7 8), [46, 20, 50, 89, 48, 80, 75], ⟨areaIndex (0, 6, 7), true, ((mkRat (46227) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [88, 98, 27, 84, 25, 77, 54], ⟨areaIndex (3, 4, 6), true, ((mkRat (141877) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 4 5 6), [26, 98, 45, 4, 27, 92, 64], ⟨areaIndex (1, 5, 6), true, ((mkRat (56069) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 8 9), [78, 21, 51, 84, 44, 92, 67], ⟨areaIndex (3, 5, 9), true, ((mkRat (3193) 25000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [11, 95, 38, 5, 86, 28, 66], ⟨areaIndex (1, 3, 8), true, ((mkRat (283729) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [88, 8, 11, 23, 1, 32, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (4757) 40000))⟩⟩,
    ⟨.relation (.six 3 5 0 4 6 8), [89, 78, 94, 12, 20, 35, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (34387) 200000))⟩⟩,
    ⟨.relation (.six 4 5 0 3 6 8), [40, 15, 20, 35, 85, 45, 75], ⟨areaIndex (0, 3, 6), true, ((mkRat (161889) 500000))⟩⟩,
    ⟨.relation (.six 4 5 0 3 6 8), [40, 15, 20, 35, 85, 45, 61], ⟨areaIndex (4, 5, 8), true, ((mkRat (414219) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 1 3 6 8), [25, 106, 40, 26, 102, 45, 71], ⟨areaIndex (1, 6, 8), true, ((mkRat (174021) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 6), [25, 18, 105, 29, 3, 38, 53], ⟨areaIndex (4, 6, 9), true, ((mkRat (14131) 125000))⟩⟩,
    ⟨.relation (.six 5 9 0 3 6 8), [105, 51, 40, 97, 20, 101, 62], ⟨areaIndex (5, 6, 9), true, ((mkRat (56089) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [6, 94, 31, 20, 7, 40, 59], ⟨areaIndex (2, 6, 8), true, ((mkRat (56163) 200000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 5), [35, 20, 15, 40, 12, 94, 59], ⟨areaIndex (5, 6, 8), true, ((mkRat (92833) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [6, 49, 31, 21, 7, 43, 59], ⟨areaIndex (2, 7, 9), true, ((mkRat (62219) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 5), [11, 51, 15, 44, 12, 96, 71], ⟨areaIndex (0, 8, 9), true, ((mkRat (248453) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [44, 86, 113], ⟨areaIndex (0, 3, 8), true, ((mkRat (12157) 20000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [46, 64, 15], ⟨areaIndex (0, 5, 7), true, ((mkRat (108807) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [94, 89, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (519953) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [21, 113, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (434453) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [99, 104, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (101703) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 44, 96], ⟨areaIndex (3, 4, 8), true, ((mkRat (83423) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [44, 101, 51], ⟨areaIndex (3, 5, 8), true, ((mkRat (7843) 25000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [45, 94, 111], ⟨areaIndex (4, 5, 8), true, ((mkRat (445091) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [45, 108, 109], ⟨areaIndex (4, 5, 9), true, ((mkRat (159113) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [53, 25, 105, 3, 11, 88], ⟨areaIndex (3, 4, 6), true, ((mkRat (147221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [53, 25, 105, 3, 116, 28, 119], ⟨areaIndex (4, 6, 8), true, ((mkRat (102381) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [53, 25, 105, 3, 18, 29, 38], ⟨areaIndex (4, 6, 9), true, ((mkRat (137009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 8, true⟩, [56, 32, 12, 8, 9, 114], ⟨areaIndex (0, 5, 8), true, ((mkRat (77563) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 9, true⟩, [56, 32, 12, 8, 10, 86], ⟨areaIndex (0, 5, 9), true, ((mkRat (85893) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 1, 4, true⟩, [56, 32, 12, 8, 1, 22, 88], ⟨areaIndex (1, 4, 5), true, ((mkRat (124453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 6, 8, true⟩, [56, 32, 12, 8, 20, 110, 40], ⟨areaIndex (5, 6, 8), true, ((mkRat (189849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 7, 9, false⟩, [56, 32, 12, 8, 21, 112, 43], ⟨areaIndex (5, 7, 9), true, ((mkRat (20229) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [57, 103, 15, 8, 84, 33, 36], ⟨areaIndex (3, 5, 7), true, ((mkRat (69967) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [62, 44, 113, 86, 1, 88, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (27601) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [62, 44, 113, 86, 116, 119], ⟨areaIndex (4, 8, 9), true, ((mkRat (10349) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 3, false⟩, [64, 49, 21, 18, 6, 31, 33], ⟨areaIndex (2, 3, 9), true, ((mkRat (5331) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 5, true⟩, [64, 49, 21, 18, 12, 118, 131], ⟨areaIndex (3, 5, 9), true, ((mkRat (75157) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 9, false⟩, [65, 124, 20, 89, 18, 113], ⟨areaIndex (0, 6, 9), true, ((mkRat (18907) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 5, true⟩, [65, 124, 20, 89, 12, 118, 120], ⟨areaIndex (3, 5, 6), true, ((mkRat (20879) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [65, 124, 20, 89, 84, 36, 42], ⟨areaIndex (3, 6, 7), true, ((mkRat (17409) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [65, 124, 20, 89, 115, 46, 50], ⟨areaIndex (5, 6, 7), true, ((mkRat (298153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [65, 124, 20, 89, 127, 122, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (71263) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [66, 125, 136, 89, 117, 48, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (155661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [68, 137, 100, 25, 132, 38, 122], ⟨areaIndex (4, 6, 9), true, ((mkRat (17183) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [71, 45, 137, 123, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (257901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [71, 45, 137, 123, 11, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (26809) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [71, 45, 137, 123, 72, 73], ⟨areaIndex (3, 6, 8), false, ((mkRat (24957) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [72, 133, 44, 38, 11, 114], ⟨areaIndex (0, 3, 9), true, ((mkRat (282217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [72, 133, 44, 38, 12, 15, 126], ⟨areaIndex (0, 5, 9), true, ((mkRat (100573) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 3, true⟩, [73, 51, 44, 135, 12, 62], ⟨areaIndex (0, 3, 9), false, ((mkRat (210641) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [73, 51, 44, 135, 88, 128, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (112249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 8, true⟩, [73, 51, 44, 135, 119, 121], ⟨areaIndex (4, 8, 9), true, ((mkRat (34469) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 6, 8, true⟩, [73, 51, 44, 135, 40, 129], ⟨areaIndex (6, 8, 9), true, ((mkRat (25939) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [107, 143, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (262461) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [44, 146, 113], ⟨areaIndex (0, 3, 8), true, ((mkRat (62367) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [124, 144, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (141463) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [123, 137, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (449011) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 44, 150], ⟨areaIndex (3, 4, 8), true, ((mkRat (71669) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [44, 135, 51], ⟨areaIndex (3, 5, 8), true, ((mkRat (168157) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [44, 41, 151], ⟨areaIndex (3, 6, 8), true, ((mkRat (72439) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [45, 124, 129], ⟨areaIndex (4, 5, 8), true, ((mkRat (487611) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [45, 142, 140], ⟨areaIndex (4, 5, 9), true, ((mkRat (37299) 100000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 9), [52, 130, 51], ⟨areaIndex (5, 7, 8), true, ((mkRat (57429) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [153, 15, 12, 154, 59], ⟨areaIndex (0, 5, 8), true, ((mkRat (70147) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [11, 20, 153, 144, 65], ⟨areaIndex (0, 3, 6), true, ((mkRat (168603) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [88, 163, 25, 11, 53], ⟨areaIndex (3, 4, 6), true, ((mkRat (149423) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [134, 11, 38, 6, 148], ⟨areaIndex (2, 3, 4), true, ((mkRat (87899) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [38, 153, 44, 11, 72], ⟨areaIndex (0, 3, 9), true, ((mkRat (142573) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [156, 1, 28, 11, 65], ⟨areaIndex (1, 3, 4), true, ((mkRat (158389) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 5, 7⟩), [46, 1, 91, 15, 64], ⟨areaIndex (1, 4, 5), true, ((mkRat (12573) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [164, 15, 45, 11, 71], ⟨areaIndex (0, 4, 6), true, ((mkRat (53973) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [131, 15, 46, 12, 71], ⟨areaIndex (0, 5, 7), true, ((mkRat (225917) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 7⟩), [45, 170, 15, 139, 74], ⟨areaIndex (0, 5, 6), true, ((mkRat (26131) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 9⟩), [156, 51, 44, 159, 73], ⟨areaIndex (4, 8, 9), true, ((mkRat (18721) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 5, 6, 9⟩), [44, 129, 158, 51, 73], ⟨areaIndex (6, 8, 9), true, ((mkRat (106137) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [167, 20, 27, 153, 25, 154, 55], ⟨areaIndex (3, 4, 6), true, ((mkRat (165889) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 5 6), [168, 20, 45, 152, 27, 162, 65], ⟨areaIndex (1, 5, 6), true, ((mkRat (124393) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [155, 20, 45, 153, 174, 162, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (105483) 500000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 5 8), [159, 25, 157, 27, 156, 175, 71], ⟨areaIndex (1, 6, 8), true, ((mkRat (53103) 250000))⟩⟩,
    ⟨.relation (.six 4 5 0 1 3 6), [0, 45, 25, 15, 163, 168, 71], ⟨areaIndex (0, 1, 6), true, ((mkRat (131979) 500000))⟩⟩,
    ⟨.relation (.six 4 5 0 3 6 8), [158, 15, 20, 155, 153, 45, 75], ⟨areaIndex (0, 3, 6), true, ((mkRat (354537) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 0 6 7 8), [141, 15, 117, 45, 20, 46, 75], ⟨areaIndex (0, 6, 7), true, ((mkRat (268591) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 5), [155, 20, 15, 158, 12, 124, 59], ⟨areaIndex (5, 6, 8), true, ((mkRat (100253) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [6, 49, 165, 21, 7, 43, 59], ⟨areaIndex (2, 7, 9), true, ((mkRat (64097) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 5), [11, 51, 15, 44, 12, 172, 71], ⟨areaIndex (0, 8, 9), true, ((mkRat (127447) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [25, 179, 178], ⟨areaIndex (0, 1, 3), true, ((mkRat (142299) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [38, 11, 148], ⟨areaIndex (0, 4, 9), true, ((mkRat (23537) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [44, 166, 183], ⟨areaIndex (0, 3, 8), true, ((mkRat (7913) 12500))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [21, 183, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (220447) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [174, 176, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (93971) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 44, 172], ⟨areaIndex (3, 4, 8), true, ((mkRat (37321) 100000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [44, 41, 173], ⟨areaIndex (3, 6, 8), true, ((mkRat (292137) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [45, 124, 181], ⟨areaIndex (4, 5, 8), true, ((mkRat (124567) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (8, 4, 1, 6, 3) true)) ⟨areaIndex (3, 4, 8), areaIndex (3, 6, 8), areaIndex (4, 6, 8), (mkRat (1023) 1000)⟩, [189, 145], ⟨areaIndex (4, 6, 8), true, ((mkRat (227533) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [53, 25, 179, 178, 185, 149, 38], ⟨areaIndex (4, 6, 9), true, ((mkRat (151403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 1, 4, true⟩, [56, 32, 12, 8, 1, 22, 167], ⟨areaIndex (1, 4, 5), true, ((mkRat (127007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 7, 9, false⟩, [56, 32, 12, 8, 21, 182, 43], ⟨areaIndex (5, 7, 9), true, ((mkRat (51059) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 7, false⟩, [58, 34, 171, 8, 84, 33, 138], ⟨areaIndex (3, 5, 7), true, ((mkRat (140939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 3, false⟩, [64, 49, 21, 185, 6, 165, 33], ⟨areaIndex (2, 3, 9), true, ((mkRat (68579) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 5, true⟩, [64, 49, 21, 185, 12, 188, 196], ⟨areaIndex (3, 5, 9), true, ((mkRat (40139) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 9, false⟩, [65, 192, 20, 169, 185, 183], ⟨areaIndex (0, 6, 9), true, ((mkRat (6599) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 5, true⟩, [65, 192, 20, 169, 12, 188, 157], ⟨areaIndex (3, 5, 6), true, ((mkRat (227519) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [65, 192, 20, 169, 84, 36, 42], ⟨areaIndex (3, 6, 7), true, ((mkRat (90269) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [65, 192, 20, 169, 170, 46, 161], ⟨areaIndex (5, 6, 7), true, ((mkRat (306133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [65, 192, 20, 169, 147, 160, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (20081) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [66, 193, 199, 169, 187, 48, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (3271) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [71, 45, 200, 174, 184, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (267471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [71, 45, 200, 174, 11, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (141569) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [71, 45, 200, 174, 72, 73], ⟨areaIndex (3, 6, 8), false, ((mkRat (3173) 8000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [72, 172, 44, 38, 11, 186], ⟨areaIndex (0, 3, 9), true, ((mkRat (1793) 6250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [72, 172, 44, 38, 12, 15, 162], ⟨areaIndex (0, 5, 9), true, ((mkRat (652) 3125))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [73, 51, 44, 198, 179, 171, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (176559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [73, 51, 44, 198, 167, 194, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (28749) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 8, true⟩, [73, 51, 44, 198, 189, 191], ⟨areaIndex (4, 8, 9), true, ((mkRat (96429) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 6, 8, true⟩, [73, 51, 44, 198, 190, 181], ⟨areaIndex (6, 8, 9), true, ((mkRat (54511) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [25, 179, 205], ⟨areaIndex (0, 1, 3), true, ((mkRat (11172) 15625))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [177, 205, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (572883) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [44, 208, 183], ⟨areaIndex (0, 3, 8), true, ((mkRat (317387) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [192, 206, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (603671) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [193, 206, 210], ⟨areaIndex (0, 4, 9), true, ((mkRat (6111) 10000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [174, 200, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (60801) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 44, 212], ⟨areaIndex (3, 4, 8), true, ((mkRat (189429) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [44, 198, 51], ⟨areaIndex (3, 5, 8), true, ((mkRat (86639) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [44, 41, 213], ⟨areaIndex (3, 6, 8), true, ((mkRat (147511) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [45, 192, 181], ⟨areaIndex (4, 5, 8), true, ((mkRat (521039) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [45, 193, 203], ⟨areaIndex (4, 5, 9), true, ((mkRat (405051) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 9), [52, 195, 51], ⟨areaIndex (5, 7, 8), true, ((mkRat (144059) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [11, 180, 84, 206, 64], ⟨areaIndex (0, 3, 6), true, ((mkRat (355187) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [11, 21, 84, 218, 64], ⟨areaIndex (0, 3, 9), true, ((mkRat (29011) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [197, 11, 38, 6, 148], ⟨areaIndex (2, 3, 4), true, ((mkRat (72009) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [220, 1, 28, 11, 65], ⟨areaIndex (1, 3, 4), true, ((mkRat (160937) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [196, 15, 46, 12, 71], ⟨areaIndex (0, 5, 7), true, ((mkRat (226727) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [221, 15, 223, 12, 71], ⟨areaIndex (0, 5, 8), true, ((mkRat (5692) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 7⟩), [45, 230, 15, 202, 74], ⟨areaIndex (0, 5, 6), true, ((mkRat (213999) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 9⟩), [220, 51, 44, 223, 73], ⟨areaIndex (4, 8, 9), true, ((mkRat (199147) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 5, 6, 9⟩), [44, 181, 222, 51, 73], ⟨areaIndex (6, 8, 9), true, ((mkRat (5483) 50000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [229, 20, 27, 216, 25, 217, 55], ⟨areaIndex (3, 4, 6), true, ((mkRat (2691) 15625))⟩⟩,
    ⟨.relation (.six 0 8 1 4 5 6), [194, 20, 45, 215, 27, 231, 65], ⟨areaIndex (1, 5, 6), true, ((mkRat (132193) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 5 8), [223, 25, 221, 27, 220, 236, 71], ⟨areaIndex (1, 6, 8), true, ((mkRat (11459) 50000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [229, 8, 11, 23, 1, 32, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (60099) 500000))⟩⟩,
    ⟨.relation (.six 4 5 0 1 3 6), [214, 45, 25, 15, 226, 194, 71], ⟨areaIndex (0, 1, 6), true, ((mkRat (270567) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 0 3 6 8), [222, 15, 20, 219, 216, 45, 75], ⟨areaIndex (0, 3, 6), true, ((mkRat (91271) 250000))⟩⟩,
    ⟨.relation (.six 4 5 0 6 7 8), [204, 15, 187, 45, 20, 46, 75], ⟨areaIndex (0, 6, 7), true, ((mkRat (275023) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 5), [219, 20, 15, 222, 12, 192, 59], ⟨areaIndex (5, 6, 8), true, ((mkRat (20879) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [6, 49, 228, 21, 7, 43, 59], ⟨areaIndex (2, 7, 9), true, ((mkRat (64503) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 5), [11, 51, 15, 44, 12, 233, 71], ⟨areaIndex (0, 8, 9), true, ((mkRat (6421) 25000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [25, 240, 239], ⟨areaIndex (0, 1, 3), true, ((mkRat (728651) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [44, 227, 244], ⟨areaIndex (0, 3, 8), true, ((mkRat (12799) 20000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 8)), [64, 217, 187], ⟨areaIndex (4, 7, 8), true, ((mkRat (21643) 200000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [21, 244, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (11071) 25000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [235, 200, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (492743) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 44, 233], ⟨areaIndex (3, 4, 8), true, ((mkRat (385147) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [44, 41, 234], ⟨areaIndex (3, 6, 8), true, ((mkRat (14783) 50000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [45, 192, 242], ⟨areaIndex (4, 5, 8), true, ((mkRat (529323) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (8, 4, 1, 6, 3) true)) ⟨areaIndex (3, 4, 8), areaIndex (3, 6, 8), areaIndex (4, 6, 8), (mkRat (1023) 1000)⟩, [250, 207], ⟨areaIndex (4, 6, 8), true, ((mkRat (117911) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [53, 25, 240, 239, 218, 211, 38], ⟨areaIndex (4, 6, 9), true, ((mkRat (155063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 1, 4, true⟩, [56, 32, 12, 8, 1, 22, 229], ⟨areaIndex (1, 4, 5), true, ((mkRat (127667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 7, 9, false⟩, [56, 32, 12, 8, 21, 243, 43], ⟨areaIndex (5, 7, 9), true, ((mkRat (12791) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 7, false⟩, [58, 34, 232, 8, 84, 33, 201], ⟨areaIndex (3, 5, 7), true, ((mkRat (70997) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 3, false⟩, [64, 49, 21, 218, 6, 228, 33], ⟨areaIndex (2, 3, 9), true, ((mkRat (137997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 5, true⟩, [64, 49, 21, 218, 12, 249, 257], ⟨areaIndex (3, 5, 9), true, ((mkRat (82339) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 5, true⟩, [65, 253, 20, 206, 12, 249, 221], ⟨areaIndex (3, 5, 6), true, ((mkRat (238549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [65, 253, 20, 206, 84, 36, 42], ⟨areaIndex (3, 6, 7), true, ((mkRat (91443) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [65, 253, 20, 206, 230, 46, 225], ⟨areaIndex (5, 6, 7), true, ((mkRat (30799) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [65, 253, 20, 206, 209, 224, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (168189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [66, 254, 210, 206, 248, 247, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (84629) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [68, 260, 236, 25, 28, 250, 252], ⟨areaIndex (4, 6, 8), true, ((mkRat (236269) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [71, 45, 260, 235, 245, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (6827) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, true⟩, [71, 45, 260, 235, 59, 12], ⟨areaIndex (0, 3, 6), false, ((mkRat (489949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [71, 45, 260, 235, 11, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (57649) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [71, 45, 260, 235, 72, 73], ⟨areaIndex (3, 6, 8), false, ((mkRat (395713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [72, 233, 44, 38, 12, 15, 231], ⟨areaIndex (0, 5, 9), true, ((mkRat (211149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [73, 51, 44, 259, 240, 232, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (179989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [73, 51, 44, 259, 229, 255, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (57853) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 8, true⟩, [73, 51, 44, 259, 250, 252], ⟨areaIndex (4, 8, 9), true, ((mkRat (202373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 6, 8, true⟩, [73, 51, 44, 259, 251, 242], ⟨areaIndex (6, 8, 9), true, ((mkRat (22327) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [25, 240, 266], ⟨areaIndex (0, 1, 3), true, ((mkRat (182791) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [237, 266, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (29763) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [265, 268, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (308757) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [254, 268, 271], ⟨areaIndex (0, 4, 9), true, ((mkRat (623297) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [235, 260, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (503773) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 44, 273], ⟨areaIndex (3, 4, 8), true, ((mkRat (388373) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [44, 259, 51], ⟨areaIndex (3, 5, 8), true, ((mkRat (175339) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [44, 41, 274], ⟨areaIndex (3, 6, 8), true, ((mkRat (59527) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [45, 265, 242], ⟨areaIndex (4, 5, 8), true, ((mkRat (538059) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [45, 254, 263], ⟨areaIndex (4, 5, 9), true, ((mkRat (104063) 250000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 9), [52, 256, 51], ⟨areaIndex (5, 7, 8), true, ((mkRat (36041) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [11, 21, 84, 278, 64], ⟨areaIndex (0, 3, 9), true, ((mkRat (294083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [258, 11, 38, 6, 148], ⟨areaIndex (2, 3, 4), true, ((mkRat (361871) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [280, 1, 28, 11, 65], ⟨areaIndex (1, 3, 4), true, ((mkRat (162119) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [238, 12, 279, 8, 63], ⟨areaIndex (2, 3, 5), true, ((mkRat (47469) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [257, 15, 46, 12, 71], ⟨areaIndex (0, 5, 7), true, ((mkRat (227577) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [281, 15, 283, 12, 71], ⟨areaIndex (0, 5, 8), true, ((mkRat (23149) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 7⟩), [45, 290, 15, 262, 74], ⟨areaIndex (0, 5, 6), true, ((mkRat (3363) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 9⟩), [280, 51, 44, 283, 73], ⟨areaIndex (4, 8, 9), true, ((mkRat (10251) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 5, 6, 9⟩), [44, 242, 282, 51, 73], ⟨areaIndex (6, 8, 9), true, ((mkRat (14009) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [235, 21, 254, 84, 38, 241, 64], ⟨areaIndex (3, 6, 9), true, ((mkRat (23733) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [288, 20, 27, 246, 25, 277, 55], ⟨areaIndex (3, 4, 6), true, ((mkRat (17471) 100000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 5 6), [255, 20, 45, 276, 27, 291, 65], ⟨areaIndex (1, 5, 6), true, ((mkRat (33953) 250000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 5 8), [283, 25, 281, 27, 280, 297, 71], ⟨areaIndex (1, 6, 8), true, ((mkRat (118647) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [288, 8, 11, 23, 1, 289, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (120519) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [282, 8, 20, 289, 246, 34, 267], ⟨areaIndex (2, 5, 8), true, ((mkRat (195989) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 0 1 3 6), [275, 45, 25, 15, 240, 255, 71], ⟨areaIndex (0, 1, 6), true, ((mkRat (11033) 40000))⟩⟩,
    ⟨.relation (.six 4 5 0 3 6 8), [282, 15, 20, 279, 246, 45, 75], ⟨areaIndex (0, 3, 6), true, ((mkRat (185051) 500000))⟩⟩,
    ⟨.relation (.six 4 5 0 6 7 8), [264, 15, 248, 45, 20, 46, 75], ⟨areaIndex (0, 6, 7), true, ((mkRat (69823) 250000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 5), [279, 20, 15, 282, 12, 265, 59], ⟨areaIndex (5, 6, 8), true, ((mkRat (212539) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [6, 49, 287, 21, 7, 43, 59], ⟨areaIndex (2, 7, 9), true, ((mkRat (129181) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 5), [11, 51, 15, 44, 12, 293, 71], ⟨areaIndex (0, 8, 9), true, ((mkRat (257797) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [25, 302, 301], ⟨areaIndex (0, 1, 3), true, ((mkRat (738927) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 5)), [289, 8, 12], ⟨areaIndex (0, 2, 3), true, ((mkRat (140469) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [300, 8, 291], ⟨areaIndex (0, 2, 8), true, ((mkRat (659373) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [279, 59, 60], ⟨areaIndex (0, 4, 5), false, ((mkRat (152089) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [269, 267, 20], ⟨areaIndex (0, 3, 8), false, ((mkRat (396331) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [44, 286, 306], ⟨areaIndex (0, 3, 8), true, ((mkRat (8061) 12500))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 8)), [64, 277, 248], ⟨areaIndex (4, 7, 8), true, ((mkRat (31001) 250000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [21, 306, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (443797) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [296, 260, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (506259) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 44, 293], ⟨areaIndex (3, 4, 8), true, ((mkRat (19551) 50000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [44, 295, 294], ⟨areaIndex (3, 6, 8), true, ((mkRat (75001) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [45, 265, 304], ⟨areaIndex (4, 5, 8), true, ((mkRat (33863) 62500))⟩⟩,
    ⟨.support (.relation (.supportPent (8, 4, 1, 6, 3) true)) ⟨areaIndex (3, 4, 8), areaIndex (3, 6, 8), areaIndex (4, 6, 8), (mkRat (1023) 1000)⟩, [316, 269], ⟨areaIndex (4, 6, 8), true, ((mkRat (239767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [53, 25, 302, 301, 278, 272, 38], ⟨areaIndex (4, 6, 9), true, ((mkRat (156727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 1, 4, true⟩, [56, 289, 12, 8, 1, 22, 288], ⟨areaIndex (1, 4, 5), true, ((mkRat (127973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 7, 9, false⟩, [56, 289, 12, 8, 21, 305, 43], ⟨areaIndex (5, 7, 9), true, ((mkRat (102373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 7, false⟩, [58, 34, 292, 8, 84, 33, 261], ⟨areaIndex (3, 5, 7), true, ((mkRat (71189) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 5, true⟩, [64, 49, 21, 278, 12, 315, 323], ⟨areaIndex (3, 5, 9), true, ((mkRat (83457) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 5, true⟩, [65, 319, 20, 268, 12, 315, 281], ⟨areaIndex (3, 5, 6), true, ((mkRat (48709) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [65, 319, 20, 268, 84, 36, 42], ⟨areaIndex (3, 6, 7), true, ((mkRat (184003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [65, 319, 20, 268, 290, 46, 285], ⟨areaIndex (5, 6, 7), true, ((mkRat (154453) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [65, 319, 20, 268, 270, 284, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (170993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [66, 320, 271, 268, 314, 313, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (34823) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [68, 325, 297, 25, 28, 316, 318], ⟨areaIndex (4, 6, 8), true, ((mkRat (60431) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [68, 325, 297, 25, 272, 38, 284], ⟨areaIndex (4, 6, 9), true, ((mkRat (78693) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [71, 45, 325, 296, 307, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (275859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, true⟩, [71, 45, 325, 296, 59, 12], ⟨areaIndex (0, 3, 6), false, ((mkRat (242663) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [71, 45, 325, 296, 11, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (290249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [71, 45, 325, 296, 72, 73], ⟨areaIndex (3, 6, 8), false, ((mkRat (79071) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, true⟩, [71, 45, 325, 296, 36, 46], ⟨areaIndex (4, 6, 7), true, ((mkRat (25797) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [72, 293, 44, 38, 12, 15, 291], ⟨areaIndex (0, 5, 9), true, ((mkRat (106139) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [72, 293, 44, 38, 25, 27, 298], ⟨areaIndex (1, 6, 9), true, ((mkRat (11971) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 3, true⟩, [73, 51, 44, 324, 12, 311], ⟨areaIndex (0, 3, 9), false, ((mkRat (6582) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [73, 51, 44, 324, 302, 292, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (45343) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [73, 51, 44, 324, 288, 321, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (23207) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 8, true⟩, [73, 51, 44, 324, 316, 318], ⟨areaIndex (4, 8, 9), true, ((mkRat (41287) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 6, 8, true⟩, [73, 51, 44, 324, 317, 304], ⟨areaIndex (6, 8, 9), true, ((mkRat (56713) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [25, 302, 332], ⟨areaIndex (0, 1, 3), true, ((mkRat (738961) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [298, 332, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (606153) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [64, 336, 303], ⟨areaIndex (0, 4, 6), false, ((mkRat (24943) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [330, 334, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (624973) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [331, 334, 340], ⟨areaIndex (0, 4, 9), true, ((mkRat (629007) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [296, 325, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (102251) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 44, 342], ⟨areaIndex (3, 4, 8), true, ((mkRat (78487) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [44, 324, 51], ⟨areaIndex (3, 5, 8), true, ((mkRat (176457) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [44, 295, 343], ⟨areaIndex (3, 6, 8), true, ((mkRat (150679) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [45, 330, 304], ⟨areaIndex (4, 5, 8), true, ((mkRat (547263) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [45, 331, 328], ⟨areaIndex (4, 5, 9), true, ((mkRat (421379) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 9), [52, 322, 51], ⟨areaIndex (5, 7, 8), true, ((mkRat (288373) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [339, 64, 11, 21, 348], ⟨areaIndex (0, 3, 7), false, ((mkRat (491539) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [33, 11, 36, 308, 69], ⟨areaIndex (0, 3, 7), true, ((mkRat (15301) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [33, 312, 42, 308, 356], ⟨areaIndex (2, 3, 8), true, ((mkRat (87583) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [350, 1, 28, 11, 65], ⟨areaIndex (1, 3, 4), true, ((mkRat (162623) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 5, 6⟩), [45, 1, 27, 15, 346], ⟨areaIndex (1, 4, 5), true, ((mkRat (128857) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [299, 12, 349, 8, 310], ⟨areaIndex (2, 3, 5), true, ((mkRat (96579) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [323, 15, 46, 12, 71], ⟨areaIndex (0, 5, 7), true, ((mkRat (227887) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [351, 15, 353, 12, 71], ⟨areaIndex (0, 5, 8), true, ((mkRat (373687) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 7⟩), [45, 362, 15, 327, 74], ⟨areaIndex (0, 5, 6), true, ((mkRat (215827) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 9⟩), [350, 51, 44, 353, 73], ⟨areaIndex (4, 8, 9), true, ((mkRat (41591) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 5, 6, 9⟩), [44, 304, 352, 51, 73], ⟨areaIndex (6, 8, 9), true, ((mkRat (4549) 40000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [296, 21, 331, 357, 38, 303, 64], ⟨areaIndex (3, 6, 9), true, ((mkRat (96529) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [359, 20, 27, 312, 25, 347, 55], ⟨areaIndex (3, 4, 6), true, ((mkRat (176297) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 5 6), [360, 20, 45, 345, 27, 363, 65], ⟨areaIndex (1, 5, 6), true, ((mkRat (34431) 250000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 5 8), [353, 25, 351, 27, 350, 369, 71], ⟨areaIndex (1, 6, 8), true, ((mkRat (1509) 6250))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [359, 8, 11, 23, 1, 361, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (120739) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [352, 8, 20, 361, 312, 34, 333], ⟨areaIndex (2, 5, 8), true, ((mkRat (49957) 250000))⟩⟩,
    ⟨.relation (.six 4 5 0 1 3 6), [344, 45, 25, 15, 302, 360, 71], ⟨areaIndex (0, 1, 6), true, ((mkRat (278991) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 0 3 6 8), [352, 15, 20, 349, 312, 45, 75], ⟨areaIndex (0, 3, 6), true, ((mkRat (374463) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 0 6 7 8), [329, 15, 314, 45, 20, 46, 75], ⟨areaIndex (0, 6, 7), true, ((mkRat (282827) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 5), [349, 20, 15, 352, 12, 330, 59], ⟨areaIndex (5, 6, 8), true, ((mkRat (215551) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 8), [308, 52, 358, 21, 309, 43, 311], ⟨areaIndex (2, 7, 9), true, ((mkRat (65437) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 5), [11, 51, 15, 44, 12, 365, 71], ⟨areaIndex (0, 8, 9), true, ((mkRat (64569) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [25, 374, 373], ⟨areaIndex (0, 1, 3), true, ((mkRat (373227) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [370, 373, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (613431) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 5)), [361, 8, 12], ⟨areaIndex (0, 2, 3), true, ((mkRat (282579) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [372, 8, 363], ⟨areaIndex (0, 2, 8), true, ((mkRat (133303) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [349, 59, 60], ⟨areaIndex (0, 4, 5), false, ((mkRat (300437) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [335, 333, 20], ⟨areaIndex (0, 3, 8), false, ((mkRat (787681) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 8)), [64, 347, 314], ⟨areaIndex (4, 7, 8), true, ((mkRat (6621) 50000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [21, 378, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (111069) 250000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 9)), [369, 338, 328], ⟨areaIndex (1, 5, 9), true, ((mkRat (428427) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [368, 325, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (256421) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 44, 365], ⟨areaIndex (3, 4, 8), true, ((mkRat (78791) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [44, 367, 366], ⟨areaIndex (3, 6, 8), true, ((mkRat (151627) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [45, 330, 376], ⟨areaIndex (4, 5, 8), true, ((mkRat (22011) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [53, 25, 374, 373, 348, 341, 38], ⟨areaIndex (4, 6, 9), true, ((mkRat (157559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 9, false⟩, [55, 370, 20, 373, 337, 387, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (21549) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 7, 9, false⟩, [56, 361, 12, 8, 21, 377, 43], ⟨areaIndex (5, 7, 9), true, ((mkRat (25703) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 7, false⟩, [58, 34, 364, 8, 357, 33, 326], ⟨areaIndex (3, 5, 7), true, ((mkRat (71363) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 3, false⟩, [64, 49, 21, 348, 11, 357], ⟨areaIndex (0, 3, 9), true, ((mkRat (148311) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 5, true⟩, [64, 49, 21, 348, 12, 388, 395], ⟨areaIndex (3, 5, 9), true, ((mkRat (168103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 5, true⟩, [65, 330, 20, 334, 12, 388, 351], ⟨areaIndex (3, 5, 6), true, ((mkRat (245919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [65, 330, 20, 334, 357, 36, 42], ⟨areaIndex (3, 6, 7), true, ((mkRat (46221) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [65, 330, 20, 334, 362, 46, 355], ⟨areaIndex (5, 6, 7), true, ((mkRat (154619) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [66, 392, 340, 334, 386, 385, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (176709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [68, 398, 369, 25, 28, 389, 391], ⟨areaIndex (4, 6, 8), true, ((mkRat (244911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [68, 398, 369, 25, 341, 38, 354], ⟨areaIndex (4, 6, 9), true, ((mkRat (158493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, true⟩, [71, 45, 398, 368, 59, 12], ⟨areaIndex (0, 3, 6), false, ((mkRat (3859) 8000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [71, 45, 398, 368, 11, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (36441) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [71, 45, 398, 368, 72, 73], ⟨areaIndex (3, 6, 8), false, ((mkRat (197563) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, true⟩, [71, 45, 398, 368, 36, 46], ⟨areaIndex (4, 6, 7), true, ((mkRat (2599) 10000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [72, 365, 44, 38, 12, 15, 363], ⟨areaIndex (0, 5, 9), true, ((mkRat (212889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [72, 365, 44, 38, 25, 27, 370], ⟨areaIndex (1, 6, 9), true, ((mkRat (60239) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 3, true⟩, [73, 51, 44, 397, 12, 384], ⟨areaIndex (0, 3, 9), false, ((mkRat (52309) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [73, 51, 44, 397, 374, 364, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (182469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [73, 51, 44, 397, 359, 360, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (58171) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 8, true⟩, [73, 51, 44, 397, 389, 391], ⟨areaIndex (4, 8, 9), true, ((mkRat (104479) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 6, 8, true⟩, [73, 51, 44, 397, 390, 376], ⟨areaIndex (6, 8, 9), true, ((mkRat (28703) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [44, 396, 378], ⟨areaIndex (0, 3, 8), true, ((mkRat (323949) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [64, 407, 375], ⟨areaIndex (0, 4, 6), false, ((mkRat (393623) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [402, 405, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (629439) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [403, 405, 411], ⟨areaIndex (0, 4, 9), true, ((mkRat (63249) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [368, 398, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (32201) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 44, 413], ⟨areaIndex (3, 4, 8), true, ((mkRat (197479) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [44, 397, 51], ⟨areaIndex (3, 5, 8), true, ((mkRat (354103) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [44, 367, 414], ⟨areaIndex (3, 6, 8), true, ((mkRat (304341) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [45, 402, 376], ⟨areaIndex (4, 5, 8), true, ((mkRat (276731) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [45, 403, 393], ⟨areaIndex (4, 5, 9), true, ((mkRat (84777) 200000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 9), [52, 394, 51], ⟨areaIndex (5, 7, 8), true, ((mkRat (72203) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [410, 64, 11, 21, 418], ⟨areaIndex (0, 3, 7), false, ((mkRat (484723) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [33, 11, 36, 381, 69], ⟨areaIndex (0, 3, 7), true, ((mkRat (76719) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [33, 415, 42, 381, 426], ⟨areaIndex (2, 3, 8), true, ((mkRat (178523) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [420, 1, 28, 11, 65], ⟨areaIndex (1, 3, 4), true, ((mkRat (162937) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 5, 6⟩), [45, 1, 27, 15, 416], ⟨areaIndex (1, 4, 5), true, ((mkRat (65323) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [371, 12, 419, 8, 383], ⟨areaIndex (2, 3, 5), true, ((mkRat (98429) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [395, 15, 46, 12, 71], ⟨areaIndex (0, 5, 7), true, ((mkRat (228167) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [421, 15, 423, 12, 71], ⟨areaIndex (0, 5, 8), true, ((mkRat (46957) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 7⟩), [45, 432, 15, 400, 74], ⟨areaIndex (0, 5, 6), true, ((mkRat (3376) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 9⟩), [420, 51, 44, 423, 73], ⟨areaIndex (4, 8, 9), true, ((mkRat (104943) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 5, 6, 9⟩), [44, 376, 422, 51, 73], ⟨areaIndex (6, 8, 9), true, ((mkRat (28763) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [368, 21, 403, 427, 38, 375, 64], ⟨areaIndex (3, 6, 9), true, ((mkRat (19509) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [429, 20, 27, 415, 25, 417, 55], ⟨areaIndex (3, 4, 6), true, ((mkRat (177257) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 5 6), [430, 20, 45, 380, 27, 433, 65], ⟨areaIndex (1, 5, 6), true, ((mkRat (27819) 200000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 5 8), [423, 25, 421, 27, 420, 439, 71], ⟨areaIndex (1, 6, 8), true, ((mkRat (122101) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [429, 8, 11, 23, 1, 431, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (120961) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [422, 8, 20, 431, 415, 34, 404], ⟨areaIndex (2, 5, 8), true, ((mkRat (50641) 250000))⟩⟩,
    ⟨.relation (.six 4 5 0 1 3 6), [379, 45, 25, 15, 374, 430, 71], ⟨areaIndex (0, 1, 6), true, ((mkRat (282371) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 0 3 6 8), [422, 15, 20, 419, 415, 45, 75], ⟨areaIndex (0, 3, 6), true, ((mkRat (188769) 500000))⟩⟩,
    ⟨.relation (.six 4 5 0 6 7 8), [401, 15, 386, 45, 20, 46, 75], ⟨areaIndex (0, 6, 7), true, ((mkRat (28471) 100000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 5), [419, 20, 15, 422, 12, 402, 59], ⟨areaIndex (5, 6, 8), true, ((mkRat (27207) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 8), [381, 52, 428, 21, 382, 43, 384], ⟨areaIndex (2, 7, 9), true, ((mkRat (26627) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 5), [11, 51, 15, 44, 12, 435, 71], ⟨areaIndex (0, 8, 9), true, ((mkRat (25859) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [25, 444, 443], ⟨areaIndex (0, 1, 3), true, ((mkRat (752909) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [440, 443, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (619573) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 5)), [431, 8, 12], ⟨areaIndex (0, 2, 3), true, ((mkRat (284429) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [442, 8, 433], ⟨areaIndex (0, 2, 8), true, ((mkRat (33561) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [419, 59, 60], ⟨areaIndex (0, 4, 5), false, ((mkRat (596913) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [406, 404, 20], ⟨areaIndex (0, 3, 8), false, ((mkRat (784501) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 8)), [64, 417, 386], ⟨areaIndex (4, 7, 8), true, ((mkRat (27473) 200000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [21, 448, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (44459) 100000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 9)), [439, 409, 393], ⟨areaIndex (1, 5, 9), true, ((mkRat (86393) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [438, 398, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (32261) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 44, 435], ⟨areaIndex (3, 4, 8), true, ((mkRat (197943) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [44, 437, 436], ⟨areaIndex (3, 6, 8), true, ((mkRat (305597) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [45, 402, 446], ⟨areaIndex (4, 5, 8), true, ((mkRat (555567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 9, false⟩, [55, 440, 20, 443, 408, 457, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (173461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 7, 9, false⟩, [56, 431, 12, 8, 21, 447, 43], ⟨areaIndex (5, 7, 9), true, ((mkRat (51699) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 7, false⟩, [58, 34, 434, 8, 427, 33, 399], ⟨areaIndex (3, 5, 7), true, ((mkRat (14301) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 3, false⟩, [64, 49, 21, 418, 11, 427], ⟨areaIndex (0, 3, 9), true, ((mkRat (298339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 5, true⟩, [64, 49, 21, 418, 12, 458, 464], ⟨areaIndex (3, 5, 9), true, ((mkRat (168811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 5, true⟩, [65, 402, 20, 405, 12, 458, 421], ⟨areaIndex (3, 5, 6), true, ((mkRat (6181) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [65, 402, 20, 405, 427, 36, 42], ⟨areaIndex (3, 6, 7), true, ((mkRat (18607) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [65, 402, 20, 405, 432, 46, 425], ⟨areaIndex (5, 6, 7), true, ((mkRat (19353) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [66, 403, 411, 405, 456, 455, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (178481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [68, 467, 439, 25, 28, 459, 461], ⟨areaIndex (4, 6, 8), true, ((mkRat (123517) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [68, 467, 439, 25, 412, 38, 424], ⟨areaIndex (4, 6, 9), true, ((mkRat (159107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, true⟩, [71, 45, 467, 438, 59, 12], ⟨areaIndex (0, 3, 6), false, ((mkRat (48059) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [71, 45, 467, 438, 11, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (146151) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [71, 45, 467, 438, 72, 73], ⟨areaIndex (3, 6, 8), false, ((mkRat (98747) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, true⟩, [71, 45, 467, 438, 36, 46], ⟨areaIndex (4, 6, 7), true, ((mkRat (261067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [72, 435, 44, 38, 12, 15, 433], ⟨areaIndex (0, 5, 9), true, ((mkRat (106627) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [72, 435, 44, 38, 25, 27, 440], ⟨areaIndex (1, 6, 9), true, ((mkRat (120989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 3, true⟩, [73, 51, 44, 466, 12, 454], ⟨areaIndex (0, 3, 9), false, ((mkRat (416699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [73, 51, 44, 466, 444, 434, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (91601) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [73, 51, 44, 466, 429, 430, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (14601) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 8, true⟩, [73, 51, 44, 466, 459, 461], ⟨areaIndex (4, 8, 9), true, ((mkRat (210557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 6, 8, true⟩, [73, 51, 44, 466, 460, 446], ⟨areaIndex (6, 8, 9), true, ((mkRat (28949) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [44, 465, 448], ⟨areaIndex (0, 3, 8), true, ((mkRat (649929) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [64, 476, 445], ⟨areaIndex (0, 4, 6), false, ((mkRat (390573) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [471, 474, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (39521) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [472, 474, 480], ⟨areaIndex (0, 4, 9), true, ((mkRat (634611) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [438, 467, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (517497) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 44, 482], ⟨areaIndex (3, 4, 8), true, ((mkRat (396557) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [44, 466, 51], ⟨areaIndex (3, 5, 8), true, ((mkRat (354811) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [44, 437, 483], ⟨areaIndex (3, 6, 8), true, ((mkRat (306341) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [45, 471, 446], ⟨areaIndex (4, 5, 8), true, ((mkRat (55769) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [45, 472, 462], ⟨areaIndex (4, 5, 9), true, ((mkRat (13299) 31250))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 9), [52, 463, 51], ⟨areaIndex (5, 7, 8), true, ((mkRat (144699) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [479, 64, 11, 21, 487], ⟨areaIndex (0, 3, 7), false, ((mkRat (480487) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [33, 11, 36, 451, 69], ⟨areaIndex (0, 3, 7), true, ((mkRat (307841) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [33, 484, 42, 451, 495], ⟨areaIndex (2, 3, 8), true, ((mkRat (11303) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [489, 1, 28, 11, 65], ⟨areaIndex (1, 3, 4), true, ((mkRat (32627) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 5, 6⟩), [45, 1, 27, 15, 485], ⟨areaIndex (1, 4, 5), true, ((mkRat (131667) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [441, 12, 488, 8, 453], ⟨areaIndex (2, 3, 5), true, ((mkRat (6217) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [464, 15, 46, 12, 71], ⟨areaIndex (0, 5, 7), true, ((mkRat (57099) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [490, 15, 492, 12, 71], ⟨areaIndex (0, 5, 8), true, ((mkRat (94229) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 7⟩), [45, 501, 15, 469, 74], ⟨areaIndex (0, 5, 6), true, ((mkRat (216341) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 9⟩), [489, 51, 44, 492, 73], ⟨areaIndex (4, 8, 9), true, ((mkRat (8447) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 5, 6, 9⟩), [44, 446, 491, 51, 73], ⟨areaIndex (6, 8, 9), true, ((mkRat (2899) 25000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [438, 21, 472, 496, 38, 445, 64], ⟨areaIndex (3, 6, 9), true, ((mkRat (6137) 62500))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [498, 20, 27, 484, 25, 486, 55], ⟨areaIndex (3, 4, 6), true, ((mkRat (177887) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 5 6), [499, 20, 45, 450, 27, 502, 65], ⟨areaIndex (1, 5, 6), true, ((mkRat (140141) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 5 8), [492, 25, 490, 27, 489, 508, 71], ⟨areaIndex (1, 6, 8), true, ((mkRat (61531) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [498, 8, 11, 23, 1, 500, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (121089) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [491, 8, 20, 500, 484, 34, 473], ⟨areaIndex (2, 5, 8), true, ((mkRat (102149) 500000))⟩⟩,
    ⟨.relation (.six 4 5 0 1 3 6), [449, 45, 25, 15, 444, 499, 71], ⟨areaIndex (0, 1, 6), true, ((mkRat (284803) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 0 3 6 8), [491, 15, 20, 488, 484, 45, 75], ⟨areaIndex (0, 3, 6), true, ((mkRat (94887) 250000))⟩⟩,
    ⟨.relation (.six 4 5 0 6 7 8), [470, 15, 456, 45, 20, 46, 75], ⟨areaIndex (0, 6, 7), true, ((mkRat (142997) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 5), [488, 20, 15, 491, 12, 471, 59], ⟨areaIndex (5, 6, 8), true, ((mkRat (219029) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 8), [451, 52, 497, 21, 452, 43, 454], ⟨areaIndex (2, 7, 9), true, ((mkRat (134727) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 5), [11, 51, 15, 44, 12, 504, 71], ⟨areaIndex (0, 8, 9), true, ((mkRat (647) 2500))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [25, 513, 512], ⟨areaIndex (0, 1, 3), true, ((mkRat (757351) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [509, 512, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (623927) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 5)), [500, 8, 12], ⟨areaIndex (0, 2, 3), true, ((mkRat (8921) 31250))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [511, 8, 502], ⟨areaIndex (0, 2, 8), true, ((mkRat (337107) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [488, 59, 60], ⟨areaIndex (0, 4, 5), false, ((mkRat (74329) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [475, 473, 20], ⟨areaIndex (0, 3, 8), false, ((mkRat (391289) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 8)), [64, 486, 456], ⟨areaIndex (4, 7, 8), true, ((mkRat (4393) 31250))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [21, 517, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (278) 625))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 9)), [508, 478, 462], ⟨areaIndex (1, 5, 9), true, ((mkRat (434591) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [507, 467, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (518127) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 44, 504], ⟨areaIndex (3, 4, 8), true, ((mkRat (15887) 40000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [44, 506, 505], ⟨areaIndex (3, 6, 8), true, ((mkRat (19197) 62500))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [45, 471, 515], ⟨areaIndex (4, 5, 8), true, ((mkRat (559063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 9, false⟩, [55, 509, 20, 512, 477, 526, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (2722) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 7, 9, false⟩, [56, 500, 12, 8, 21, 516, 43], ⟨areaIndex (5, 7, 9), true, ((mkRat (10381) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 7, false⟩, [58, 34, 503, 8, 496, 33, 468], ⟨areaIndex (3, 5, 7), true, ((mkRat (71681) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 3, false⟩, [64, 49, 21, 487, 11, 496], ⟨areaIndex (0, 3, 9), true, ((mkRat (37461) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 5, true⟩, [64, 49, 21, 487, 12, 527, 533], ⟨areaIndex (3, 5, 9), true, ((mkRat (169357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 5, true⟩, [65, 471, 20, 474, 12, 527, 490], ⟨areaIndex (3, 5, 6), true, ((mkRat (248029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [65, 471, 20, 474, 496, 36, 42], ⟨areaIndex (3, 6, 7), true, ((mkRat (37399) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [65, 471, 20, 474, 501, 46, 494], ⟨areaIndex (5, 6, 7), true, ((mkRat (310051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [66, 472, 480, 474, 525, 524, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (179647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [68, 536, 508, 25, 28, 528, 530], ⟨areaIndex (4, 6, 8), true, ((mkRat (124261) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [68, 536, 508, 25, 481, 38, 493], ⟨areaIndex (4, 6, 9), true, ((mkRat (9977) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, true⟩, [71, 45, 536, 507, 59, 12], ⟨areaIndex (0, 3, 6), false, ((mkRat (479419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [71, 45, 536, 507, 11, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (29281) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [71, 45, 536, 507, 72, 73], ⟨areaIndex (3, 6, 8), false, ((mkRat (394897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, true⟩, [71, 45, 536, 507, 36, 46], ⟨areaIndex (4, 6, 7), true, ((mkRat (130917) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [72, 504, 44, 38, 12, 15, 502], ⟨areaIndex (0, 5, 9), true, ((mkRat (213487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [72, 504, 44, 38, 25, 27, 509], ⟨areaIndex (1, 6, 9), true, ((mkRat (24269) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 3, true⟩, [73, 51, 44, 535, 12, 523], ⟨areaIndex (0, 3, 9), false, ((mkRat (415627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [73, 51, 44, 535, 513, 503, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (45927) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [73, 51, 44, 535, 498, 499, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (117077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 8, true⟩, [73, 51, 44, 535, 528, 530], ⟨areaIndex (4, 8, 9), true, ((mkRat (6613) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 6, 8, true⟩, [73, 51, 44, 535, 529, 515], ⟨areaIndex (6, 8, 9), true, ((mkRat (29111) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [44, 534, 517], ⟨areaIndex (0, 3, 8), true, ((mkRat (20359) 31250))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [64, 545, 514], ⟨areaIndex (0, 4, 6), false, ((mkRat (194261) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [540, 543, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (158583) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [541, 543, 549], ⟨areaIndex (0, 4, 9), true, ((mkRat (12723) 20000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [507, 536, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (129729) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 44, 551], ⟨areaIndex (3, 4, 8), true, ((mkRat (24851) 62500))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [44, 535, 51], ⟨areaIndex (3, 5, 8), true, ((mkRat (355357) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [44, 506, 552], ⟨areaIndex (3, 6, 8), true, ((mkRat (76909) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [45, 540, 515], ⟨areaIndex (4, 5, 8), true, ((mkRat (560551) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [45, 541, 531], ⟨areaIndex (4, 5, 9), true, ((mkRat (10671) 25000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 9), [52, 532, 51], ⟨areaIndex (5, 7, 8), true, ((mkRat (28981) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [548, 64, 11, 21, 556], ⟨areaIndex (0, 3, 7), false, ((mkRat (477747) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [33, 11, 36, 520, 69], ⟨areaIndex (0, 3, 7), true, ((mkRat (154193) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [33, 553, 42, 520, 564], ⟨areaIndex (2, 3, 8), true, ((mkRat (22799) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [558, 1, 28, 11, 65], ⟨areaIndex (1, 3, 4), true, ((mkRat (163267) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 5, 6⟩), [45, 1, 27, 15, 554], ⟨areaIndex (1, 4, 5), true, ((mkRat (66181) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [510, 12, 557, 8, 522], ⟨areaIndex (2, 3, 5), true, ((mkRat (1564) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [533, 15, 46, 12, 71], ⟨areaIndex (0, 5, 7), true, ((mkRat (5717) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [559, 15, 561, 12, 71], ⟨areaIndex (0, 5, 8), true, ((mkRat (188911) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 7⟩), [45, 570, 15, 538, 74], ⟨areaIndex (0, 5, 6), true, ((mkRat (216621) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 9⟩), [558, 51, 44, 561, 73], ⟨areaIndex (4, 8, 9), true, ((mkRat (212043) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 5, 6, 9⟩), [44, 515, 560, 51, 73], ⟨areaIndex (6, 8, 9), true, ((mkRat (116551) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [507, 21, 541, 565, 38, 514, 64], ⟨areaIndex (3, 6, 9), true, ((mkRat (12331) 125000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [567, 20, 27, 553, 25, 555, 55], ⟨areaIndex (3, 4, 6), true, ((mkRat (178341) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 5 6), [568, 20, 45, 519, 27, 571, 65], ⟨areaIndex (1, 5, 6), true, ((mkRat (140881) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 5 8), [561, 25, 559, 27, 558, 577, 71], ⟨areaIndex (1, 6, 8), true, ((mkRat (49491) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [567, 8, 11, 23, 1, 569, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (60583) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [560, 8, 20, 569, 553, 34, 542], ⟨areaIndex (2, 5, 8), true, ((mkRat (6421) 31250))⟩⟩,
    ⟨.relation (.six 4 5 0 1 3 6), [518, 45, 25, 15, 513, 568, 71], ⟨areaIndex (0, 1, 6), true, ((mkRat (286453) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 0 3 6 8), [560, 15, 20, 557, 553, 45, 75], ⟨areaIndex (0, 3, 6), true, ((mkRat (3047) 8000))⟩⟩,
    ⟨.relation (.six 4 5 0 6 7 8), [539, 15, 525, 45, 20, 46, 75], ⟨areaIndex (0, 6, 7), true, ((mkRat (7171) 25000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 5), [557, 20, 15, 560, 12, 540, 59], ⟨areaIndex (5, 6, 8), true, ((mkRat (54981) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 8), [520, 52, 566, 21, 521, 43, 523], ⟨areaIndex (2, 7, 9), true, ((mkRat (67861) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 5), [11, 51, 15, 44, 12, 573, 71], ⟨areaIndex (0, 8, 9), true, ((mkRat (129471) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [25, 582, 581], ⟨areaIndex (0, 1, 3), true, ((mkRat (95041) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [578, 581, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (156727) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 5)), [569, 8, 12], ⟨areaIndex (0, 2, 3), true, ((mkRat (17881) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [580, 8, 571], ⟨areaIndex (0, 2, 8), true, ((mkRat (338147) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [557, 59, 60], ⟨areaIndex (0, 4, 5), false, ((mkRat (593213) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [544, 542, 20], ⟨areaIndex (0, 3, 8), false, ((mkRat (195329) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 8)), [64, 555, 525], ⟨areaIndex (4, 7, 8), true, ((mkRat (71391) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [21, 586, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (222471) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 9)), [577, 547, 531], ⟨areaIndex (1, 5, 9), true, ((mkRat (218217) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [576, 536, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (51937) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 44, 573], ⟨areaIndex (3, 4, 8), true, ((mkRat (398043) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [44, 575, 574], ⟨areaIndex (3, 6, 8), true, ((mkRat (308199) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [45, 540, 584], ⟨areaIndex (4, 5, 8), true, ((mkRat (280723) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 9, false⟩, [55, 578, 20, 581, 546, 595, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (87361) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 7, 9, false⟩, [56, 569, 12, 8, 21, 585, 43], ⟨areaIndex (5, 7, 9), true, ((mkRat (26017) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 7, false⟩, [58, 34, 572, 8, 565, 33, 537], ⟨areaIndex (3, 5, 7), true, ((mkRat (71801) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 3, false⟩, [64, 49, 21, 556, 11, 565], ⟨areaIndex (0, 3, 9), true, ((mkRat (75141) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 5, true⟩, [64, 49, 21, 556, 12, 596, 602], ⟨areaIndex (3, 5, 9), true, ((mkRat (84863) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 5, true⟩, [65, 540, 20, 543, 12, 596, 559], ⟨areaIndex (3, 5, 6), true, ((mkRat (9943) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [65, 540, 20, 543, 565, 36, 42], ⟨areaIndex (3, 6, 7), true, ((mkRat (187603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [65, 540, 20, 543, 570, 46, 563], ⟨areaIndex (5, 6, 7), true, ((mkRat (310391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [66, 541, 549, 543, 594, 593, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (180499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [68, 605, 577, 25, 28, 597, 599], ⟨areaIndex (4, 6, 8), true, ((mkRat (249551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [68, 605, 577, 25, 550, 38, 562], ⟨areaIndex (4, 6, 9), true, ((mkRat (159991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, true⟩, [71, 45, 605, 576, 59, 12], ⟨areaIndex (0, 3, 6), false, ((mkRat (19143) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [71, 45, 605, 576, 11, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (36647) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [71, 45, 605, 576, 72, 73], ⟨areaIndex (3, 6, 8), false, ((mkRat (24677) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, true⟩, [71, 45, 605, 576, 36, 46], ⟨areaIndex (4, 6, 7), true, ((mkRat (131193) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [72, 573, 44, 38, 12, 15, 571], ⟨areaIndex (0, 5, 9), true, ((mkRat (42731) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [72, 573, 44, 38, 25, 27, 578], ⟨areaIndex (1, 6, 9), true, ((mkRat (121591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 3, true⟩, [73, 51, 44, 604, 12, 592], ⟨areaIndex (0, 3, 9), false, ((mkRat (103731) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [73, 51, 44, 604, 582, 572, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (2876) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [73, 51, 44, 604, 567, 568, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (5863) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 8, true⟩, [73, 51, 44, 604, 597, 599], ⟨areaIndex (4, 8, 9), true, ((mkRat (42467) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 6, 8, true⟩, [73, 51, 44, 604, 598, 584], ⟨areaIndex (6, 8, 9), true, ((mkRat (58437) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [44, 603, 586], ⟨areaIndex (0, 3, 8), true, ((mkRat (326253) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [64, 614, 583], ⟨areaIndex (0, 4, 6), false, ((mkRat (96781) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [609, 612, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (635727) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [610, 612, 618], ⟨areaIndex (0, 4, 9), true, ((mkRat (637231) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [576, 605, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (129979) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 44, 620], ⟨areaIndex (3, 4, 8), true, ((mkRat (79667) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [44, 604, 51], ⟨areaIndex (3, 5, 8), true, ((mkRat (177863) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [44, 575, 621], ⟨areaIndex (3, 6, 8), true, ((mkRat (154261) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [45, 609, 584], ⟨areaIndex (4, 5, 8), true, ((mkRat (22499) 40000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [45, 610, 600], ⟨areaIndex (4, 5, 9), true, ((mkRat (427713) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 9), [52, 601, 51], ⟨areaIndex (5, 7, 8), true, ((mkRat (72517) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [617, 64, 11, 21, 625], ⟨areaIndex (0, 3, 7), false, ((mkRat (475903) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [33, 11, 36, 589, 69], ⟨areaIndex (0, 3, 7), true, ((mkRat (308711) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [33, 622, 42, 589, 633], ⟨areaIndex (2, 3, 8), true, ((mkRat (183419) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [627, 1, 28, 11, 65], ⟨areaIndex (1, 3, 4), true, ((mkRat (40839) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 5, 6⟩), [45, 1, 27, 15, 623], ⟨areaIndex (1, 4, 5), true, ((mkRat (3321) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [579, 12, 626, 8, 591], ⟨areaIndex (2, 3, 5), true, ((mkRat (12563) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [602, 15, 46, 12, 71], ⟨areaIndex (0, 5, 7), true, ((mkRat (114437) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [628, 15, 630, 12, 71], ⟨areaIndex (0, 5, 8), true, ((mkRat (378433) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 7⟩), [45, 639, 15, 607, 74], ⟨areaIndex (0, 5, 6), true, ((mkRat (54213) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 9⟩), [627, 51, 44, 630, 73], ⟨areaIndex (4, 8, 9), true, ((mkRat (53157) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 5, 6, 9⟩), [44, 584, 629, 51, 73], ⟨areaIndex (6, 8, 9), true, ((mkRat (23389) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [576, 21, 610, 634, 38, 583, 64], ⟨areaIndex (3, 6, 9), true, ((mkRat (98951) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [636, 20, 27, 622, 25, 624, 55], ⟨areaIndex (3, 4, 6), true, ((mkRat (178649) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 5 6), [637, 20, 45, 588, 27, 640, 65], ⟨areaIndex (1, 5, 6), true, ((mkRat (70693) 500000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 5 8), [630, 25, 628, 27, 627, 646, 71], ⟨areaIndex (1, 6, 8), true, ((mkRat (124179) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [636, 8, 11, 23, 1, 638, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (121217) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [629, 8, 20, 638, 622, 34, 611], ⟨areaIndex (2, 5, 8), true, ((mkRat (51571) 250000))⟩⟩,
    ⟨.relation (.six 4 5 0 1 3 6), [587, 45, 25, 15, 582, 637, 71], ⟨areaIndex (0, 1, 6), true, ((mkRat (57513) 200000))⟩⟩,
    ⟨.relation (.six 4 5 0 3 6 8), [629, 15, 20, 626, 622, 45, 75], ⟨areaIndex (0, 3, 6), true, ((mkRat (381781) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 0 6 7 8), [608, 15, 594, 45, 20, 46, 75], ⟨areaIndex (0, 6, 7), true, ((mkRat (8983) 31250))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 5), [626, 20, 15, 629, 12, 609, 59], ⟨areaIndex (5, 6, 8), true, ((mkRat (11027) 50000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 8), [589, 52, 635, 21, 590, 43, 592], ⟨areaIndex (2, 7, 9), true, ((mkRat (27277) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 5), [11, 51, 15, 44, 12, 642, 71], ⟨areaIndex (0, 8, 9), true, ((mkRat (259037) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [25, 651, 650], ⟨areaIndex (0, 1, 3), true, ((mkRat (381173) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [647, 650, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (628923) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 5)), [638, 8, 12], ⟨areaIndex (0, 2, 3), true, ((mkRat (35813) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [649, 8, 640], ⟨areaIndex (0, 2, 8), true, ((mkRat (677717) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [626, 59, 60], ⟨areaIndex (0, 4, 5), false, ((mkRat (592213) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [613, 611, 20], ⟨areaIndex (0, 3, 8), false, ((mkRat (780407) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 8)), [64, 624, 594], ⟨areaIndex (4, 7, 8), true, ((mkRat (144319) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [21, 655, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (445037) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 9)), [646, 616, 600], ⟨areaIndex (1, 5, 9), true, ((mkRat (437699) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [645, 605, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (16257) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 44, 642], ⟨areaIndex (3, 4, 8), true, ((mkRat (99657) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [44, 644, 643], ⟨areaIndex (3, 6, 8), true, ((mkRat (9653) 31250))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [45, 609, 653], ⟨areaIndex (4, 5, 8), true, ((mkRat (563091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 9, false⟩, [55, 647, 20, 650, 615, 664, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (175077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 7, 9, false⟩, [56, 638, 12, 8, 21, 654, 43], ⟨areaIndex (5, 7, 9), true, ((mkRat (1303) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 7, false⟩, [58, 34, 641, 8, 634, 33, 606], ⟨areaIndex (3, 5, 7), true, ((mkRat (28751) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 3, false⟩, [64, 49, 21, 625, 11, 634], ⟨areaIndex (0, 3, 9), true, ((mkRat (301141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 5, true⟩, [64, 49, 21, 625, 12, 665, 671], ⟨areaIndex (3, 5, 9), true, ((mkRat (169973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 5, true⟩, [65, 609, 20, 612, 12, 665, 628], ⟨areaIndex (3, 5, 6), true, ((mkRat (124477) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [65, 609, 20, 612, 634, 36, 42], ⟨areaIndex (3, 6, 7), true, ((mkRat (23501) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [65, 609, 20, 612, 639, 46, 632], ⟨areaIndex (5, 6, 7), true, ((mkRat (38827) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [66, 610, 618, 612, 663, 662, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (45273) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [68, 674, 646, 25, 28, 666, 668], ⟨areaIndex (4, 6, 8), true, ((mkRat (15641) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [68, 674, 646, 25, 619, 38, 631], ⟨areaIndex (4, 6, 9), true, ((mkRat (40059) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [71, 45, 674, 645, 11, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (18339) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, true⟩, [71, 45, 674, 645, 36, 46], ⟨areaIndex (4, 6, 7), true, ((mkRat (262761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [72, 642, 44, 38, 658, 7, 659], ⟨areaIndex (0, 2, 9), true, ((mkRat (436141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [72, 642, 44, 38, 12, 15, 640], ⟨areaIndex (0, 5, 9), true, ((mkRat (26721) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [72, 642, 44, 38, 25, 27, 647], ⟨areaIndex (1, 6, 9), true, ((mkRat (121759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 3, true⟩, [73, 51, 44, 673, 12, 661], ⟨areaIndex (0, 3, 9), false, ((mkRat (414417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [73, 51, 44, 673, 651, 641, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (46079) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 8, true⟩, [73, 51, 44, 673, 666, 668], ⟨areaIndex (4, 8, 9), true, ((mkRat (212829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 6, 8, true⟩, [73, 51, 44, 673, 667, 653], ⟨areaIndex (6, 8, 9), true, ((mkRat (29291) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [44, 672, 655], ⟨areaIndex (0, 3, 8), true, ((mkRat (326589) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [64, 681, 652], ⟨areaIndex (0, 4, 6), false, ((mkRat (386133) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [678, 680, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (15917) 25000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [679, 680, 686], ⟨areaIndex (0, 4, 9), true, ((mkRat (79747) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [645, 674, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (520603) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 44, 687], ⟨areaIndex (3, 4, 8), true, ((mkRat (398829) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [44, 673, 51], ⟨areaIndex (3, 5, 8), true, ((mkRat (355973) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [44, 644, 688], ⟨areaIndex (3, 6, 8), true, ((mkRat (61823) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [45, 678, 653], ⟨areaIndex (4, 5, 8), true, ((mkRat (140949) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [45, 679, 669], ⟨areaIndex (4, 5, 9), true, ((mkRat (428313) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 9), [52, 670, 51], ⟨areaIndex (5, 7, 8), true, ((mkRat (907) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [11, 21, 634, 692, 64], ⟨areaIndex (0, 3, 9), true, ((mkRat (301387) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [685, 64, 11, 21, 692], ⟨areaIndex (0, 3, 7), false, ((mkRat (474603) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [33, 11, 36, 658, 69], ⟨areaIndex (0, 3, 7), true, ((mkRat (77231) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [33, 689, 42, 658, 701], ⟨areaIndex (2, 3, 8), true, ((mkRat (184133) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [694, 1, 28, 11, 65], ⟨areaIndex (1, 3, 4), true, ((mkRat (81709) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 5, 6⟩), [45, 1, 27, 15, 690], ⟨areaIndex (1, 4, 5), true, ((mkRat (133181) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [648, 12, 693, 8, 660], ⟨areaIndex (2, 3, 5), true, ((mkRat (10079) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [671, 15, 46, 12, 71], ⟨areaIndex (0, 5, 7), true, ((mkRat (228997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [695, 15, 697, 12, 71], ⟨areaIndex (0, 5, 8), true, ((mkRat (11839) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 7⟩), [45, 707, 15, 676, 74], ⟨areaIndex (0, 5, 6), true, ((mkRat (54251) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 9⟩), [694, 51, 44, 697, 73], ⟨areaIndex (4, 8, 9), true, ((mkRat (213029) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [704, 20, 27, 689, 25, 691, 55], ⟨areaIndex (3, 4, 6), true, ((mkRat (178857) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 5 6), [705, 20, 45, 657, 27, 708, 65], ⟨areaIndex (1, 5, 6), true, ((mkRat (14173) 100000))⟩⟩,
    ⟨.relation (.six 0 9 2 3 7 8), [33, 655, 42, 682, 703, 21, 685], ⟨areaIndex (2, 7, 8), true, ((mkRat (197327) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 5 7), [46, 25, 671, 27, 36, 712, 71], ⟨areaIndex (1, 6, 7), true, ((mkRat (41169) 200000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 5 8), [697, 25, 695, 27, 694, 712, 71], ⟨areaIndex (1, 6, 8), true, ((mkRat (248977) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 0 1 3 6), [656, 45, 25, 15, 651, 705, 71], ⟨areaIndex (0, 1, 6), true, ((mkRat (288333) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 0 3 6 8), [696, 15, 20, 693, 689, 45, 75], ⟨areaIndex (0, 3, 6), true, ((mkRat (95597) 250000))⟩⟩,
    ⟨.relation (.six 4 5 0 6 7 8), [677, 15, 663, 45, 20, 46, 75], ⟨areaIndex (0, 6, 7), true, ((mkRat (71971) 250000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 5), [693, 20, 15, 696, 12, 678, 59], ⟨areaIndex (5, 6, 8), true, ((mkRat (44191) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 8), [658, 52, 703, 21, 659, 43, 661], ⟨areaIndex (2, 7, 9), true, ((mkRat (136847) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 5), [11, 51, 15, 44, 12, 710, 71], ⟨areaIndex (0, 8, 9), true, ((mkRat (259103) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [25, 717, 716], ⟨areaIndex (0, 1, 3), true, ((mkRat (763721) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [714, 716, 718], ⟨areaIndex (0, 1, 7), true, ((mkRat (391031) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [715, 716, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (63031) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 5)), [706, 8, 12], ⟨areaIndex (0, 2, 3), true, ((mkRat (28679) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [44, 700, 721], ⟨areaIndex (0, 3, 8), true, ((mkRat (65349) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [681, 680, 718], ⟨areaIndex (0, 4, 7), true, ((mkRat (844069) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 8)), [64, 691, 663], ⟨areaIndex (4, 7, 8), true, ((mkRat (145367) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [21, 721, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (445103) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [674, 25, 712], ⟨areaIndex (1, 3, 5), true, ((mkRat (120921) 250000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 9)), [712, 684, 669], ⟨areaIndex (1, 5, 9), true, ((mkRat (219283) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [711, 674, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (520811) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 44, 710], ⟨areaIndex (3, 4, 8), true, ((mkRat (399029) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [45, 678, 719], ⟨areaIndex (4, 5, 8), true, ((mkRat (564211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 9, false⟩, [55, 715, 20, 716, 683, 731, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (4383) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 7, 9, false⟩, [56, 706, 12, 8, 21, 720, 43], ⟨areaIndex (5, 7, 9), true, ((mkRat (2609) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 7, false⟩, [58, 34, 709, 8, 702, 33, 675], ⟨areaIndex (3, 5, 7), true, ((mkRat (8991) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 5, true⟩, [64, 49, 21, 692, 12, 732, 737], ⟨areaIndex (3, 5, 9), true, ((mkRat (170141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 5, true⟩, [65, 678, 20, 680, 12, 732, 695], ⟨areaIndex (3, 5, 6), true, ((mkRat (24921) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [68, 739, 712, 25, 28, 733, 734], ⟨areaIndex (4, 6, 8), true, ((mkRat (250737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 8, true⟩, [73, 51, 44, 738, 733, 734], ⟨areaIndex (4, 8, 9), true, ((mkRat (42633) 200000))⟩⟩]⟩,
   ⟨[⟨.endpoint 725 (0, 2, 3) true, [((mkRat (-28679) 100000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 701 (0, 3, 7) true, [((mkRat (474603) 1000000), []), (1, [2, 8]), (-1, [9])]⟩,
    ⟨.endpoint 726 (0, 3, 8) true, [((mkRat (-65349) 100000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 722 (0, 1, 3) false, [((mkRat (-763721) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 729 (0, 7, 8) true, [((mkRat (-445103) 1000000), []), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 727 (0, 4, 7) false, [((mkRat (-844069) 1000000), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 723 (0, 1, 7) false, [((mkRat (-391031) 500000), []), (1, [0, 8])]⟩,
    ⟨.endpoint 691 (0, 4, 8) false, [((mkRat (-15917) 25000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 33 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 703 (2, 3, 8) true, [((mkRat (-184133) 1000000), []), (1, [1, 2]), (-1, [1, 11]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 713 (2, 7, 8) true, [((mkRat (-197327) 1000000), []), (1, [1, 9]), (-1, [1, 11]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 42 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 733 (3, 4, 8) false, [((mkRat (-1399029) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 728 (4, 7, 8) true, [((mkRat (-145367) 1000000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 28 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 8 (0, 2, 5) true, [((mkRat (-93) 1000), []), (1, [1, 5])]⟩,
    ⟨.endpoint 699 (5, 7, 8) true, [((mkRat (-907) 3125), []), (1, [4, 9]), (-1, [4, 11]), (-1, [5, 8]), (1, [5, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 734 (4, 5, 8) true, [((mkRat (-564211) 1000000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 52 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 741 (4, 8, 9) false, [((mkRat (-42633) 200000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 38 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 44 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 739 (3, 5, 6) false, [((mkRat (-24921) 100000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 45 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 719 (5, 6, 8) false, [((mkRat (-44191) 200000), []), (-1, [4, 7]), (1, [4, 11]), (1, [5, 6]), (-1, [5, 10]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 12 (0, 3, 5) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 718 (0, 6, 7) false, [((mkRat (-71971) 250000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 20 (0, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 692 (0, 4, 9) false, [((mkRat (-79747) 125000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 730 (1, 3, 5) false, [((mkRat (-120921) 250000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 732 (3, 4, 5) true, [((mkRat (479189) 1000000), []), (-1, [2, 3]), (1, [2, 4]), (1, [3, 5]), (-1, [4]), (-1, [5])]⟩,
    ⟨.endpoint 695 (3, 5, 8) false, [((mkRat (-355973) 1000000), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 46 (4, 5, 7) true, [((mkRat (-347) 500), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 698 (4, 5, 9) true, [((mkRat (-428313) 1000000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.endpoint 736 (5, 7, 9) true, [((mkRat (-2609) 25000), []), (1, [4, 9]), (-1, [4, 13]), (-1, [5, 8]), (1, [5, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 25 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 51 (5, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [4, 13]), (1, [5, 10]), (-1, [5, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 7, 8, 6) [9] false), [((mkRat (-449) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10])]⟩,
    ⟨.endpoint 724 (0, 1, 8) false, [((mkRat (-63031) 100000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 27 (1, 4, 6) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 740 (4, 6, 8) true, [((mkRat (-250737) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 43 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 735 (5, 6, 9) false, [((mkRat (-4383) 25000), []), (-1, [4, 7]), (1, [4, 13]), (1, [5, 6]), (-1, [5, 12]), (-1, [6, 13]), (1, [7, 12])]⟩],
    [⟨0, 1, true, ((mkRat (14473) 20000))⟩,
    ⟨0, 2, true, ((mkRat (316633) 1000000))⟩,
    ⟨1, 9, false, ((mkRat (870913) 1000000))⟩,
    ⟨2, 11, true, ((mkRat (13479) 15625))⟩,
    ⟨3, 0, true, ((mkRat (763721) 1000000))⟩,
    ⟨4, 9, false, ((mkRat (209999) 250000))⟩,
    ⟨5, 8, true, ((mkRat (907719) 1000000))⟩,
    ⟨6, 0, true, ((mkRat (391031) 500000))⟩,
    ⟨7, 10, true, ((mkRat (181207) 250000))⟩,
    ⟨8, 3, true, ((mkRat (102677) 1000000))⟩,
    ⟨9, 1, false, ((mkRat (878133) 1000000))⟩,
    ⟨10, 1, false, ((mkRat (875633) 1000000))⟩,
    ⟨11, 8, true, ((mkRat (92171) 100000))⟩,
    ⟨12, 9, true, ((mkRat (654603) 1000000))⟩,
    ⟨12, 10, false, ((mkRat (25697) 31250))⟩,
    ⟨13, 11, true, ((mkRat (896647) 1000000))⟩,
    ⟨14, 9, false, ((mkRat (797997) 1000000))⟩,
    ⟨15, 0, false, ((mkRat (885513) 1000000))⟩,
    ⟨16, 5, true, ((mkRat (3319) 31250))⟩,
    ⟨17, 4, false, ((mkRat (596589) 1000000))⟩,
    ⟨17, 8, true, ((mkRat (959681) 1000000))⟩,
    ⟨17, 10, false, ((mkRat (790541) 1000000))⟩,
    ⟨17, 11, true, ((mkRat (464513) 500000))⟩,
    ⟨18, 3, false, ((mkRat (79643) 500000))⟩,
    ⟨18, 10, true, ((mkRat (183483) 250000))⟩,
    ⟨19, 13, false, ((mkRat (367181) 500000))⟩,
    ⟨20, 13, false, ((mkRat (345053) 500000))⟩,
    ⟨21, 13, true, ((mkRat (284697) 500000))⟩,
    ⟨22, 12, false, ((mkRat (196609) 250000))⟩,
    ⟨23, 7, true, ((mkRat (261661) 500000))⟩,
    ⟨24, 6, true, ((mkRat (14759) 40000))⟩,
    ⟨25, 6, false, ((mkRat (115639) 250000))⟩,
    ⟨26, 2, true, ((mkRat (333911) 1000000))⟩,
    ⟨26, 4, true, ((mkRat (502657) 1000000))⟩,
    ⟨26, 5, false, ((mkRat (28687) 200000))⟩,
    ⟨27, 7, true, ((mkRat (66177) 125000))⟩,
    ⟨28, 6, false, ((mkRat (434081) 1000000))⟩,
    ⟨28, 7, true, ((mkRat (137813) 250000))⟩,
    ⟨29, 12, true, ((mkRat (696439) 1000000))⟩,
    ⟨30, 0, true, ((mkRat (392771) 500000))⟩,
    ⟨31, 4, false, ((mkRat (113699) 200000))⟩,
    ⟨32, 4, false, ((mkRat (556533) 1000000))⟩,
    ⟨33, 3, false, ((mkRat (142029) 1000000))⟩,
    ⟨33, 5, false, ((mkRat (68273) 500000))⟩,
    ⟨33, 8, true, ((mkRat (484771) 500000))⟩,
    ⟨33, 9, true, ((mkRat (45621) 62500))⟩,
    ⟨34, 12, true, ((mkRat (360283) 500000))⟩,
    ⟨35, 13, true, ((mkRat (143061) 250000))⟩,
    ⟨36, 0, true, ((mkRat (789229) 1000000))⟩,
    ⟨36, 7, false, ((mkRat (61201) 100000))⟩,
    ⟨37, 12, true, ((mkRat (145413) 200000))⟩,
    ⟨38, 2, false, ((mkRat (395977) 1000000))⟩,
    ⟨39, 2, false, ((mkRat (196249) 500000))⟩,
    ⟨39, 6, false, ((mkRat (212239) 500000))⟩,
    ⟨39, 11, true, ((mkRat (941413) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (365339) 500000))⟩,
    ⟨4, 8, true, ((mkRat (490413) 500000))⟩,
    ⟨4, 9, false, ((mkRat (756061) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (3801) 5000))⟩,
    ⟨4, 11, true, ((mkRat (490413) 500000))⟩,
    ⟨7, 3, false, ((mkRat (25187) 200000))⟩,
    ⟨7, 10, true, ((mkRat (184347) 250000))⟩,
    ⟨40, 0, true, ((mkRat (829137) 1000000))⟩,
    ⟨8, 3, true, ((mkRat (105023) 1000000))⟩,
    ⟨9, 1, false, ((mkRat (397433) 500000))⟩,
    ⟨13, 2, false, ((mkRat (390961) 1000000))⟩,
    ⟨15, 0, false, ((mkRat (107641) 125000))⟩,
    ⟨16, 5, true, ((mkRat (117) 1000))⟩,
    ⟨17, 4, false, ((mkRat (104263) 200000))⟩,
    ⟨17, 5, false, ((mkRat (34047) 250000))⟩,
    ⟨17, 8, true, ((mkRat (994293) 1000000))⟩,
    ⟨17, 9, false, ((mkRat (751403) 1000000))⟩,
    ⟨17, 10, false, ((mkRat (745609) 1000000))⟩,
    ⟨17, 11, true, ((mkRat (247467) 250000))⟩,
    ⟨18, 3, false, ((mkRat (106639) 1000000))⟩,
    ⟨18, 5, false, ((mkRat (119227) 1000000))⟩,
    ⟨18, 10, true, ((mkRat (743993) 1000000))⟩,
    ⟨18, 11, true, ((mkRat (249103) 250000))⟩,
    ⟨41, 0, false, ((mkRat (21449) 25000))⟩,
    ⟨41, 6, true, ((mkRat (185431) 500000))⟩,
    ⟨42, 7, false, ((mkRat (304291) 500000))⟩,
    ⟨43, 12, false, ((mkRat (388621) 500000))⟩,
    ⟨19, 13, false, ((mkRat (654587) 1000000))⟩,
    ⟨21, 13, true, ((mkRat (150903) 250000))⟩,
    ⟨22, 12, false, ((mkRat (379239) 500000))⟩,
    ⟨24, 6, true, ((mkRat (386609) 1000000))⟩,
    ⟨25, 6, false, ((mkRat (24747) 62500))⟩,
    ⟨25, 7, true, ((mkRat (571803) 1000000))⟩,
    ⟨44, 12, true, ((mkRat (365323) 500000))⟩],
    [((mkRat (829137) 1000000), (mkRat (21449) 25000)), ((mkRat (365339) 500000), (mkRat (397433) 500000)), ((mkRat (333911) 1000000), (mkRat (390961) 1000000)), ((mkRat (105023) 1000000), (mkRat (106639) 1000000)), ((mkRat (502657) 1000000), (mkRat (104263) 200000)), ((mkRat (117) 1000), (mkRat (119227) 1000000)), ((mkRat (386609) 1000000), (mkRat (24747) 62500)), ((mkRat (571803) 1000000), (mkRat (304291) 500000)), ((mkRat (994293) 1000000), 1), ((mkRat (45621) 62500), (mkRat (751403) 1000000)), ((mkRat (743993) 1000000), (mkRat (745609) 1000000)), ((mkRat (249103) 250000), 1), ((mkRat (365323) 500000), (mkRat (379239) 500000)), ((mkRat (150903) 250000), (mkRat (654587) 1000000))]⟩⟩

def bittt_node_rpmpmmmmmpEnd : CoordinateLeaf := ⟨bittt_node_rpmpmmmmmpStage0, 26⟩

def bittt_node_rpmpmmmmmpStage0Input : Box := [((mkRat (175911) 250000), (mkRat (226437) 250000)), ((mkRat (175911) 250000), (mkRat (226437) 250000)), ((mkRat (313773) 1000000), (mkRat (39631) 100000)), ((mkRat (102183) 1000000), (mkRat (210169) 1000000)), ((mkRat (15383) 31250), (mkRat (621669) 1000000)), ((mkRat (102183) 1000000), (mkRat (9603) 62500)), ((mkRat (181629) 500000), (mkRat (65211) 125000)), ((mkRat (476341) 1000000), (mkRat (627763) 1000000)), ((mkRat (21899) 25000), 1), ((mkRat (155727) 250000), (mkRat (87297) 100000)), ((mkRat (132119) 200000), (mkRat (83429) 100000)), ((mkRat (83799) 100000), 1), ((mkRat (682377) 1000000), (mkRat (25131) 31250)), ((mkRat (140929) 250000), (mkRat (764889) 1000000))]

def bittt_node_rpmpmmmmmpStage0Facts0 : List SFact := (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))

def bittt_node_rpmpmmmmmpStage0SignData1 : List SignStep := (bittt_node_rpmpmmmmmpStage0.signs.drop 0).take 8
def bittt_node_rpmpmmmmmpStage0Facts1 : List SFact := bittt_node_rpmpmmmmmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmmpStage0Facts0
theorem bittt_node_rpmpmmmmmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts0 bittt_node_rpmpmmmmmpStage0SignData1 = some bittt_node_rpmpmmmmmpStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmmmmpStage0SignData2 : List SignStep := (bittt_node_rpmpmmmmmpStage0.signs.drop 8).take 8
def bittt_node_rpmpmmmmmpStage0Facts2 : List SFact := bittt_node_rpmpmmmmmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmmpStage0Facts1
theorem bittt_node_rpmpmmmmmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts1 bittt_node_rpmpmmmmmpStage0SignData2 = some bittt_node_rpmpmmmmmpStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmmmmpStage0SignData3 : List SignStep := (bittt_node_rpmpmmmmmpStage0.signs.drop 16).take 8
def bittt_node_rpmpmmmmmpStage0Facts3 : List SFact := bittt_node_rpmpmmmmmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmmpStage0Facts2
theorem bittt_node_rpmpmmmmmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts2 bittt_node_rpmpmmmmmpStage0SignData3 = some bittt_node_rpmpmmmmmpStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmmmmpStage0SignData4 : List SignStep := (bittt_node_rpmpmmmmmpStage0.signs.drop 24).take 8
def bittt_node_rpmpmmmmmpStage0Facts4 : List SFact := bittt_node_rpmpmmmmmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmmpStage0Facts3
theorem bittt_node_rpmpmmmmmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts3 bittt_node_rpmpmmmmmpStage0SignData4 = some bittt_node_rpmpmmmmmpStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmmmmpStage0SignData5 : List SignStep := (bittt_node_rpmpmmmmmpStage0.signs.drop 32).take 8
def bittt_node_rpmpmmmmmpStage0Facts5 : List SFact := bittt_node_rpmpmmmmmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmmpStage0Facts4
theorem bittt_node_rpmpmmmmmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts4 bittt_node_rpmpmmmmmpStage0SignData5 = some bittt_node_rpmpmmmmmpStage0Facts5 := by
  decide +kernel

def bittt_node_rpmpmmmmmpStage0SignData6 : List SignStep := (bittt_node_rpmpmmmmmpStage0.signs.drop 40).take 5
def bittt_node_rpmpmmmmmpStage0Facts6 : List SFact := bittt_node_rpmpmmmmmpStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmmpStage0Facts5
theorem bittt_node_rpmpmmmmmpStage0Signs6_checked :
    replaySigns .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts5 bittt_node_rpmpmmmmmpStage0SignData6 = some bittt_node_rpmpmmmmmpStage0Facts6 := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts0 bittt_node_rpmpmmmmmpStage0.signs = some bittt_node_rpmpmmmmmpStage0Facts6 := by
  let chunks := bittt_node_rpmpmmmmmpStage0SignData1 ++ (bittt_node_rpmpmmmmmpStage0SignData2 ++ (bittt_node_rpmpmmmmmpStage0SignData3 ++ (bittt_node_rpmpmmmmmpStage0SignData4 ++ (bittt_node_rpmpmmmmmpStage0SignData5 ++ (bittt_node_rpmpmmmmmpStage0SignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmmmmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts0 steps = some bittt_node_rpmpmmmmmpStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmmmmpStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmmmmpStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmmmmpStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmmmmpStage0Signs4_checked (replaySigns_compose bittt_node_rpmpmmmmmpStage0Signs5_checked (bittt_node_rpmpmmmmmpStage0Signs6_checked))))))

theorem bittt_node_rpmpmmmmmpStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmmmmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmmmmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmmmmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmmmmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmmmmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmmmmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Seeds6_checked :
    (listSlice bittt_node_rpmpmmmmmpStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Seeds7_checked :
    (listSlice bittt_node_rpmpmmmmmpStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Seeds8_checked :
    (listSlice bittt_node_rpmpmmmmmpStage0.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Seeds9_checked :
    (listSlice bittt_node_rpmpmmmmmpStage0.area.seeds (72,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Seeds_checked : bittt_node_rpmpmmmmmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmmmmpStage0Seeds0_checked, bittt_node_rpmpmmmmmpStage0Seeds1_checked, bittt_node_rpmpmmmmmpStage0Seeds2_checked, bittt_node_rpmpmmmmmpStage0Seeds3_checked, bittt_node_rpmpmmmmmpStage0Seeds4_checked, bittt_node_rpmpmmmmmpStage0Seeds5_checked, bittt_node_rpmpmmmmmpStage0Seeds6_checked, bittt_node_rpmpmmmmmpStage0Seeds7_checked, bittt_node_rpmpmmmmmpStage0Seeds8_checked, bittt_node_rpmpmmmmmpStage0Seeds9_checked]

def bittt_node_rpmpmmmmmpStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (175911) 250000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (2706038913) 7812500000))⟩,
    ⟨16, true, ((mkRat (31950539019) 125000000000))⟩,
    ⟨17, true, ((mkRat (3852274989) 6250000000))⟩,
    ⟨18, true, ((mkRat (23241185409) 50000000000))⟩,
    ⟨23, true, ((mkRat (279) 1000))⟩,
    ⟨24, true, ((mkRat (175911) 250000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨28, true, ((mkRat (14741165889) 25000000000))⟩,
    ⟨29, true, ((mkRat (24790961319) 62500000000))⟩,
    ⟨34, true, ((mkRat (91670792361) 100000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (3369885359) 12500000000))⟩,
    ⟨38, true, ((mkRat (5073525301) 10000000000))⟩,
    ⟨45, true, ((mkRat (28747747093) 62500000000))⟩,
    ⟨46, true, ((mkRat (231321678053) 1000000000000))⟩,
    ⟨48, true, ((mkRat (225213) 500000))⟩,
    ⟨49, true, ((mkRat (521621043759) 1000000000000))⟩,
    ⟨56, true, ((mkRat (4822668671) 31250000000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (39717975543) 250000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (73153951577) 500000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (30811986703) 250000000000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨158, true, ((mkRat (107364308049) 250000000000))⟩,
    ⟨234, true, ((mkRat (312505909567) 1000000000000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (96523159003) 250000000000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (55425020141) 500000000000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (226437) 250000))⟩,
    ⟨17, false, ((mkRat (226437) 250000))⟩,
    ⟨18, false, ((mkRat (18891412473) 25000000000))⟩,
    ⟨23, false, ((mkRat (8973924747) 25000000000))⟩,
    ⟨24, false, ((mkRat (226437) 250000))⟩,
    ⟨26, false, ((mkRat (142148770431) 250000000000))⟩,
    ⟨34, false, ((mkRat (967937733541) 1000000000000))⟩,
    ⟨35, false, ((mkRat (14419064139) 100000000000))⟩,
    ⟨36, false, ((mkRat (256891223783) 500000000000))⟩,
    ⟨38, false, ((mkRat (158544625013) 200000000000))⟩,
    ⟨45, false, ((mkRat (611227634511) 1000000000000))⟩,
    ⟨47, false, ((mkRat (234087347959) 250000000000))⟩,
    ⟨48, false, ((mkRat (74866166783) 100000000000))⟩,
    ⟨49, false, ((mkRat (186647451993) 250000000000))⟩,
    ⟨78, false, ((mkRat (29425504487) 50000000000))⟩,
    ⟨135, false, ((mkRat (2159340187) 3906250000))⟩,
    ⟨234, false, ((mkRat (53472100891) 100000000000))⟩,
    ⟨238, false, ((mkRat (31341674919) 100000000000))⟩,
    ⟨345, false, ((mkRat (570592196119) 1000000000000))⟩,
    ⟨348, false, ((mkRat (502391590289) 1000000000000))⟩,
    ⟨358, false, ((mkRat (210121172919) 500000000000))⟩,
    ⟨457, false, ((mkRat (756524392299) 1000000000000))⟩,
    ⟨458, false, ((mkRat (657298110419) 1000000000000))⟩,
    ⟨26, true, ((mkRat (13613) 40000))⟩,
    ⟨47, true, ((mkRat (707621) 1000000))⟩,
    ⟨358, true, ((mkRat (5937) 20000))⟩,
    ⟨359, false, ((mkRat (234243) 1000000))⟩,
    ⟨56, true, ((mkRat (158019) 1000000))⟩,
    ⟨36, true, ((mkRat (67659) 250000))⟩,
    ⟨346, true, ((mkRat (137841) 1000000))⟩,
    ⟨138, true, ((mkRat (69877) 250000))⟩,
    ⟨37, true, ((mkRat (305009) 1000000))⟩,
    ⟨38, true, ((mkRat (52239) 100000))⟩,
    ⟨39, true, ((mkRat (266397) 1000000))⟩,
    ⟨357, true, ((mkRat (723) 6250))⟩,
    ⟨134, true, ((mkRat (37133) 250000))⟩,
    ⟨46, true, ((mkRat (16283) 62500))⟩,
    ⟨458, true, ((mkRat (379529) 1000000))⟩,
    ⟨147, true, ((mkRat (115631) 1000000))⟩,
    ⟨57, true, ((mkRat (41273) 200000))⟩,
    ⟨58, true, ((mkRat (150577) 500000))⟩,
    ⟨468, true, ((mkRat (6657) 40000))⟩,
    ⟨189, true, ((mkRat (78447) 500000))⟩,
    ⟨489, true, ((mkRat (36923) 250000))⟩,
    ⟨59, true, ((mkRat (168233) 1000000))⟩,
    ⟨67, true, ((mkRat (46227) 200000))⟩,
    ⟨346, true, ((mkRat (141877) 1000000))⟩,
    ⟨156, true, ((mkRat (56069) 500000))⟩,
    ⟨359, true, ((mkRat (3193) 25000))⟩,
    ⟨138, true, ((mkRat (283729) 1000000))⟩,
    ⟨245, true, ((mkRat (4757) 40000))⟩,
    ⟨356, true, ((mkRat (34387) 200000))⟩,
    ⟨36, true, ((mkRat (161889) 500000))⟩,
    ⟨458, true, ((mkRat (414219) 1000000))⟩,
    ⟨168, true, ((mkRat (174021) 1000000))⟩,
    ⟨469, true, ((mkRat (14131) 125000))⟩,
    ⟨569, true, ((mkRat (56089) 500000))⟩,
    ⟨268, true, ((mkRat (56163) 200000))⟩,
    ⟨568, true, ((mkRat (92833) 500000))⟩,
    ⟨279, true, ((mkRat (62219) 500000))⟩,
    ⟨89, true, ((mkRat (248453) 1000000))⟩,
    ⟨38, true, ((mkRat (12157) 20000))⟩,
    ⟨57, true, ((mkRat (108807) 500000))⟩,
    ⟨48, true, ((mkRat (519953) 1000000))⟩,
    ⟨78, true, ((mkRat (434453) 1000000))⟩,
    ⟨345, true, ((mkRat (101703) 250000))⟩,
    ⟨348, true, ((mkRat (83423) 250000))⟩,
    ⟨358, true, ((mkRat (7843) 25000))⟩,
    ⟨458, true, ((mkRat (445091) 1000000))⟩,
    ⟨459, true, ((mkRat (159113) 500000))⟩,
    ⟨346, true, ((mkRat (147221) 1000000))⟩,
    ⟨468, true, ((mkRat (102381) 500000))⟩,
    ⟨469, true, ((mkRat (137009) 1000000))⟩,
    ⟨58, true, ((mkRat (77563) 250000))⟩,
    ⟨59, true, ((mkRat (85893) 500000))⟩,
    ⟨145, true, ((mkRat (124453) 1000000))⟩,
    ⟨568, true, ((mkRat (189849) 1000000))⟩,
    ⟨579, true, ((mkRat (20229) 200000))⟩,
    ⟨357, true, ((mkRat (69967) 500000))⟩,
    ⟨149, true, ((mkRat (27601) 250000))⟩,
    ⟨489, true, ((mkRat (10349) 62500))⟩,
    ⟨239, true, ((mkRat (5331) 40000))⟩,
    ⟨359, true, ((mkRat (75157) 500000))⟩,
    ⟨69, true, ((mkRat (18907) 125000))⟩,
    ⟨356, true, ((mkRat (20879) 100000))⟩,
    ⟨367, true, ((mkRat (17409) 100000))⟩,
    ⟨567, true, ((mkRat (298153) 1000000))⟩,
    ⟨569, true, ((mkRat (71263) 500000))⟩,
    ⟨678, true, ((mkRat (155661) 1000000))⟩,
    ⟨469, true, ((mkRat (17183) 125000))⟩,
    ⟨16, true, ((mkRat (257901) 1000000))⟩,
    ⟨46, true, ((mkRat (26809) 100000))⟩,
    ⟨368, false, ((mkRat (24957) 62500))⟩,
    ⟨39, true, ((mkRat (282217) 1000000))⟩,
    ⟨59, true, ((mkRat (100573) 500000))⟩,
    ⟨39, false, ((mkRat (210641) 500000))⟩,
    ⟨149, true, ((mkRat (112249) 1000000))⟩,
    ⟨489, true, ((mkRat (34469) 200000))⟩,
    ⟨689, true, ((mkRat (25939) 250000))⟩,
    ⟨18, true, ((mkRat (262461) 500000))⟩,
    ⟨38, true, ((mkRat (62367) 100000))⟩,
    ⟨48, true, ((mkRat (141463) 250000))⟩,
    ⟨345, true, ((mkRat (449011) 1000000))⟩,
    ⟨348, true, ((mkRat (71669) 200000))⟩,
    ⟨358, true, ((mkRat (168157) 500000))⟩,
    ⟨368, true, ((mkRat (72439) 250000))⟩,
    ⟨458, true, ((mkRat (487611) 1000000))⟩,
    ⟨459, true, ((mkRat (37299) 100000))⟩,
    ⟨578, true, ((mkRat (57429) 200000))⟩,
    ⟨58, true, ((mkRat (70147) 200000))⟩,
    ⟨36, true, ((mkRat (168603) 500000))⟩,
    ⟨346, true, ((mkRat (149423) 1000000))⟩,
    ⟨234, true, ((mkRat (87899) 250000))⟩,
    ⟨39, true, ((mkRat (142573) 500000))⟩,
    ⟨134, true, ((mkRat (158389) 1000000))⟩,
    ⟨145, true, ((mkRat (12573) 100000))⟩,
    ⟨46, true, ((mkRat (53973) 200000))⟩,
    ⟨57, true, ((mkRat (225917) 1000000))⟩,
    ⟨56, true, ((mkRat (26131) 125000))⟩,
    ⟨489, true, ((mkRat (18721) 100000))⟩,
    ⟨689, true, ((mkRat (106137) 1000000))⟩,
    ⟨346, true, ((mkRat (165889) 1000000))⟩,
    ⟨156, true, ((mkRat (124393) 1000000))⟩,
    ⟨356, true, ((mkRat (105483) 500000))⟩,
    ⟨168, true, ((mkRat (53103) 250000))⟩,
    ⟨16, true, ((mkRat (131979) 500000))⟩,
    ⟨36, true, ((mkRat (354537) 1000000))⟩,
    ⟨67, true, ((mkRat (268591) 1000000))⟩,
    ⟨568, true, ((mkRat (100253) 500000))⟩,
    ⟨279, true, ((mkRat (64097) 500000))⟩,
    ⟨89, true, ((mkRat (127447) 500000))⟩,
    ⟨13, true, ((mkRat (142299) 200000))⟩,
    ⟨49, true, ((mkRat (23537) 40000))⟩,
    ⟨38, true, ((mkRat (7913) 12500))⟩,
    ⟨78, true, ((mkRat (220447) 500000))⟩,
    ⟨345, true, ((mkRat (93971) 200000))⟩,
    ⟨348, true, ((mkRat (37321) 100000))⟩,
    ⟨368, true, ((mkRat (292137) 1000000))⟩,
    ⟨458, true, ((mkRat (124567) 250000))⟩,
    ⟨468, true, ((mkRat (227533) 1000000))⟩,
    ⟨469, true, ((mkRat (151403) 1000000))⟩,
    ⟨145, true, ((mkRat (127007) 1000000))⟩,
    ⟨579, true, ((mkRat (51059) 500000))⟩,
    ⟨357, true, ((mkRat (140939) 1000000))⟩,
    ⟨239, true, ((mkRat (68579) 500000))⟩,
    ⟨359, true, ((mkRat (40139) 250000))⟩,
    ⟨69, true, ((mkRat (6599) 40000))⟩,
    ⟨356, true, ((mkRat (227519) 1000000))⟩,
    ⟨367, true, ((mkRat (90269) 500000))⟩,
    ⟨567, true, ((mkRat (306133) 1000000))⟩,
    ⟨569, true, ((mkRat (20081) 125000))⟩,
    ⟨678, true, ((mkRat (3271) 20000))⟩,
    ⟨16, true, ((mkRat (267471) 1000000))⟩,
    ⟨46, true, ((mkRat (141569) 500000))⟩,
    ⟨368, false, ((mkRat (3173) 8000))⟩,
    ⟨39, true, ((mkRat (1793) 6250))⟩,
    ⟨59, true, ((mkRat (652) 3125))⟩,
    ⟨69, true, ((mkRat (176559) 1000000))⟩,
    ⟨149, true, ((mkRat (28749) 250000))⟩,
    ⟨489, true, ((mkRat (96429) 500000))⟩,
    ⟨689, true, ((mkRat (54511) 500000))⟩,
    ⟨13, true, ((mkRat (11172) 15625))⟩,
    ⟨18, true, ((mkRat (572883) 1000000))⟩,
    ⟨38, true, ((mkRat (317387) 500000))⟩,
    ⟨48, true, ((mkRat (603671) 1000000))⟩,
    ⟨49, true, ((mkRat (6111) 10000))⟩,
    ⟨345, true, ((mkRat (60801) 125000))⟩,
    ⟨348, true, ((mkRat (189429) 500000))⟩,
    ⟨358, true, ((mkRat (86639) 250000))⟩,
    ⟨368, true, ((mkRat (147511) 500000))⟩,
    ⟨458, true, ((mkRat (521039) 1000000))⟩,
    ⟨459, true, ((mkRat (405051) 1000000))⟩,
    ⟨578, true, ((mkRat (144059) 500000))⟩,
    ⟨36, true, ((mkRat (355187) 1000000))⟩,
    ⟨39, true, ((mkRat (29011) 100000))⟩,
    ⟨234, true, ((mkRat (72009) 200000))⟩,
    ⟨134, true, ((mkRat (160937) 1000000))⟩,
    ⟨57, true, ((mkRat (226727) 1000000))⟩,
    ⟨58, true, ((mkRat (5692) 15625))⟩,
    ⟨56, true, ((mkRat (213999) 1000000))⟩,
    ⟨489, true, ((mkRat (199147) 1000000))⟩,
    ⟨689, true, ((mkRat (5483) 50000))⟩,
    ⟨346, true, ((mkRat (2691) 15625))⟩,
    ⟨156, true, ((mkRat (132193) 1000000))⟩,
    ⟨168, true, ((mkRat (11459) 50000))⟩,
    ⟨245, true, ((mkRat (60099) 500000))⟩,
    ⟨16, true, ((mkRat (270567) 1000000))⟩,
    ⟨36, true, ((mkRat (91271) 250000))⟩,
    ⟨67, true, ((mkRat (275023) 1000000))⟩,
    ⟨568, true, ((mkRat (20879) 100000))⟩,
    ⟨279, true, ((mkRat (64503) 500000))⟩,
    ⟨89, true, ((mkRat (6421) 25000))⟩,
    ⟨13, true, ((mkRat (728651) 1000000))⟩,
    ⟨38, true, ((mkRat (12799) 20000))⟩,
    ⟨478, true, ((mkRat (21643) 200000))⟩,
    ⟨78, true, ((mkRat (11071) 25000))⟩,
    ⟨345, true, ((mkRat (492743) 1000000))⟩,
    ⟨348, true, ((mkRat (385147) 1000000))⟩,
    ⟨368, true, ((mkRat (14783) 50000))⟩,
    ⟨458, true, ((mkRat (529323) 1000000))⟩,
    ⟨468, true, ((mkRat (117911) 500000))⟩,
    ⟨469, true, ((mkRat (155063) 1000000))⟩,
    ⟨145, true, ((mkRat (127667) 1000000))⟩,
    ⟨579, true, ((mkRat (12791) 125000))⟩,
    ⟨357, true, ((mkRat (70997) 500000))⟩,
    ⟨239, true, ((mkRat (137997) 1000000))⟩,
    ⟨359, true, ((mkRat (82339) 500000))⟩,
    ⟨356, true, ((mkRat (238549) 1000000))⟩,
    ⟨367, true, ((mkRat (91443) 500000))⟩,
    ⟨567, true, ((mkRat (30799) 100000))⟩,
    ⟨569, true, ((mkRat (168189) 1000000))⟩,
    ⟨678, true, ((mkRat (84629) 500000))⟩,
    ⟨468, true, ((mkRat (236269) 1000000))⟩,
    ⟨16, true, ((mkRat (6827) 25000))⟩,
    ⟨36, false, ((mkRat (489949) 1000000))⟩,
    ⟨46, true, ((mkRat (57649) 200000))⟩,
    ⟨368, false, ((mkRat (395713) 1000000))⟩,
    ⟨59, true, ((mkRat (211149) 1000000))⟩,
    ⟨69, true, ((mkRat (179989) 1000000))⟩,
    ⟨149, true, ((mkRat (57853) 500000))⟩,
    ⟨489, true, ((mkRat (202373) 1000000))⟩,
    ⟨689, true, ((mkRat (22327) 200000))⟩,
    ⟨13, true, ((mkRat (182791) 250000))⟩,
    ⟨18, true, ((mkRat (29763) 50000))⟩,
    ⟨48, true, ((mkRat (308757) 500000))⟩,
    ⟨49, true, ((mkRat (623297) 1000000))⟩,
    ⟨345, true, ((mkRat (503773) 1000000))⟩,
    ⟨348, true, ((mkRat (388373) 1000000))⟩,
    ⟨358, true, ((mkRat (175339) 500000))⟩,
    ⟨368, true, ((mkRat (59527) 200000))⟩,
    ⟨458, true, ((mkRat (538059) 1000000))⟩,
    ⟨459, true, ((mkRat (104063) 250000))⟩,
    ⟨578, true, ((mkRat (36041) 125000))⟩,
    ⟨39, true, ((mkRat (294083) 1000000))⟩,
    ⟨234, true, ((mkRat (361871) 1000000))⟩,
    ⟨134, true, ((mkRat (162119) 1000000))⟩,
    ⟨235, true, ((mkRat (47469) 500000))⟩,
    ⟨57, true, ((mkRat (227577) 1000000))⟩,
    ⟨58, true, ((mkRat (23149) 62500))⟩,
    ⟨56, true, ((mkRat (3363) 15625))⟩,
    ⟨489, true, ((mkRat (10251) 50000))⟩,
    ⟨689, true, ((mkRat (14009) 125000))⟩,
    ⟨369, true, ((mkRat (23733) 250000))⟩,
    ⟨346, true, ((mkRat (17471) 100000))⟩,
    ⟨156, true, ((mkRat (33953) 250000))⟩,
    ⟨168, true, ((mkRat (118647) 500000))⟩,
    ⟨245, true, ((mkRat (120519) 1000000))⟩,
    ⟨258, true, ((mkRat (195989) 1000000))⟩,
    ⟨16, true, ((mkRat (11033) 40000))⟩,
    ⟨36, true, ((mkRat (185051) 500000))⟩,
    ⟨67, true, ((mkRat (69823) 250000))⟩,
    ⟨568, true, ((mkRat (212539) 1000000))⟩,
    ⟨279, true, ((mkRat (129181) 1000000))⟩,
    ⟨89, true, ((mkRat (257797) 1000000))⟩,
    ⟨13, true, ((mkRat (738927) 1000000))⟩,
    ⟨23, true, ((mkRat (140469) 500000))⟩,
    ⟨28, true, ((mkRat (659373) 1000000))⟩,
    ⟨45, false, ((mkRat (152089) 250000))⟩,
    ⟨38, false, ((mkRat (396331) 500000))⟩,
    ⟨38, true, ((mkRat (8061) 12500))⟩,
    ⟨478, true, ((mkRat (31001) 250000))⟩,
    ⟨78, true, ((mkRat (443797) 1000000))⟩,
    ⟨345, true, ((mkRat (506259) 1000000))⟩,
    ⟨348, true, ((mkRat (19551) 50000))⟩,
    ⟨368, true, ((mkRat (75001) 250000))⟩,
    ⟨458, true, ((mkRat (33863) 62500))⟩,
    ⟨468, true, ((mkRat (239767) 1000000))⟩,
    ⟨469, true, ((mkRat (156727) 1000000))⟩,
    ⟨145, true, ((mkRat (127973) 1000000))⟩,
    ⟨579, true, ((mkRat (102373) 1000000))⟩,
    ⟨357, true, ((mkRat (71189) 500000))⟩,
    ⟨359, true, ((mkRat (83457) 500000))⟩,
    ⟨356, true, ((mkRat (48709) 200000))⟩,
    ⟨367, true, ((mkRat (184003) 1000000))⟩,
    ⟨567, true, ((mkRat (154453) 500000))⟩,
    ⟨569, true, ((mkRat (170993) 1000000))⟩,
    ⟨678, true, ((mkRat (34823) 200000))⟩,
    ⟨468, true, ((mkRat (60431) 250000))⟩,
    ⟨469, true, ((mkRat (78693) 500000))⟩,
    ⟨16, true, ((mkRat (275859) 1000000))⟩,
    ⟨36, false, ((mkRat (242663) 500000))⟩,
    ⟨46, true, ((mkRat (290249) 1000000))⟩,
    ⟨368, false, ((mkRat (79071) 200000))⟩,
    ⟨467, true, ((mkRat (25797) 100000))⟩,
    ⟨59, true, ((mkRat (106139) 500000))⟩,
    ⟨169, true, ((mkRat (11971) 100000))⟩,
    ⟨39, false, ((mkRat (6582) 15625))⟩,
    ⟨69, true, ((mkRat (45343) 250000))⟩,
    ⟨149, true, ((mkRat (23207) 200000))⟩,
    ⟨489, true, ((mkRat (41287) 200000))⟩,
    ⟨689, true, ((mkRat (56713) 500000))⟩,
    ⟨13, true, ((mkRat (738961) 1000000))⟩,
    ⟨18, true, ((mkRat (606153) 1000000))⟩,
    ⟨46, false, ((mkRat (24943) 62500))⟩,
    ⟨48, true, ((mkRat (624973) 1000000))⟩,
    ⟨49, true, ((mkRat (629007) 1000000))⟩,
    ⟨345, true, ((mkRat (102251) 200000))⟩,
    ⟨348, true, ((mkRat (78487) 200000))⟩,
    ⟨358, true, ((mkRat (176457) 500000))⟩,
    ⟨368, true, ((mkRat (150679) 500000))⟩,
    ⟨458, true, ((mkRat (547263) 1000000))⟩,
    ⟨459, true, ((mkRat (421379) 1000000))⟩,
    ⟨578, true, ((mkRat (288373) 1000000))⟩,
    ⟨37, false, ((mkRat (491539) 1000000))⟩,
    ⟨37, true, ((mkRat (15301) 50000))⟩,
    ⟨238, true, ((mkRat (87583) 500000))⟩,
    ⟨134, true, ((mkRat (162623) 1000000))⟩,
    ⟨145, true, ((mkRat (128857) 1000000))⟩,
    ⟨235, true, ((mkRat (96579) 1000000))⟩,
    ⟨57, true, ((mkRat (227887) 1000000))⟩,
    ⟨58, true, ((mkRat (373687) 1000000))⟩,
    ⟨56, true, ((mkRat (215827) 1000000))⟩,
    ⟨489, true, ((mkRat (41591) 200000))⟩,
    ⟨689, true, ((mkRat (4549) 40000))⟩,
    ⟨369, true, ((mkRat (96529) 1000000))⟩,
    ⟨346, true, ((mkRat (176297) 1000000))⟩,
    ⟨156, true, ((mkRat (34431) 250000))⟩,
    ⟨168, true, ((mkRat (1509) 6250))⟩,
    ⟨245, true, ((mkRat (120739) 1000000))⟩,
    ⟨258, true, ((mkRat (49957) 250000))⟩,
    ⟨16, true, ((mkRat (278991) 1000000))⟩,
    ⟨36, true, ((mkRat (374463) 1000000))⟩,
    ⟨67, true, ((mkRat (282827) 1000000))⟩,
    ⟨568, true, ((mkRat (215551) 1000000))⟩,
    ⟨279, true, ((mkRat (65437) 500000))⟩,
    ⟨89, true, ((mkRat (64569) 250000))⟩,
    ⟨13, true, ((mkRat (373227) 500000))⟩,
    ⟨18, true, ((mkRat (613431) 1000000))⟩,
    ⟨23, true, ((mkRat (282579) 1000000))⟩,
    ⟨28, true, ((mkRat (133303) 200000))⟩,
    ⟨45, false, ((mkRat (300437) 500000))⟩,
    ⟨38, false, ((mkRat (787681) 1000000))⟩,
    ⟨478, true, ((mkRat (6621) 50000))⟩,
    ⟨78, true, ((mkRat (111069) 250000))⟩,
    ⟨159, true, ((mkRat (428427) 1000000))⟩,
    ⟨345, true, ((mkRat (256421) 500000))⟩,
    ⟨348, true, ((mkRat (78791) 200000))⟩,
    ⟨368, true, ((mkRat (151627) 500000))⟩,
    ⟨458, true, ((mkRat (22011) 40000))⟩,
    ⟨469, true, ((mkRat (157559) 1000000))⟩,
    ⟨569, true, ((mkRat (21549) 125000))⟩,
    ⟨579, true, ((mkRat (25703) 250000))⟩,
    ⟨357, true, ((mkRat (71363) 500000))⟩,
    ⟨39, true, ((mkRat (148311) 500000))⟩,
    ⟨359, true, ((mkRat (168103) 1000000))⟩,
    ⟨356, true, ((mkRat (245919) 1000000))⟩,
    ⟨367, true, ((mkRat (46221) 250000))⟩,
    ⟨567, true, ((mkRat (154619) 500000))⟩,
    ⟨678, true, ((mkRat (176709) 1000000))⟩,
    ⟨468, true, ((mkRat (244911) 1000000))⟩,
    ⟨469, true, ((mkRat (158493) 1000000))⟩,
    ⟨36, false, ((mkRat (3859) 8000))⟩,
    ⟨46, true, ((mkRat (36441) 125000))⟩,
    ⟨368, false, ((mkRat (197563) 500000))⟩,
    ⟨467, true, ((mkRat (2599) 10000))⟩,
    ⟨59, true, ((mkRat (212889) 1000000))⟩,
    ⟨169, true, ((mkRat (60239) 500000))⟩,
    ⟨39, false, ((mkRat (52309) 125000))⟩,
    ⟨69, true, ((mkRat (182469) 1000000))⟩,
    ⟨149, true, ((mkRat (58171) 500000))⟩,
    ⟨489, true, ((mkRat (104479) 500000))⟩,
    ⟨689, true, ((mkRat (28703) 250000))⟩,
    ⟨38, true, ((mkRat (323949) 500000))⟩,
    ⟨46, false, ((mkRat (393623) 1000000))⟩,
    ⟨48, true, ((mkRat (629439) 1000000))⟩,
    ⟨49, true, ((mkRat (63249) 100000))⟩,
    ⟨345, true, ((mkRat (32201) 62500))⟩,
    ⟨348, true, ((mkRat (197479) 500000))⟩,
    ⟨358, true, ((mkRat (354103) 1000000))⟩,
    ⟨368, true, ((mkRat (304341) 1000000))⟩,
    ⟨458, true, ((mkRat (276731) 500000))⟩,
    ⟨459, true, ((mkRat (84777) 200000))⟩,
    ⟨578, true, ((mkRat (72203) 250000))⟩,
    ⟨37, false, ((mkRat (484723) 1000000))⟩,
    ⟨37, true, ((mkRat (76719) 250000))⟩,
    ⟨238, true, ((mkRat (178523) 1000000))⟩,
    ⟨134, true, ((mkRat (162937) 1000000))⟩,
    ⟨145, true, ((mkRat (65323) 500000))⟩,
    ⟨235, true, ((mkRat (98429) 1000000))⟩,
    ⟨57, true, ((mkRat (228167) 1000000))⟩,
    ⟨58, true, ((mkRat (46957) 125000))⟩,
    ⟨56, true, ((mkRat (3376) 15625))⟩,
    ⟨489, true, ((mkRat (104943) 500000))⟩,
    ⟨689, true, ((mkRat (28763) 250000))⟩,
    ⟨369, true, ((mkRat (19509) 200000))⟩,
    ⟨346, true, ((mkRat (177257) 1000000))⟩,
    ⟨156, true, ((mkRat (27819) 200000))⟩,
    ⟨168, true, ((mkRat (122101) 500000))⟩,
    ⟨245, true, ((mkRat (120961) 1000000))⟩,
    ⟨258, true, ((mkRat (50641) 250000))⟩,
    ⟨16, true, ((mkRat (282371) 1000000))⟩,
    ⟨36, true, ((mkRat (188769) 500000))⟩,
    ⟨67, true, ((mkRat (28471) 100000))⟩,
    ⟨568, true, ((mkRat (27207) 125000))⟩,
    ⟨279, true, ((mkRat (26627) 200000))⟩,
    ⟨89, true, ((mkRat (25859) 100000))⟩,
    ⟨13, true, ((mkRat (752909) 1000000))⟩,
    ⟨18, true, ((mkRat (619573) 1000000))⟩,
    ⟨23, true, ((mkRat (284429) 1000000))⟩,
    ⟨28, true, ((mkRat (33561) 50000))⟩,
    ⟨45, false, ((mkRat (596913) 1000000))⟩,
    ⟨38, false, ((mkRat (784501) 1000000))⟩,
    ⟨478, true, ((mkRat (27473) 200000))⟩,
    ⟨78, true, ((mkRat (44459) 100000))⟩,
    ⟨159, true, ((mkRat (86393) 200000))⟩,
    ⟨345, true, ((mkRat (32261) 62500))⟩,
    ⟨348, true, ((mkRat (197943) 500000))⟩,
    ⟨368, true, ((mkRat (305597) 1000000))⟩,
    ⟨458, true, ((mkRat (555567) 1000000))⟩,
    ⟨569, true, ((mkRat (173461) 1000000))⟩,
    ⟨579, true, ((mkRat (51699) 500000))⟩,
    ⟨357, true, ((mkRat (14301) 100000))⟩,
    ⟨39, true, ((mkRat (298339) 1000000))⟩,
    ⟨359, true, ((mkRat (168811) 1000000))⟩,
    ⟨356, true, ((mkRat (6181) 25000))⟩,
    ⟨367, true, ((mkRat (18607) 100000))⟩,
    ⟨567, true, ((mkRat (19353) 62500))⟩,
    ⟨678, true, ((mkRat (178481) 1000000))⟩,
    ⟨468, true, ((mkRat (123517) 500000))⟩,
    ⟨469, true, ((mkRat (159107) 1000000))⟩,
    ⟨36, false, ((mkRat (48059) 100000))⟩,
    ⟨46, true, ((mkRat (146151) 500000))⟩,
    ⟨368, false, ((mkRat (98747) 250000))⟩,
    ⟨467, true, ((mkRat (261067) 1000000))⟩,
    ⟨59, true, ((mkRat (106627) 500000))⟩,
    ⟨169, true, ((mkRat (120989) 1000000))⟩,
    ⟨39, false, ((mkRat (416699) 1000000))⟩,
    ⟨69, true, ((mkRat (91601) 500000))⟩,
    ⟨149, true, ((mkRat (14601) 125000))⟩,
    ⟨489, true, ((mkRat (210557) 1000000))⟩,
    ⟨689, true, ((mkRat (28949) 250000))⟩,
    ⟨38, true, ((mkRat (649929) 1000000))⟩,
    ⟨46, false, ((mkRat (390573) 1000000))⟩,
    ⟨48, true, ((mkRat (39521) 62500))⟩,
    ⟨49, true, ((mkRat (634611) 1000000))⟩,
    ⟨345, true, ((mkRat (517497) 1000000))⟩,
    ⟨348, true, ((mkRat (396557) 1000000))⟩,
    ⟨358, true, ((mkRat (354811) 1000000))⟩,
    ⟨368, true, ((mkRat (306341) 1000000))⟩,
    ⟨458, true, ((mkRat (55769) 100000))⟩,
    ⟨459, true, ((mkRat (13299) 31250))⟩,
    ⟨578, true, ((mkRat (144699) 500000))⟩,
    ⟨37, false, ((mkRat (480487) 1000000))⟩,
    ⟨37, true, ((mkRat (307841) 1000000))⟩,
    ⟨238, true, ((mkRat (11303) 62500))⟩,
    ⟨134, true, ((mkRat (32627) 200000))⟩,
    ⟨145, true, ((mkRat (131667) 1000000))⟩,
    ⟨235, true, ((mkRat (6217) 62500))⟩,
    ⟨57, true, ((mkRat (57099) 250000))⟩,
    ⟨58, true, ((mkRat (94229) 250000))⟩,
    ⟨56, true, ((mkRat (216341) 1000000))⟩,
    ⟨489, true, ((mkRat (8447) 40000))⟩,
    ⟨689, true, ((mkRat (2899) 25000))⟩,
    ⟨369, true, ((mkRat (6137) 62500))⟩,
    ⟨346, true, ((mkRat (177887) 1000000))⟩,
    ⟨156, true, ((mkRat (140141) 1000000))⟩,
    ⟨168, true, ((mkRat (61531) 250000))⟩,
    ⟨245, true, ((mkRat (121089) 1000000))⟩,
    ⟨258, true, ((mkRat (102149) 500000))⟩,
    ⟨16, true, ((mkRat (284803) 1000000))⟩,
    ⟨36, true, ((mkRat (94887) 250000))⟩,
    ⟨67, true, ((mkRat (142997) 500000))⟩,
    ⟨568, true, ((mkRat (219029) 1000000))⟩,
    ⟨279, true, ((mkRat (134727) 1000000))⟩,
    ⟨89, true, ((mkRat (647) 2500))⟩,
    ⟨13, true, ((mkRat (757351) 1000000))⟩,
    ⟨18, true, ((mkRat (623927) 1000000))⟩,
    ⟨23, true, ((mkRat (8921) 31250))⟩,
    ⟨28, true, ((mkRat (337107) 500000))⟩,
    ⟨45, false, ((mkRat (74329) 125000))⟩,
    ⟨38, false, ((mkRat (391289) 500000))⟩,
    ⟨478, true, ((mkRat (4393) 31250))⟩,
    ⟨78, true, ((mkRat (278) 625))⟩,
    ⟨159, true, ((mkRat (434591) 1000000))⟩,
    ⟨345, true, ((mkRat (518127) 1000000))⟩,
    ⟨348, true, ((mkRat (15887) 40000))⟩,
    ⟨368, true, ((mkRat (19197) 62500))⟩,
    ⟨458, true, ((mkRat (559063) 1000000))⟩,
    ⟨569, true, ((mkRat (2722) 15625))⟩,
    ⟨579, true, ((mkRat (10381) 100000))⟩,
    ⟨357, true, ((mkRat (71681) 500000))⟩,
    ⟨39, true, ((mkRat (37461) 125000))⟩,
    ⟨359, true, ((mkRat (169357) 1000000))⟩,
    ⟨356, true, ((mkRat (248029) 1000000))⟩,
    ⟨367, true, ((mkRat (37399) 200000))⟩,
    ⟨567, true, ((mkRat (310051) 1000000))⟩,
    ⟨678, true, ((mkRat (179647) 1000000))⟩,
    ⟨468, true, ((mkRat (124261) 500000))⟩,
    ⟨469, true, ((mkRat (9977) 62500))⟩,
    ⟨36, false, ((mkRat (479419) 1000000))⟩,
    ⟨46, true, ((mkRat (29281) 100000))⟩,
    ⟨368, false, ((mkRat (394897) 1000000))⟩,
    ⟨467, true, ((mkRat (130917) 500000))⟩,
    ⟨59, true, ((mkRat (213487) 1000000))⟩,
    ⟨169, true, ((mkRat (24269) 200000))⟩,
    ⟨39, false, ((mkRat (415627) 1000000))⟩,
    ⟨69, true, ((mkRat (45927) 250000))⟩,
    ⟨149, true, ((mkRat (117077) 1000000))⟩,
    ⟨489, true, ((mkRat (6613) 31250))⟩,
    ⟨689, true, ((mkRat (29111) 250000))⟩,
    ⟨38, true, ((mkRat (20359) 31250))⟩,
    ⟨46, false, ((mkRat (194261) 500000))⟩,
    ⟨48, true, ((mkRat (158583) 250000))⟩,
    ⟨49, true, ((mkRat (12723) 20000))⟩,
    ⟨345, true, ((mkRat (129729) 250000))⟩,
    ⟨348, true, ((mkRat (24851) 62500))⟩,
    ⟨358, true, ((mkRat (355357) 1000000))⟩,
    ⟨368, true, ((mkRat (76909) 250000))⟩,
    ⟨458, true, ((mkRat (560551) 1000000))⟩,
    ⟨459, true, ((mkRat (10671) 25000))⟩,
    ⟨578, true, ((mkRat (28981) 100000))⟩,
    ⟨37, false, ((mkRat (477747) 1000000))⟩,
    ⟨37, true, ((mkRat (154193) 500000))⟩,
    ⟨238, true, ((mkRat (22799) 125000))⟩,
    ⟨134, true, ((mkRat (163267) 1000000))⟩,
    ⟨145, true, ((mkRat (66181) 500000))⟩,
    ⟨235, true, ((mkRat (1564) 15625))⟩,
    ⟨57, true, ((mkRat (5717) 25000))⟩,
    ⟨58, true, ((mkRat (188911) 500000))⟩,
    ⟨56, true, ((mkRat (216621) 1000000))⟩,
    ⟨489, true, ((mkRat (212043) 1000000))⟩,
    ⟨689, true, ((mkRat (116551) 1000000))⟩,
    ⟨369, true, ((mkRat (12331) 125000))⟩,
    ⟨346, true, ((mkRat (178341) 1000000))⟩,
    ⟨156, true, ((mkRat (140881) 1000000))⟩,
    ⟨168, true, ((mkRat (49491) 200000))⟩,
    ⟨245, true, ((mkRat (60583) 500000))⟩,
    ⟨258, true, ((mkRat (6421) 31250))⟩,
    ⟨16, true, ((mkRat (286453) 1000000))⟩,
    ⟨36, true, ((mkRat (3047) 8000))⟩,
    ⟨67, true, ((mkRat (7171) 25000))⟩,
    ⟨568, true, ((mkRat (54981) 250000))⟩,
    ⟨279, true, ((mkRat (67861) 500000))⟩,
    ⟨89, true, ((mkRat (129471) 500000))⟩,
    ⟨13, true, ((mkRat (95041) 125000))⟩,
    ⟨18, true, ((mkRat (156727) 250000))⟩,
    ⟨23, true, ((mkRat (17881) 62500))⟩,
    ⟨28, true, ((mkRat (338147) 500000))⟩,
    ⟨45, false, ((mkRat (593213) 1000000))⟩,
    ⟨38, false, ((mkRat (195329) 250000))⟩,
    ⟨478, true, ((mkRat (71391) 500000))⟩,
    ⟨78, true, ((mkRat (222471) 500000))⟩,
    ⟨159, true, ((mkRat (218217) 500000))⟩,
    ⟨345, true, ((mkRat (51937) 100000))⟩,
    ⟨348, true, ((mkRat (398043) 1000000))⟩,
    ⟨368, true, ((mkRat (308199) 1000000))⟩,
    ⟨458, true, ((mkRat (280723) 500000))⟩,
    ⟨569, true, ((mkRat (87361) 500000))⟩,
    ⟨579, true, ((mkRat (26017) 250000))⟩,
    ⟨357, true, ((mkRat (71801) 500000))⟩,
    ⟨39, true, ((mkRat (75141) 250000))⟩,
    ⟨359, true, ((mkRat (84863) 500000))⟩,
    ⟨356, true, ((mkRat (9943) 40000))⟩,
    ⟨367, true, ((mkRat (187603) 1000000))⟩,
    ⟨567, true, ((mkRat (310391) 1000000))⟩,
    ⟨678, true, ((mkRat (180499) 1000000))⟩,
    ⟨468, true, ((mkRat (249551) 1000000))⟩,
    ⟨469, true, ((mkRat (159991) 1000000))⟩,
    ⟨36, false, ((mkRat (19143) 40000))⟩,
    ⟨46, true, ((mkRat (36647) 125000))⟩,
    ⟨368, false, ((mkRat (24677) 62500))⟩,
    ⟨467, true, ((mkRat (131193) 500000))⟩,
    ⟨59, true, ((mkRat (42731) 200000))⟩,
    ⟨169, true, ((mkRat (121591) 1000000))⟩,
    ⟨39, false, ((mkRat (103731) 250000))⟩,
    ⟨69, true, ((mkRat (2876) 15625))⟩,
    ⟨149, true, ((mkRat (5863) 50000))⟩,
    ⟨489, true, ((mkRat (42467) 200000))⟩,
    ⟨689, true, ((mkRat (58437) 500000))⟩,
    ⟨38, true, ((mkRat (326253) 500000))⟩,
    ⟨46, false, ((mkRat (96781) 250000))⟩,
    ⟨48, true, ((mkRat (635727) 1000000))⟩,
    ⟨49, true, ((mkRat (637231) 1000000))⟩,
    ⟨345, true, ((mkRat (129979) 250000))⟩,
    ⟨348, true, ((mkRat (79667) 200000))⟩,
    ⟨358, true, ((mkRat (177863) 500000))⟩,
    ⟨368, true, ((mkRat (154261) 500000))⟩,
    ⟨458, true, ((mkRat (22499) 40000))⟩,
    ⟨459, true, ((mkRat (427713) 1000000))⟩,
    ⟨578, true, ((mkRat (72517) 250000))⟩,
    ⟨37, false, ((mkRat (475903) 1000000))⟩,
    ⟨37, true, ((mkRat (308711) 1000000))⟩,
    ⟨238, true, ((mkRat (183419) 1000000))⟩,
    ⟨134, true, ((mkRat (40839) 250000))⟩,
    ⟨145, true, ((mkRat (3321) 25000))⟩,
    ⟨235, true, ((mkRat (12563) 125000))⟩,
    ⟨57, true, ((mkRat (114437) 500000))⟩,
    ⟨58, true, ((mkRat (378433) 1000000))⟩,
    ⟨56, true, ((mkRat (54213) 250000))⟩,
    ⟨489, true, ((mkRat (53157) 250000))⟩,
    ⟨689, true, ((mkRat (23389) 200000))⟩,
    ⟨369, true, ((mkRat (98951) 1000000))⟩,
    ⟨346, true, ((mkRat (178649) 1000000))⟩,
    ⟨156, true, ((mkRat (70693) 500000))⟩,
    ⟨168, true, ((mkRat (124179) 500000))⟩,
    ⟨245, true, ((mkRat (121217) 1000000))⟩,
    ⟨258, true, ((mkRat (51571) 250000))⟩,
    ⟨16, true, ((mkRat (57513) 200000))⟩,
    ⟨36, true, ((mkRat (381781) 1000000))⟩,
    ⟨67, true, ((mkRat (8983) 31250))⟩,
    ⟨568, true, ((mkRat (11027) 50000))⟩,
    ⟨279, true, ((mkRat (27277) 200000))⟩,
    ⟨89, true, ((mkRat (259037) 1000000))⟩,
    ⟨13, true, ((mkRat (381173) 500000))⟩,
    ⟨18, true, ((mkRat (628923) 1000000))⟩,
    ⟨23, true, ((mkRat (35813) 125000))⟩,
    ⟨28, true, ((mkRat (677717) 1000000))⟩,
    ⟨45, false, ((mkRat (592213) 1000000))⟩,
    ⟨38, false, ((mkRat (780407) 1000000))⟩,
    ⟨478, true, ((mkRat (144319) 1000000))⟩,
    ⟨78, true, ((mkRat (445037) 1000000))⟩,
    ⟨159, true, ((mkRat (437699) 1000000))⟩,
    ⟨345, true, ((mkRat (16257) 31250))⟩,
    ⟨348, true, ((mkRat (99657) 250000))⟩,
    ⟨368, true, ((mkRat (9653) 31250))⟩,
    ⟨458, true, ((mkRat (563091) 1000000))⟩,
    ⟨569, true, ((mkRat (175077) 1000000))⟩,
    ⟨579, true, ((mkRat (1303) 12500))⟩,
    ⟨357, true, ((mkRat (28751) 200000))⟩,
    ⟨39, true, ((mkRat (301141) 1000000))⟩,
    ⟨359, true, ((mkRat (169973) 1000000))⟩,
    ⟨356, true, ((mkRat (124477) 500000))⟩,
    ⟨367, true, ((mkRat (23501) 125000))⟩,
    ⟨567, true, ((mkRat (38827) 125000))⟩,
    ⟨678, true, ((mkRat (45273) 250000))⟩,
    ⟨468, true, ((mkRat (15641) 62500))⟩,
    ⟨469, true, ((mkRat (40059) 250000))⟩,
    ⟨46, true, ((mkRat (18339) 62500))⟩,
    ⟨467, true, ((mkRat (262761) 1000000))⟩,
    ⟨29, true, ((mkRat (436141) 1000000))⟩,
    ⟨59, true, ((mkRat (26721) 125000))⟩,
    ⟨169, true, ((mkRat (121759) 1000000))⟩,
    ⟨39, false, ((mkRat (414417) 1000000))⟩,
    ⟨69, true, ((mkRat (46079) 250000))⟩,
    ⟨489, true, ((mkRat (212829) 1000000))⟩,
    ⟨689, true, ((mkRat (29291) 250000))⟩,
    ⟨38, true, ((mkRat (326589) 500000))⟩,
    ⟨46, false, ((mkRat (386133) 1000000))⟩,
    ⟨48, true, ((mkRat (15917) 25000))⟩,
    ⟨49, true, ((mkRat (79747) 125000))⟩,
    ⟨345, true, ((mkRat (520603) 1000000))⟩,
    ⟨348, true, ((mkRat (398829) 1000000))⟩,
    ⟨358, true, ((mkRat (355973) 1000000))⟩,
    ⟨368, true, ((mkRat (61823) 200000))⟩,
    ⟨458, true, ((mkRat (140949) 250000))⟩,
    ⟨459, true, ((mkRat (428313) 1000000))⟩,
    ⟨578, true, ((mkRat (907) 3125))⟩,
    ⟨39, true, ((mkRat (301387) 1000000))⟩,
    ⟨37, false, ((mkRat (474603) 1000000))⟩,
    ⟨37, true, ((mkRat (77231) 250000))⟩,
    ⟨238, true, ((mkRat (184133) 1000000))⟩,
    ⟨134, true, ((mkRat (81709) 500000))⟩,
    ⟨145, true, ((mkRat (133181) 1000000))⟩,
    ⟨235, true, ((mkRat (10079) 100000))⟩,
    ⟨57, true, ((mkRat (228997) 1000000))⟩,
    ⟨58, true, ((mkRat (11839) 31250))⟩,
    ⟨56, true, ((mkRat (54251) 250000))⟩,
    ⟨489, true, ((mkRat (213029) 1000000))⟩,
    ⟨346, true, ((mkRat (178857) 1000000))⟩,
    ⟨156, true, ((mkRat (14173) 100000))⟩,
    ⟨278, true, ((mkRat (197327) 1000000))⟩,
    ⟨167, true, ((mkRat (41169) 200000))⟩,
    ⟨168, true, ((mkRat (248977) 1000000))⟩,
    ⟨16, true, ((mkRat (288333) 1000000))⟩,
    ⟨36, true, ((mkRat (95597) 250000))⟩,
    ⟨67, true, ((mkRat (71971) 250000))⟩,
    ⟨568, true, ((mkRat (44191) 200000))⟩,
    ⟨279, true, ((mkRat (136847) 1000000))⟩,
    ⟨89, true, ((mkRat (259103) 1000000))⟩,
    ⟨13, true, ((mkRat (763721) 1000000))⟩,
    ⟨17, true, ((mkRat (391031) 500000))⟩,
    ⟨18, true, ((mkRat (63031) 100000))⟩,
    ⟨23, true, ((mkRat (28679) 100000))⟩,
    ⟨38, true, ((mkRat (65349) 100000))⟩,
    ⟨47, true, ((mkRat (844069) 1000000))⟩,
    ⟨478, true, ((mkRat (145367) 1000000))⟩,
    ⟨78, true, ((mkRat (445103) 1000000))⟩,
    ⟨135, true, ((mkRat (120921) 250000))⟩,
    ⟨159, true, ((mkRat (219283) 500000))⟩,
    ⟨345, true, ((mkRat (520811) 1000000))⟩,
    ⟨348, true, ((mkRat (399029) 1000000))⟩,
    ⟨458, true, ((mkRat (564211) 1000000))⟩,
    ⟨569, true, ((mkRat (4383) 25000))⟩,
    ⟨579, true, ((mkRat (2609) 25000))⟩,
    ⟨357, true, ((mkRat (8991) 62500))⟩,
    ⟨359, true, ((mkRat (170141) 1000000))⟩,
    ⟨356, true, ((mkRat (24921) 100000))⟩,
    ⟨468, true, ((mkRat (250737) 1000000))⟩,
    ⟨489, true, ((mkRat (42633) 200000))⟩]
theorem bittt_node_rpmpmmmmmpStage0Records_eq : bittt_node_rpmpmmmmmpStage0Records = bittt_node_rpmpmmmmmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmmmmpStage0Area0_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area1_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area2_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area3_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area4_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area5_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area6_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area7_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area8_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area9_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area10_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area11_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area12_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area13_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area14_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area15_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area16_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area17_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area18_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area19_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area20_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area21_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area22_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area23_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area24_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area25_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area26_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area27_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area28_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area29_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area30_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area31_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area32_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area33_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area34_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area35_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area36_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area37_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area38_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area39_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area40_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area41_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area42_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (504,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area43_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (516,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area44_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (528,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area45_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (540,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area46_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (552,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area47_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (564,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area48_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (576,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area49_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (588,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area50_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (600,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area51_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (612,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area52_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (624,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area53_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (636,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area54_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (648,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area55_checked :
    bittt_node_rpmpmmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records (660,6) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Area_checked :
    bittt_node_rpmpmmmmmpStage0.area.check .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmmmmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12), (564, 12), (576, 12), (588, 12), (600, 12), (612, 12), (624, 12), (636, 12), (648, 12), (660, 6)] bittt_node_rpmpmmmmmpStage0Records_eq (by decide +kernel) bittt_node_rpmpmmmmmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmmmmpStage0Area0_checked, bittt_node_rpmpmmmmmpStage0Area1_checked, bittt_node_rpmpmmmmmpStage0Area2_checked, bittt_node_rpmpmmmmmpStage0Area3_checked, bittt_node_rpmpmmmmmpStage0Area4_checked, bittt_node_rpmpmmmmmpStage0Area5_checked, bittt_node_rpmpmmmmmpStage0Area6_checked, bittt_node_rpmpmmmmmpStage0Area7_checked, bittt_node_rpmpmmmmmpStage0Area8_checked, bittt_node_rpmpmmmmmpStage0Area9_checked, bittt_node_rpmpmmmmmpStage0Area10_checked, bittt_node_rpmpmmmmmpStage0Area11_checked, bittt_node_rpmpmmmmmpStage0Area12_checked, bittt_node_rpmpmmmmmpStage0Area13_checked, bittt_node_rpmpmmmmmpStage0Area14_checked, bittt_node_rpmpmmmmmpStage0Area15_checked, bittt_node_rpmpmmmmmpStage0Area16_checked, bittt_node_rpmpmmmmmpStage0Area17_checked, bittt_node_rpmpmmmmmpStage0Area18_checked, bittt_node_rpmpmmmmmpStage0Area19_checked, bittt_node_rpmpmmmmmpStage0Area20_checked, bittt_node_rpmpmmmmmpStage0Area21_checked, bittt_node_rpmpmmmmmpStage0Area22_checked, bittt_node_rpmpmmmmmpStage0Area23_checked, bittt_node_rpmpmmmmmpStage0Area24_checked, bittt_node_rpmpmmmmmpStage0Area25_checked, bittt_node_rpmpmmmmmpStage0Area26_checked, bittt_node_rpmpmmmmmpStage0Area27_checked, bittt_node_rpmpmmmmmpStage0Area28_checked, bittt_node_rpmpmmmmmpStage0Area29_checked, bittt_node_rpmpmmmmmpStage0Area30_checked, bittt_node_rpmpmmmmmpStage0Area31_checked, bittt_node_rpmpmmmmmpStage0Area32_checked, bittt_node_rpmpmmmmmpStage0Area33_checked, bittt_node_rpmpmmmmmpStage0Area34_checked, bittt_node_rpmpmmmmmpStage0Area35_checked, bittt_node_rpmpmmmmmpStage0Area36_checked, bittt_node_rpmpmmmmmpStage0Area37_checked, bittt_node_rpmpmmmmmpStage0Area38_checked, bittt_node_rpmpmmmmmpStage0Area39_checked, bittt_node_rpmpmmmmmpStage0Area40_checked, bittt_node_rpmpmmmmmpStage0Area41_checked, bittt_node_rpmpmmmmmpStage0Area42_checked, bittt_node_rpmpmmmmmpStage0Area43_checked, bittt_node_rpmpmmmmmpStage0Area44_checked, bittt_node_rpmpmmmmmpStage0Area45_checked, bittt_node_rpmpmmmmmpStage0Area46_checked, bittt_node_rpmpmmmmmpStage0Area47_checked, bittt_node_rpmpmmmmmpStage0Area48_checked, bittt_node_rpmpmmmmmpStage0Area49_checked, bittt_node_rpmpmmmmmpStage0Area50_checked, bittt_node_rpmpmmmmmpStage0Area51_checked, bittt_node_rpmpmmmmmpStage0Area52_checked, bittt_node_rpmpmmmmmpStage0Area53_checked, bittt_node_rpmpmmmmmpStage0Area54_checked, bittt_node_rpmpmmmmmpStage0Area55_checked]

theorem bittt_node_rpmpmmmmmpStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmmmmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmmmmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmmmmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Factors3_checked :
    (listSlice bittt_node_rpmpmmmmmpStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Factors4_checked :
    (listSlice bittt_node_rpmpmmmmmpStage0.coordinate.factors (32,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Factors5_checked :
    (listSlice bittt_node_rpmpmmmmmpStage0.coordinate.factors (40,5)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Factors_checked : bittt_node_rpmpmmmmmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmmmmpStage0Factors0_checked, bittt_node_rpmpmmmmmpStage0Factors1_checked, bittt_node_rpmpmmmmmpStage0Factors2_checked, bittt_node_rpmpmmmmmpStage0Factors3_checked, bittt_node_rpmpmmmmmpStage0Factors4_checked, bittt_node_rpmpmmmmmpStage0Factors5_checked]

def bittt_node_rpmpmmmmmpStage0CutData1 : List Cut := (bittt_node_rpmpmmmmmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmmmmpStage0CutBox1 : Box := [((mkRat (763721) 1000000), (mkRat (226437) 250000)), ((mkRat (14473) 20000), (mkRat (226437) 250000)), ((mkRat (316633) 1000000), (mkRat (39631) 100000)), ((mkRat (102183) 1000000), (mkRat (210169) 1000000)), ((mkRat (15383) 31250), (mkRat (621669) 1000000)), ((mkRat (102183) 1000000), (mkRat (9603) 62500)), ((mkRat (181629) 500000), (mkRat (65211) 125000)), ((mkRat (476341) 1000000), (mkRat (627763) 1000000)), ((mkRat (21899) 25000), 1), ((mkRat (155727) 250000), (mkRat (870913) 1000000)), ((mkRat (132119) 200000), (mkRat (83429) 100000)), ((mkRat (13479) 15625), 1), ((mkRat (682377) 1000000), (mkRat (25131) 31250)), ((mkRat (140929) 250000), (mkRat (764889) 1000000))]
theorem bittt_node_rpmpmmmmmpStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0CutData1 = some bittt_node_rpmpmmmmmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmmmmpStage0CutData2 : List Cut := (bittt_node_rpmpmmmmmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmmmmpStage0CutBox2 : Box := [((mkRat (391031) 500000), (mkRat (226437) 250000)), ((mkRat (14473) 20000), (mkRat (226437) 250000)), ((mkRat (316633) 1000000), (mkRat (39631) 100000)), ((mkRat (102677) 1000000), (mkRat (210169) 1000000)), ((mkRat (15383) 31250), (mkRat (621669) 1000000)), ((mkRat (102183) 1000000), (mkRat (9603) 62500)), ((mkRat (181629) 500000), (mkRat (65211) 125000)), ((mkRat (476341) 1000000), (mkRat (627763) 1000000)), ((mkRat (907719) 1000000), 1), ((mkRat (155727) 250000), (mkRat (209999) 250000)), ((mkRat (181207) 250000), (mkRat (83429) 100000)), ((mkRat (13479) 15625), 1), ((mkRat (682377) 1000000), (mkRat (25131) 31250)), ((mkRat (140929) 250000), (mkRat (764889) 1000000))]
theorem bittt_node_rpmpmmmmmpStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmpStage0CutBox1 bittt_node_rpmpmmmmmpStage0CutData2 = some bittt_node_rpmpmmmmmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmmmmpStage0CutData3 : List Cut := (bittt_node_rpmpmmmmmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmmmmpStage0CutBox3 : Box := [((mkRat (391031) 500000), (mkRat (226437) 250000)), ((mkRat (14473) 20000), (mkRat (875633) 1000000)), ((mkRat (316633) 1000000), (mkRat (39631) 100000)), ((mkRat (102677) 1000000), (mkRat (210169) 1000000)), ((mkRat (15383) 31250), (mkRat (621669) 1000000)), ((mkRat (102183) 1000000), (mkRat (9603) 62500)), ((mkRat (181629) 500000), (mkRat (65211) 125000)), ((mkRat (476341) 1000000), (mkRat (627763) 1000000)), ((mkRat (92171) 100000), 1), ((mkRat (654603) 1000000), (mkRat (209999) 250000)), ((mkRat (181207) 250000), (mkRat (25697) 31250)), ((mkRat (13479) 15625), 1), ((mkRat (682377) 1000000), (mkRat (25131) 31250)), ((mkRat (140929) 250000), (mkRat (764889) 1000000))]
theorem bittt_node_rpmpmmmmmpStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmpStage0CutBox2 bittt_node_rpmpmmmmmpStage0CutData3 = some bittt_node_rpmpmmmmmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmmmmpStage0CutData4 : List Cut := (bittt_node_rpmpmmmmmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmmmmpStage0CutBox4 : Box := [((mkRat (391031) 500000), (mkRat (885513) 1000000)), ((mkRat (14473) 20000), (mkRat (875633) 1000000)), ((mkRat (316633) 1000000), (mkRat (39631) 100000)), ((mkRat (102677) 1000000), (mkRat (210169) 1000000)), ((mkRat (15383) 31250), (mkRat (596589) 1000000)), ((mkRat (3319) 31250), (mkRat (9603) 62500)), ((mkRat (181629) 500000), (mkRat (65211) 125000)), ((mkRat (476341) 1000000), (mkRat (627763) 1000000)), ((mkRat (92171) 100000), 1), ((mkRat (654603) 1000000), (mkRat (797997) 1000000)), ((mkRat (181207) 250000), (mkRat (25697) 31250)), ((mkRat (896647) 1000000), 1), ((mkRat (682377) 1000000), (mkRat (25131) 31250)), ((mkRat (140929) 250000), (mkRat (764889) 1000000))]
theorem bittt_node_rpmpmmmmmpStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmpStage0CutBox3 bittt_node_rpmpmmmmmpStage0CutData4 = some bittt_node_rpmpmmmmmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmmmmpStage0CutData5 : List Cut := (bittt_node_rpmpmmmmmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmmmmpStage0CutBox5 : Box := [((mkRat (391031) 500000), (mkRat (885513) 1000000)), ((mkRat (14473) 20000), (mkRat (875633) 1000000)), ((mkRat (316633) 1000000), (mkRat (39631) 100000)), ((mkRat (102677) 1000000), (mkRat (79643) 500000)), ((mkRat (15383) 31250), (mkRat (596589) 1000000)), ((mkRat (3319) 31250), (mkRat (9603) 62500)), ((mkRat (181629) 500000), (mkRat (65211) 125000)), ((mkRat (476341) 1000000), (mkRat (627763) 1000000)), ((mkRat (959681) 1000000), 1), ((mkRat (654603) 1000000), (mkRat (797997) 1000000)), ((mkRat (183483) 250000), (mkRat (790541) 1000000)), ((mkRat (464513) 500000), 1), ((mkRat (682377) 1000000), (mkRat (25131) 31250)), ((mkRat (140929) 250000), (mkRat (764889) 1000000))]
theorem bittt_node_rpmpmmmmmpStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmpStage0CutBox4 bittt_node_rpmpmmmmmpStage0CutData5 = some bittt_node_rpmpmmmmmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmmmmpStage0CutData6 : List Cut := (bittt_node_rpmpmmmmmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmmmmpStage0CutBox6 : Box := [((mkRat (391031) 500000), (mkRat (885513) 1000000)), ((mkRat (14473) 20000), (mkRat (875633) 1000000)), ((mkRat (316633) 1000000), (mkRat (39631) 100000)), ((mkRat (102677) 1000000), (mkRat (79643) 500000)), ((mkRat (15383) 31250), (mkRat (596589) 1000000)), ((mkRat (3319) 31250), (mkRat (9603) 62500)), ((mkRat (181629) 500000), (mkRat (65211) 125000)), ((mkRat (261661) 500000), (mkRat (627763) 1000000)), ((mkRat (959681) 1000000), 1), ((mkRat (654603) 1000000), (mkRat (797997) 1000000)), ((mkRat (183483) 250000), (mkRat (790541) 1000000)), ((mkRat (464513) 500000), 1), ((mkRat (682377) 1000000), (mkRat (196609) 250000)), ((mkRat (284697) 500000), (mkRat (345053) 500000))]
theorem bittt_node_rpmpmmmmmpStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmpStage0CutBox5 bittt_node_rpmpmmmmmpStage0CutData6 = some bittt_node_rpmpmmmmmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmmmmpStage0CutData7 : List Cut := (bittt_node_rpmpmmmmmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmmmmpStage0CutBox7 : Box := [((mkRat (391031) 500000), (mkRat (885513) 1000000)), ((mkRat (14473) 20000), (mkRat (875633) 1000000)), ((mkRat (333911) 1000000), (mkRat (39631) 100000)), ((mkRat (102677) 1000000), (mkRat (79643) 500000)), ((mkRat (502657) 1000000), (mkRat (596589) 1000000)), ((mkRat (3319) 31250), (mkRat (28687) 200000)), ((mkRat (14759) 40000), (mkRat (115639) 250000)), ((mkRat (261661) 500000), (mkRat (627763) 1000000)), ((mkRat (959681) 1000000), 1), ((mkRat (654603) 1000000), (mkRat (797997) 1000000)), ((mkRat (183483) 250000), (mkRat (790541) 1000000)), ((mkRat (464513) 500000), 1), ((mkRat (682377) 1000000), (mkRat (196609) 250000)), ((mkRat (284697) 500000), (mkRat (345053) 500000))]
theorem bittt_node_rpmpmmmmmpStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmpStage0CutBox6 bittt_node_rpmpmmmmmpStage0CutData7 = some bittt_node_rpmpmmmmmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmmmmpStage0CutData8 : List Cut := (bittt_node_rpmpmmmmmpStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmmmmpStage0CutBox8 : Box := [((mkRat (392771) 500000), (mkRat (885513) 1000000)), ((mkRat (14473) 20000), (mkRat (875633) 1000000)), ((mkRat (333911) 1000000), (mkRat (39631) 100000)), ((mkRat (102677) 1000000), (mkRat (79643) 500000)), ((mkRat (502657) 1000000), (mkRat (596589) 1000000)), ((mkRat (3319) 31250), (mkRat (28687) 200000)), ((mkRat (14759) 40000), (mkRat (434081) 1000000)), ((mkRat (137813) 250000), (mkRat (627763) 1000000)), ((mkRat (959681) 1000000), 1), ((mkRat (654603) 1000000), (mkRat (797997) 1000000)), ((mkRat (183483) 250000), (mkRat (790541) 1000000)), ((mkRat (464513) 500000), 1), ((mkRat (696439) 1000000), (mkRat (196609) 250000)), ((mkRat (284697) 500000), (mkRat (345053) 500000))]
theorem bittt_node_rpmpmmmmmpStage0Cut8_checked : fastRefineBox (bittt_node_rpmpmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmpStage0CutBox7 bittt_node_rpmpmmmmmpStage0CutData8 = some bittt_node_rpmpmmmmmpStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmmmmpStage0CutData9 : List Cut := (bittt_node_rpmpmmmmmpStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmmmmpStage0CutBox9 : Box := [((mkRat (392771) 500000), (mkRat (885513) 1000000)), ((mkRat (14473) 20000), (mkRat (875633) 1000000)), ((mkRat (333911) 1000000), (mkRat (39631) 100000)), ((mkRat (102677) 1000000), (mkRat (142029) 1000000)), ((mkRat (502657) 1000000), (mkRat (556533) 1000000)), ((mkRat (3319) 31250), (mkRat (68273) 500000)), ((mkRat (14759) 40000), (mkRat (434081) 1000000)), ((mkRat (137813) 250000), (mkRat (627763) 1000000)), ((mkRat (484771) 500000), 1), ((mkRat (654603) 1000000), (mkRat (797997) 1000000)), ((mkRat (183483) 250000), (mkRat (790541) 1000000)), ((mkRat (464513) 500000), 1), ((mkRat (696439) 1000000), (mkRat (196609) 250000)), ((mkRat (284697) 500000), (mkRat (345053) 500000))]
theorem bittt_node_rpmpmmmmmpStage0Cut9_checked : fastRefineBox (bittt_node_rpmpmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmpStage0CutBox8 bittt_node_rpmpmmmmmpStage0CutData9 = some bittt_node_rpmpmmmmmpStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmmmmpStage0CutData10 : List Cut := (bittt_node_rpmpmmmmmpStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmmmmpStage0CutBox10 : Box := [((mkRat (789229) 1000000), (mkRat (885513) 1000000)), ((mkRat (14473) 20000), (mkRat (875633) 1000000)), ((mkRat (333911) 1000000), (mkRat (39631) 100000)), ((mkRat (102677) 1000000), (mkRat (142029) 1000000)), ((mkRat (502657) 1000000), (mkRat (556533) 1000000)), ((mkRat (3319) 31250), (mkRat (68273) 500000)), ((mkRat (14759) 40000), (mkRat (434081) 1000000)), ((mkRat (137813) 250000), (mkRat (61201) 100000)), ((mkRat (484771) 500000), 1), ((mkRat (45621) 62500), (mkRat (797997) 1000000)), ((mkRat (183483) 250000), (mkRat (790541) 1000000)), ((mkRat (464513) 500000), 1), ((mkRat (360283) 500000), (mkRat (196609) 250000)), ((mkRat (143061) 250000), (mkRat (345053) 500000))]
theorem bittt_node_rpmpmmmmmpStage0Cut10_checked : fastRefineBox (bittt_node_rpmpmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmpStage0CutBox9 bittt_node_rpmpmmmmmpStage0CutData10 = some bittt_node_rpmpmmmmmpStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmmmmpStage0CutData11 : List Cut := (bittt_node_rpmpmmmmmpStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmmmmpStage0CutBox11 : Box := [((mkRat (789229) 1000000), (mkRat (885513) 1000000)), ((mkRat (14473) 20000), (mkRat (875633) 1000000)), ((mkRat (333911) 1000000), (mkRat (196249) 500000)), ((mkRat (102677) 1000000), (mkRat (142029) 1000000)), ((mkRat (502657) 1000000), (mkRat (556533) 1000000)), ((mkRat (3319) 31250), (mkRat (68273) 500000)), ((mkRat (14759) 40000), (mkRat (212239) 500000)), ((mkRat (137813) 250000), (mkRat (61201) 100000)), ((mkRat (484771) 500000), 1), ((mkRat (45621) 62500), (mkRat (797997) 1000000)), ((mkRat (183483) 250000), (mkRat (790541) 1000000)), ((mkRat (941413) 1000000), 1), ((mkRat (145413) 200000), (mkRat (196609) 250000)), ((mkRat (143061) 250000), (mkRat (345053) 500000))]
theorem bittt_node_rpmpmmmmmpStage0Cut11_checked : fastRefineBox (bittt_node_rpmpmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmpStage0CutBox10 bittt_node_rpmpmmmmmpStage0CutData11 = some bittt_node_rpmpmmmmmpStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmmmmpStage0CutData12 : List Cut := (bittt_node_rpmpmmmmmpStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmmmmpStage0CutBox12 : Box := [((mkRat (789229) 1000000), (mkRat (885513) 1000000)), ((mkRat (365339) 500000), (mkRat (875633) 1000000)), ((mkRat (333911) 1000000), (mkRat (196249) 500000)), ((mkRat (102677) 1000000), (mkRat (142029) 1000000)), ((mkRat (502657) 1000000), (mkRat (556533) 1000000)), ((mkRat (3319) 31250), (mkRat (68273) 500000)), ((mkRat (14759) 40000), (mkRat (212239) 500000)), ((mkRat (137813) 250000), (mkRat (61201) 100000)), ((mkRat (490413) 500000), 1), ((mkRat (45621) 62500), (mkRat (756061) 1000000)), ((mkRat (183483) 250000), (mkRat (3801) 5000)), ((mkRat (490413) 500000), 1), ((mkRat (145413) 200000), (mkRat (196609) 250000)), ((mkRat (143061) 250000), (mkRat (345053) 500000))]
theorem bittt_node_rpmpmmmmmpStage0Cut12_checked : fastRefineBox (bittt_node_rpmpmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmpStage0CutBox11 bittt_node_rpmpmmmmmpStage0CutData12 = some bittt_node_rpmpmmmmmpStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmmmmpStage0CutData13 : List Cut := (bittt_node_rpmpmmmmmpStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmmmmpStage0CutBox13 : Box := [((mkRat (829137) 1000000), (mkRat (885513) 1000000)), ((mkRat (365339) 500000), (mkRat (397433) 500000)), ((mkRat (333911) 1000000), (mkRat (196249) 500000)), ((mkRat (105023) 1000000), (mkRat (25187) 200000)), ((mkRat (502657) 1000000), (mkRat (556533) 1000000)), ((mkRat (3319) 31250), (mkRat (68273) 500000)), ((mkRat (14759) 40000), (mkRat (212239) 500000)), ((mkRat (137813) 250000), (mkRat (61201) 100000)), ((mkRat (490413) 500000), 1), ((mkRat (45621) 62500), (mkRat (756061) 1000000)), ((mkRat (184347) 250000), (mkRat (3801) 5000)), ((mkRat (490413) 500000), 1), ((mkRat (145413) 200000), (mkRat (196609) 250000)), ((mkRat (143061) 250000), (mkRat (345053) 500000))]
theorem bittt_node_rpmpmmmmmpStage0Cut13_checked : fastRefineBox (bittt_node_rpmpmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmpStage0CutBox12 bittt_node_rpmpmmmmmpStage0CutData13 = some bittt_node_rpmpmmmmmpStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmmmmpStage0CutData14 : List Cut := (bittt_node_rpmpmmmmmpStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmmmmpStage0CutBox14 : Box := [((mkRat (829137) 1000000), (mkRat (107641) 125000)), ((mkRat (365339) 500000), (mkRat (397433) 500000)), ((mkRat (333911) 1000000), (mkRat (390961) 1000000)), ((mkRat (105023) 1000000), (mkRat (25187) 200000)), ((mkRat (502657) 1000000), (mkRat (104263) 200000)), ((mkRat (117) 1000), (mkRat (34047) 250000)), ((mkRat (14759) 40000), (mkRat (212239) 500000)), ((mkRat (137813) 250000), (mkRat (61201) 100000)), ((mkRat (490413) 500000), 1), ((mkRat (45621) 62500), (mkRat (756061) 1000000)), ((mkRat (184347) 250000), (mkRat (3801) 5000)), ((mkRat (490413) 500000), 1), ((mkRat (145413) 200000), (mkRat (196609) 250000)), ((mkRat (143061) 250000), (mkRat (345053) 500000))]
theorem bittt_node_rpmpmmmmmpStage0Cut14_checked : fastRefineBox (bittt_node_rpmpmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmpStage0CutBox13 bittt_node_rpmpmmmmmpStage0CutData14 = some bittt_node_rpmpmmmmmpStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmmmmpStage0CutData15 : List Cut := (bittt_node_rpmpmmmmmpStage0.coordinate.updates.drop 70).take 5
def bittt_node_rpmpmmmmmpStage0CutBox15 : Box := [((mkRat (829137) 1000000), (mkRat (107641) 125000)), ((mkRat (365339) 500000), (mkRat (397433) 500000)), ((mkRat (333911) 1000000), (mkRat (390961) 1000000)), ((mkRat (105023) 1000000), (mkRat (106639) 1000000)), ((mkRat (502657) 1000000), (mkRat (104263) 200000)), ((mkRat (117) 1000), (mkRat (34047) 250000)), ((mkRat (14759) 40000), (mkRat (212239) 500000)), ((mkRat (137813) 250000), (mkRat (61201) 100000)), ((mkRat (994293) 1000000), 1), ((mkRat (45621) 62500), (mkRat (751403) 1000000)), ((mkRat (184347) 250000), (mkRat (745609) 1000000)), ((mkRat (247467) 250000), 1), ((mkRat (145413) 200000), (mkRat (196609) 250000)), ((mkRat (143061) 250000), (mkRat (345053) 500000))]
theorem bittt_node_rpmpmmmmmpStage0Cut15_checked : fastRefineBox (bittt_node_rpmpmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmpStage0CutBox14 bittt_node_rpmpmmmmmpStage0CutData15 = some bittt_node_rpmpmmmmmpStage0CutBox15 := by
  decide +kernel

def bittt_node_rpmpmmmmmpStage0CutData16 : List Cut := (bittt_node_rpmpmmmmmpStage0.coordinate.updates.drop 75).take 5
def bittt_node_rpmpmmmmmpStage0CutBox16 : Box := [((mkRat (829137) 1000000), (mkRat (21449) 25000)), ((mkRat (365339) 500000), (mkRat (397433) 500000)), ((mkRat (333911) 1000000), (mkRat (390961) 1000000)), ((mkRat (105023) 1000000), (mkRat (106639) 1000000)), ((mkRat (502657) 1000000), (mkRat (104263) 200000)), ((mkRat (117) 1000), (mkRat (119227) 1000000)), ((mkRat (185431) 500000), (mkRat (212239) 500000)), ((mkRat (137813) 250000), (mkRat (61201) 100000)), ((mkRat (994293) 1000000), 1), ((mkRat (45621) 62500), (mkRat (751403) 1000000)), ((mkRat (743993) 1000000), (mkRat (745609) 1000000)), ((mkRat (249103) 250000), 1), ((mkRat (145413) 200000), (mkRat (196609) 250000)), ((mkRat (143061) 250000), (mkRat (345053) 500000))]
theorem bittt_node_rpmpmmmmmpStage0Cut16_checked : fastRefineBox (bittt_node_rpmpmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmpStage0CutBox15 bittt_node_rpmpmmmmmpStage0CutData16 = some bittt_node_rpmpmmmmmpStage0CutBox16 := by
  decide +kernel

def bittt_node_rpmpmmmmmpStage0CutData17 : List Cut := (bittt_node_rpmpmmmmmpStage0.coordinate.updates.drop 80).take 5
def bittt_node_rpmpmmmmmpStage0CutBox17 : Box := [((mkRat (829137) 1000000), (mkRat (21449) 25000)), ((mkRat (365339) 500000), (mkRat (397433) 500000)), ((mkRat (333911) 1000000), (mkRat (390961) 1000000)), ((mkRat (105023) 1000000), (mkRat (106639) 1000000)), ((mkRat (502657) 1000000), (mkRat (104263) 200000)), ((mkRat (117) 1000), (mkRat (119227) 1000000)), ((mkRat (185431) 500000), (mkRat (212239) 500000)), ((mkRat (137813) 250000), (mkRat (304291) 500000)), ((mkRat (994293) 1000000), 1), ((mkRat (45621) 62500), (mkRat (751403) 1000000)), ((mkRat (743993) 1000000), (mkRat (745609) 1000000)), ((mkRat (249103) 250000), 1), ((mkRat (145413) 200000), (mkRat (379239) 500000)), ((mkRat (150903) 250000), (mkRat (654587) 1000000))]
theorem bittt_node_rpmpmmmmmpStage0Cut17_checked : fastRefineBox (bittt_node_rpmpmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmpStage0CutBox16 bittt_node_rpmpmmmmmpStage0CutData17 = some bittt_node_rpmpmmmmmpStage0CutBox17 := by
  decide +kernel

def bittt_node_rpmpmmmmmpStage0CutData18 : List Cut := (bittt_node_rpmpmmmmmpStage0.coordinate.updates.drop 85).take 4
def bittt_node_rpmpmmmmmpStage0CutBox18 : Box := [((mkRat (829137) 1000000), (mkRat (21449) 25000)), ((mkRat (365339) 500000), (mkRat (397433) 500000)), ((mkRat (333911) 1000000), (mkRat (390961) 1000000)), ((mkRat (105023) 1000000), (mkRat (106639) 1000000)), ((mkRat (502657) 1000000), (mkRat (104263) 200000)), ((mkRat (117) 1000), (mkRat (119227) 1000000)), ((mkRat (386609) 1000000), (mkRat (24747) 62500)), ((mkRat (571803) 1000000), (mkRat (304291) 500000)), ((mkRat (994293) 1000000), 1), ((mkRat (45621) 62500), (mkRat (751403) 1000000)), ((mkRat (743993) 1000000), (mkRat (745609) 1000000)), ((mkRat (249103) 250000), 1), ((mkRat (365323) 500000), (mkRat (379239) 500000)), ((mkRat (150903) 250000), (mkRat (654587) 1000000))]
theorem bittt_node_rpmpmmmmmpStage0Cut18_checked : fastRefineBox (bittt_node_rpmpmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmpStage0CutBox17 bittt_node_rpmpmmmmmpStage0CutData18 = some bittt_node_rpmpmmmmmpStage0CutBox18 := by
  decide +kernel

theorem bittt_node_rpmpmmmmmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0.coordinate.updates = some bittt_node_rpmpmmmmmpStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmmmmpStage0CutData1 ++ (bittt_node_rpmpmmmmmpStage0CutData2 ++ (bittt_node_rpmpmmmmmpStage0CutData3 ++ (bittt_node_rpmpmmmmmpStage0CutData4 ++ (bittt_node_rpmpmmmmmpStage0CutData5 ++ (bittt_node_rpmpmmmmmpStage0CutData6 ++ (bittt_node_rpmpmmmmmpStage0CutData7 ++ (bittt_node_rpmpmmmmmpStage0CutData8 ++ (bittt_node_rpmpmmmmmpStage0CutData9 ++ (bittt_node_rpmpmmmmmpStage0CutData10 ++ (bittt_node_rpmpmmmmmpStage0CutData11 ++ (bittt_node_rpmpmmmmmpStage0CutData12 ++ (bittt_node_rpmpmmmmmpStage0CutData13 ++ (bittt_node_rpmpmmmmmpStage0CutData14 ++ (bittt_node_rpmpmmmmmpStage0CutData15 ++ (bittt_node_rpmpmmmmmpStage0CutData16 ++ (bittt_node_rpmpmmmmmpStage0CutData17 ++ (bittt_node_rpmpmmmmmpStage0CutData18)))))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmmmmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmmmmpStage0CutBox18 = bittt_node_rpmpmmmmmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmpStage0Input updates = some bittt_node_rpmpmmmmmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmmmmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmmmmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmmmmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmmmmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmmmmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmmmmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmmmmpStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmmmmpStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmmmmpStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmmmmpStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmmmmpStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmmmmpStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmmmmpStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmmmmpStage0Cut14_checked (fastRefineBox_compose bittt_node_rpmpmmmmmpStage0Cut15_checked (fastRefineBox_compose bittt_node_rpmpmmmmmpStage0Cut16_checked (fastRefineBox_compose bittt_node_rpmpmmmmmpStage0Cut17_checked (bittt_node_rpmpmmmmmpStage0Cut18_checked)))))))))))))))))))

theorem bittt_node_rpmpmmmmmpStage0Coordinate_checked :
    bittt_node_rpmpmmmmmpStage0.coordinate.check .bittt bittt_node_rpmpmmmmmpStage0Input bittt_node_rpmpmmmmmpStage0Facts6 bittt_node_rpmpmmmmmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmmmmpStage0Factors_checked bittt_node_rpmpmmmmmpStage0Cuts_checked

theorem bittt_node_rpmpmmmmmpStage0_checked : bittt_node_rpmpmmmmmpStage0.check .bittt bittt_node_rpmpmmmmmpStage0Input (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmmmmpStage0Signs_checked bittt_node_rpmpmmmmmpStage0Area_checked (bittt_node_rpmpmmmmmpStage0Records_eq ▸ bittt_node_rpmpmmmmmpStage0Coordinate_checked)

theorem bittt_node_rpmpmmmmmpEnd_checked : bittt_node_rpmpmmmmmpEnd.check .bittt [((mkRat (175911) 250000), (mkRat (226437) 250000)), ((mkRat (175911) 250000), (mkRat (226437) 250000)), ((mkRat (313773) 1000000), (mkRat (39631) 100000)), ((mkRat (102183) 1000000), (mkRat (210169) 1000000)), ((mkRat (15383) 31250), (mkRat (621669) 1000000)), ((mkRat (102183) 1000000), (mkRat (9603) 62500)), ((mkRat (181629) 500000), (mkRat (65211) 125000)), ((mkRat (476341) 1000000), (mkRat (627763) 1000000)), ((mkRat (21899) 25000), 1), ((mkRat (155727) 250000), (mkRat (87297) 100000)), ((mkRat (132119) 200000), (mkRat (83429) 100000)), ((mkRat (83799) 100000), 1), ((mkRat (682377) 1000000), (mkRat (25131) 31250)), ((mkRat (140929) 250000), (mkRat (764889) 1000000))] (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  apply CoordinateLeaf.check_of_parts bittt_node_rpmpmmmmmpStage0_checked
  decide +kernel

def bittt_node_rpmpmmmmmp : Branch :=
  .coordinateEnd bittt_node_rpmpmmmmmpEnd

theorem bittt_node_rpmpmmmmmp_checked : bittt_node_rpmpmmmmmp.check .bittt [((mkRat (175911) 250000), (mkRat (226437) 250000)), ((mkRat (175911) 250000), (mkRat (226437) 250000)), ((mkRat (313773) 1000000), (mkRat (39631) 100000)), ((mkRat (102183) 1000000), (mkRat (210169) 1000000)), ((mkRat (15383) 31250), (mkRat (621669) 1000000)), ((mkRat (102183) 1000000), (mkRat (9603) 62500)), ((mkRat (181629) 500000), (mkRat (65211) 125000)), ((mkRat (476341) 1000000), (mkRat (627763) 1000000)), ((mkRat (21899) 25000), 1), ((mkRat (155727) 250000), (mkRat (87297) 100000)), ((mkRat (132119) 200000), (mkRat (83429) 100000)), ((mkRat (83799) 100000), 1), ((mkRat (682377) 1000000), (mkRat (25131) 31250)), ((mkRat (140929) 250000), (mkRat (764889) 1000000))] (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  change bittt_node_rpmpmmmmmpEnd.check .bittt [((mkRat (175911) 250000), (mkRat (226437) 250000)), ((mkRat (175911) 250000), (mkRat (226437) 250000)), ((mkRat (313773) 1000000), (mkRat (39631) 100000)), ((mkRat (102183) 1000000), (mkRat (210169) 1000000)), ((mkRat (15383) 31250), (mkRat (621669) 1000000)), ((mkRat (102183) 1000000), (mkRat (9603) 62500)), ((mkRat (181629) 500000), (mkRat (65211) 125000)), ((mkRat (476341) 1000000), (mkRat (627763) 1000000)), ((mkRat (21899) 25000), 1), ((mkRat (155727) 250000), (mkRat (87297) 100000)), ((mkRat (132119) 200000), (mkRat (83429) 100000)), ((mkRat (83799) 100000), 1), ((mkRat (682377) 1000000), (mkRat (25131) 31250)), ((mkRat (140929) 250000), (mkRat (764889) 1000000))] (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true
  rw [bittt_node_rpmpmmmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
