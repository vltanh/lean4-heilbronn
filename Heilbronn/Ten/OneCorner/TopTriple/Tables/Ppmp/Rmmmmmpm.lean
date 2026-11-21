module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmmmmpm of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmmmmmpmEnd : WeightedLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-89204908119) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-10023779177) 40000000000)),
    .box (0, 4, 6) false ((mkRat (32235508109) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-46506256777) 250000000000)),
    .box (1, 2, 9) true ((mkRat (18296563299) 200000000000)),
    .box (2, 6, 7) false ((mkRat (-11456344569) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (86613205569) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (33906381189) 500000000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 8, ((6, 8, 9), false)⟩ 7 8 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .support ⟨(6, 8, 9), [], 2, ((2, 6, 9), false)⟩ 0 2 true,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩], ⟨[(.floor (0, 1, 3) false, ((mkRat (412953) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (99701) 250000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 7) true, ((mkRat (5730713779) 50000000000))),
    (.floor (0, 3, 4) true, ((mkRat (947485667979) 1000000000000))),
    (.floor (0, 3, 8) true, ((mkRat (491003546637) 1000000000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (2, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (964071) 1000000))),
    (.cap (0, 1, 4) false .box, ((mkRat (217102040703) 1000000000000))),
    (.cap (0, 1, 6) false .box, ((mkRat (492228622683) 1000000000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (787143726009) 1000000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (102512701609) 500000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (439597) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (123724793321) 125000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (66218147041) 125000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (94838403823) 100000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (48614123831) 50000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (46922604539) 62500000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (96742971833) 125000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (34390451953) 40000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (84074440663) 125000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (170659130521) 200000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (33513957473) 40000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (453421059269) 1000000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (16792636123) 25000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (81913709641) 250000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (295882363871) 500000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (144007) 200000))),
    (.cap (3, 4, 7) false .box, ((mkRat (114467217749) 250000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (64387113777) 100000000000))),
    (.cap (3, 7, 8) true .box, ((mkRat (51893825587) 200000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (20524021647) 40000000000)))], #[⟨.relation (.fan (4, 7, 8) 9), [56, 29, 31], ⟨areaIndex (4, 8, 9), false, ((mkRat (327101) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [7, 12, 8, 9, 42], ⟨areaIndex (0, 3, 6), true, ((mkRat (178191) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 7, 23, 3, 49], ⟨areaIndex (0, 3, 7), true, ((mkRat (72029) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [19, 7, 24, 3, 40], ⟨areaIndex (2, 3, 4), true, ((mkRat (153047) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [24, 59, 25, 7, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (135291) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [60, 9, 20, 7, 37], ⟨areaIndex (3, 4, 6), true, ((mkRat (66301) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [60, 10, 24, 4, 38], ⟨areaIndex (2, 4, 8), true, ((mkRat (198693) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [61, 10, 28, 7, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (155353) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [61, 11, 29, 7, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (2589) 20000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 8), [7, 21, 64, 6, 10, 18, 40], ⟨areaIndex (2, 4, 7), true, ((mkRat (85911) 250000))⟩⟩,
    ⟨.relation (.six 4 7 2 3 8 9), [19, 29, 27, 66, 22, 61, 56], ⟨areaIndex (2, 3, 9), true, ((mkRat (4293) 31250))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 31, 10, 26, 8, 29, 54], ⟨areaIndex (0, 7, 9), true, ((mkRat (31009) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [3, 30, 7, 22, 4, 27, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (99637) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [64, 7, 40], ⟨areaIndex (0, 4, 8), true, ((mkRat (309807) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [65, 7, 43], ⟨areaIndex (0, 3, 9), true, ((mkRat (302991) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [27, 71, 69], ⟨areaIndex (0, 3, 8), true, ((mkRat (119053) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 8, 9)), [67, 22, 27], ⟨areaIndex (2, 3, 8), true, ((mkRat (20211) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [65, 27, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (6309) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [32, 15, 58, 2, 70, 17, 74], ⟨areaIndex (4, 6, 8), true, ((mkRat (135373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [37, 20, 9, 5, 72, 73, 74], ⟨areaIndex (3, 6, 8), true, ((mkRat (172943) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 8, 9, true⟩, [37, 20, 9, 5, 69, 22, 30], ⟨areaIndex (6, 8, 9), true, ((mkRat (104241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [42, 75, 12, 9, 3, 60, 73], ⟨areaIndex (2, 3, 6), true, ((mkRat (73967) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [42, 75, 12, 9, 59, 61, 25], ⟨areaIndex (3, 6, 7), true, ((mkRat (21489) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 2, 3, false⟩, [44, 31, 69, 68, 3, 18, 73], ⟨areaIndex (2, 3, 9), true, ((mkRat (159471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 4, 8, true⟩, [44, 31, 69, 68, 70, 28], ⟨areaIndex (4, 8, 9), true, ((mkRat (98177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 0, 3, true⟩, [45, 78, 15, 14, 32, 3], ⟨areaIndex (0, 3, 6), false, ((mkRat (10697) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 3, 8, true⟩, [45, 78, 15, 14, 47, 51], ⟨areaIndex (3, 6, 8), false, ((mkRat (343987) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [45, 78, 15, 14, 17, 63, 74], ⟨areaIndex (4, 6, 8), true, ((mkRat (34593) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 3, true⟩, [51, 27, 22, 80, 3, 40], ⟨areaIndex (0, 3, 9), false, ((mkRat (317839) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 4, true⟩, [51, 27, 22, 80, 4, 7, 70], ⟨areaIndex (0, 4, 9), true, ((mkRat (424009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [56, 31, 81, 29, 7, 59, 72], ⟨areaIndex (0, 3, 9), true, ((mkRat (371461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [56, 31, 81, 29, 60, 18, 73], ⟨areaIndex (2, 3, 9), true, ((mkRat (173379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [56, 31, 81, 29, 62, 79, 76], ⟨areaIndex (3, 6, 9), true, ((mkRat (77611) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 8, 7, 3), false, ((mkRat (66) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 8) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (947485667979) 1000000000000))⟩, ⟨.seed (.cap (0, 4, 7) false .box), ((mkRat (48614123831) 50000000000))⟩, ⟨.seed (.cost (0, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (3, 4, 7) false .box), ((mkRat (114467217749) 250000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 3, 7), areaIndex (0, 4, 7), (mkRat (1156) 625)⟩, [7, 39], ⟨areaIndex (0, 4, 7), true, ((mkRat (135223) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [27, 87, 69], ⟨areaIndex (0, 3, 8), true, ((mkRat (132747) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [84, 9, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (81093) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [88, 22, 27], ⟨areaIndex (2, 3, 8), true, ((mkRat (359379) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [65, 27, 81], ⟨areaIndex (3, 4, 8), true, ((mkRat (320627) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [27, 89, 77], ⟨areaIndex (3, 6, 8), true, ((mkRat (352463) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [29, 81, 31], ⟨areaIndex (4, 7, 8), true, ((mkRat (284177) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [7, 12, 91, 9, 42], ⟨areaIndex (0, 3, 6), true, ((mkRat (49897) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 7, 61, 3, 49], ⟨areaIndex (0, 3, 7), true, ((mkRat (74957) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [93, 7, 94, 3, 40], ⟨areaIndex (2, 3, 4), true, ((mkRat (390479) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [65, 98, 26, 7, 85], ⟨areaIndex (3, 4, 7), true, ((mkRat (84573) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [99, 92, 94, 4, 38], ⟨areaIndex (2, 4, 8), true, ((mkRat (257151) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [100, 92, 96, 7, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (333359) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [100, 86, 29, 7, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (20549) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [103, 69, 27, 86, 85], ⟨areaIndex (4, 8, 9), true, ((mkRat (56783) 500000))⟩⟩,
    ⟨.relation (.six 1 6 2 3 4 8), [102, 14, 101, 15, 93, 16, 49], ⟨areaIndex (1, 6, 8), true, ((mkRat (26303) 200000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [3, 84, 99, 12, 4, 95, 38], ⟨areaIndex (2, 6, 8), true, ((mkRat (95851) 500000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [99, 31, 101, 26, 93, 29, 54], ⟨areaIndex (2, 7, 9), true, ((mkRat (145451) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [3, 104, 7, 22, 4, 27, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (101061) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [99, 36, 38], ⟨areaIndex (0, 2, 4), false, ((mkRat (160869) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [102, 7, 40], ⟨areaIndex (0, 4, 8), true, ((mkRat (16623) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [103, 7, 85], ⟨areaIndex (0, 4, 9), true, ((mkRat (476199) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [27, 87, 108], ⟨areaIndex (0, 3, 8), true, ((mkRat (666583) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [106, 14, 105], ⟨areaIndex (1, 2, 8), true, ((mkRat (416217) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [107, 22, 31], ⟨areaIndex (2, 7, 8), true, ((mkRat (331451) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [103, 27, 104], ⟨areaIndex (3, 4, 8), true, ((mkRat (185479) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [32, 15, 97, 2, 110, 17, 115], ⟨areaIndex (4, 6, 8), true, ((mkRat (142913) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [109, 20, 9, 5, 112, 93, 115], ⟨areaIndex (3, 6, 8), true, ((mkRat (396237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [42, 116, 12, 9, 3, 99, 93], ⟨areaIndex (2, 3, 6), true, ((mkRat (162847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [45, 118, 15, 14, 17, 101, 115], ⟨areaIndex (4, 6, 8), true, ((mkRat (15413) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [56, 31, 104, 29, 7, 98, 112], ⟨areaIndex (0, 3, 9), true, ((mkRat (388121) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [56, 31, 104, 29, 99, 18, 93], ⟨areaIndex (2, 3, 9), true, ((mkRat (195199) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [119, 9, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (34013) 100000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [121, 22, 27], ⟨areaIndex (2, 3, 8), true, ((mkRat (381199) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [3, 90, 4, 98, 38], ⟨areaIndex (0, 2, 7), true, ((mkRat (123929) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 7, 100, 3, 49], ⟨areaIndex (0, 3, 7), true, ((mkRat (154601) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [123, 7, 115, 3, 40], ⟨areaIndex (2, 3, 4), true, ((mkRat (208607) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [103, 125, 26, 7, 85], ⟨areaIndex (3, 4, 7), true, ((mkRat (89299) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [126, 122, 115, 4, 38], ⟨areaIndex (2, 4, 8), true, ((mkRat (292833) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [126, 111, 103, 4, 38], ⟨areaIndex (2, 4, 9), true, ((mkRat (3337) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [127, 111, 29, 7, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (1781) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 8⟩), [126, 17, 115, 13, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (98813) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [130, 108, 27, 111, 85], ⟨areaIndex (4, 8, 9), true, ((mkRat (126297) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 2 3 4 8), [115, 14, 128, 15, 123, 16, 49], ⟨areaIndex (1, 6, 8), true, ((mkRat (72341) 500000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 8), [7, 114, 115, 124, 122, 18, 40], ⟨areaIndex (2, 4, 7), true, ((mkRat (82593) 200000))⟩⟩,
    ⟨.relation (.six 3 8 2 4 7 9), [134, 27, 29, 123, 129, 25, 54], ⟨areaIndex (2, 7, 9), true, ((mkRat (153267) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [3, 119, 126, 12, 4, 117, 38], ⟨areaIndex (2, 6, 8), true, ((mkRat (53333) 250000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [13, 31, 17, 135, 113, 29, 52], ⟨areaIndex (1, 7, 9), true, ((mkRat (10959) 100000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [126, 31, 128, 26, 123, 29, 54], ⟨areaIndex (2, 7, 9), true, ((mkRat (78809) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [3, 132, 7, 22, 4, 27, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (50971) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [126, 36, 38], ⟨areaIndex (0, 2, 4), false, ((mkRat (77761) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [115, 7, 40], ⟨areaIndex (0, 4, 8), true, ((mkRat (370059) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [130, 7, 85], ⟨areaIndex (0, 4, 9), true, ((mkRat (489907) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [27, 120, 139], ⟨areaIndex (0, 3, 8), true, ((mkRat (137001) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [136, 14, 133], ⟨areaIndex (1, 2, 8), true, ((mkRat (225507) 500000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [138, 22, 31], ⟨areaIndex (2, 7, 8), true, ((mkRat (171809) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [130, 27, 132], ⟨areaIndex (3, 4, 8), true, ((mkRat (397397) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [140, 20, 9, 5, 143, 123, 146], ⟨areaIndex (3, 6, 8), true, ((mkRat (41947) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 3, false⟩, [42, 119, 12, 9, 7, 143], ⟨areaIndex (0, 3, 6), true, ((mkRat (202223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [42, 119, 12, 9, 3, 126, 123], ⟨areaIndex (2, 3, 6), true, ((mkRat (84431) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [45, 149, 15, 14, 17, 128, 146], ⟨areaIndex (4, 6, 8), true, ((mkRat (1017) 6250))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 6, true⟩, [51, 27, 22, 121, 5, 148, 12], ⟨areaIndex (0, 6, 9), true, ((mkRat (22033) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [51, 27, 22, 121, 13, 131, 17], ⟨areaIndex (1, 4, 9), true, ((mkRat (138673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [54, 132, 27, 130, 15, 16, 133], ⟨areaIndex (1, 6, 9), true, ((mkRat (21459) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [56, 31, 132, 29, 7, 125, 143], ⟨areaIndex (0, 3, 9), true, ((mkRat (24653) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [56, 31, 132, 29, 126, 18, 123], ⟨areaIndex (2, 3, 9), true, ((mkRat (51) 250))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [153, 2, 151], ⟨areaIndex (0, 1, 9), true, ((mkRat (15523) 50000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [149, 14, 15], ⟨areaIndex (1, 2, 3), true, ((mkRat (177431) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [155, 22, 27], ⟨areaIndex (2, 3, 8), true, ((mkRat (39) 100))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [3, 90, 4, 125, 38], ⟨areaIndex (0, 2, 7), true, ((mkRat (125817) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 7, 127, 3, 49], ⟨areaIndex (0, 3, 7), true, ((mkRat (15591) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [158, 7, 146, 3, 40], ⟨areaIndex (2, 3, 4), true, ((mkRat (428599) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [130, 160, 26, 7, 85], ⟨areaIndex (3, 4, 7), true, ((mkRat (182299) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [18, 131, 162, 157, 49], ⟨areaIndex (1, 3, 7), true, ((mkRat (12367) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [161, 141, 146, 4, 38], ⟨areaIndex (2, 4, 8), true, ((mkRat (160179) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [161, 142, 130, 4, 38], ⟨areaIndex (2, 4, 9), true, ((mkRat (35487) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [162, 142, 29, 7, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (182483) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 8⟩), [161, 17, 146, 13, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (209341) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [166, 139, 27, 142, 85], ⟨areaIndex (4, 8, 9), true, ((mkRat (65101) 500000))⟩⟩,
    ⟨.relation (.six 1 6 2 3 4 8), [146, 14, 164, 15, 158, 16, 49], ⟨areaIndex (1, 6, 8), true, ((mkRat (38343) 250000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [7, 137, 162, 156, 160, 152, 41], ⟨areaIndex (1, 3, 9), true, ((mkRat (187241) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 8), [7, 145, 146, 159, 141, 18, 40], ⟨areaIndex (2, 4, 7), true, ((mkRat (432301) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 2 4 7 9), [171, 27, 29, 158, 165, 25, 54], ⟨areaIndex (2, 7, 9), true, ((mkRat (159777) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [3, 150, 161, 12, 4, 147, 38], ⟨areaIndex (2, 6, 8), true, ((mkRat (224569) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [13, 31, 17, 172, 144, 29, 52], ⟨areaIndex (1, 7, 9), true, ((mkRat (4597) 40000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [161, 31, 164, 26, 158, 29, 54], ⟨areaIndex (2, 7, 9), true, ((mkRat (164509) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [3, 168, 7, 22, 4, 27, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (8177) 40000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 3 4), [157, 168, 167, 22, 13, 27, 49], ⟨areaIndex (1, 8, 9), true, ((mkRat (68199) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [161, 36, 38], ⟨areaIndex (0, 2, 4), false, ((mkRat (30649) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [162, 7, 41], ⟨areaIndex (0, 3, 7), true, ((mkRat (78751) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [146, 7, 40], ⟨areaIndex (0, 4, 8), true, ((mkRat (198249) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [166, 7, 85], ⟨areaIndex (0, 4, 9), true, ((mkRat (49429) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [27, 154, 176], ⟨areaIndex (0, 3, 8), true, ((mkRat (691873) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [173, 14, 169], ⟨areaIndex (1, 2, 8), true, ((mkRat (470941) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [27, 170, 177], ⟨areaIndex (1, 3, 8), true, ((mkRat (416639) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [166, 27, 168], ⟨areaIndex (3, 4, 8), true, ((mkRat (81137) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [178, 20, 9, 5, 182, 158, 185], ⟨areaIndex (3, 6, 8), true, ((mkRat (428543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 3, false⟩, [42, 150, 12, 9, 7, 182], ⟨areaIndex (0, 3, 6), true, ((mkRat (101537) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [42, 150, 12, 9, 3, 161, 158], ⟨areaIndex (2, 3, 6), true, ((mkRat (85681) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [45, 188, 15, 14, 17, 164, 185], ⟨areaIndex (4, 6, 8), true, ((mkRat (167671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 6, true⟩, [51, 27, 22, 155, 5, 187, 12], ⟨areaIndex (0, 6, 9), true, ((mkRat (55149) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [51, 27, 22, 155, 13, 167, 17], ⟨areaIndex (1, 4, 9), true, ((mkRat (28103) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 8, true⟩, [51, 27, 22, 155, 183, 184], ⟨areaIndex (1, 8, 9), true, ((mkRat (139489) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [54, 168, 27, 166, 15, 16, 169], ⟨areaIndex (1, 6, 9), true, ((mkRat (11011) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [56, 31, 168, 29, 7, 179, 182], ⟨areaIndex (0, 3, 9), true, ((mkRat (198771) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [56, 31, 168, 29, 167, 163, 184], ⟨areaIndex (1, 3, 9), true, ((mkRat (96149) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [56, 31, 168, 29, 161, 18, 158], ⟨areaIndex (2, 3, 9), true, ((mkRat (207659) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [193, 2, 190], ⟨areaIndex (0, 1, 9), true, ((mkRat (4897) 15625))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [188, 14, 15], ⟨areaIndex (1, 2, 3), true, ((mkRat (178681) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [27, 195, 192], ⟨areaIndex (1, 3, 8), true, ((mkRat (424787) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [196, 22, 27], ⟨areaIndex (2, 3, 8), true, ((mkRat (393659) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [200, 7, 185, 3, 40], ⟨areaIndex (2, 3, 4), true, ((mkRat (108267) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [166, 179, 26, 7, 85], ⟨areaIndex (3, 4, 7), true, ((mkRat (183831) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [18, 167, 202, 198, 49], ⟨areaIndex (1, 3, 7), true, ((mkRat (63393) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [201, 180, 185, 4, 38], ⟨areaIndex (2, 4, 8), true, ((mkRat (42117) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [202, 181, 29, 7, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (46021) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 8⟩), [201, 17, 185, 13, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (21313) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 3, 9⟩), [22, 199, 27, 183, 51], ⟨areaIndex (1, 8, 9), true, ((mkRat (140769) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [205, 176, 27, 181, 85], ⟨areaIndex (4, 8, 9), true, ((mkRat (131513) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 2 3 4 8), [185, 14, 204, 15, 200, 16, 49], ⟨areaIndex (1, 6, 8), true, ((mkRat (157321) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [7, 174, 202, 197, 179, 191, 41], ⟨areaIndex (1, 3, 9), true, ((mkRat (48503) 250000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [3, 189, 201, 12, 4, 186, 38], ⟨areaIndex (2, 6, 8), true, ((mkRat (22911) 100000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [13, 31, 17, 175, 183, 29, 52], ⟨areaIndex (1, 7, 9), true, ((mkRat (11811) 100000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [201, 31, 204, 26, 200, 29, 54], ⟨areaIndex (2, 7, 9), true, ((mkRat (84039) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [3, 208, 7, 22, 4, 27, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (204607) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [201, 36, 38], ⟨areaIndex (0, 2, 4), false, ((mkRat (190439) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [202, 7, 41], ⟨areaIndex (0, 3, 7), true, ((mkRat (79517) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [185, 7, 40], ⟨areaIndex (0, 4, 8), true, ((mkRat (202393) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [205, 7, 85], ⟨areaIndex (0, 4, 9), true, ((mkRat (495891) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [27, 194, 214], ⟨areaIndex (0, 3, 8), true, ((mkRat (695149) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [211, 14, 209], ⟨areaIndex (1, 2, 8), true, ((mkRat (479431) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [27, 210, 207], ⟨areaIndex (1, 3, 8), true, ((mkRat (427781) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [205, 27, 208], ⟨areaIndex (3, 4, 8), true, ((mkRat (408597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [215, 20, 9, 5, 219, 200, 222], ⟨areaIndex (3, 6, 8), true, ((mkRat (43229) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 3, false⟩, [42, 189, 12, 9, 7, 219], ⟨areaIndex (0, 3, 6), true, ((mkRat (5087) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [42, 189, 12, 9, 3, 201, 200], ⟨areaIndex (2, 3, 6), true, ((mkRat (172369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [45, 225, 15, 14, 17, 204, 222], ⟨areaIndex (4, 6, 8), true, ((mkRat (85183) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 6, true⟩, [51, 27, 22, 196, 5, 224, 12], ⟨areaIndex (0, 6, 9), true, ((mkRat (55181) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [51, 27, 22, 196, 13, 206, 17], ⟨areaIndex (1, 4, 9), true, ((mkRat (14111) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 8, true⟩, [51, 27, 22, 196, 220, 221], ⟨areaIndex (1, 8, 9), true, ((mkRat (71287) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [54, 208, 27, 205, 15, 16, 209], ⟨areaIndex (1, 6, 9), true, ((mkRat (111389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [56, 31, 208, 29, 7, 216, 219], ⟨areaIndex (0, 3, 9), true, ((mkRat (399113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [56, 31, 208, 29, 206, 203, 221], ⟨areaIndex (1, 3, 9), true, ((mkRat (196991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [56, 31, 208, 29, 201, 18, 200], ⟨areaIndex (2, 3, 9), true, ((mkRat (52283) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [230, 2, 227], ⟨areaIndex (0, 1, 9), true, ((mkRat (314751) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [225, 14, 15], ⟨areaIndex (1, 2, 3), true, ((mkRat (358369) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [27, 232, 229], ⟨areaIndex (1, 3, 8), true, ((mkRat (86513) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [233, 22, 27], ⟨areaIndex (2, 3, 8), true, ((mkRat (98783) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [237, 7, 222, 3, 40], ⟨areaIndex (2, 3, 4), true, ((mkRat (17393) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [205, 216, 26, 7, 85], ⟨areaIndex (3, 4, 7), true, ((mkRat (184671) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [18, 206, 239, 235, 49], ⟨areaIndex (1, 3, 7), true, ((mkRat (64017) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [238, 217, 222, 4, 38], ⟨areaIndex (2, 4, 8), true, ((mkRat (171227) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [239, 218, 29, 7, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (36963) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 8⟩), [238, 17, 222, 13, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (42897) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 3, 9⟩), [22, 236, 27, 220, 51], ⟨areaIndex (1, 8, 9), true, ((mkRat (71663) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [242, 214, 27, 218, 85], ⟨areaIndex (4, 8, 9), true, ((mkRat (26407) 200000))⟩⟩,
    ⟨.relation (.six 1 6 2 3 4 8), [222, 14, 241, 15, 237, 16, 49], ⟨areaIndex (1, 6, 8), true, ((mkRat (158693) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [7, 212, 239, 234, 216, 228, 41], ⟨areaIndex (1, 3, 9), true, ((mkRat (197961) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [3, 226, 238, 12, 4, 223, 38], ⟨areaIndex (2, 6, 8), true, ((mkRat (115519) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [13, 31, 17, 213, 220, 29, 52], ⟨areaIndex (1, 7, 9), true, ((mkRat (29917) 250000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [238, 31, 241, 26, 237, 29, 54], ⟨areaIndex (2, 7, 9), true, ((mkRat (169341) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [3, 245, 7, 22, 4, 27, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (204679) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [238, 36, 38], ⟨areaIndex (0, 2, 4), false, ((mkRat (759999) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [239, 7, 41], ⟨areaIndex (0, 3, 7), true, ((mkRat (79937) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [222, 7, 40], ⟨areaIndex (0, 4, 8), true, ((mkRat (203849) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [242, 7, 85], ⟨areaIndex (0, 4, 9), true, ((mkRat (248311) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [27, 231, 251], ⟨areaIndex (0, 3, 8), true, ((mkRat (87099) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [248, 14, 246], ⟨areaIndex (1, 2, 8), true, ((mkRat (482731) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [27, 247, 244], ⟨areaIndex (1, 3, 8), true, ((mkRat (434287) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [242, 27, 245], ⟨areaIndex (3, 4, 8), true, ((mkRat (8197) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [252, 20, 9, 5, 256, 237, 259], ⟨areaIndex (3, 6, 8), true, ((mkRat (216923) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 3, false⟩, [42, 226, 12, 9, 7, 256], ⟨areaIndex (0, 3, 6), true, ((mkRat (203683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [42, 226, 12, 9, 3, 238, 237], ⟨areaIndex (2, 3, 6), true, ((mkRat (172769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [45, 262, 15, 14, 17, 241, 259], ⟨areaIndex (4, 6, 8), true, ((mkRat (171303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 6, true⟩, [51, 27, 22, 233, 5, 261, 12], ⟨areaIndex (0, 6, 9), true, ((mkRat (55197) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [51, 27, 22, 233, 13, 243, 17], ⟨areaIndex (1, 4, 9), true, ((mkRat (141323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 8, true⟩, [51, 27, 22, 233, 257, 258], ⟨areaIndex (1, 8, 9), true, ((mkRat (28823) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [54, 245, 27, 242, 15, 16, 246], ⟨areaIndex (1, 6, 9), true, ((mkRat (6991) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [56, 31, 245, 29, 7, 253, 256], ⟨areaIndex (0, 3, 9), true, ((mkRat (199973) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [56, 31, 245, 29, 243, 240, 258], ⟨areaIndex (1, 3, 9), true, ((mkRat (49803) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [56, 31, 245, 29, 238, 18, 237], ⟨areaIndex (2, 3, 9), true, ((mkRat (209717) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [267, 2, 264], ⟨areaIndex (0, 1, 9), true, ((mkRat (1261) 4000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [262, 14, 15], ⟨areaIndex (1, 2, 3), true, ((mkRat (358769) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [27, 269, 266], ⟨areaIndex (1, 3, 8), true, ((mkRat (436327) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [270, 22, 27], ⟨areaIndex (2, 3, 8), true, ((mkRat (395717) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [274, 7, 259, 3, 40], ⟨areaIndex (2, 3, 4), true, ((mkRat (108883) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [242, 253, 26, 7, 85], ⟨areaIndex (3, 4, 7), true, ((mkRat (92549) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [18, 243, 276, 272, 49], ⟨areaIndex (1, 3, 7), true, ((mkRat (1607) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [275, 254, 259, 4, 38], ⟨areaIndex (2, 4, 8), true, ((mkRat (34453) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [276, 255, 29, 7, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (46293) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 8⟩), [275, 17, 259, 13, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (107531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 3, 9⟩), [22, 273, 27, 257, 51], ⟨areaIndex (1, 8, 9), true, ((mkRat (36109) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [279, 251, 27, 255, 85], ⟨areaIndex (4, 8, 9), true, ((mkRat (66139) 500000))⟩⟩,
    ⟨.relation (.six 1 6 2 3 4 8), [259, 14, 278, 15, 274, 16, 49], ⟨areaIndex (1, 6, 8), true, ((mkRat (31847) 200000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [7, 249, 276, 271, 253, 265, 41], ⟨areaIndex (1, 3, 9), true, ((mkRat (199869) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [3, 263, 275, 12, 4, 260, 38], ⟨areaIndex (2, 6, 8), true, ((mkRat (11591) 50000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [13, 31, 17, 250, 257, 29, 52], ⟨areaIndex (1, 7, 9), true, ((mkRat (120257) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [275, 31, 278, 26, 274, 29, 54], ⟨areaIndex (2, 7, 9), true, ((mkRat (42457) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [3, 282, 7, 22, 4, 27, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (25589) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [275, 36, 38], ⟨areaIndex (0, 2, 4), false, ((mkRat (189823) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [276, 7, 41], ⟨areaIndex (0, 3, 7), true, ((mkRat (160301) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [259, 7, 40], ⟨areaIndex (0, 4, 8), true, ((mkRat (408951) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [279, 7, 85], ⟨areaIndex (0, 4, 9), true, ((mkRat (496979) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [27, 268, 288], ⟨areaIndex (0, 3, 8), true, ((mkRat (348829) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [285, 14, 283], ⟨areaIndex (1, 2, 8), true, ((mkRat (96811) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [27, 284, 281], ⟨areaIndex (1, 3, 8), true, ((mkRat (87461) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [279, 27, 282], ⟨areaIndex (3, 4, 8), true, ((mkRat (8209) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [289, 20, 9, 5, 293, 274, 296], ⟨areaIndex (3, 6, 8), true, ((mkRat (54313) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 3, false⟩, [42, 263, 12, 9, 7, 293], ⟨areaIndex (0, 3, 6), true, ((mkRat (20379) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [42, 263, 12, 9, 3, 275, 274], ⟨areaIndex (2, 3, 6), true, ((mkRat (172929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [45, 299, 15, 14, 17, 278, 296], ⟨areaIndex (4, 6, 8), true, ((mkRat (171673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 6, true⟩, [51, 27, 22, 270, 5, 298, 12], ⟨areaIndex (0, 6, 9), true, ((mkRat (110411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [51, 27, 22, 270, 13, 280, 17], ⟨areaIndex (1, 4, 9), true, ((mkRat (70707) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 8, true⟩, [51, 27, 22, 270, 294, 295], ⟨areaIndex (1, 8, 9), true, ((mkRat (72399) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [54, 282, 27, 279, 15, 16, 283], ⟨areaIndex (1, 6, 9), true, ((mkRat (7003) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [56, 31, 282, 29, 7, 290, 293], ⟨areaIndex (0, 3, 9), true, ((mkRat (3203) 8000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [56, 31, 282, 29, 280, 277, 295], ⟨areaIndex (1, 3, 9), true, ((mkRat (100099) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [56, 31, 282, 29, 275, 18, 274], ⟨areaIndex (2, 3, 9), true, ((mkRat (6561) 31250))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [304, 2, 301], ⟨areaIndex (0, 1, 9), true, ((mkRat (315459) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [27, 306, 303], ⟨areaIndex (1, 3, 8), true, ((mkRat (109499) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [307, 22, 27], ⟨areaIndex (2, 3, 8), true, ((mkRat (24747) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [310, 7, 296, 3, 40], ⟨areaIndex (2, 3, 4), true, ((mkRat (217913) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [279, 290, 26, 7, 85], ⟨areaIndex (3, 4, 7), true, ((mkRat (185313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [311, 291, 296, 4, 38], ⟨areaIndex (2, 4, 8), true, ((mkRat (86361) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [312, 292, 29, 7, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (3707) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 8⟩), [311, 17, 296, 13, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (215333) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 3, 9⟩), [22, 309, 27, 294, 51], ⟨areaIndex (1, 8, 9), true, ((mkRat (72453) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [314, 288, 27, 292, 85], ⟨areaIndex (4, 8, 9), true, ((mkRat (132397) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 2 3 4 8), [296, 14, 313, 15, 310, 16, 49], ⟨areaIndex (1, 6, 8), true, ((mkRat (159477) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [7, 286, 312, 308, 290, 302, 41], ⟨areaIndex (1, 3, 9), true, ((mkRat (20063) 100000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [3, 300, 311, 12, 4, 297, 38], ⟨areaIndex (2, 6, 8), true, ((mkRat (232147) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [13, 31, 17, 287, 294, 29, 52], ⟨areaIndex (1, 7, 9), true, ((mkRat (120491) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [311, 31, 313, 26, 310, 29, 54], ⟨areaIndex (2, 7, 9), true, ((mkRat (42509) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [3, 317, 7, 22, 4, 27, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (204729) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [311, 36, 38], ⟨areaIndex (0, 2, 4), false, ((mkRat (379499) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [312, 7, 41], ⟨areaIndex (0, 3, 7), true, ((mkRat (40129) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [296, 7, 40], ⟨areaIndex (0, 4, 8), true, ((mkRat (409551) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [314, 7, 85], ⟨areaIndex (0, 4, 9), true, ((mkRat (497157) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [27, 305, 323], ⟨areaIndex (0, 3, 8), true, ((mkRat (87263) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [320, 14, 318], ⟨areaIndex (1, 2, 8), true, ((mkRat (30289) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [27, 319, 316], ⟨areaIndex (1, 3, 8), true, ((mkRat (54817) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [314, 27, 317], ⟨areaIndex (3, 4, 8), true, ((mkRat (410747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [324, 20, 9, 5, 328, 310, 331], ⟨areaIndex (3, 6, 8), true, ((mkRat (434787) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 3, false⟩, [42, 300, 12, 9, 7, 328], ⟨areaIndex (0, 3, 6), true, ((mkRat (101923) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [42, 300, 12, 9, 3, 311, 310], ⟨areaIndex (2, 3, 6), true, ((mkRat (34599) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [45, 334, 15, 14, 17, 313, 331], ⟨areaIndex (4, 6, 8), true, ((mkRat (537) 3125))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 6, true⟩, [51, 27, 22, 307, 5, 333, 12], ⟨areaIndex (0, 6, 9), true, ((mkRat (5521) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [51, 27, 22, 307, 13, 315, 17], ⟨areaIndex (1, 4, 9), true, ((mkRat (8841) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 8, true⟩, [51, 27, 22, 307, 329, 330], ⟨areaIndex (1, 8, 9), true, ((mkRat (145081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [54, 317, 27, 314, 15, 16, 318], ⟨areaIndex (1, 6, 9), true, ((mkRat (14017) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [56, 31, 317, 29, 7, 325, 328], ⟨areaIndex (0, 3, 9), true, ((mkRat (400593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [56, 31, 317, 29, 311, 18, 310], ⟨areaIndex (2, 3, 9), true, ((mkRat (210047) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [339, 2, 336], ⟨areaIndex (0, 1, 9), true, ((mkRat (78889) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [27, 319, 338], ⟨areaIndex (1, 3, 8), true, ((mkRat (438711) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [341, 22, 27], ⟨areaIndex (2, 3, 8), true, ((mkRat (396047) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [344, 7, 331, 3, 40], ⟨areaIndex (2, 3, 4), true, ((mkRat (8719) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [314, 325, 26, 7, 85], ⟨areaIndex (3, 4, 7), true, ((mkRat (9271) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [345, 326, 331, 4, 38], ⟨areaIndex (2, 4, 8), true, ((mkRat (345879) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [346, 327, 29, 7, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (92719) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 8⟩), [345, 17, 331, 13, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (26933) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 3, 9⟩), [22, 343, 27, 329, 51], ⟨areaIndex (1, 8, 9), true, ((mkRat (36277) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [348, 323, 27, 327, 85], ⟨areaIndex (4, 8, 9), true, ((mkRat (132457) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 2 3 4 8), [331, 14, 347, 15, 344, 16, 49], ⟨areaIndex (1, 6, 8), true, ((mkRat (159591) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [7, 321, 346, 342, 325, 337, 41], ⟨areaIndex (1, 3, 9), true, ((mkRat (200949) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [3, 335, 345, 12, 4, 332, 38], ⟨areaIndex (2, 6, 8), true, ((mkRat (7259) 31250))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [13, 31, 17, 322, 329, 29, 52], ⟨areaIndex (1, 7, 9), true, ((mkRat (120591) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [3, 351, 7, 22, 4, 27, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (204737) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [345, 36, 38], ⟨areaIndex (0, 2, 4), false, ((mkRat (379437) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [346, 7, 41], ⟨areaIndex (0, 3, 7), true, ((mkRat (160623) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [331, 7, 40], ⟨areaIndex (0, 4, 8), true, ((mkRat (51231) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [348, 7, 85], ⟨areaIndex (0, 4, 9), true, ((mkRat (99449) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [27, 340, 356], ⟨areaIndex (0, 3, 8), true, ((mkRat (69833) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [354, 14, 352], ⟨areaIndex (1, 2, 8), true, ((mkRat (484879) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [27, 353, 350], ⟨areaIndex (1, 3, 8), true, ((mkRat (439057) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [348, 27, 351], ⟨areaIndex (3, 4, 8), true, ((mkRat (82179) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [357, 20, 9, 5, 361, 344, 364], ⟨areaIndex (3, 6, 8), true, ((mkRat (434911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 3, false⟩, [42, 335, 12, 9, 7, 361], ⟨areaIndex (0, 3, 6), true, ((mkRat (101937) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [42, 335, 12, 9, 3, 345, 344], ⟨areaIndex (2, 3, 6), true, ((mkRat (86511) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [45, 367, 15, 14, 17, 347, 364], ⟨areaIndex (4, 6, 8), true, ((mkRat (171921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 6, true⟩, [51, 27, 22, 341, 5, 366, 12], ⟨areaIndex (0, 6, 9), true, ((mkRat (13803) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [51, 27, 22, 341, 13, 349, 17], ⟨areaIndex (1, 4, 9), true, ((mkRat (141477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 8, true⟩, [51, 27, 22, 341, 362, 363], ⟨areaIndex (1, 8, 9), true, ((mkRat (145203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [54, 351, 27, 348, 15, 16, 352], ⟨areaIndex (1, 6, 9), true, ((mkRat (56089) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [56, 31, 351, 29, 7, 358, 361], ⟨areaIndex (0, 3, 9), true, ((mkRat (200351) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [56, 31, 351, 29, 345, 18, 344], ⟨areaIndex (2, 3, 9), true, ((mkRat (210087) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [372, 2, 369], ⟨areaIndex (0, 1, 9), true, ((mkRat (157801) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [27, 373, 356], ⟨areaIndex (0, 3, 8), true, ((mkRat (698439) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [40, 27, 373], ⟨areaIndex (0, 8, 9), false, ((mkRat (454683) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [367, 14, 15], ⟨areaIndex (1, 2, 3), true, ((mkRat (179511) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [27, 353, 371], ⟨areaIndex (1, 3, 8), true, ((mkRat (27447) 62500))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [374, 22, 27], ⟨areaIndex (2, 3, 8), true, ((mkRat (396087) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [51, 374, 22], ⟨areaIndex (3, 8, 9), false, ((mkRat (144339) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [3, 90, 4, 358, 38], ⟨areaIndex (0, 2, 7), true, ((mkRat (32061) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [3, 359, 4, 376, 38], ⟨areaIndex (0, 2, 8), true, ((mkRat (319919) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [380, 7, 364, 3, 40], ⟨areaIndex (2, 3, 4), true, ((mkRat (109001) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [348, 358, 26, 7, 85], ⟨areaIndex (3, 4, 7), true, ((mkRat (92737) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [384, 359, 364, 4, 38], ⟨areaIndex (2, 4, 8), true, ((mkRat (86523) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [385, 360, 29, 7, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (185483) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 8⟩), [384, 17, 364, 13, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (26941) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 3, 9⟩), [22, 379, 27, 362, 51], ⟨areaIndex (1, 8, 9), true, ((mkRat (145217) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [387, 356, 27, 360, 85], ⟨areaIndex (4, 8, 9), true, ((mkRat (66243) 500000))⟩⟩,
    ⟨.relation (.six 0 3 4 7 8 9), [56, 85, 390, 358, 29, 376, 7], ⟨areaIndex (7, 8, 9), false, ((mkRat (25323) 100000))⟩⟩,
    ⟨.relation (.six 1 6 2 3 4 8), [364, 14, 386, 15, 380, 16, 49], ⟨areaIndex (1, 6, 8), true, ((mkRat (159647) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [7, 355, 385, 375, 358, 370, 41], ⟨areaIndex (1, 3, 9), true, ((mkRat (50273) 250000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [3, 368, 384, 12, 4, 365, 38], ⟨areaIndex (2, 6, 8), true, ((mkRat (232351) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 31, 359, 26, 376, 29, 54], ⟨areaIndex (0, 7, 9), true, ((mkRat (296933) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [3, 390, 7, 22, 4, 27, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (204741) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [384, 36, 38], ⟨areaIndex (0, 2, 4), false, ((mkRat (37941) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [385, 7, 41], ⟨areaIndex (0, 3, 7), true, ((mkRat (160677) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [364, 7, 40], ⟨areaIndex (0, 4, 8), true, ((mkRat (102499) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [27, 373, 396], ⟨areaIndex (0, 3, 8), true, ((mkRat (698443) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [394, 46, 14], ⟨areaIndex (1, 6, 8), false, ((mkRat (105589) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [27, 393, 389], ⟨areaIndex (1, 3, 8), true, ((mkRat (439309) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [387, 27, 390], ⟨areaIndex (3, 4, 8), true, ((mkRat (410969) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [29, 390, 31], ⟨areaIndex (4, 7, 8), true, ((mkRat (159243) 500000))⟩⟩,
    ⟨.relation (.anchorQuad false), [378], ⟨areaIndex (1, 3, 4), false, ((mkRat (320489) 500000))⟩⟩,
    ⟨.relation (.anchorQuad true), [384], ⟨areaIndex (1, 2, 4), false, ((mkRat (140999) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [397, 20, 9, 5, 400, 380, 403], ⟨areaIndex (3, 6, 8), true, ((mkRat (434967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 2, 8, false⟩, [40, 27, 396, 373, 383, 51], ⟨areaIndex (2, 8, 9), false, ((mkRat (252337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 7, true⟩, [40, 27, 396, 373, 90, 385, 56], ⟨areaIndex (4, 7, 9), false, ((mkRat (122837) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 3, false⟩, [42, 368, 12, 9, 7, 400], ⟨areaIndex (0, 3, 6), true, ((mkRat (12743) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 1, 4, false⟩, [42, 368, 12, 9, 33, 48], ⟨areaIndex (1, 4, 6), false, ((mkRat (171569) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [42, 368, 12, 9, 3, 384, 380], ⟨areaIndex (2, 3, 6), true, ((mkRat (86517) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 0, 8, true⟩, [45, 412, 15, 14, 35, 383, 400], ⟨areaIndex (0, 6, 8), false, ((mkRat (214329) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 2, 4, true⟩, [45, 412, 15, 14, 406, 384], ⟨areaIndex (2, 4, 6), false, ((mkRat (173871) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 2, true⟩, [406, 20, 16, 14, 406], ⟨areaIndex (1, 2, 6), false, ((mkRat (94499) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 1, 3, false⟩, [46, 394, 392, 14, 45, 402], ⟨areaIndex (1, 3, 6), false, ((mkRat (46033) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 7, true⟩, [51, 27, 22, 374, 382, 398, 44], ⟨areaIndex (0, 7, 9), false, ((mkRat (544121) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 3, 7, true⟩, [51, 27, 22, 374, 50, 55], ⟨areaIndex (3, 7, 9), false, ((mkRat (50391) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [56, 31, 390, 29, 7, 398, 400], ⟨areaIndex (0, 3, 9), true, ((mkRat (400757) 1000000))⟩⟩]⟩, .lift ⟨[.rectangle 1 2 true false,
    .rectangle 1 2 false true,
    .rectangle 2 3 false true,
    .rectangle 2 8 false false,
    .rectangle 2 10 true true,
    .rectangle 3 9 true true,
    .rectangle 3 11 false false,
    .rectangle 8 11 true false,
    .rectangle 9 10 false false,
    .rectangle 0 1 true true,
    .rectangle 0 3 false true,
    .rectangle 137 48 true true,
    .rectangle 248 27 true false,
    .rectangle 148 37 false true,
    .rectangle 138 62 true true,
    .rectangle 262 28 false true,
    .rectangle 162 38 true false,
    .rectangle 361 93 true false,
    .rectangle 393 61 true true,
    .rectangle 493 51 true true,
    .rectangle 248 30 false true,
    .rectangle 260 27 true true,
    .rectangle 160 37 false true,
    .rectangle 150 38 true true,
    .rectangle 503 37 true true,
    .rectangle 403 38 true true,
    .rectangle 138 50 true false,
    .rectangle 492 53 true false,
    .rectangle 493 52 true true,
    .rectangle 403 61 true true,
    .rectangle 248 103 false true,
    .rectangle 361 103 true true,
    .rectangle 382 138 true true,
    .rectangle 260 152 true false,
    .rectangle 262 150 true true,
    .rectangle 248 182 false true,
    .identity [(1, []), (-1, [.coordinate 1]), (1, [.coordinate 1, .coordinate 2]), (-1, [.coordinate 2, .coordinate 3]), (-1, [.area (2, 3, 4) true])],
    .identity [(-1, []), (1, [.coordinate 2, .coordinate 3]), (-1, [.coordinate 2, .coordinate 8]), (-1, [.coordinate 3, .coordinate 9]), (1, [.coordinate 8]), (1, [.coordinate 9]), (-1, [.area (3, 4, 7) false])],
    .identity [(1, [.coordinate 3, .coordinate 9]), (-1, [.coordinate 3, .coordinate 11]), (-1, [.coordinate 8]), (1, [.coordinate 8, .coordinate 11]), (-1, [.coordinate 9, .coordinate 10]), (1, [.coordinate 10]), (-1, [.area (4, 7, 8) true])],
    .identity [(-1, [.coordinate 0, .coordinate 1]), (1, [.coordinate 0, .coordinate 3]), (1, [.coordinate 1]), (-1, [.area (1, 2, 4) true])],
    .identity [(1, [.coordinate 1, .coordinate 2]), (-1, [.area (0, 2, 3) true])],
    .identity [(-1, []), (1, [.coordinate 2, .coordinate 3]), (1, [.area (0, 3, 4) true])],
    .identity [(-1, [.coordinate 2, .coordinate 10]), (1, [.coordinate 11]), (-1, [.area (0, 3, 8) true])],
    .identity [(1, [.coordinate 3, .coordinate 9]), (-1, [.coordinate 8]), (1, [.area (0, 4, 7) false])],
    .identity [(1, [.coordinate 0, .coordinate 3]), (-1, [.area (0, 1, 4) false])],
    .identity [(1, [.coordinate 8, .coordinate 11]), (-1, [.coordinate 9, .coordinate 10]), (-1, [.area (0, 7, 8) true])],
    .identity [(-1, [.area (4, 7, 8) true]), (1, [.area (4, 7, 9) true]), (1, [.area (4, 8, 9) false]), (1, [.area (7, 8, 9) true])],
    .identity [(-1, [.area (1, 2, 3) true, .area (0, 3, 4) true]), (1, [.area (2, 3, 4) true, .area (0, 1, 3) false]), (1, [.area (1, 3, 4) true, .area (0, 2, 3) true])],
    .identity [(-1, [.area (1, 2, 4) true, .area (0, 4, 8) false]), (1, [.area (2, 4, 8) false, .area (0, 1, 4) false]), (1, [.area (1, 4, 8) false, .area (0, 2, 4) true])],
    .identity [(1, [.area (3, 4, 7) false, .area (0, 7, 9) true]), (-1, [.area (3, 7, 9) true, .area (0, 4, 7) false]), (-1, [.area (4, 7, 9) true, .area (0, 3, 7) true])],
    .identity [(1, [.area (1, 2, 4) true, .area (0, 3, 6) true]), (-1, [.area (2, 4, 6) true, .area (0, 1, 3) false]), (1, [.area (1, 4, 6) false, .area (0, 2, 3) true]), (-1, [.area (1, 2, 6) true, .area (0, 3, 4) true])],
    .identity [(1, [.area (0, 2, 3) true, .area (1, 4, 6) false]), (1, [.area (2, 3, 4) true, .area (0, 1, 6) false]), (-1, [.area (0, 3, 4) true, .area (1, 2, 6) true]), (-1, [.area (0, 2, 4) true, .area (1, 3, 6) false])],
    .identity [(-1, [.area (1, 3, 6) false, .area (2, 4, 8) false]), (-1, [.area (3, 6, 8) false, .area (1, 2, 4) true]), (1, [.area (1, 6, 8) true, .area (2, 3, 4) true]), (1, [.area (1, 3, 8) true, .area (2, 4, 6) true])],
    .identity [(-1, [.area (0, 3, 8) true, .area (4, 7, 9) true]), (-1, [.area (3, 8, 9) true, .area (0, 4, 7) false]), (-1, [.area (0, 8, 9) false, .area (3, 4, 7) false]), (1, [.area (0, 3, 9) true, .area (4, 7, 8) true])],
    .identity [(-1, [.area (0, 2, 3) true, .area (4, 8, 9) false]), (1, [.area (2, 3, 4) true, .area (0, 8, 9) false]), (-1, [.area (0, 3, 4) true, .area (2, 8, 9) false]), (-1, [.area (0, 2, 4) true, .area (3, 8, 9) true])],
    .identity [(1, [.area (0, 1, 2) false]), (-1, [.area (0, 2, 3) true]), (-1, [.area (0, 1, 3) false]), (1, [.area (1, 2, 3) true])],
    .identity [(-1, [.area (0, 1, 2) false]), (1, [.area (0, 2, 4) true]), (1, [.area (0, 1, 4) false]), (-1, [.area (1, 2, 4) true])],
    .identity [(-1, [.area (0, 1, 3) false]), (1, [.area (0, 3, 4) true]), (1, [.area (0, 1, 4) false]), (-1, [.area (1, 3, 4) true])],
    .identity [(1, [.area (0, 1, 3) false]), (-1, [.area (0, 3, 6) true]), (-1, [.area (0, 1, 6) false]), (-1, [.area (1, 3, 6) false])],
    .identity [(1, [.area (0, 1, 4) false]), (1, [.area (0, 4, 6) false]), (-1, [.area (0, 1, 6) false]), (-1, [.area (1, 4, 6) false])],
    .identity [(1, [.area (0, 1, 4) false]), (1, [.area (0, 4, 8) false]), (-1, [.area (0, 1, 8) false]), (-1, [.area (1, 4, 8) false])],
    .identity [(-1, [.area (0, 1, 6) false]), (-1, [.area (0, 6, 8) false]), (1, [.area (0, 1, 8) false]), (-1, [.area (1, 6, 8) true])],
    .identity [(-1, [.area (0, 2, 3) true]), (-1, [.area (0, 3, 6) true]), (1, [.area (0, 2, 6) true]), (1, [.area (2, 3, 6) true])],
    .identity [(1, [.area (0, 2, 4) true]), (-1, [.area (0, 4, 6) false]), (-1, [.area (0, 2, 6) true]), (-1, [.area (2, 4, 6) true])],
    .identity [(-1, [.area (0, 3, 4) true]), (1, [.area (0, 4, 7) false]), (1, [.area (0, 3, 7) true]), (-1, [.area (3, 4, 7) false])],
    .identity [(1, [.area (0, 3, 6) true]), (-1, [.area (0, 6, 8) false]), (-1, [.area (0, 3, 8) true]), (1, [.area (3, 6, 8) false])],
    .identity [(1, [.area (0, 3, 8) true]), (-1, [.area (0, 8, 9) false]), (-1, [.area (0, 3, 9) true]), (-1, [.area (3, 8, 9) true])],
    .identity [(1, [.area (0, 4, 7) false]), (-1, [.area (0, 7, 9) true]), (-1, [.area (0, 4, 9) false]), (1, [.area (4, 7, 9) true])],
    .identity [(-1, [.area (0, 4, 8) false]), (-1, [.area (0, 8, 9) false]), (1, [.area (0, 4, 9) false]), (1, [.area (4, 8, 9) false])],
    .identity [(1, [.area (0, 7, 8) true]), (-1, [.area (0, 8, 9) false]), (-1, [.area (0, 7, 9) true]), (-1, [.area (7, 8, 9) true])],
    .identity [(1, [.area (1, 2, 3) true]), (1, [.area (1, 3, 4) true]), (-1, [.area (1, 2, 4) true]), (-1, [.area (2, 3, 4) true])],
    .identity [(1, [.area (1, 2, 3) true]), (-1, [.area (1, 3, 6) false]), (-1, [.area (1, 2, 6) true]), (-1, [.area (2, 3, 6) true])],
    .identity [(-1, [.area (1, 3, 6) false]), (1, [.area (1, 6, 8) true]), (-1, [.area (1, 3, 8) true]), (1, [.area (3, 6, 8) false])]], [79, 7, 23, 35, 9, 7, 27, 1, 43, 6, 25, 9, 9, 9, 6, 6, 6, 100, 100, 100, 18, 23, 42, 18, 63, 63, 23, 47, 47, 47, 63, 47, 6, 6, 6, 6, 23, 35, 27, 6, 64, 10, 9, 1, 19, 16, 3, 9, 6, 100, 23, 18, 6, 47, 63, 3, 3, 2, 4, 4, 5, 5, 4, 4, 9, 1, 15, 3, 3, 16, 2, 4, 1], [((mkRat (-6352930891849460479) 500000000000000000), []), ((mkRat (4569) 250000), [0]), ((mkRat (-314709) 1000000), [1]), (1, [1, 2]), ((mkRat (486401) 1000000), [2]), (-1, [2, 3]), ((mkRat (453541) 1000000), [3]), ((mkRat (-32379) 200000), [8]), (42, [8, 11]), ((mkRat (-156741) 200000), [9]), ((mkRat (-290319) 1000000), [10]), ((mkRat (3702313) 1000000), [11]), ((mkRat (196259) 250000), [27]), ((mkRat (-67979) 100000), [28]), ((mkRat (-11366274893) 12500000000), [30]), ((mkRat (-2958301) 50000), [37]), (-1, [37, 160]), ((mkRat (1) 40), [38]), ((mkRat (-115599) 500000), [48]), (-41, [48, 140]), (-63, [48, 303]), ((mkRat (-583) 1000), [50]), ((mkRat (-3) 10), [51]), ((mkRat (629) 1000), [52]), ((mkRat (-15579) 500000), [53]), ((mkRat (-671) 1000), [61]), ((mkRat (163) 500), [62]), (-6, [82]), ((mkRat (-2263) 5000), [93]), ((mkRat (-9995874251) 25000000000), [103]), ((mkRat (472628988189) 1000000000000), [137]), ((mkRat (-161897) 500000), [138]), (-4, [140]), ((mkRat (837) 1000), [148]), ((mkRat (-1140939) 62500), [150]), ((mkRat (-221) 500), [152]), ((mkRat (-47) 500), [160]), ((mkRat (-11177) 25000), [162]), ((mkRat (377908369) 12500000000), [182]), ((mkRat (-198199) 250000), [248]), ((mkRat (-169416507581) 20000000000), [260]), ((mkRat (789273) 1000000), [361]), ((mkRat (163) 500), [382]), ((mkRat (-135223) 2000), [393]), ((mkRat (-71902057) 1000000), [403]), ((mkRat (-61567) 500000), [492]), ((mkRat (-42894521) 1000000), [493]), ((mkRat (141) 1000), [503]), (-13, [803])], [0, 1, 2, 3, 4, 7, 12, 13, 14, 15, 16, 17, 20, 22, 26, 27, 29, 31, 32, 33, 34, 36, 38, 39, 40, 41, 42, 45, 47, 48, 49, 52, 53, 56, 57, 82, 83, 85, 90, 377, 378, 381, 384, 385, 386, 388, 390, 391, 392, 395, 396, 397, 398, 399, 400, 401, 402, 404, 405, 406, 407, 408, 409, 410, 411, 413, 414, 415, 416, 417, 418, 419]⟩⟩

def ppmp_node_rmmmmmpmEndInput : Box := [((mkRat (412953) 1000000), (mkRat (964071) 1000000)), ((mkRat (99701) 250000), (mkRat (439597) 500000)), ((mkRat (52889) 500000), (mkRat (233197) 1000000)), ((mkRat (24111) 250000), (mkRat (225193) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (113077) 1000000), (mkRat (510573) 1000000)), ((mkRat (208269) 1000000), (mkRat (394213) 500000)), ((mkRat (195631) 250000), 1), ((mkRat (57479) 200000), (mkRat (612519) 1000000)), ((mkRat (97593) 200000), (mkRat (816479) 1000000)), ((mkRat (170351) 250000), 1), ((mkRat (382133) 1000000), (mkRat (32659) 40000)), ((mkRat (220497) 500000), (mkRat (217711) 250000))]

def ppmp_node_rmmmmmpmEndFacts0 : List SFact := (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))

def ppmp_node_rmmmmmpmEndSignData1 : List SignStep := (ppmp_node_rmmmmmpmEnd.signs.drop 0).take 8
def ppmp_node_rmmmmmpmEndFacts1 : List SFact := ppmp_node_rmmmmmpmEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmmpmEndFacts0
theorem ppmp_node_rmmmmmpmEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts0 ppmp_node_rmmmmmpmEndSignData1 = some ppmp_node_rmmmmmpmEndFacts1 := by
  decide +kernel

def ppmp_node_rmmmmmpmEndSignData2 : List SignStep := (ppmp_node_rmmmmmpmEnd.signs.drop 8).take 8
def ppmp_node_rmmmmmpmEndFacts2 : List SFact := ppmp_node_rmmmmmpmEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmmpmEndFacts1
theorem ppmp_node_rmmmmmpmEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts1 ppmp_node_rmmmmmpmEndSignData2 = some ppmp_node_rmmmmmpmEndFacts2 := by
  decide +kernel

def ppmp_node_rmmmmmpmEndSignData3 : List SignStep := (ppmp_node_rmmmmmpmEnd.signs.drop 16).take 7
def ppmp_node_rmmmmmpmEndFacts3 : List SFact := ppmp_node_rmmmmmpmEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmmpmEndFacts2
theorem ppmp_node_rmmmmmpmEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts2 ppmp_node_rmmmmmpmEndSignData3 = some ppmp_node_rmmmmmpmEndFacts3 := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndSigns_checked :
    replaySigns .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts0 ppmp_node_rmmmmmpmEnd.signs = some ppmp_node_rmmmmmpmEndFacts3 := by
  let chunks := ppmp_node_rmmmmmpmEndSignData1 ++ (ppmp_node_rmmmmmpmEndSignData2 ++ (ppmp_node_rmmmmmpmEndSignData3))
  have hSteps : chunks = ppmp_node_rmmmmmpmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts0 steps = some ppmp_node_rmmmmmpmEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rmmmmmpmEndSigns1_checked (replaySigns_compose ppmp_node_rmmmmmpmEndSigns2_checked (ppmp_node_rmmmmmpmEndSigns3_checked)))

theorem ppmp_node_rmmmmmpmEndSeeds0_checked :
    (listSlice ppmp_node_rmmmmmpmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndSeeds1_checked :
    (listSlice ppmp_node_rmmmmmpmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndSeeds2_checked :
    (listSlice ppmp_node_rmmmmmpmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndSeeds3_checked :
    (listSlice ppmp_node_rmmmmmpmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndSeeds4_checked :
    (listSlice ppmp_node_rmmmmmpmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndSeeds5_checked :
    (listSlice ppmp_node_rmmmmmpmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndSeeds6_checked :
    (listSlice ppmp_node_rmmmmmpmEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndSeeds7_checked :
    (listSlice ppmp_node_rmmmmmpmEnd.area.seeds (56,1)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndSeeds_checked : ppmp_node_rmmmmmpmEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmmpmEndSeeds0_checked, ppmp_node_rmmmmmpmEndSeeds1_checked, ppmp_node_rmmmmmpmEndSeeds2_checked, ppmp_node_rmmmmmpmEndSeeds3_checked, ppmp_node_rmmmmmpmEndSeeds4_checked, ppmp_node_rmmmmmpmEndSeeds5_checked, ppmp_node_rmmmmmpmEndSeeds6_checked, ppmp_node_rmmmmmpmEndSeeds7_checked]

def ppmp_node_rmmmmmpmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (412953) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (99701) 250000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨27, true, ((mkRat (5730713779) 50000000000))⟩,
    ⟨34, true, ((mkRat (947485667979) 1000000000000))⟩,
    ⟨38, true, ((mkRat (491003546637) 1000000000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (279) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (279) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (964071) 1000000))⟩,
    ⟨14, false, ((mkRat (217102040703) 1000000000000))⟩,
    ⟨16, false, ((mkRat (492228622683) 1000000000000))⟩,
    ⟨18, false, ((mkRat (787143726009) 1000000000000))⟩,
    ⟨23, false, ((mkRat (102512701609) 500000000000))⟩,
    ⟨24, false, ((mkRat (439597) 500000))⟩,
    ⟨34, false, ((mkRat (123724793321) 125000000000))⟩,
    ⟨37, false, ((mkRat (66218147041) 125000000000))⟩,
    ⟨38, false, ((mkRat (94838403823) 100000000000))⟩,
    ⟨47, false, ((mkRat (48614123831) 50000000000))⟩,
    ⟨48, false, ((mkRat (46922604539) 62500000000))⟩,
    ⟨49, false, ((mkRat (96742971833) 125000000000))⟩,
    ⟨78, false, ((mkRat (34390451953) 40000000000))⟩,
    ⟨123, false, ((mkRat (84074440663) 125000000000))⟩,
    ⟨128, false, ((mkRat (170659130521) 200000000000))⟩,
    ⟨138, false, ((mkRat (33513957473) 40000000000))⟩,
    ⟨148, false, ((mkRat (453421059269) 1000000000000))⟩,
    ⟨234, false, ((mkRat (16792636123) 25000000000))⟩,
    ⟨237, false, ((mkRat (81913709641) 250000000000))⟩,
    ⟨238, false, ((mkRat (295882363871) 500000000000))⟩,
    ⟨248, false, ((mkRat (144007) 200000))⟩,
    ⟨347, false, ((mkRat (114467217749) 250000000000))⟩,
    ⟨348, false, ((mkRat (64387113777) 100000000000))⟩,
    ⟨378, false, ((mkRat (51893825587) 200000000000))⟩,
    ⟨478, false, ((mkRat (20524021647) 40000000000))⟩,
    ⟨489, false, ((mkRat (327101) 1000000))⟩,
    ⟨36, true, ((mkRat (178191) 1000000))⟩,
    ⟨37, true, ((mkRat (72029) 500000))⟩,
    ⟨234, true, ((mkRat (153047) 500000))⟩,
    ⟨347, true, ((mkRat (135291) 1000000))⟩,
    ⟨346, true, ((mkRat (66301) 500000))⟩,
    ⟨248, true, ((mkRat (198693) 1000000))⟩,
    ⟨348, true, ((mkRat (155353) 500000))⟩,
    ⟨349, true, ((mkRat (2589) 20000))⟩,
    ⟨247, true, ((mkRat (85911) 250000))⟩,
    ⟨239, true, ((mkRat (4293) 31250))⟩,
    ⟨79, true, ((mkRat (31009) 125000))⟩,
    ⟨89, true, ((mkRat (99637) 500000))⟩,
    ⟨48, true, ((mkRat (309807) 1000000))⟩,
    ⟨39, true, ((mkRat (302991) 1000000))⟩,
    ⟨38, true, ((mkRat (119053) 200000))⟩,
    ⟨238, true, ((mkRat (20211) 62500))⟩,
    ⟨348, true, ((mkRat (6309) 20000))⟩,
    ⟨468, true, ((mkRat (135373) 1000000))⟩,
    ⟨368, true, ((mkRat (172943) 500000))⟩,
    ⟨689, true, ((mkRat (104241) 1000000))⟩,
    ⟨236, true, ((mkRat (73967) 500000))⟩,
    ⟨367, true, ((mkRat (21489) 200000))⟩,
    ⟨239, true, ((mkRat (159471) 1000000))⟩,
    ⟨489, true, ((mkRat (98177) 1000000))⟩,
    ⟨36, false, ((mkRat (10697) 15625))⟩,
    ⟨368, false, ((mkRat (343987) 500000))⟩,
    ⟨468, true, ((mkRat (34593) 250000))⟩,
    ⟨39, false, ((mkRat (317839) 500000))⟩,
    ⟨49, true, ((mkRat (424009) 1000000))⟩,
    ⟨39, true, ((mkRat (371461) 1000000))⟩,
    ⟨239, true, ((mkRat (173379) 1000000))⟩,
    ⟨369, true, ((mkRat (77611) 500000))⟩,
    ⟨47, true, ((mkRat (135223) 200000))⟩,
    ⟨38, true, ((mkRat (132747) 200000))⟩,
    ⟨48, true, ((mkRat (81093) 250000))⟩,
    ⟨238, true, ((mkRat (359379) 1000000))⟩,
    ⟨348, true, ((mkRat (320627) 1000000))⟩,
    ⟨368, true, ((mkRat (352463) 1000000))⟩,
    ⟨478, true, ((mkRat (284177) 1000000))⟩,
    ⟨36, true, ((mkRat (49897) 250000))⟩,
    ⟨37, true, ((mkRat (74957) 500000))⟩,
    ⟨234, true, ((mkRat (390479) 1000000))⟩,
    ⟨347, true, ((mkRat (84573) 500000))⟩,
    ⟨248, true, ((mkRat (257151) 1000000))⟩,
    ⟨348, true, ((mkRat (333359) 1000000))⟩,
    ⟨349, true, ((mkRat (20549) 125000))⟩,
    ⟨489, true, ((mkRat (56783) 500000))⟩,
    ⟨168, true, ((mkRat (26303) 200000))⟩,
    ⟨268, true, ((mkRat (95851) 500000))⟩,
    ⟨279, true, ((mkRat (145451) 1000000))⟩,
    ⟨89, true, ((mkRat (101061) 500000))⟩,
    ⟨24, false, ((mkRat (160869) 200000))⟩,
    ⟨48, true, ((mkRat (16623) 50000))⟩,
    ⟨49, true, ((mkRat (476199) 1000000))⟩,
    ⟨38, true, ((mkRat (666583) 1000000))⟩,
    ⟨128, true, ((mkRat (416217) 1000000))⟩,
    ⟨278, true, ((mkRat (331451) 1000000))⟩,
    ⟨348, true, ((mkRat (185479) 500000))⟩,
    ⟨468, true, ((mkRat (142913) 1000000))⟩,
    ⟨368, true, ((mkRat (396237) 1000000))⟩,
    ⟨236, true, ((mkRat (162847) 1000000))⟩,
    ⟨468, true, ((mkRat (15413) 100000))⟩,
    ⟨39, true, ((mkRat (388121) 1000000))⟩,
    ⟨239, true, ((mkRat (195199) 1000000))⟩,
    ⟨48, true, ((mkRat (34013) 100000))⟩,
    ⟨238, true, ((mkRat (381199) 1000000))⟩,
    ⟨27, true, ((mkRat (123929) 1000000))⟩,
    ⟨37, true, ((mkRat (154601) 1000000))⟩,
    ⟨234, true, ((mkRat (208607) 500000))⟩,
    ⟨347, true, ((mkRat (89299) 500000))⟩,
    ⟨248, true, ((mkRat (292833) 1000000))⟩,
    ⟨249, true, ((mkRat (3337) 12500))⟩,
    ⟨349, true, ((mkRat (1781) 10000))⟩,
    ⟨134, true, ((mkRat (98813) 500000))⟩,
    ⟨489, true, ((mkRat (126297) 1000000))⟩,
    ⟨168, true, ((mkRat (72341) 500000))⟩,
    ⟨247, true, ((mkRat (82593) 200000))⟩,
    ⟨279, true, ((mkRat (153267) 1000000))⟩,
    ⟨268, true, ((mkRat (53333) 250000))⟩,
    ⟨179, true, ((mkRat (10959) 100000))⟩,
    ⟨279, true, ((mkRat (78809) 500000))⟩,
    ⟨89, true, ((mkRat (50971) 250000))⟩,
    ⟨24, false, ((mkRat (77761) 100000))⟩,
    ⟨48, true, ((mkRat (370059) 1000000))⟩,
    ⟨49, true, ((mkRat (489907) 1000000))⟩,
    ⟨38, true, ((mkRat (137001) 200000))⟩,
    ⟨128, true, ((mkRat (225507) 500000))⟩,
    ⟨278, true, ((mkRat (171809) 500000))⟩,
    ⟨348, true, ((mkRat (397397) 1000000))⟩,
    ⟨368, true, ((mkRat (41947) 100000))⟩,
    ⟨36, true, ((mkRat (202223) 1000000))⟩,
    ⟨236, true, ((mkRat (84431) 500000))⟩,
    ⟨468, true, ((mkRat (1017) 6250))⟩,
    ⟨69, true, ((mkRat (22033) 200000))⟩,
    ⟨149, true, ((mkRat (138673) 1000000))⟩,
    ⟨169, true, ((mkRat (21459) 200000))⟩,
    ⟨39, true, ((mkRat (24653) 62500))⟩,
    ⟨239, true, ((mkRat (51) 250))⟩,
    ⟨19, true, ((mkRat (15523) 50000))⟩,
    ⟨123, true, ((mkRat (177431) 500000))⟩,
    ⟨238, true, ((mkRat (39) 100))⟩,
    ⟨27, true, ((mkRat (125817) 1000000))⟩,
    ⟨37, true, ((mkRat (15591) 100000))⟩,
    ⟨234, true, ((mkRat (428599) 1000000))⟩,
    ⟨347, true, ((mkRat (182299) 1000000))⟩,
    ⟨137, true, ((mkRat (12367) 100000))⟩,
    ⟨248, true, ((mkRat (160179) 500000))⟩,
    ⟨249, true, ((mkRat (35487) 125000))⟩,
    ⟨349, true, ((mkRat (182483) 1000000))⟩,
    ⟨134, true, ((mkRat (209341) 1000000))⟩,
    ⟨489, true, ((mkRat (65101) 500000))⟩,
    ⟨168, true, ((mkRat (38343) 250000))⟩,
    ⟨139, true, ((mkRat (187241) 1000000))⟩,
    ⟨247, true, ((mkRat (432301) 1000000))⟩,
    ⟨279, true, ((mkRat (159777) 1000000))⟩,
    ⟨268, true, ((mkRat (224569) 1000000))⟩,
    ⟨179, true, ((mkRat (4597) 40000))⟩,
    ⟨279, true, ((mkRat (164509) 1000000))⟩,
    ⟨89, true, ((mkRat (8177) 40000))⟩,
    ⟨189, true, ((mkRat (68199) 500000))⟩,
    ⟨24, false, ((mkRat (30649) 40000))⟩,
    ⟨37, true, ((mkRat (78751) 500000))⟩,
    ⟨48, true, ((mkRat (198249) 500000))⟩,
    ⟨49, true, ((mkRat (49429) 100000))⟩,
    ⟨38, true, ((mkRat (691873) 1000000))⟩,
    ⟨128, true, ((mkRat (470941) 1000000))⟩,
    ⟨138, true, ((mkRat (416639) 1000000))⟩,
    ⟨348, true, ((mkRat (81137) 200000))⟩,
    ⟨368, true, ((mkRat (428543) 1000000))⟩,
    ⟨36, true, ((mkRat (101537) 500000))⟩,
    ⟨236, true, ((mkRat (85681) 500000))⟩,
    ⟨468, true, ((mkRat (167671) 1000000))⟩,
    ⟨69, true, ((mkRat (55149) 500000))⟩,
    ⟨149, true, ((mkRat (28103) 200000))⟩,
    ⟨189, true, ((mkRat (139489) 1000000))⟩,
    ⟨169, true, ((mkRat (11011) 100000))⟩,
    ⟨39, true, ((mkRat (198771) 500000))⟩,
    ⟨139, true, ((mkRat (96149) 500000))⟩,
    ⟨239, true, ((mkRat (207659) 1000000))⟩,
    ⟨19, true, ((mkRat (4897) 15625))⟩,
    ⟨123, true, ((mkRat (178681) 500000))⟩,
    ⟨138, true, ((mkRat (424787) 1000000))⟩,
    ⟨238, true, ((mkRat (393659) 1000000))⟩,
    ⟨234, true, ((mkRat (108267) 250000))⟩,
    ⟨347, true, ((mkRat (183831) 1000000))⟩,
    ⟨137, true, ((mkRat (63393) 500000))⟩,
    ⟨248, true, ((mkRat (42117) 125000))⟩,
    ⟨349, true, ((mkRat (46021) 250000))⟩,
    ⟨134, true, ((mkRat (21313) 100000))⟩,
    ⟨189, true, ((mkRat (140769) 1000000))⟩,
    ⟨489, true, ((mkRat (131513) 1000000))⟩,
    ⟨168, true, ((mkRat (157321) 1000000))⟩,
    ⟨139, true, ((mkRat (48503) 250000))⟩,
    ⟨268, true, ((mkRat (22911) 100000))⟩,
    ⟨179, true, ((mkRat (11811) 100000))⟩,
    ⟨279, true, ((mkRat (84039) 500000))⟩,
    ⟨89, true, ((mkRat (204607) 1000000))⟩,
    ⟨24, false, ((mkRat (190439) 250000))⟩,
    ⟨37, true, ((mkRat (79517) 500000))⟩,
    ⟨48, true, ((mkRat (202393) 500000))⟩,
    ⟨49, true, ((mkRat (495891) 1000000))⟩,
    ⟨38, true, ((mkRat (695149) 1000000))⟩,
    ⟨128, true, ((mkRat (479431) 1000000))⟩,
    ⟨138, true, ((mkRat (427781) 1000000))⟩,
    ⟨348, true, ((mkRat (408597) 1000000))⟩,
    ⟨368, true, ((mkRat (43229) 100000))⟩,
    ⟨36, true, ((mkRat (5087) 25000))⟩,
    ⟨236, true, ((mkRat (172369) 1000000))⟩,
    ⟨468, true, ((mkRat (85183) 500000))⟩,
    ⟨69, true, ((mkRat (55181) 500000))⟩,
    ⟨149, true, ((mkRat (14111) 100000))⟩,
    ⟨189, true, ((mkRat (71287) 500000))⟩,
    ⟨169, true, ((mkRat (111389) 1000000))⟩,
    ⟨39, true, ((mkRat (399113) 1000000))⟩,
    ⟨139, true, ((mkRat (196991) 1000000))⟩,
    ⟨239, true, ((mkRat (52283) 250000))⟩,
    ⟨19, true, ((mkRat (314751) 1000000))⟩,
    ⟨123, true, ((mkRat (358369) 1000000))⟩,
    ⟨138, true, ((mkRat (86513) 200000))⟩,
    ⟨238, true, ((mkRat (98783) 250000))⟩,
    ⟨234, true, ((mkRat (17393) 40000))⟩,
    ⟨347, true, ((mkRat (184671) 1000000))⟩,
    ⟨137, true, ((mkRat (64017) 500000))⟩,
    ⟨248, true, ((mkRat (171227) 500000))⟩,
    ⟨349, true, ((mkRat (36963) 200000))⟩,
    ⟨134, true, ((mkRat (42897) 200000))⟩,
    ⟨189, true, ((mkRat (71663) 500000))⟩,
    ⟨489, true, ((mkRat (26407) 200000))⟩,
    ⟨168, true, ((mkRat (158693) 1000000))⟩,
    ⟨139, true, ((mkRat (197961) 1000000))⟩,
    ⟨268, true, ((mkRat (115519) 500000))⟩,
    ⟨179, true, ((mkRat (29917) 250000))⟩,
    ⟨279, true, ((mkRat (169341) 1000000))⟩,
    ⟨89, true, ((mkRat (204679) 1000000))⟩,
    ⟨24, false, ((mkRat (759999) 1000000))⟩,
    ⟨37, true, ((mkRat (79937) 500000))⟩,
    ⟨48, true, ((mkRat (203849) 500000))⟩,
    ⟨49, true, ((mkRat (248311) 500000))⟩,
    ⟨38, true, ((mkRat (87099) 125000))⟩,
    ⟨128, true, ((mkRat (482731) 1000000))⟩,
    ⟨138, true, ((mkRat (434287) 1000000))⟩,
    ⟨348, true, ((mkRat (8197) 20000))⟩,
    ⟨368, true, ((mkRat (216923) 500000))⟩,
    ⟨36, true, ((mkRat (203683) 1000000))⟩,
    ⟨236, true, ((mkRat (172769) 1000000))⟩,
    ⟨468, true, ((mkRat (171303) 1000000))⟩,
    ⟨69, true, ((mkRat (55197) 500000))⟩,
    ⟨149, true, ((mkRat (141323) 1000000))⟩,
    ⟨189, true, ((mkRat (28823) 200000))⟩,
    ⟨169, true, ((mkRat (6991) 62500))⟩,
    ⟨39, true, ((mkRat (199973) 500000))⟩,
    ⟨139, true, ((mkRat (49803) 250000))⟩,
    ⟨239, true, ((mkRat (209717) 1000000))⟩,
    ⟨19, true, ((mkRat (1261) 4000))⟩,
    ⟨123, true, ((mkRat (358769) 1000000))⟩,
    ⟨138, true, ((mkRat (436327) 1000000))⟩,
    ⟨238, true, ((mkRat (395717) 1000000))⟩,
    ⟨234, true, ((mkRat (108883) 250000))⟩,
    ⟨347, true, ((mkRat (92549) 500000))⟩,
    ⟨137, true, ((mkRat (1607) 12500))⟩,
    ⟨248, true, ((mkRat (34453) 100000))⟩,
    ⟨349, true, ((mkRat (46293) 250000))⟩,
    ⟨134, true, ((mkRat (107531) 500000))⟩,
    ⟨189, true, ((mkRat (36109) 250000))⟩,
    ⟨489, true, ((mkRat (66139) 500000))⟩,
    ⟨168, true, ((mkRat (31847) 200000))⟩,
    ⟨139, true, ((mkRat (199869) 1000000))⟩,
    ⟨268, true, ((mkRat (11591) 50000))⟩,
    ⟨179, true, ((mkRat (120257) 1000000))⟩,
    ⟨279, true, ((mkRat (42457) 250000))⟩,
    ⟨89, true, ((mkRat (25589) 125000))⟩,
    ⟨24, false, ((mkRat (189823) 250000))⟩,
    ⟨37, true, ((mkRat (160301) 1000000))⟩,
    ⟨48, true, ((mkRat (408951) 1000000))⟩,
    ⟨49, true, ((mkRat (496979) 1000000))⟩,
    ⟨38, true, ((mkRat (348829) 500000))⟩,
    ⟨128, true, ((mkRat (96811) 200000))⟩,
    ⟨138, true, ((mkRat (87461) 200000))⟩,
    ⟨348, true, ((mkRat (8209) 20000))⟩,
    ⟨368, true, ((mkRat (54313) 125000))⟩,
    ⟨36, true, ((mkRat (20379) 100000))⟩,
    ⟨236, true, ((mkRat (172929) 1000000))⟩,
    ⟨468, true, ((mkRat (171673) 1000000))⟩,
    ⟨69, true, ((mkRat (110411) 1000000))⟩,
    ⟨149, true, ((mkRat (70707) 500000))⟩,
    ⟨189, true, ((mkRat (72399) 500000))⟩,
    ⟨169, true, ((mkRat (7003) 62500))⟩,
    ⟨39, true, ((mkRat (3203) 8000))⟩,
    ⟨139, true, ((mkRat (100099) 500000))⟩,
    ⟨239, true, ((mkRat (6561) 31250))⟩,
    ⟨19, true, ((mkRat (315459) 1000000))⟩,
    ⟨138, true, ((mkRat (109499) 250000))⟩,
    ⟨238, true, ((mkRat (24747) 62500))⟩,
    ⟨234, true, ((mkRat (217913) 500000))⟩,
    ⟨347, true, ((mkRat (185313) 1000000))⟩,
    ⟨248, true, ((mkRat (86361) 250000))⟩,
    ⟨349, true, ((mkRat (3707) 20000))⟩,
    ⟨134, true, ((mkRat (215333) 1000000))⟩,
    ⟨189, true, ((mkRat (72453) 500000))⟩,
    ⟨489, true, ((mkRat (132397) 1000000))⟩,
    ⟨168, true, ((mkRat (159477) 1000000))⟩,
    ⟨139, true, ((mkRat (20063) 100000))⟩,
    ⟨268, true, ((mkRat (232147) 1000000))⟩,
    ⟨179, true, ((mkRat (120491) 1000000))⟩,
    ⟨279, true, ((mkRat (42509) 250000))⟩,
    ⟨89, true, ((mkRat (204729) 1000000))⟩,
    ⟨24, false, ((mkRat (379499) 500000))⟩,
    ⟨37, true, ((mkRat (40129) 250000))⟩,
    ⟨48, true, ((mkRat (409551) 1000000))⟩,
    ⟨49, true, ((mkRat (497157) 1000000))⟩,
    ⟨38, true, ((mkRat (87263) 125000))⟩,
    ⟨128, true, ((mkRat (30289) 62500))⟩,
    ⟨138, true, ((mkRat (54817) 125000))⟩,
    ⟨348, true, ((mkRat (410747) 1000000))⟩,
    ⟨368, true, ((mkRat (434787) 1000000))⟩,
    ⟨36, true, ((mkRat (101923) 500000))⟩,
    ⟨236, true, ((mkRat (34599) 200000))⟩,
    ⟨468, true, ((mkRat (537) 3125))⟩,
    ⟨69, true, ((mkRat (5521) 50000))⟩,
    ⟨149, true, ((mkRat (8841) 62500))⟩,
    ⟨189, true, ((mkRat (145081) 1000000))⟩,
    ⟨169, true, ((mkRat (14017) 125000))⟩,
    ⟨39, true, ((mkRat (400593) 1000000))⟩,
    ⟨239, true, ((mkRat (210047) 1000000))⟩,
    ⟨19, true, ((mkRat (78889) 250000))⟩,
    ⟨138, true, ((mkRat (438711) 1000000))⟩,
    ⟨238, true, ((mkRat (396047) 1000000))⟩,
    ⟨234, true, ((mkRat (8719) 20000))⟩,
    ⟨347, true, ((mkRat (9271) 50000))⟩,
    ⟨248, true, ((mkRat (345879) 1000000))⟩,
    ⟨349, true, ((mkRat (92719) 500000))⟩,
    ⟨134, true, ((mkRat (26933) 125000))⟩,
    ⟨189, true, ((mkRat (36277) 250000))⟩,
    ⟨489, true, ((mkRat (132457) 1000000))⟩,
    ⟨168, true, ((mkRat (159591) 1000000))⟩,
    ⟨139, true, ((mkRat (200949) 1000000))⟩,
    ⟨268, true, ((mkRat (7259) 31250))⟩,
    ⟨179, true, ((mkRat (120591) 1000000))⟩,
    ⟨89, true, ((mkRat (204737) 1000000))⟩,
    ⟨24, false, ((mkRat (379437) 500000))⟩,
    ⟨37, true, ((mkRat (160623) 1000000))⟩,
    ⟨48, true, ((mkRat (51231) 125000))⟩,
    ⟨49, true, ((mkRat (99449) 200000))⟩,
    ⟨38, true, ((mkRat (69833) 100000))⟩,
    ⟨128, true, ((mkRat (484879) 1000000))⟩,
    ⟨138, true, ((mkRat (439057) 1000000))⟩,
    ⟨348, true, ((mkRat (82179) 200000))⟩,
    ⟨368, true, ((mkRat (434911) 1000000))⟩,
    ⟨36, true, ((mkRat (101937) 500000))⟩,
    ⟨236, true, ((mkRat (86511) 500000))⟩,
    ⟨468, true, ((mkRat (171921) 1000000))⟩,
    ⟨69, true, ((mkRat (13803) 125000))⟩,
    ⟨149, true, ((mkRat (141477) 1000000))⟩,
    ⟨189, true, ((mkRat (145203) 1000000))⟩,
    ⟨169, true, ((mkRat (56089) 500000))⟩,
    ⟨39, true, ((mkRat (200351) 500000))⟩,
    ⟨239, true, ((mkRat (210087) 1000000))⟩,
    ⟨19, true, ((mkRat (157801) 500000))⟩,
    ⟨38, true, ((mkRat (698439) 1000000))⟩,
    ⟨89, false, ((mkRat (454683) 1000000))⟩,
    ⟨123, true, ((mkRat (179511) 500000))⟩,
    ⟨138, true, ((mkRat (27447) 62500))⟩,
    ⟨238, true, ((mkRat (396087) 1000000))⟩,
    ⟨389, false, ((mkRat (144339) 500000))⟩,
    ⟨27, true, ((mkRat (32061) 250000))⟩,
    ⟨28, true, ((mkRat (319919) 1000000))⟩,
    ⟨234, true, ((mkRat (109001) 250000))⟩,
    ⟨347, true, ((mkRat (92737) 500000))⟩,
    ⟨248, true, ((mkRat (86523) 250000))⟩,
    ⟨349, true, ((mkRat (185483) 1000000))⟩,
    ⟨134, true, ((mkRat (26941) 125000))⟩,
    ⟨189, true, ((mkRat (145217) 1000000))⟩,
    ⟨489, true, ((mkRat (66243) 500000))⟩,
    ⟨789, false, ((mkRat (25323) 100000))⟩,
    ⟨168, true, ((mkRat (159647) 1000000))⟩,
    ⟨139, true, ((mkRat (50273) 250000))⟩,
    ⟨268, true, ((mkRat (232351) 1000000))⟩,
    ⟨79, true, ((mkRat (296933) 1000000))⟩,
    ⟨89, true, ((mkRat (204741) 1000000))⟩,
    ⟨24, false, ((mkRat (37941) 50000))⟩,
    ⟨37, true, ((mkRat (160677) 1000000))⟩,
    ⟨48, true, ((mkRat (102499) 250000))⟩,
    ⟨38, true, ((mkRat (698443) 1000000))⟩,
    ⟨168, false, ((mkRat (105589) 200000))⟩,
    ⟨138, true, ((mkRat (439309) 1000000))⟩,
    ⟨348, true, ((mkRat (410969) 1000000))⟩,
    ⟨478, true, ((mkRat (159243) 500000))⟩,
    ⟨134, false, ((mkRat (320489) 500000))⟩,
    ⟨124, false, ((mkRat (140999) 250000))⟩,
    ⟨368, true, ((mkRat (434967) 1000000))⟩,
    ⟨289, false, ((mkRat (252337) 1000000))⟩,
    ⟨479, false, ((mkRat (122837) 500000))⟩,
    ⟨36, true, ((mkRat (12743) 62500))⟩,
    ⟨146, false, ((mkRat (171569) 500000))⟩,
    ⟨236, true, ((mkRat (86517) 500000))⟩,
    ⟨68, false, ((mkRat (214329) 500000))⟩,
    ⟨246, false, ((mkRat (173871) 500000))⟩,
    ⟨126, false, ((mkRat (94499) 250000))⟩,
    ⟨136, false, ((mkRat (46033) 125000))⟩,
    ⟨79, false, ((mkRat (544121) 1000000))⟩,
    ⟨379, false, ((mkRat (50391) 200000))⟩,
    ⟨39, true, ((mkRat (400757) 1000000))⟩]
theorem ppmp_node_rmmmmmpmEndRecords_eq : ppmp_node_rmmmmmpmEndRecords = ppmp_node_rmmmmmpmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmmmmmpmEndArea0_checked :
    ppmp_node_rmmmmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 ppmp_node_rmmmmmpmEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndArea1_checked :
    ppmp_node_rmmmmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 ppmp_node_rmmmmmpmEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndArea2_checked :
    ppmp_node_rmmmmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 ppmp_node_rmmmmmpmEndRecords (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndArea3_checked :
    ppmp_node_rmmmmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 ppmp_node_rmmmmmpmEndRecords (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndArea4_checked :
    ppmp_node_rmmmmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 ppmp_node_rmmmmmpmEndRecords (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndArea5_checked :
    ppmp_node_rmmmmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 ppmp_node_rmmmmmpmEndRecords (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndArea6_checked :
    ppmp_node_rmmmmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 ppmp_node_rmmmmmpmEndRecords (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndArea7_checked :
    ppmp_node_rmmmmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 ppmp_node_rmmmmmpmEndRecords (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndArea8_checked :
    ppmp_node_rmmmmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 ppmp_node_rmmmmmpmEndRecords (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndArea9_checked :
    ppmp_node_rmmmmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 ppmp_node_rmmmmmpmEndRecords (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndArea10_checked :
    ppmp_node_rmmmmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 ppmp_node_rmmmmmpmEndRecords (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndArea11_checked :
    ppmp_node_rmmmmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 ppmp_node_rmmmmmpmEndRecords (132,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndArea12_checked :
    ppmp_node_rmmmmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 ppmp_node_rmmmmmpmEndRecords (144,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndArea13_checked :
    ppmp_node_rmmmmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 ppmp_node_rmmmmmpmEndRecords (156,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndArea14_checked :
    ppmp_node_rmmmmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 ppmp_node_rmmmmmpmEndRecords (168,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndArea15_checked :
    ppmp_node_rmmmmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 ppmp_node_rmmmmmpmEndRecords (180,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndArea16_checked :
    ppmp_node_rmmmmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 ppmp_node_rmmmmmpmEndRecords (192,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndArea17_checked :
    ppmp_node_rmmmmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 ppmp_node_rmmmmmpmEndRecords (204,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndArea18_checked :
    ppmp_node_rmmmmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 ppmp_node_rmmmmmpmEndRecords (216,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndArea19_checked :
    ppmp_node_rmmmmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 ppmp_node_rmmmmmpmEndRecords (228,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndArea20_checked :
    ppmp_node_rmmmmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 ppmp_node_rmmmmmpmEndRecords (240,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndArea21_checked :
    ppmp_node_rmmmmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 ppmp_node_rmmmmmpmEndRecords (252,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndArea22_checked :
    ppmp_node_rmmmmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 ppmp_node_rmmmmmpmEndRecords (264,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndArea23_checked :
    ppmp_node_rmmmmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 ppmp_node_rmmmmmpmEndRecords (276,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndArea24_checked :
    ppmp_node_rmmmmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 ppmp_node_rmmmmmpmEndRecords (288,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndArea25_checked :
    ppmp_node_rmmmmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 ppmp_node_rmmmmmpmEndRecords (300,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndArea26_checked :
    ppmp_node_rmmmmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 ppmp_node_rmmmmmpmEndRecords (312,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndArea27_checked :
    ppmp_node_rmmmmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 ppmp_node_rmmmmmpmEndRecords (324,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndArea28_checked :
    ppmp_node_rmmmmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 ppmp_node_rmmmmmpmEndRecords (336,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndArea29_checked :
    ppmp_node_rmmmmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 ppmp_node_rmmmmmpmEndRecords (348,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndArea30_checked :
    ppmp_node_rmmmmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 ppmp_node_rmmmmmpmEndRecords (360,3) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmpmEndArea_checked :
    ppmp_node_rmmmmmpmEnd.area.check .ppmp ppmp_node_rmmmmmpmEndInput ppmp_node_rmmmmmpmEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmmmmmpmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 3)] ppmp_node_rmmmmmpmEndRecords_eq (by decide +kernel) ppmp_node_rmmmmmpmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmmpmEndArea0_checked, ppmp_node_rmmmmmpmEndArea1_checked, ppmp_node_rmmmmmpmEndArea2_checked, ppmp_node_rmmmmmpmEndArea3_checked, ppmp_node_rmmmmmpmEndArea4_checked, ppmp_node_rmmmmmpmEndArea5_checked, ppmp_node_rmmmmmpmEndArea6_checked, ppmp_node_rmmmmmpmEndArea7_checked, ppmp_node_rmmmmmpmEndArea8_checked, ppmp_node_rmmmmmpmEndArea9_checked, ppmp_node_rmmmmmpmEndArea10_checked, ppmp_node_rmmmmmpmEndArea11_checked, ppmp_node_rmmmmmpmEndArea12_checked, ppmp_node_rmmmmmpmEndArea13_checked, ppmp_node_rmmmmmpmEndArea14_checked, ppmp_node_rmmmmmpmEndArea15_checked, ppmp_node_rmmmmmpmEndArea16_checked, ppmp_node_rmmmmmpmEndArea17_checked, ppmp_node_rmmmmmpmEndArea18_checked, ppmp_node_rmmmmmpmEndArea19_checked, ppmp_node_rmmmmmpmEndArea20_checked, ppmp_node_rmmmmmpmEndArea21_checked, ppmp_node_rmmmmmpmEndArea22_checked, ppmp_node_rmmmmmpmEndArea23_checked, ppmp_node_rmmmmmpmEndArea24_checked, ppmp_node_rmmmmmpmEndArea25_checked, ppmp_node_rmmmmmpmEndArea26_checked, ppmp_node_rmmmmmpmEndArea27_checked, ppmp_node_rmmmmmpmEndArea28_checked, ppmp_node_rmmmmmpmEndArea29_checked, ppmp_node_rmmmmmpmEndArea30_checked]

theorem ppmp_node_rmmmmmpmEnd_checked : ppmp_node_rmmmmmpmEnd.check .ppmp ppmp_node_rmmmmmpmEndInput (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))) = true := by
  apply WeightedLeaf.check_of_parts ppmp_node_rmmmmmpmEndSigns_checked ppmp_node_rmmmmmpmEndArea_checked
  rw [← ppmp_node_rmmmmmpmEndRecords_eq]
  decide +kernel

def ppmp_node_rmmmmmpm : Branch :=
  .weighted ppmp_node_rmmmmmpmEnd

theorem ppmp_node_rmmmmmpm_checked : ppmp_node_rmmmmmpm.check .ppmp [((mkRat (412953) 1000000), (mkRat (964071) 1000000)), ((mkRat (99701) 250000), (mkRat (439597) 500000)), ((mkRat (52889) 500000), (mkRat (233197) 1000000)), ((mkRat (24111) 250000), (mkRat (225193) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (113077) 1000000), (mkRat (510573) 1000000)), ((mkRat (208269) 1000000), (mkRat (394213) 500000)), ((mkRat (195631) 250000), 1), ((mkRat (57479) 200000), (mkRat (612519) 1000000)), ((mkRat (97593) 200000), (mkRat (816479) 1000000)), ((mkRat (170351) 250000), 1), ((mkRat (382133) 1000000), (mkRat (32659) 40000)), ((mkRat (220497) 500000), (mkRat (217711) 250000))] (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))) = true := by
  change ppmp_node_rmmmmmpmEnd.check .ppmp ppmp_node_rmmmmmpmEndInput (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))) = true
  rw [ppmp_node_rmmmmmpmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
