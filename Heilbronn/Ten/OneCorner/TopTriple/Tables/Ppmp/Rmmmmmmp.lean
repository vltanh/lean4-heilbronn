module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmmmmmp of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmmmmmmpEnd : AreaLeaf :=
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
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .plucker ⟨6, 0, 1, 2, 9⟩ ((2, 6, 9), false)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (412953) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (99701) 250000))),
    (.floor (0, 2, 9) true, ((mkRat (21983771397) 125000000000))),
    (.floor (0, 3, 4) true, ((mkRat (947485667979) 1000000000000))),
    (.floor (0, 3, 8) true, ((mkRat (491003546637) 1000000000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (644589008833) 1000000000000))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (2682687311) 25000000000))),
    (.cost (1, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (1, 3, 4) true, ((mkRat (13302176507) 125000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (2, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (964071) 1000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (102512701609) 500000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (439597) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (123724793321) 125000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (94838403823) 100000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (48614123831) 50000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (46922604539) 62500000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (96742971833) 125000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (84074440663) 125000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (170659130521) 200000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (33513957473) 40000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (16792636123) 25000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (19659931121) 25000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (144007) 200000))),
    (.cap (3, 4, 8) false .box, ((mkRat (64387113777) 100000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (20524021647) 40000000000)))], #[⟨.relation (.fan (0, 2, 8) 9), [30, 4, 12], ⟨areaIndex (0, 2, 8), true, ((mkRat (36187) 100000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [56, 25, 37], ⟨areaIndex (2, 6, 8), false, ((mkRat (106807) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [56, 25, 28], ⟨areaIndex (4, 6, 8), false, ((mkRat (69607) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [5, 11, 6, 7, 49], ⟨areaIndex (0, 3, 6), true, ((mkRat (178191) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 8⟩), [25, 14, 28, 13, 56], ⟨areaIndex (1, 2, 6), true, ((mkRat (8201) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 4, 7, 8⟩), [23, 29, 24, 26, 55], ⟨areaIndex (2, 3, 8), true, ((mkRat (115067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [15, 62, 16, 5, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (111069) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [24, 5, 31, 2, 54], ⟨areaIndex (0, 3, 7), true, ((mkRat (72029) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [32, 66, 34, 5, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (135291) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [26, 1, 18, 3, 49], ⟨areaIndex (1, 2, 4), true, ((mkRat (13537) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [32, 1, 18, 5, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (151929) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [38, 1, 18, 8, 49], ⟨areaIndex (1, 4, 7), true, ((mkRat (14301) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [25, 5, 65, 3, 54], ⟨areaIndex (0, 4, 6), true, ((mkRat (98563) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [67, 9, 38, 5, 48], ⟨areaIndex (3, 4, 8), true, ((mkRat (155353) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [67, 10, 39, 5, 48], ⟨areaIndex (3, 4, 9), true, ((mkRat (2589) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 3, 6, 8⟩), [26, 65, 25, 72, 54], ⟨areaIndex (4, 6, 8), true, ((mkRat (157773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 3, 6, 8⟩), [54, 61, 25, 72, 26], ⟨areaIndex (3, 4, 6), false, ((mkRat (295219) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 3, 4, 8⟩), [25, 33, 28, 65, 61], ⟨areaIndex (2, 3, 6), true, ((mkRat (16359) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 3, 4⟩), [64, 18, 72, 14, 56], ⟨areaIndex (1, 3, 8), true, ((mkRat (314333) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 3, 7⟩), [64, 22, 34, 14, 53], ⟨areaIndex (2, 7, 8), true, ((mkRat (115349) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 6⟩), [61, 52, 28, 18, 26], ⟨areaIndex (1, 6, 8), false, ((mkRat (390533) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 7⟩), [78, 18, 38, 14, 56], ⟨areaIndex (1, 7, 8), true, ((mkRat (28381) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 4, 7⟩), [64, 38, 26, 34, 57], ⟨areaIndex (2, 7, 8), true, ((mkRat (1501) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 4, 6, 9⟩), [26, 41, 30, 74, 60], ⟨areaIndex (4, 8, 9), true, ((mkRat (37083) 250000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 8), [25, 6, 28, 5, 61, 44, 56], ⟨areaIndex (0, 3, 6), true, ((mkRat (6629) 20000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [69, 11, 17, 6, 16, 9, 75], ⟨areaIndex (0, 1, 8), true, ((mkRat (290427) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 2 4 6 8), [25, 77, 28, 69, 26, 16, 51], ⟨areaIndex (4, 6, 8), true, ((mkRat (50611) 250000))⟩⟩,
    ⟨.relation (.six 1 3 2 4 6 8), [25, 77, 28, 69, 26, 16, 61], ⟨areaIndex (1, 2, 3), true, ((mkRat (195617) 500000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [5, 80, 67, 84, 66, 18, 48], ⟨areaIndex (1, 3, 8), true, ((mkRat (330763) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [0, 25, 16, 3, 83, 68, 54], ⟨areaIndex (0, 1, 6), true, ((mkRat (44797) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 8 9), [11, 27, 41, 3, 12, 25, 56], ⟨areaIndex (0, 6, 9), true, ((mkRat (99557) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 1 3 6 8), [16, 26, 33, 68, 87, 25, 54], ⟨areaIndex (1, 6, 8), true, ((mkRat (198109) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 1 3 6 8), [16, 26, 33, 68, 87, 25, 79], ⟨areaIndex (2, 3, 4), true, ((mkRat (170371) 500000))⟩⟩,
    ⟨.relation (.six 2 4 1 6 7 8), [20, 26, 40, 68, 80, 25, 79], ⟨areaIndex (2, 4, 7), true, ((mkRat (329561) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 4 6), [69, 28, 17, 64, 16, 26, 52], ⟨areaIndex (3, 4, 6), true, ((mkRat (27571) 200000))⟩⟩,
    ⟨.relation (.six 2 8 1 4 6 7), [17, 81, 20, 26, 70, 28, 52], ⟨areaIndex (4, 6, 7), true, ((mkRat (25881) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [59, 73, 30, 5, 12, 91, 57], ⟨areaIndex (0, 2, 9), true, ((mkRat (258823) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 2 6 8 9), [28, 39, 41, 92, 30, 94, 58], ⟨areaIndex (2, 6, 9), true, ((mkRat (133757) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [5, 40, 67, 11, 66, 85, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (15741) 50000))⟩⟩,
    ⟨.relation (.six 6 9 1 2 4 8), [68, 41, 26, 21, 18, 96, 52], ⟨areaIndex (4, 6, 9), true, ((mkRat (10497) 100000))⟩⟩,
    ⟨.relation (.six 7 9 3 4 6 8), [93, 42, 85, 35, 97, 39, 57], ⟨areaIndex (6, 7, 9), true, ((mkRat (2957) 31250))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [91, 44, 46], ⟨areaIndex (0, 2, 4), false, ((mkRat (427041) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [73, 5, 50], ⟨areaIndex (0, 3, 9), true, ((mkRat (302991) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [98, 71, 89], ⟨areaIndex (0, 4, 9), true, ((mkRat (401653) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [76, 25, 93], ⟨areaIndex (2, 3, 4), true, ((mkRat (78889) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [56, 25, 85], ⟨areaIndex (2, 6, 8), false, ((mkRat (424591) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [25, 96, 98], ⟨areaIndex (2, 4, 9), true, ((mkRat (331727) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [56, 30, 82], ⟨areaIndex (2, 4, 9), false, ((mkRat (478703) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 8, 9)), [30, 96, 41], ⟨areaIndex (2, 6, 8), true, ((mkRat (319757) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 8, 9)), [104, 96, 41], ⟨areaIndex (2, 8, 9), false, ((mkRat (98917) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [73, 36, 82], ⟨areaIndex (3, 4, 8), true, ((mkRat (185391) 500000))⟩⟩,
    ⟨.relation (.affine (6, 7, 8, 9)), [42, 99, 41], ⟨areaIndex (6, 7, 8), true, ((mkRat (17539) 62500))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 9, 4) true)) ⟨areaIndex (2, 3, 4), areaIndex (2, 4, 9), areaIndex (2, 3, 9), (mkRat (1023) 1000)⟩, [103, 106], ⟨areaIndex (2, 3, 9), true, ((mkRat (52467) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (8, 7, 3, 2, 6) false)) ⟨areaIndex (6, 7, 8), areaIndex (2, 6, 8), areaIndex (2, 7, 8), (mkRat (1023) 1000)⟩, [110, 104], ⟨areaIndex (2, 7, 8), true, ((mkRat (20519) 125000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 8, 9) true)) ⟨areaIndex (2, 3, 9), areaIndex (2, 8, 9), areaIndex (2, 3, 8), (mkRat (1023) 1000)⟩, [111, 108], ⟨areaIndex (2, 3, 8), true, ((mkRat (84641) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [43, 16, 83, 88, 5, 69], ⟨areaIndex (3, 4, 6), true, ((mkRat (143633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [43, 16, 83, 88, 102, 19, 73], ⟨areaIndex (4, 6, 9), true, ((mkRat (129549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 0, 4, false⟩, [45, 30, 12, 95, 100, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (733323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [47, 36, 12, 101, 1, 69, 18], ⟨areaIndex (1, 4, 9), true, ((mkRat (49389) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [49, 85, 11, 71, 66, 67, 34], ⟨areaIndex (3, 6, 7), true, ((mkRat (56003) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 3, false⟩, [116, 115, 89, 71, 2, 103, 111], ⟨areaIndex (2, 3, 6), true, ((mkRat (8267) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [51, 119, 16, 63, 18, 26, 109], ⟨areaIndex (4, 6, 8), true, ((mkRat (57573) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [51, 119, 16, 63, 117, 105, 73], ⟨areaIndex (4, 6, 9), true, ((mkRat (136971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 2, 3, false⟩, [52, 107, 90, 63, 86, 113], ⟨areaIndex (2, 3, 6), true, ((mkRat (172639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 3, true⟩, [54, 114, 25, 122, 2, 46], ⟨areaIndex (0, 3, 6), false, ((mkRat (621219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 4, true⟩, [54, 114, 25, 122, 3, 5], ⟨areaIndex (0, 4, 6), true, ((mkRat (10823) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 8, false⟩, [56, 120, 107, 25, 52, 18], ⟨areaIndex (1, 6, 8), false, ((mkRat (10089) 31250))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 2, 8, true⟩, [56, 120, 107, 25, 56], ⟨areaIndex (2, 6, 8), false, ((mkRat (396743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 4, 8, false⟩, [56, 120, 107, 25, 56], ⟨areaIndex (4, 6, 8), false, ((mkRat (153639) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [56, 82, 30, 105, 24, 67, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (49231) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 0, 3, true⟩, [126, 41, 30, 96, 2, 123, 47], ⟨areaIndex (0, 3, 9), false, ((mkRat (125517) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 3, 8, false⟩, [126, 41, 30, 96, 113, 97], ⟨areaIndex (3, 8, 9), true, ((mkRat (113477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 4, 6, true⟩, [126, 41, 30, 96, 25, 127], ⟨areaIndex (4, 6, 9), false, ((mkRat (141421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 4, 8, true⟩, [126, 41, 30, 96, 26, 120], ⟨areaIndex (4, 8, 9), true, ((mkRat (108331) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 7, 8, false⟩, [126, 41, 30, 96, 112, 110], ⟨areaIndex (7, 8, 9), true, ((mkRat (104259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [57, 132, 130, 73, 16, 17, 90], ⟨areaIndex (1, 6, 9), true, ((mkRat (28533) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [58, 133, 132, 39, 114, 118, 97], ⟨areaIndex (3, 6, 9), true, ((mkRat (19399) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [121, 124, 89], ⟨areaIndex (0, 4, 9), true, ((mkRat (113247) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [56, 30, 132], ⟨areaIndex (2, 4, 9), false, ((mkRat (410373) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [137, 25, 121], ⟨areaIndex (2, 6, 9), false, ((mkRat (90201) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [24, 5, 67, 2, 54], ⟨areaIndex (0, 3, 7), true, ((mkRat (74957) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [73, 139, 128, 5, 129], ⟨areaIndex (3, 4, 7), true, ((mkRat (179573) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [140, 136, 39, 5, 48], ⟨areaIndex (3, 4, 9), true, ((mkRat (174291) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 6, 8, 9⟩), [26, 121, 25, 132, 137], ⟨areaIndex (4, 6, 8), true, ((mkRat (140369) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 6, 8, 9⟩), [57, 131, 141, 142, 132], ⟨areaIndex (3, 4, 6), false, ((mkRat (48609) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 4, 9⟩), [25, 134, 96, 17, 131], ⟨areaIndex (1, 2, 6), true, ((mkRat (81507) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 8, 9⟩), [138, 125, 144, 41, 107], ⟨areaIndex (1, 6, 9), false, ((mkRat (67367) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 9⟩), [135, 17, 121, 16, 145], ⟨areaIndex (3, 4, 6), true, ((mkRat (40333) 200000))⟩⟩]⟩, .interval 146 143⟩

def ppmp_node_rmmmmmmpEndInput : Box := [((mkRat (412953) 1000000), (mkRat (964071) 1000000)), ((mkRat (99701) 250000), (mkRat (439597) 500000)), ((mkRat (52889) 500000), (mkRat (233197) 1000000)), ((mkRat (24111) 250000), (mkRat (225193) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (113077) 1000000), (mkRat (510573) 1000000)), ((mkRat (208269) 1000000), (mkRat (394213) 500000)), ((mkRat (195631) 250000), 1), ((mkRat (57479) 200000), (mkRat (612519) 1000000)), ((mkRat (97593) 200000), (mkRat (816479) 1000000)), ((mkRat (170351) 250000), 1), ((mkRat (382133) 1000000), (mkRat (32659) 40000)), ((mkRat (220497) 500000), (mkRat (217711) 250000))]

def ppmp_node_rmmmmmmpEndFacts0 : List SFact := (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))

def ppmp_node_rmmmmmmpEndSignData1 : List SignStep := (ppmp_node_rmmmmmmpEnd.signs.drop 0).take 8
def ppmp_node_rmmmmmmpEndFacts1 : List SFact := ppmp_node_rmmmmmmpEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmmmpEndFacts0
theorem ppmp_node_rmmmmmmpEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rmmmmmmpEndInput ppmp_node_rmmmmmmpEndFacts0 ppmp_node_rmmmmmmpEndSignData1 = some ppmp_node_rmmmmmmpEndFacts1 := by
  decide +kernel

def ppmp_node_rmmmmmmpEndSignData2 : List SignStep := (ppmp_node_rmmmmmmpEnd.signs.drop 8).take 8
def ppmp_node_rmmmmmmpEndFacts2 : List SFact := ppmp_node_rmmmmmmpEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmmmpEndFacts1
theorem ppmp_node_rmmmmmmpEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rmmmmmmpEndInput ppmp_node_rmmmmmmpEndFacts1 ppmp_node_rmmmmmmpEndSignData2 = some ppmp_node_rmmmmmmpEndFacts2 := by
  decide +kernel

def ppmp_node_rmmmmmmpEndSignData3 : List SignStep := (ppmp_node_rmmmmmmpEnd.signs.drop 16).take 7
def ppmp_node_rmmmmmmpEndFacts3 : List SFact := ppmp_node_rmmmmmmpEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmmmpEndFacts2
theorem ppmp_node_rmmmmmmpEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rmmmmmmpEndInput ppmp_node_rmmmmmmpEndFacts2 ppmp_node_rmmmmmmpEndSignData3 = some ppmp_node_rmmmmmmpEndFacts3 := by
  decide +kernel

theorem ppmp_node_rmmmmmmpEndSigns_checked :
    replaySigns .ppmp ppmp_node_rmmmmmmpEndInput ppmp_node_rmmmmmmpEndFacts0 ppmp_node_rmmmmmmpEnd.signs = some ppmp_node_rmmmmmmpEndFacts3 := by
  let chunks := ppmp_node_rmmmmmmpEndSignData1 ++ (ppmp_node_rmmmmmmpEndSignData2 ++ (ppmp_node_rmmmmmmpEndSignData3))
  have hSteps : chunks = ppmp_node_rmmmmmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmmmmmmpEndInput ppmp_node_rmmmmmmpEndFacts0 steps = some ppmp_node_rmmmmmmpEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rmmmmmmpEndSigns1_checked (replaySigns_compose ppmp_node_rmmmmmmpEndSigns2_checked (ppmp_node_rmmmmmmpEndSigns3_checked)))

theorem ppmp_node_rmmmmmmpEndSeeds0_checked :
    (listSlice ppmp_node_rmmmmmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmmmpEndInput ppmp_node_rmmmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmmpEndSeeds1_checked :
    (listSlice ppmp_node_rmmmmmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmmmpEndInput ppmp_node_rmmmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmmpEndSeeds2_checked :
    (listSlice ppmp_node_rmmmmmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmmmpEndInput ppmp_node_rmmmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmmpEndSeeds3_checked :
    (listSlice ppmp_node_rmmmmmmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmmmpEndInput ppmp_node_rmmmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmmpEndSeeds4_checked :
    (listSlice ppmp_node_rmmmmmmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmmmpEndInput ppmp_node_rmmmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmmpEndSeeds5_checked :
    (listSlice ppmp_node_rmmmmmmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmmmpEndInput ppmp_node_rmmmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmmpEndSeeds6_checked :
    (listSlice ppmp_node_rmmmmmmpEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmmmpEndInput ppmp_node_rmmmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmmpEndSeeds7_checked :
    (listSlice ppmp_node_rmmmmmmpEnd.area.seeds (56,3)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmmmpEndInput ppmp_node_rmmmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmmpEndSeeds_checked : ppmp_node_rmmmmmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmmmpEndInput ppmp_node_rmmmmmmpEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmmmpEndSeeds0_checked, ppmp_node_rmmmmmmpEndSeeds1_checked, ppmp_node_rmmmmmmpEndSeeds2_checked, ppmp_node_rmmmmmmpEndSeeds3_checked, ppmp_node_rmmmmmmpEndSeeds4_checked, ppmp_node_rmmmmmmpEndSeeds5_checked, ppmp_node_rmmmmmmpEndSeeds6_checked, ppmp_node_rmmmmmmpEndSeeds7_checked]

def ppmp_node_rmmmmmmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (412953) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (99701) 250000))⟩,
    ⟨29, true, ((mkRat (21983771397) 125000000000))⟩,
    ⟨34, true, ((mkRat (947485667979) 1000000000000))⟩,
    ⟨38, true, ((mkRat (491003546637) 1000000000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (644589008833) 1000000000000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (2682687311) 25000000000))⟩,
    ⟨128, true, ((mkRat (347) 500))⟩,
    ⟨134, true, ((mkRat (13302176507) 125000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (279) 1000))⟩,
    ⟨234, true, ((mkRat (279) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨248, true, ((mkRat (347) 500))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨268, true, ((mkRat (279) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (279) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (964071) 1000000))⟩,
    ⟨23, false, ((mkRat (102512701609) 500000000000))⟩,
    ⟨28, false, ((mkRat (439597) 500000))⟩,
    ⟨34, false, ((mkRat (123724793321) 125000000000))⟩,
    ⟨38, false, ((mkRat (94838403823) 100000000000))⟩,
    ⟨47, false, ((mkRat (48614123831) 50000000000))⟩,
    ⟨48, false, ((mkRat (46922604539) 62500000000))⟩,
    ⟨49, false, ((mkRat (96742971833) 125000000000))⟩,
    ⟨123, false, ((mkRat (84074440663) 125000000000))⟩,
    ⟨128, false, ((mkRat (170659130521) 200000000000))⟩,
    ⟨138, false, ((mkRat (33513957473) 40000000000))⟩,
    ⟨234, false, ((mkRat (16792636123) 25000000000))⟩,
    ⟨247, false, ((mkRat (19659931121) 25000000000))⟩,
    ⟨248, false, ((mkRat (144007) 200000))⟩,
    ⟨348, false, ((mkRat (64387113777) 100000000000))⟩,
    ⟨478, false, ((mkRat (20524021647) 40000000000))⟩,
    ⟨28, true, ((mkRat (36187) 100000))⟩,
    ⟨268, false, ((mkRat (106807) 200000))⟩,
    ⟨468, false, ((mkRat (69607) 200000))⟩,
    ⟨36, true, ((mkRat (178191) 1000000))⟩,
    ⟨126, true, ((mkRat (8201) 62500))⟩,
    ⟨238, true, ((mkRat (115067) 1000000))⟩,
    ⟨346, true, ((mkRat (111069) 1000000))⟩,
    ⟨37, true, ((mkRat (72029) 500000))⟩,
    ⟨347, true, ((mkRat (135291) 1000000))⟩,
    ⟨124, true, ((mkRat (13537) 100000))⟩,
    ⟨134, true, ((mkRat (151929) 1000000))⟩,
    ⟨147, true, ((mkRat (14301) 125000))⟩,
    ⟨46, true, ((mkRat (98563) 500000))⟩,
    ⟨348, true, ((mkRat (155353) 500000))⟩,
    ⟨349, true, ((mkRat (2589) 20000))⟩,
    ⟨468, true, ((mkRat (157773) 1000000))⟩,
    ⟨346, false, ((mkRat (295219) 1000000))⟩,
    ⟨236, true, ((mkRat (16359) 100000))⟩,
    ⟨138, true, ((mkRat (314333) 1000000))⟩,
    ⟨278, true, ((mkRat (115349) 1000000))⟩,
    ⟨168, false, ((mkRat (390533) 1000000))⟩,
    ⟨178, true, ((mkRat (28381) 100000))⟩,
    ⟨278, true, ((mkRat (1501) 10000))⟩,
    ⟨489, true, ((mkRat (37083) 250000))⟩,
    ⟨36, true, ((mkRat (6629) 20000))⟩,
    ⟨18, true, ((mkRat (290427) 1000000))⟩,
    ⟨468, true, ((mkRat (50611) 250000))⟩,
    ⟨123, true, ((mkRat (195617) 500000))⟩,
    ⟨138, true, ((mkRat (330763) 1000000))⟩,
    ⟨16, true, ((mkRat (44797) 250000))⟩,
    ⟨69, true, ((mkRat (99557) 1000000))⟩,
    ⟨168, true, ((mkRat (198109) 1000000))⟩,
    ⟨234, true, ((mkRat (170371) 500000))⟩,
    ⟨247, true, ((mkRat (329561) 1000000))⟩,
    ⟨346, true, ((mkRat (27571) 200000))⟩,
    ⟨467, true, ((mkRat (25881) 200000))⟩,
    ⟨29, true, ((mkRat (258823) 1000000))⟩,
    ⟨269, true, ((mkRat (133757) 1000000))⟩,
    ⟨368, true, ((mkRat (15741) 50000))⟩,
    ⟨469, true, ((mkRat (10497) 100000))⟩,
    ⟨679, true, ((mkRat (2957) 31250))⟩,
    ⟨24, false, ((mkRat (427041) 500000))⟩,
    ⟨39, true, ((mkRat (302991) 1000000))⟩,
    ⟨49, true, ((mkRat (401653) 1000000))⟩,
    ⟨234, true, ((mkRat (78889) 200000))⟩,
    ⟨268, false, ((mkRat (424591) 1000000))⟩,
    ⟨249, true, ((mkRat (331727) 1000000))⟩,
    ⟨249, false, ((mkRat (478703) 1000000))⟩,
    ⟨268, true, ((mkRat (319757) 1000000))⟩,
    ⟨289, false, ((mkRat (98917) 500000))⟩,
    ⟨348, true, ((mkRat (185391) 500000))⟩,
    ⟨678, true, ((mkRat (17539) 62500))⟩,
    ⟨239, true, ((mkRat (52467) 250000))⟩,
    ⟨278, true, ((mkRat (20519) 125000))⟩,
    ⟨238, true, ((mkRat (84641) 500000))⟩,
    ⟨346, true, ((mkRat (143633) 1000000))⟩,
    ⟨469, true, ((mkRat (129549) 1000000))⟩,
    ⟨49, false, ((mkRat (733323) 1000000))⟩,
    ⟨149, true, ((mkRat (49389) 500000))⟩,
    ⟨367, true, ((mkRat (56003) 500000))⟩,
    ⟨236, true, ((mkRat (8267) 50000))⟩,
    ⟨468, true, ((mkRat (57573) 250000))⟩,
    ⟨469, true, ((mkRat (136971) 1000000))⟩,
    ⟨236, true, ((mkRat (172639) 1000000))⟩,
    ⟨36, false, ((mkRat (621219) 1000000))⟩,
    ⟨46, true, ((mkRat (10823) 50000))⟩,
    ⟨168, false, ((mkRat (10089) 31250))⟩,
    ⟨268, false, ((mkRat (396743) 1000000))⟩,
    ⟨468, false, ((mkRat (153639) 500000))⟩,
    ⟨379, true, ((mkRat (49231) 500000))⟩,
    ⟨39, false, ((mkRat (125517) 200000))⟩,
    ⟨389, true, ((mkRat (113477) 1000000))⟩,
    ⟨469, false, ((mkRat (141421) 1000000))⟩,
    ⟨489, true, ((mkRat (108331) 500000))⟩,
    ⟨789, true, ((mkRat (104259) 1000000))⟩,
    ⟨169, true, ((mkRat (28533) 250000))⟩,
    ⟨369, true, ((mkRat (19399) 125000))⟩,
    ⟨49, true, ((mkRat (113247) 250000))⟩,
    ⟨249, false, ((mkRat (410373) 1000000))⟩,
    ⟨269, false, ((mkRat (90201) 500000))⟩,
    ⟨37, true, ((mkRat (74957) 500000))⟩,
    ⟨347, true, ((mkRat (179573) 1000000))⟩,
    ⟨349, true, ((mkRat (174291) 1000000))⟩,
    ⟨468, true, ((mkRat (140369) 500000))⟩,
    ⟨346, false, ((mkRat (48609) 250000))⟩,
    ⟨126, true, ((mkRat (81507) 500000))⟩,
    ⟨169, false, ((mkRat (67367) 500000))⟩,
    ⟨346, true, ((mkRat (40333) 200000))⟩]
theorem ppmp_node_rmmmmmmpEndRecords_eq : ppmp_node_rmmmmmmpEndRecords = ppmp_node_rmmmmmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmmmmmmpEndArea0_checked :
    ppmp_node_rmmmmmmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmmmpEndInput ppmp_node_rmmmmmmpEndFacts3 ppmp_node_rmmmmmmpEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmmpEndArea1_checked :
    ppmp_node_rmmmmmmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmmmpEndInput ppmp_node_rmmmmmmpEndFacts3 ppmp_node_rmmmmmmpEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmmpEndArea2_checked :
    ppmp_node_rmmmmmmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmmmpEndInput ppmp_node_rmmmmmmpEndFacts3 ppmp_node_rmmmmmmpEndRecords (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmmpEndArea3_checked :
    ppmp_node_rmmmmmmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmmmpEndInput ppmp_node_rmmmmmmpEndFacts3 ppmp_node_rmmmmmmpEndRecords (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmmpEndArea4_checked :
    ppmp_node_rmmmmmmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmmmpEndInput ppmp_node_rmmmmmmpEndFacts3 ppmp_node_rmmmmmmpEndRecords (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmmpEndArea5_checked :
    ppmp_node_rmmmmmmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmmmpEndInput ppmp_node_rmmmmmmpEndFacts3 ppmp_node_rmmmmmmpEndRecords (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmmpEndArea6_checked :
    ppmp_node_rmmmmmmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmmmpEndInput ppmp_node_rmmmmmmpEndFacts3 ppmp_node_rmmmmmmpEndRecords (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmmpEndArea7_checked :
    ppmp_node_rmmmmmmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmmmpEndInput ppmp_node_rmmmmmmpEndFacts3 ppmp_node_rmmmmmmpEndRecords (84,4) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmmpEndArea_checked :
    ppmp_node_rmmmmmmpEnd.area.check .ppmp ppmp_node_rmmmmmmpEndInput ppmp_node_rmmmmmmpEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmmmmmmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 4)] ppmp_node_rmmmmmmpEndRecords_eq (by decide +kernel) ppmp_node_rmmmmmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmmmpEndArea0_checked, ppmp_node_rmmmmmmpEndArea1_checked, ppmp_node_rmmmmmmpEndArea2_checked, ppmp_node_rmmmmmmpEndArea3_checked, ppmp_node_rmmmmmmpEndArea4_checked, ppmp_node_rmmmmmmpEndArea5_checked, ppmp_node_rmmmmmmpEndArea6_checked, ppmp_node_rmmmmmmpEndArea7_checked]

theorem ppmp_node_rmmmmmmpEnd_checked : ppmp_node_rmmmmmmpEnd.check .ppmp ppmp_node_rmmmmmmpEndInput (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rmmmmmmpEndSigns_checked ppmp_node_rmmmmmmpEndArea_checked
  rw [← ppmp_node_rmmmmmmpEndRecords_eq]
  decide +kernel

def ppmp_node_rmmmmmmp : Branch :=
  .area ppmp_node_rmmmmmmpEnd

theorem ppmp_node_rmmmmmmp_checked : ppmp_node_rmmmmmmp.check .ppmp [((mkRat (412953) 1000000), (mkRat (964071) 1000000)), ((mkRat (99701) 250000), (mkRat (439597) 500000)), ((mkRat (52889) 500000), (mkRat (233197) 1000000)), ((mkRat (24111) 250000), (mkRat (225193) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (113077) 1000000), (mkRat (510573) 1000000)), ((mkRat (208269) 1000000), (mkRat (394213) 500000)), ((mkRat (195631) 250000), 1), ((mkRat (57479) 200000), (mkRat (612519) 1000000)), ((mkRat (97593) 200000), (mkRat (816479) 1000000)), ((mkRat (170351) 250000), 1), ((mkRat (382133) 1000000), (mkRat (32659) 40000)), ((mkRat (220497) 500000), (mkRat (217711) 250000))] (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))) = true := by
  change ppmp_node_rmmmmmmpEnd.check .ppmp ppmp_node_rmmmmmmpEndInput (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))) = true
  rw [ppmp_node_rmmmmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
