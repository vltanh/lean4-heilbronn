module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmmpmmppmmmmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmmpmmppmmmmpStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-208369127831) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-86723944219) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-15700794943) 125000000000)),
    .box (1, 5, 7) true ((mkRat (-27664445059) 250000000000)),
    .box (1, 5, 8) true ((mkRat (-46485680367) 500000000000)),
    .box (1, 7, 9) false ((mkRat (77420602637) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (809157301) 15625000000)),
    .box (2, 5, 7) false ((mkRat (10992510277) 125000000000)),
    .box (2, 6, 7) false ((mkRat (16683528797) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (10587729753) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-7211132433) 500000000000)),
    .box (4, 6, 7) true ((mkRat (24185829353) 500000000000)),
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 2, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 4, 8), [], 6, ((1, 6, 8), true)⟩ false ((mkRat (8081550741) 31250000000)),
    .capacity ⟨(1, 7, 8), [], 6, ((1, 6, 7), true)⟩ true ((mkRat (13916471921) 50000000000)),
    .plucker ⟨2, 0, 4, 6, 9⟩ ((2, 6, 9), false),
    .plucker ⟨5, 0, 4, 6, 8⟩ ((5, 6, 8), false),
    .plucker ⟨5, 0, 4, 6, 9⟩ ((5, 6, 9), false),
    .plucker ⟨6, 0, 7, 8, 9⟩ ((6, 8, 9), false)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (59863399) 250000000))),
    (.floor (0, 1, 7) false, ((mkRat (6600287) 15625000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (876606532663) 1000000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (931169030841) 1000000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (964971) 1000000))),
    (.cap (0, 1, 4) false .box, ((mkRat (386217098127) 1000000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (297501524271) 1000000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (964971) 1000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (85068948447) 100000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (3870021639) 3906250000))),
    (.cap (0, 3, 7) true .box, ((mkRat (6429316029) 7812500000))),
    (.cap (0, 3, 8) true .box, ((mkRat (5965776801) 6250000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (22840247853) 31250000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (8519063343) 15625000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (392633) 500000))),
    (.cap (1, 3, 8) true .box, ((mkRat (13014260247) 15625000000))),
    (.cap (1, 4, 5) false .box, ((mkRat (227307813219) 500000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (18504195483) 62500000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (22176304473) 31250000000)))], #[⟨.relation (.fan (0, 3, 7) 9), [47, 35, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (636953) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [50, 20, 24], ⟨areaIndex (3, 4, 6), false, ((mkRat (359221) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [9, 14, 8, 16, 56], ⟨areaIndex (0, 5, 7), true, ((mkRat (28727) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [19, 28, 21, 25, 52], ⟨areaIndex (1, 4, 7), true, ((mkRat (108641) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 5⟩), [17, 6, 18, 5, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (97177) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 7⟩), [30, 0, 21, 4, 47], ⟨areaIndex (1, 2, 3), true, ((mkRat (78427) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [31, 7, 33, 4, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (141569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [34, 10, 36, 9, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (237) 2500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 5⟩), [62, 11, 60, 7, 44], ⟨areaIndex (3, 4, 5), true, ((mkRat (129209) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [64, 12, 37, 7, 49], ⟨areaIndex (3, 4, 6), true, ((mkRat (63991) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [34, 59, 38, 21, 55], ⟨areaIndex (1, 7, 8), true, ((mkRat (105187) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [17, 8, 23, 4, 18, 7, 41], ⟨areaIndex (2, 4, 5), true, ((mkRat (138261) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [61, 58, 29, 3, 18, 9, 45], ⟨areaIndex (1, 3, 5), true, ((mkRat (143237) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [11, 20, 37, 0, 12, 68, 50], ⟨areaIndex (0, 5, 6), true, ((mkRat (119) 625))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 23, 62, 2, 7, 18, 44], ⟨areaIndex (1, 3, 5), true, ((mkRat (73251) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [21, 6, 9, 18, 3, 29, 41], ⟨areaIndex (2, 5, 7), true, ((mkRat (2181) 12500))⟩⟩,
    ⟨.relation (.six 4 6 0 1 3 5), [0, 37, 70, 12, 8, 24, 57], ⟨areaIndex (0, 1, 5), true, ((mkRat (241677) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 3 7 9), [63, 13, 16, 32, 10, 38, 47], ⟨areaIndex (4, 8, 9), true, ((mkRat (95197) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 39, 32, 16, 13, 63, 48], ⟨areaIndex (4, 7, 9), true, ((mkRat (1403) 10000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 7)), [21, 47, 0], ⟨areaIndex (0, 1, 7), true, ((mkRat (565047) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 8)), [22, 48, 0], ⟨areaIndex (0, 1, 8), true, ((mkRat (17339) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [63, 47, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (635153) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [37, 12, 69], ⟨areaIndex (0, 4, 5), true, ((mkRat (941) 2500))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [65, 20, 24], ⟨areaIndex (1, 3, 4), true, ((mkRat (156991) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 63, 74], ⟨areaIndex (3, 4, 7), true, ((mkRat (3281) 10000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 36, 73], ⟨areaIndex (3, 4, 8), true, ((mkRat (281197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [40, 18, 6, 72, 7, 79, 62], ⟨areaIndex (3, 4, 5), true, ((mkRat (1161) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 7, false⟩, [40, 18, 6, 72, 9, 21, 30], ⟨areaIndex (3, 5, 7), true, ((mkRat (213049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [44, 67, 78, 6, 10, 31, 33], ⟨areaIndex (3, 5, 9), true, ((mkRat (2393) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [46, 82, 78, 8, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (68099) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [46, 82, 78, 8, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (100479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [46, 82, 78, 8, 46], ⟨areaIndex (0, 4, 5), false, ((mkRat (332763) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [47, 63, 16, 10, 13, 81, 38], ⟨areaIndex (4, 8, 9), true, ((mkRat (135693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [77, 84, 14, 8, 9, 16], ⟨areaIndex (0, 5, 7), true, ((mkRat (115233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [87, 37, 69, 12, 5, 67], ⟨areaIndex (2, 4, 6), true, ((mkRat (116299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [87, 37, 69, 12, 7, 82], ⟨areaIndex (3, 4, 6), true, ((mkRat (154943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 7, false⟩, [87, 37, 69, 12, 9, 80, 83], ⟨areaIndex (3, 6, 7), true, ((mkRat (313171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [87, 37, 69, 12, 10, 33, 84], ⟨areaIndex (3, 6, 9), true, ((mkRat (24543) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 1, true⟩, [51, 92, 27, 20, 0, 75], ⟨areaIndex (0, 1, 6), true, ((mkRat (14911) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 2, 5, true⟩, [51, 92, 27, 20, 18, 29, 71], ⟨areaIndex (2, 5, 6), true, ((mkRat (102649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 4, 8, true⟩, [51, 92, 27, 20, 25, 81, 38], ⟨areaIndex (4, 6, 8), true, ((mkRat (14411) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 7, false⟩, [53, 37, 26, 24, 21, 80, 83], ⟨areaIndex (3, 6, 7), true, ((mkRat (83743) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 1, 0, 2, 3), true, ((mkRat (649) 1000), (mkRat (347) 500), (mkRat (38) 125)), ⟨.seed (.floor (0, 1, 7) false), ((mkRat (6600287) 15625000))⟩, ⟨.seed (.floor (0, 1, 2) false), ((mkRat (120409) 250000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 3, 7) true [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (1, 2, 7) true .box), ((mkRat (453545353) 500000000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 2, 3) true .box), ((mkRat (25462101) 50000000))⟩⟩) ⟨areaIndex (1, 3, 7), areaIndex (2, 3, 7), areaIndex (1, 2, 7), (mkRat (2712609) 1000000)⟩, [21, 54], ⟨areaIndex (1, 2, 7), true, ((mkRat (618253) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [44, 90, 12], ⟨areaIndex (0, 2, 6), false, ((mkRat (94459) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [46, 91, 12], ⟨areaIndex (0, 3, 6), false, ((mkRat (742783) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [84, 8, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (6113) 20000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [96, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (37661) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [91, 20, 24], ⟨areaIndex (1, 3, 4), true, ((mkRat (340943) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 36, 88], ⟨areaIndex (3, 4, 8), true, ((mkRat (321693) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [103, 66, 21, 25, 52], ⟨areaIndex (1, 4, 7), true, ((mkRat (60273) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [33, 0, 103, 101, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (17033) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [31, 7, 33, 4, 77], ⟨areaIndex (2, 3, 4), true, ((mkRat (141971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [34, 101, 36, 9, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (24349) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [34, 105, 38, 21, 55], ⟨areaIndex (1, 7, 8), true, ((mkRat (106747) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [37, 4, 95, 7, 90, 8, 100], ⟨areaIndex (2, 4, 5), true, ((mkRat (36837) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [61, 89, 29, 75, 18, 9, 45], ⟨areaIndex (1, 3, 5), true, ((mkRat (15889) 100000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [78, 20, 37, 0, 12, 111, 50], ⟨areaIndex (0, 5, 6), true, ((mkRat (52421) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [21, 86, 9, 18, 75, 29, 41], ⟨areaIndex (2, 5, 7), true, ((mkRat (38721) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 39, 22, 16, 76, 108, 48], ⟨areaIndex (1, 7, 9), true, ((mkRat (179463) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 39, 104, 16, 102, 108, 48], ⟨areaIndex (4, 7, 9), true, ((mkRat (147493) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [108, 47, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (632557) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [37, 12, 112], ⟨areaIndex (0, 4, 5), true, ((mkRat (98921) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 108, 115], ⟨areaIndex (3, 4, 7), true, ((mkRat (337889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 7, false⟩, [40, 18, 86, 85, 9, 21, 30], ⟨areaIndex (3, 5, 7), true, ((mkRat (54469) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 2, true⟩, [44, 110, 117, 86, 44], ⟨areaIndex (0, 2, 5), false, ((mkRat (421939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [99, 95, 112, 86, 7, 107, 91], ⟨areaIndex (3, 4, 5), true, ((mkRat (243487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [99, 95, 112, 86, 101, 31, 93], ⟨areaIndex (3, 5, 9), true, ((mkRat (125837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [46, 121, 117, 8, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (57181) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [46, 121, 117, 8, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (102289) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [46, 121, 117, 8, 46], ⟨areaIndex (0, 4, 5), false, ((mkRat (654239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, true⟩, [46, 121, 117, 8, 47, 55], ⟨areaIndex (3, 5, 7), false, ((mkRat (483639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [125, 37, 112, 12, 44, 120], ⟨areaIndex (0, 2, 6), false, ((mkRat (750609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [125, 37, 112, 12, 5, 110], ⟨areaIndex (2, 4, 6), true, ((mkRat (119597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [125, 37, 112, 12, 7, 121], ⟨areaIndex (3, 4, 6), true, ((mkRat (159221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [125, 37, 112, 12, 101, 33, 122], ⟨areaIndex (3, 6, 9), true, ((mkRat (25579) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 2, 5, true⟩, [51, 97, 27, 20, 18, 29, 113], ⟨areaIndex (2, 5, 6), true, ((mkRat (52457) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 4, 8, true⟩, [51, 97, 27, 20, 25, 104, 38], ⟨areaIndex (4, 6, 8), true, ((mkRat (30021) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [51, 108, 114, 106, 25, 104, 38], ⟨areaIndex (4, 8, 9), true, ((mkRat (29053) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 7, false⟩, [53, 37, 26, 24, 21, 118, 119], ⟨areaIndex (3, 6, 7), true, ((mkRat (169913) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [46, 129, 12], ⟨areaIndex (0, 3, 6), false, ((mkRat (147701) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [122, 8, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (311837) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [132, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (76521) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [129, 20, 24], ⟨areaIndex (1, 3, 4), true, ((mkRat (345221) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 36, 133], ⟨areaIndex (3, 4, 8), true, ((mkRat (66253) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [138, 109, 21, 25, 52], ⟨areaIndex (1, 4, 7), true, ((mkRat (121733) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [33, 0, 138, 136, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (86903) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [31, 7, 33, 4, 116], ⟨areaIndex (2, 3, 4), true, ((mkRat (142553) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [34, 136, 36, 9, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (97999) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 7⟩), [30, 111, 29, 21, 126], ⟨areaIndex (1, 2, 3), true, ((mkRat (41001) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [34, 140, 38, 21, 55], ⟨areaIndex (1, 7, 8), true, ((mkRat (106903) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [37, 4, 131, 7, 128, 8, 135], ⟨areaIndex (2, 4, 5), true, ((mkRat (30261) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [144, 117, 29, 1, 18, 7, 44], ⟨areaIndex (1, 3, 5), true, ((mkRat (20087) 125000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [117, 20, 37, 0, 12, 147, 50], ⟨areaIndex (0, 5, 6), true, ((mkRat (213281) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [21, 124, 9, 18, 75, 29, 41], ⟨areaIndex (2, 5, 7), true, ((mkRat (194907) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 37, 142, 148, 7, 131, 44], ⟨areaIndex (3, 5, 6), true, ((mkRat (135777) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 39, 22, 16, 76, 143, 48], ⟨areaIndex (1, 7, 9), true, ((mkRat (179737) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 39, 139, 16, 137, 143, 48], ⟨areaIndex (4, 7, 9), true, ((mkRat (37277) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [150, 8, 148], ⟨areaIndex (0, 3, 6), true, ((mkRat (221029) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [143, 47, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (315977) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [37, 12, 148], ⟨areaIndex (0, 4, 5), true, ((mkRat (399281) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 143, 152], ⟨areaIndex (3, 4, 7), true, ((mkRat (340107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 7, false⟩, [40, 18, 124, 123, 9, 21, 30], ⟨areaIndex (3, 5, 7), true, ((mkRat (54761) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [127, 131, 148, 124, 7, 142, 129], ⟨areaIndex (3, 4, 5), true, ((mkRat (3866) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [127, 131, 148, 124, 136, 31, 130], ⟨areaIndex (3, 5, 9), true, ((mkRat (64171) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [46, 158, 155, 8, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (11537) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [46, 158, 155, 8, 46], ⟨areaIndex (0, 4, 5), false, ((mkRat (325151) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [46, 158, 155, 8, 42, 50], ⟨areaIndex (1, 4, 5), false, ((mkRat (454331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [46, 158, 155, 8, 46], ⟨areaIndex (3, 4, 5), false, ((mkRat (99689) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, true⟩, [46, 158, 155, 8, 47, 55], ⟨areaIndex (3, 5, 7), false, ((mkRat (480651) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [46, 129, 12, 153, 43, 44], ⟨areaIndex (0, 2, 6), false, ((mkRat (373617) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [161, 37, 148, 12, 5, 146], ⟨areaIndex (2, 4, 6), true, ((mkRat (120887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [161, 37, 148, 12, 7, 158], ⟨areaIndex (3, 4, 6), true, ((mkRat (40187) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [161, 37, 148, 12, 136, 33, 159], ⟨areaIndex (3, 6, 9), true, ((mkRat (2587) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 2, 5, true⟩, [51, 134, 27, 20, 18, 29, 149], ⟨areaIndex (2, 5, 6), true, ((mkRat (26267) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 4, 8, true⟩, [51, 134, 27, 20, 25, 139, 38], ⟨areaIndex (4, 6, 8), true, ((mkRat (60609) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [51, 143, 151, 141, 25, 139, 38], ⟨areaIndex (4, 8, 9), true, ((mkRat (29507) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 7, false⟩, [162, 37, 26, 24, 21, 156, 157], ⟨areaIndex (3, 6, 7), true, ((mkRat (341047) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [46, 167, 12], ⟨areaIndex (0, 3, 6), false, ((mkRat (368489) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [159, 8, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (157171) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [170, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (153609) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [167, 20, 24], ⟨areaIndex (1, 3, 4), true, ((mkRat (86687) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 36, 171], ⟨areaIndex (3, 4, 8), true, ((mkRat (66707) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [176, 145, 21, 25, 52], ⟨areaIndex (1, 4, 7), true, ((mkRat (60997) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [33, 0, 176, 174, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (43791) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [31, 7, 33, 4, 154], ⟨areaIndex (2, 3, 4), true, ((mkRat (142689) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [34, 174, 36, 9, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (98243) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 7⟩), [30, 147, 29, 21, 164], ⟨areaIndex (1, 2, 3), true, ((mkRat (165373) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [29, 155, 146, 8, 163], ⟨areaIndex (0, 2, 5), true, ((mkRat (12841) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [34, 178, 38, 21, 55], ⟨areaIndex (1, 7, 8), true, ((mkRat (106937) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [37, 4, 169, 7, 166, 8, 173], ⟨areaIndex (2, 4, 5), true, ((mkRat (37991) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [182, 155, 29, 1, 18, 7, 44], ⟨areaIndex (1, 3, 5), true, ((mkRat (161873) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [155, 20, 37, 0, 12, 186, 50], ⟨areaIndex (0, 5, 6), true, ((mkRat (42819) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [21, 183, 9, 18, 75, 29, 41], ⟨areaIndex (2, 5, 7), true, ((mkRat (195223) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 37, 180, 187, 7, 169, 44], ⟨areaIndex (3, 5, 6), true, ((mkRat (136067) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 39, 22, 16, 76, 181, 48], ⟨areaIndex (1, 7, 9), true, ((mkRat (22481) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 39, 177, 16, 175, 181, 48], ⟨areaIndex (4, 7, 9), true, ((mkRat (37381) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [189, 8, 187], ⟨areaIndex (0, 3, 6), true, ((mkRat (221581) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [181, 47, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (63171) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [37, 12, 187], ⟨areaIndex (0, 4, 5), true, ((mkRat (80019) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 181, 191], ⟨areaIndex (3, 4, 7), true, ((mkRat (340767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 7, false⟩, [40, 18, 183, 160, 9, 21, 30], ⟨areaIndex (3, 5, 7), true, ((mkRat (219327) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [165, 169, 187, 183, 7, 180, 167], ⟨areaIndex (3, 4, 5), true, ((mkRat (248367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [165, 169, 187, 183, 174, 31, 168], ⟨areaIndex (3, 5, 9), true, ((mkRat (807) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [46, 197, 194, 8, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (57799) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [46, 197, 194, 8, 46], ⟨areaIndex (0, 4, 5), false, ((mkRat (649359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [46, 197, 194, 8, 42, 50], ⟨areaIndex (1, 4, 5), false, ((mkRat (22709) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [46, 197, 194, 8, 46], ⟨areaIndex (3, 4, 5), false, ((mkRat (497631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, true⟩, [46, 197, 194, 8, 47, 55], ⟨areaIndex (3, 5, 7), false, ((mkRat (19199) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [46, 167, 12, 192, 43, 44], ⟨areaIndex (0, 2, 6), false, ((mkRat (372873) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [200, 37, 187, 12, 5, 185], ⟨areaIndex (2, 4, 6), true, ((mkRat (121157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [200, 37, 187, 12, 7, 197], ⟨areaIndex (3, 4, 6), true, ((mkRat (40279) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [200, 37, 187, 12, 174, 33, 198], ⟨areaIndex (3, 6, 9), true, ((mkRat (129873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 2, 5, true⟩, [51, 172, 27, 20, 18, 29, 188], ⟨areaIndex (2, 5, 6), true, ((mkRat (52553) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 4, 8, true⟩, [51, 172, 27, 20, 25, 177, 38], ⟨areaIndex (4, 6, 8), true, ((mkRat (60743) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [51, 181, 190, 179, 25, 177, 38], ⟨areaIndex (4, 8, 9), true, ((mkRat (148089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 7, false⟩, [201, 37, 26, 24, 21, 195, 196], ⟨areaIndex (3, 6, 7), true, ((mkRat (341389) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [46, 206, 12], ⟨areaIndex (0, 3, 6), false, ((mkRat (73661) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [198, 8, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (3939) 12500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [209, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (153743) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [206, 20, 24], ⟨areaIndex (1, 3, 4), true, ((mkRat (86779) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 36, 210], ⟨areaIndex (3, 4, 8), true, ((mkRat (334089) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [215, 184, 21, 25, 52], ⟨areaIndex (1, 4, 7), true, ((mkRat (24411) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [33, 0, 215, 213, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (175553) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [31, 7, 33, 4, 193], ⟨areaIndex (2, 3, 4), true, ((mkRat (17843) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [34, 213, 36, 9, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (98319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 7⟩), [30, 186, 29, 21, 203], ⟨areaIndex (1, 2, 3), true, ((mkRat (82917) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [29, 194, 185, 8, 202], ⟨areaIndex (0, 2, 5), true, ((mkRat (103171) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [34, 217, 38, 21, 55], ⟨areaIndex (1, 7, 8), true, ((mkRat (21389) 200000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [37, 4, 208, 7, 205, 8, 212], ⟨areaIndex (2, 4, 5), true, ((mkRat (3803) 25000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [221, 194, 29, 1, 18, 7, 44], ⟨areaIndex (1, 3, 5), true, ((mkRat (40551) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [194, 20, 37, 0, 12, 225, 50], ⟨areaIndex (0, 5, 6), true, ((mkRat (214291) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [21, 222, 9, 18, 75, 29, 41], ⟨areaIndex (2, 5, 7), true, ((mkRat (195541) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 37, 219, 226, 7, 208, 44], ⟨areaIndex (3, 5, 6), true, ((mkRat (136143) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 39, 22, 16, 76, 220, 48], ⟨areaIndex (1, 7, 9), true, ((mkRat (179883) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 39, 216, 16, 214, 220, 48], ⟨areaIndex (4, 7, 9), true, ((mkRat (14963) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [228, 8, 226], ⟨areaIndex (0, 3, 6), true, ((mkRat (221717) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [220, 47, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (315817) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [37, 12, 226], ⟨areaIndex (0, 4, 5), true, ((mkRat (400291) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 220, 230], ⟨areaIndex (3, 4, 7), true, ((mkRat (340949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 7, false⟩, [40, 18, 222, 199, 9, 21, 30], ⟨areaIndex (3, 5, 7), true, ((mkRat (219613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [204, 208, 226, 222, 7, 219, 206], ⟨areaIndex (3, 4, 5), true, ((mkRat (62179) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [204, 208, 226, 222, 213, 31, 207], ⟨areaIndex (3, 5, 9), true, ((mkRat (64703) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [46, 236, 233, 8, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (72283) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [46, 236, 233, 8, 46], ⟨areaIndex (0, 4, 5), false, ((mkRat (64901) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [46, 236, 233, 8, 42, 50], ⟨areaIndex (1, 4, 5), false, ((mkRat (113531) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [46, 236, 233, 8, 46], ⟨areaIndex (3, 4, 5), false, ((mkRat (99487) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, true⟩, [46, 236, 233, 8, 47, 55], ⟨areaIndex (3, 5, 7), false, ((mkRat (119953) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [46, 206, 12, 231, 43, 44], ⟨areaIndex (0, 2, 6), false, ((mkRat (186347) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [239, 37, 226, 12, 5, 224], ⟨areaIndex (2, 4, 6), true, ((mkRat (30311) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [239, 37, 226, 12, 7, 236], ⟨areaIndex (3, 4, 6), true, ((mkRat (161253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [239, 37, 226, 12, 213, 33, 237], ⟨areaIndex (3, 6, 9), true, ((mkRat (26009) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 2, 5, true⟩, [51, 211, 27, 20, 18, 29, 227], ⟨areaIndex (2, 5, 6), true, ((mkRat (13143) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 4, 8, true⟩, [51, 211, 27, 20, 25, 216, 38], ⟨areaIndex (4, 6, 8), true, ((mkRat (7597) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [51, 220, 229, 218, 25, 216, 38], ⟨areaIndex (4, 8, 9), true, ((mkRat (74113) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 7, false⟩, [240, 37, 26, 24, 21, 234, 235], ⟨areaIndex (3, 6, 7), true, ((mkRat (341611) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [46, 245, 12], ⟨areaIndex (0, 3, 6), false, ((mkRat (736473) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [237, 8, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (157703) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [248, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (9611) 31250))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [245, 20, 24], ⟨areaIndex (1, 3, 4), true, ((mkRat (347253) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 36, 249], ⟨areaIndex (3, 4, 8), true, ((mkRat (167113) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [254, 223, 21, 25, 52], ⟨areaIndex (1, 4, 7), true, ((mkRat (30519) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [33, 0, 254, 252, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (175697) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [31, 7, 33, 4, 232], ⟨areaIndex (2, 3, 4), true, ((mkRat (71381) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [34, 252, 36, 9, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (98347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 7⟩), [30, 225, 29, 21, 242], ⟨areaIndex (1, 2, 3), true, ((mkRat (82977) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [29, 233, 224, 8, 241], ⟨areaIndex (0, 2, 5), true, ((mkRat (51639) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [34, 256, 38, 21, 55], ⟨areaIndex (1, 7, 8), true, ((mkRat (26737) 250000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [37, 4, 247, 7, 244, 8, 251], ⟨areaIndex (2, 4, 5), true, ((mkRat (38051) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [260, 233, 29, 1, 18, 7, 44], ⟨areaIndex (1, 3, 5), true, ((mkRat (10143) 62500))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [233, 20, 37, 0, 12, 264, 50], ⟨areaIndex (0, 5, 6), true, ((mkRat (107169) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [21, 261, 9, 18, 75, 29, 41], ⟨areaIndex (2, 5, 7), true, ((mkRat (97809) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 37, 258, 265, 7, 247, 44], ⟨areaIndex (3, 5, 6), true, ((mkRat (34047) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 39, 22, 16, 76, 259, 48], ⟨areaIndex (1, 7, 9), true, ((mkRat (35979) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 39, 255, 16, 253, 259, 48], ⟨areaIndex (4, 7, 9), true, ((mkRat (7483) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [267, 8, 265], ⟨areaIndex (0, 3, 6), true, ((mkRat (221763) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [259, 47, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (315803) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [37, 12, 265], ⟨areaIndex (0, 4, 5), true, ((mkRat (200169) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 259, 269], ⟨areaIndex (3, 4, 7), true, ((mkRat (341007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 7, false⟩, [40, 18, 261, 238, 9, 21, 30], ⟨areaIndex (3, 5, 7), true, ((mkRat (109841) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [243, 247, 265, 261, 7, 258, 245], ⟨areaIndex (3, 4, 5), true, ((mkRat (248839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [243, 247, 265, 261, 252, 31, 246], ⟨areaIndex (3, 5, 9), true, ((mkRat (25901) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [46, 275, 272, 8, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (57833) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [46, 275, 272, 8, 46], ⟨areaIndex (0, 4, 5), false, ((mkRat (648887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [46, 275, 272, 8, 42, 50], ⟨areaIndex (1, 4, 5), false, ((mkRat (56763) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [46, 275, 272, 8, 46], ⟨areaIndex (3, 4, 5), false, ((mkRat (124347) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, true⟩, [46, 275, 272, 8, 47, 55], ⟨areaIndex (3, 5, 7), false, ((mkRat (479773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [46, 245, 12, 270, 43, 44], ⟨areaIndex (0, 2, 6), false, ((mkRat (149051) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [278, 37, 265, 12, 5, 263], ⟨areaIndex (2, 4, 6), true, ((mkRat (121279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [278, 37, 265, 12, 7, 275], ⟨areaIndex (3, 4, 6), true, ((mkRat (161301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [278, 37, 265, 12, 252, 33, 276], ⟨areaIndex (3, 6, 9), true, ((mkRat (130107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 2, 5, true⟩, [51, 250, 27, 20, 18, 29, 266], ⟨areaIndex (2, 5, 6), true, ((mkRat (105153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 4, 8, true⟩, [51, 250, 27, 20, 25, 255, 38], ⟨areaIndex (4, 6, 8), true, ((mkRat (3799) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [51, 259, 268, 257, 25, 255, 38], ⟨areaIndex (4, 8, 9), true, ((mkRat (148261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 7, false⟩, [279, 37, 26, 24, 21, 273, 274], ⟨areaIndex (3, 6, 7), true, ((mkRat (341669) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [46, 284, 12], ⟨areaIndex (0, 3, 6), false, ((mkRat (29457) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [276, 8, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (63101) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [287, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (19223) 62500))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [284, 20, 24], ⟨areaIndex (1, 3, 4), true, ((mkRat (347301) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 36, 288], ⟨areaIndex (3, 4, 8), true, ((mkRat (334261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [293, 262, 21, 25, 52], ⟨areaIndex (1, 4, 7), true, ((mkRat (122083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [33, 0, 293, 291, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (175747) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [31, 7, 33, 4, 271], ⟨areaIndex (2, 3, 4), true, ((mkRat (8923) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [34, 291, 36, 9, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (24589) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 7⟩), [30, 264, 29, 21, 281], ⟨areaIndex (1, 2, 3), true, ((mkRat (5187) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [29, 272, 263, 8, 280], ⟨areaIndex (0, 2, 5), true, ((mkRat (6457) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [34, 295, 38, 21, 55], ⟨areaIndex (1, 7, 8), true, ((mkRat (106949) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [37, 4, 286, 7, 283, 8, 290], ⟨areaIndex (2, 4, 5), true, ((mkRat (152229) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [299, 272, 29, 1, 18, 7, 44], ⟨areaIndex (1, 3, 5), true, ((mkRat (40577) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [272, 20, 37, 0, 12, 303, 50], ⟨areaIndex (0, 5, 6), true, ((mkRat (4287) 20000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [21, 300, 9, 18, 75, 29, 41], ⟨areaIndex (2, 5, 7), true, ((mkRat (195643) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 37, 297, 304, 7, 286, 44], ⟨areaIndex (3, 5, 6), true, ((mkRat (681) 5000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 39, 22, 16, 76, 298, 48], ⟨areaIndex (1, 7, 9), true, ((mkRat (179899) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 39, 294, 16, 292, 298, 48], ⟨areaIndex (4, 7, 9), true, ((mkRat (37417) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [306, 8, 304], ⟨areaIndex (0, 3, 6), true, ((mkRat (8871) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [298, 47, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (631597) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [37, 12, 304], ⟨areaIndex (0, 4, 5), true, ((mkRat (8007) 20000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 298, 308], ⟨areaIndex (3, 4, 7), true, ((mkRat (10657) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 7, false⟩, [40, 18, 300, 277, 9, 21, 30], ⟨areaIndex (3, 5, 7), true, ((mkRat (27463) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [282, 286, 304, 300, 7, 297, 284], ⟨areaIndex (3, 4, 5), true, ((mkRat (248879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [282, 286, 304, 300, 291, 31, 285], ⟨areaIndex (3, 5, 9), true, ((mkRat (64769) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [46, 314, 311, 8, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (289173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [46, 314, 311, 8, 46], ⟨areaIndex (0, 4, 5), false, ((mkRat (648847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [46, 314, 311, 8, 42, 50], ⟨areaIndex (1, 4, 5), false, ((mkRat (454097) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [46, 314, 311, 8, 46], ⟨areaIndex (3, 4, 5), false, ((mkRat (15543) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, true⟩, [46, 314, 311, 8, 47, 55], ⟨areaIndex (3, 5, 7), false, ((mkRat (479763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [46, 284, 12, 309, 43, 44], ⟨areaIndex (0, 2, 6), false, ((mkRat (93151) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [317, 37, 304, 12, 5, 302], ⟨areaIndex (2, 4, 6), true, ((mkRat (12129) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [317, 37, 304, 12, 7, 314], ⟨areaIndex (3, 4, 6), true, ((mkRat (161317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [317, 37, 304, 12, 291, 33, 315], ⟨areaIndex (3, 6, 9), true, ((mkRat (8133) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 2, 5, true⟩, [51, 289, 27, 20, 18, 29, 305], ⟨areaIndex (2, 5, 6), true, ((mkRat (26289) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 4, 8, true⟩, [51, 289, 27, 20, 25, 294, 38], ⟨areaIndex (4, 6, 8), true, ((mkRat (30393) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [51, 298, 307, 296, 25, 294, 38], ⟨areaIndex (4, 8, 9), true, ((mkRat (148271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 7, false⟩, [318, 37, 26, 24, 21, 312, 313], ⟨areaIndex (3, 6, 7), true, ((mkRat (341687) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [46, 323, 12], ⟨areaIndex (0, 3, 6), false, ((mkRat (736409) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [315, 8, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (157769) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [326, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (76893) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [323, 20, 24], ⟨areaIndex (1, 3, 4), true, ((mkRat (347317) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 36, 327], ⟨areaIndex (3, 4, 8), true, ((mkRat (334271) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [33, 0, 332, 330, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (175763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [31, 7, 33, 4, 310], ⟨areaIndex (2, 3, 4), true, ((mkRat (14277) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [34, 330, 36, 9, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (2459) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 7⟩), [30, 303, 29, 21, 320], ⟨areaIndex (1, 2, 3), true, ((mkRat (165991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [29, 311, 302, 8, 319], ⟨areaIndex (0, 2, 5), true, ((mkRat (103321) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [37, 4, 325, 7, 322, 8, 329], ⟨areaIndex (2, 4, 5), true, ((mkRat (152237) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [337, 311, 29, 1, 18, 7, 44], ⟨areaIndex (1, 3, 5), true, ((mkRat (162313) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [311, 20, 37, 0, 12, 340, 50], ⟨areaIndex (0, 5, 6), true, ((mkRat (214353) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 37, 335, 341, 7, 325, 44], ⟨areaIndex (3, 5, 6), true, ((mkRat (136203) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 39, 22, 16, 76, 336, 48], ⟨areaIndex (1, 7, 9), true, ((mkRat (179901) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 39, 333, 16, 331, 336, 48], ⟨areaIndex (4, 7, 9), true, ((mkRat (14967) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [342, 8, 341], ⟨areaIndex (0, 3, 6), true, ((mkRat (110889) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [336, 47, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (631593) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [37, 12, 341], ⟨areaIndex (0, 4, 5), true, ((mkRat (400353) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 336, 344], ⟨areaIndex (3, 4, 7), true, ((mkRat (34103) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 7, false⟩, [40, 18, 338, 316, 9, 21, 30], ⟨areaIndex (3, 5, 7), true, ((mkRat (21971) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [321, 325, 341, 338, 7, 335, 323], ⟨areaIndex (3, 4, 5), true, ((mkRat (62223) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [321, 325, 341, 338, 330, 31, 324], ⟨areaIndex (3, 5, 9), true, ((mkRat (129549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [46, 350, 347, 8, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (11567) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [46, 350, 347, 8, 46], ⟨areaIndex (0, 4, 5), false, ((mkRat (324417) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [46, 350, 347, 8, 42, 50], ⟨areaIndex (1, 4, 5), false, ((mkRat (90819) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [46, 350, 347, 8, 46], ⟨areaIndex (3, 4, 5), false, ((mkRat (497373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, true⟩, [46, 350, 347, 8, 47, 55], ⟨areaIndex (3, 5, 7), false, ((mkRat (479761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [46, 323, 12, 345, 43, 44], ⟨areaIndex (0, 2, 6), false, ((mkRat (93149) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [353, 37, 341, 12, 7, 350], ⟨areaIndex (3, 4, 6), true, ((mkRat (80661) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [353, 37, 341, 12, 330, 33, 351], ⟨areaIndex (3, 6, 9), true, ((mkRat (26027) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 4, 8, true⟩, [51, 328, 27, 20, 25, 333, 38], ⟨areaIndex (4, 6, 8), true, ((mkRat (60787) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [51, 336, 343, 334, 25, 333, 38], ⟨areaIndex (4, 8, 9), true, ((mkRat (74137) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 7, false⟩, [354, 37, 26, 24, 21, 348, 349], ⟨areaIndex (3, 6, 7), true, ((mkRat (85423) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [351, 8, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (315549) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [360, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (153787) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 36, 361], ⟨areaIndex (3, 4, 8), true, ((mkRat (167137) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [31, 7, 33, 4, 346], ⟨areaIndex (2, 3, 4), true, ((mkRat (142771) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [34, 363, 36, 9, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (98361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 7⟩), [30, 340, 29, 21, 356], ⟨areaIndex (1, 2, 3), true, ((mkRat (165993) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [29, 347, 339, 8, 355], ⟨areaIndex (0, 2, 5), true, ((mkRat (25831) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [368, 347, 29, 1, 18, 7, 44], ⟨areaIndex (1, 3, 5), true, ((mkRat (81157) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [21, 369, 9, 18, 75, 29, 41], ⟨areaIndex (2, 5, 7), true, ((mkRat (195651) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 39, 22, 16, 76, 367, 48], ⟨areaIndex (1, 7, 9), true, ((mkRat (89951) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 39, 365, 16, 364, 367, 48], ⟨areaIndex (4, 7, 9), true, ((mkRat (149671) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 367, 373], ⟨areaIndex (3, 4, 7), true, ((mkRat (42629) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 7, false⟩, [40, 18, 369, 352, 9, 21, 30], ⟨areaIndex (3, 5, 7), true, ((mkRat (3433) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [357, 325, 341, 369, 7, 366, 358], ⟨areaIndex (3, 4, 5), true, ((mkRat (3889) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [357, 325, 341, 369, 363, 31, 359], ⟨areaIndex (3, 5, 9), true, ((mkRat (129553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [46, 376, 347, 8, 46], ⟨areaIndex (0, 4, 5), false, ((mkRat (64883) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [46, 358, 12, 345, 43, 44], ⟨areaIndex (0, 2, 6), false, ((mkRat (745187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [378, 37, 341, 12, 7, 376], ⟨areaIndex (3, 4, 6), true, ((mkRat (161323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 2, 5, true⟩, [51, 362, 27, 20, 18, 29, 371], ⟨areaIndex (2, 5, 6), true, ((mkRat (105157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 7, false⟩, [354, 37, 26, 24, 21, 374, 375], ⟨areaIndex (3, 6, 7), true, ((mkRat (170847) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [381, 369, 341], ⟨areaIndex (0, 2, 6), true, ((mkRat (211417) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [46, 380, 12], ⟨areaIndex (0, 3, 6), false, ((mkRat (736403) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [377, 8, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (315553) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [380, 20, 24], ⟨areaIndex (1, 3, 4), true, ((mkRat (347323) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [386, 301, 21, 25, 52], ⟨areaIndex (1, 4, 7), true, ((mkRat (122087) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 37, 366, 341, 7, 381, 44], ⟨areaIndex (3, 5, 6), true, ((mkRat (34051) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [388, 8, 341], ⟨areaIndex (0, 3, 6), true, ((mkRat (443557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [379, 381, 341, 369, 7, 366, 380], ⟨areaIndex (3, 4, 5), true, ((mkRat (124449) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 390, 347, 8, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (13659) 40000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 9 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 98 (1, 2, 7) true, [((mkRat (-618253) 1000000), []), (-1, [0, 1]), (1, [0, 8]), (1, [1, 9])]⟩,
    ⟨.endpoint 34 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 21 (1, 3, 7) true, [((mkRat (-347) 500), []), (-1, [0]), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 22 (1, 3, 8) true, [((mkRat (-347) 500), []), (-1, [0]), (1, [0, 10]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 38 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 387 (1, 4, 7) false, [((mkRat (-122087) 1000000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 25 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 18 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 375 (3, 5, 7) false, [((mkRat (-3433) 15625), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 23 (1, 4, 5) false, [((mkRat (-279) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 383 (0, 2, 6) true, [((mkRat (-211417) 500000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 382 (3, 6, 7) false, [((mkRat (-170847) 500000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 360 (4, 6, 8) true, [((mkRat (-60787) 500000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 94 (0, 1, 6) false, [((mkRat (-14911) 100000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 373 (4, 7, 9) false, [((mkRat (-149671) 1000000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 36 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 8 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 391 (0, 3, 5) true, [((mkRat (13659) 40000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 347 (0, 4, 5) false, [((mkRat (-400353) 1000000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 16 (0, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 20 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 389 (0, 3, 6) true, [((mkRat (-443557) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 384 (0, 3, 6) true, [((mkRat (736403) 1000000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 385 (0, 3, 9) true, [((mkRat (-315553) 1000000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 372 (1, 7, 9) false, [((mkRat (-89951) 500000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 370 (1, 3, 5) false, [((mkRat (-81157) 500000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 27 (1, 6, 7) true, [((mkRat (-93) 1000), []), (-1, [0, 6]), (1, [0, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (0, 2, 3, 9) [5] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.relation (.quad (1, 3, 9, 4) [6] false), [((mkRat (-449) 1000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.relation (.quad (1, 5, 9, 4) [6] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 13]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    ⟨.endpoint 33 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 37 (4, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [3, 7]), (1, [4]), (-1, [4, 7]), (1, [5, 6]), (-1, [6])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩],
    [⟨0, 2, true, ((mkRat (771) 8000))⟩,
    ⟨1, 2, false, ((mkRat (308163) 1000000))⟩,
    ⟨1, 9, true, ((mkRat (37633) 50000))⟩,
    ⟨2, 3, true, ((mkRat (771) 8000))⟩,
    ⟨3, 8, true, ((mkRat (19689) 31250))⟩,
    ⟨4, 10, false, ((mkRat (881559) 1000000))⟩,
    ⟨5, 2, false, ((mkRat (18757) 100000))⟩,
    ⟨5, 8, true, ((mkRat (211851) 250000))⟩,
    ⟨5, 9, true, ((mkRat (6323) 8000))⟩,
    ⟨6, 10, true, ((mkRat (162309) 250000))⟩,
    ⟨6, 11, true, ((mkRat (430579) 500000))⟩,
    ⟨7, 9, false, ((mkRat (881557) 1000000))⟩,
    ⟨7, 11, true, ((mkRat (904671) 1000000))⟩,
    ⟨8, 0, false, ((mkRat (93633) 100000))⟩,
    ⟨9, 0, false, ((mkRat (446629) 500000))⟩,
    ⟨10, 4, false, ((mkRat (724499) 1000000))⟩,
    ⟨10, 5, false, ((mkRat (47749) 100000))⟩,
    ⟨11, 4, false, ((mkRat (720177) 1000000))⟩,
    ⟨12, 3, true, ((mkRat (20651) 200000))⟩,
    ⟨13, 7, true, ((mkRat (438183) 1000000))⟩,
    ⟨14, 6, false, ((mkRat (282411) 500000))⟩,
    ⟨15, 7, false, ((mkRat (843797) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (10433) 62500))⟩,
    ⟨17, 13, false, ((mkRat (394167) 500000))⟩,
    ⟨18, 12, false, ((mkRat (863453) 1000000))⟩,
    ⟨19, 5, true, ((mkRat (31563) 250000))⟩,
    ⟨20, 5, false, ((mkRat (476559) 1000000))⟩,
    ⟨21, 4, true, ((mkRat (413389) 1000000))⟩,
    ⟨22, 12, true, ((mkRat (444757) 1000000))⟩,
    ⟨23, 7, true, ((mkRat (56181) 125000))⟩,
    ⟨24, 7, true, ((mkRat (114911) 250000))⟩,
    ⟨25, 7, false, ((mkRat (842347) 1000000))⟩,
    ⟨26, 13, true, ((mkRat (22401) 62500))⟩,
    ⟨27, 13, false, ((mkRat (88519) 125000))⟩,
    ⟨28, 5, false, ((mkRat (439221) 1000000))⟩,
    ⟨29, 7, false, ((mkRat (159661) 200000))⟩,
    ⟨30, 1, false, ((mkRat (446629) 500000))⟩,
    ⟨31, 3, false, ((mkRat (40019) 100000))⟩,
    ⟨32, 13, true, ((mkRat (182437) 500000))⟩,
    ⟨33, 12, true, ((mkRat (482843) 1000000))⟩,
    ⟨34, 12, true, ((mkRat (100777) 200000))⟩,
    ⟨35, 9, false, ((mkRat (88051) 100000))⟩,
    ⟨35, 11, true, ((mkRat (181973) 200000))⟩,
    ⟨0, 2, true, ((mkRat (104113) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (104113) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (110027) 125000))⟩,
    ⟨5, 2, false, ((mkRat (18651) 100000))⟩,
    ⟨5, 8, true, ((mkRat (860317) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (798113) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (657753) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (880171) 1000000))⟩,
    ⟨7, 11, true, ((mkRat (915783) 1000000))⟩,
    ⟨9, 0, false, ((mkRat (891469) 1000000))⟩,
    ⟨10, 4, false, ((mkRat (662431) 1000000))⟩,
    ⟨10, 5, false, ((mkRat (74959) 200000))⟩,
    ⟨12, 3, true, ((mkRat (134383) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (473361) 1000000))⟩,
    ⟨14, 6, false, ((mkRat (279853) 500000))⟩,
    ⟨16, 6, true, ((mkRat (167263) 1000000))⟩,
    ⟨36, 12, true, ((mkRat (520177) 1000000))⟩,
    ⟨18, 12, false, ((mkRat (53833) 62500))⟩,
    ⟨37, 6, false, ((mkRat (472337) 1000000))⟩,
    ⟨19, 5, true, ((mkRat (136039) 1000000))⟩,
    ⟨21, 4, true, ((mkRat (209317) 500000))⟩,
    ⟨23, 7, true, ((mkRat (254187) 500000))⟩,
    ⟨26, 13, true, ((mkRat (36971) 100000))⟩,
    ⟨27, 13, false, ((mkRat (705691) 1000000))⟩,
    ⟨29, 7, false, ((mkRat (39829) 50000))⟩,
    ⟨30, 1, false, ((mkRat (891469) 1000000))⟩,
    ⟨31, 3, false, ((mkRat (395009) 1000000))⟩,
    ⟨32, 13, true, ((mkRat (1519) 4000))⟩,
    ⟨38, 10, false, ((mkRat (220041) 250000))⟩,
    ⟨35, 9, false, ((mkRat (875299) 1000000))⟩,
    ⟨35, 11, true, ((mkRat (461407) 500000))⟩,
    ⟨0, 2, true, ((mkRat (52161) 500000))⟩,
    ⟨4, 10, false, ((mkRat (439687) 500000))⟩,
    ⟨5, 2, false, ((mkRat (181299) 1000000))⟩,
    ⟨5, 8, true, ((mkRat (869459) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (399161) 500000))⟩,
    ⟨6, 10, true, ((mkRat (328993) 500000))⟩,
    ⟨7, 9, false, ((mkRat (875167) 1000000))⟩,
    ⟨9, 0, false, ((mkRat (88909) 100000))⟩,
    ⟨10, 4, false, ((mkRat (130093) 200000))⟩,
    ⟨10, 5, false, ((mkRat (367251) 1000000))⟩,
    ⟨12, 3, true, ((mkRat (143303) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (16771) 100000))⟩,
    ⟨36, 12, true, ((mkRat (105727) 200000))⟩,
    ⟨18, 12, false, ((mkRat (34363) 40000))⟩,
    ⟨37, 6, false, ((mkRat (446513) 1000000))⟩,
    ⟨19, 5, true, ((mkRat (4271) 31250))⟩,
    ⟨21, 4, true, ((mkRat (209969) 500000))⟩,
    ⟨23, 7, true, ((mkRat (523701) 1000000))⟩,
    ⟨27, 13, false, ((mkRat (175457) 250000))⟩,
    ⟨29, 7, false, ((mkRat (158751) 200000))⟩,
    ⟨30, 1, false, ((mkRat (88909) 100000))⟩,
    ⟨31, 3, false, ((mkRat (98717) 250000))⟩,
    ⟨32, 13, true, ((mkRat (383649) 1000000))⟩,
    ⟨38, 10, false, ((mkRat (439677) 500000))⟩,
    ⟨35, 9, false, ((mkRat (873651) 1000000))⟩,
    ⟨35, 11, true, ((mkRat (924671) 1000000))⟩],
    [((mkRat (347) 500), (mkRat (88909) 100000)), ((mkRat (347) 500), (mkRat (88909) 100000)), ((mkRat (52161) 500000), (mkRat (181299) 1000000)), ((mkRat (143303) 1000000), (mkRat (98717) 250000)), ((mkRat (209969) 500000), (mkRat (130093) 200000)), ((mkRat (4271) 31250), (mkRat (367251) 1000000)), ((mkRat (16771) 100000), (mkRat (446513) 1000000)), ((mkRat (523701) 1000000), (mkRat (158751) 200000)), ((mkRat (869459) 1000000), 1), ((mkRat (399161) 500000), (mkRat (873651) 1000000)), ((mkRat (328993) 500000), (mkRat (439677) 500000)), ((mkRat (924671) 1000000), 1), ((mkRat (105727) 200000), (mkRat (34363) 40000)), ((mkRat (383649) 1000000), (mkRat (175457) 250000))]⟩⟩

def bittt_node_rpmmpmmppmmmmpStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-442748639613) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-9115982463) 40000000000)),
    .box (0, 4, 9) false ((mkRat (-15719098831) 62500000000)),
    .box (0, 5, 8) true ((mkRat (-4085053409) 62500000000)),
    .box (1, 2, 9) true ((mkRat (-1031077673) 50000000000)),
    .box (1, 3, 5) false ((mkRat (5681590027) 100000000000)),
    .box (1, 5, 7) true ((mkRat (-327903630827) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-38982973239) 125000000000)),
    .box (1, 5, 9) true ((mkRat (529093203) 10000000000)),
    .box (1, 6, 7) true ((mkRat (4112957869) 50000000000)),
    .box (1, 6, 8) true ((mkRat (2451706243) 50000000000)),
    .box (1, 7, 9) false ((mkRat (-4732026047) 100000000000)),
    .box (1, 8, 9) false ((mkRat (-115057180973) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-29367640359) 500000000000)),
    .box (2, 5, 8) false ((mkRat (-27029374471) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (27517689) 625000000)),
    .box (2, 6, 7) false ((mkRat (-289462370573) 1000000000000)),
    .box (2, 6, 8) false ((mkRat (-200257759207) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (38451634467) 500000000000)),
    .box (3, 4, 5) true ((mkRat (-87820324217) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-49059086173) 250000000000)),
    .box (3, 5, 9) false ((mkRat (1315048257) 50000000000)),
    .box (3, 6, 8) false ((mkRat (-10098910589) 50000000000)),
    .box (4, 5, 7) true ((mkRat (-248748688893) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (9112066383) 125000000000)),
    .box (4, 6, 7) true ((mkRat (-17493272097) 200000000000)),
    .box (5, 6, 7) false ((mkRat (-1137399609) 20000000000)),
    .box (5, 6, 8) false ((mkRat (-817092197) 40000000000)),
    .box (5, 6, 9) false ((mkRat (3038536089) 62500000000)),
    .box (6, 7, 9) false ((mkRat (76038553087) 1000000000000)),
    .box (6, 8, 9) false ((mkRat (44172210467) 1000000000000)),
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(5, 6, 9), [], 4, ((4, 6, 9), true)⟩ 8 4 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 2, true⟩,
    .capacity ⟨(2, 3, 9), [], 6, ((2, 6, 9), false)⟩ true ((mkRat (48947975427) 200000000000))],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (347) 500))),
    (.floor (0, 1, 4) false, ((mkRat (49726141) 500000000))),
    (.floor (0, 1, 5) false, ((mkRat (72859243) 250000000))),
    (.floor (0, 1, 7) false, ((mkRat (301702273) 500000000))),
    (.floor (0, 1, 8) false, ((mkRat (114160571) 250000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 7) true [5, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (232102706617) 250000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (131120544233) 250000000000))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (8486159349) 50000000000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (40617056871) 250000000000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (7904810281) 10000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (88909) 100000))),
    (.cap (0, 1, 9) false .box, ((mkRat (3055179967) 4000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (16119112791) 100000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (88909) 100000))),
    (.cap (0, 2, 7) true .box, ((mkRat (77675436759) 100000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (492525172217) 500000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (391473649101) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (232839396127) 250000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (19714984137) 31250000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (67355621563) 125000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (769329) 1000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (206133927003) 250000000000))),
    (.cap (1, 4, 5) false .box, ((mkRat (26194580169) 62500000000))),
    (.cap (1, 5, 7) true .box, ((mkRat (372967288609) 500000000000))),
    (.cap (1, 5, 8) true .box, ((mkRat (366892425561) 500000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (59339396127) 250000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (659081846313) 1000000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (223129259199) 500000000000)))], #[⟨.relation (.fan (0, 2, 7) 9), [47, 35, 16], ⟨areaIndex (0, 2, 9), false, ((mkRat (118151) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [52, 21, 25], ⟨areaIndex (3, 4, 6), false, ((mkRat (70569) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 9⟩), [3, 15, 2, 16, 44], ⟨areaIndex (0, 5, 7), true, ((mkRat (27239) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 7⟩), [5, 63, 7, 9, 49], ⟨areaIndex (0, 2, 5), true, ((mkRat (5961) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 9⟩), [7, 15, 64, 16, 61], ⟨areaIndex (0, 5, 7), true, ((mkRat (31067) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [17, 2, 19, 0, 42], ⟨areaIndex (1, 3, 5), true, ((mkRat (144223) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 5, 8⟩), [23, 24, 66, 26, 57], ⟨areaIndex (1, 3, 4), true, ((mkRat (282151) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [67, 29, 22, 26, 54], ⟨areaIndex (1, 4, 7), true, ((mkRat (1101) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [67, 9, 66, 8, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (90057) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [36, 0, 67, 11, 48], ⟨areaIndex (1, 3, 9), true, ((mkRat (36359) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [37, 11, 38, 10, 50], ⟨areaIndex (3, 7, 9), true, ((mkRat (48579) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 7⟩), [32, 66, 31, 22, 60], ⟨areaIndex (1, 2, 3), true, ((mkRat (34937) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [69, 12, 39, 8, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (163411) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [69, 12, 39, 8, 62], ⟨areaIndex (0, 4, 5), true, ((mkRat (11687) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [37, 13, 40, 10, 59], ⟨areaIndex (0, 7, 8), true, ((mkRat (85967) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [37, 68, 40, 22, 59], ⟨areaIndex (1, 7, 8), true, ((mkRat (56731) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 7⟩), [37, 26, 40, 23, 58], ⟨areaIndex (3, 4, 8), true, ((mkRat (308357) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [18, 9, 24, 5, 19, 8, 43], ⟨areaIndex (2, 4, 5), true, ((mkRat (3887) 25000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [72, 65, 31, 3, 19, 10, 47], ⟨areaIndex (1, 3, 5), true, ((mkRat (183283) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [74, 21, 39, 0, 12, 79, 52], ⟨areaIndex (0, 5, 6), true, ((mkRat (100919) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [75, 70, 41, 0, 16, 23, 53], ⟨areaIndex (0, 8, 9), true, ((mkRat (20029) 100000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [22, 64, 10, 19, 3, 31, 43], ⟨areaIndex (2, 5, 7), true, ((mkRat (105079) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 41, 23, 16, 4, 71, 50], ⟨areaIndex (1, 7, 9), true, ((mkRat (93117) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 41, 77, 16, 14, 71, 50], ⟨areaIndex (4, 7, 9), true, ((mkRat (152601) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 7)), [22, 49, 0], ⟨areaIndex (0, 1, 7), true, ((mkRat (151263) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 9)), [34, 64, 15], ⟨areaIndex (0, 2, 9), true, ((mkRat (8793) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [77, 8, 50], ⟨areaIndex (0, 4, 8), true, ((mkRat (30541) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [39, 12, 80], ⟨areaIndex (0, 4, 5), true, ((mkRat (193919) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [73, 21, 25], ⟨areaIndex (1, 3, 4), true, ((mkRat (349411) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 71, 84], ⟨areaIndex (3, 4, 7), true, ((mkRat (342759) 1000000))⟩⟩,
    ⟨.support (.relation (.supportQuad (7, 0, 2, 3) [5, 9] true 2)) ⟨areaIndex (0, 3, 7), areaIndex (0, 2, 7), areaIndex (2, 3, 7), (mkRat (897) 1000)⟩, [10, 47], ⟨areaIndex (2, 3, 7), true, ((mkRat (11629) 125000))⟩⟩,
    ⟨.relation (.quad (0, 2, 3, 9) [5] false), [45], ⟨areaIndex (0, 3, 9), true, ((mkRat (4497) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [42, 19, 64, 2, 8, 89, 30], ⟨areaIndex (3, 4, 5), true, ((mkRat (4299) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 7, false⟩, [42, 19, 64, 2, 10, 22, 91], ⟨areaIndex (3, 5, 7), true, ((mkRat (47249) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [46, 78, 88, 64, 92, 33, 36], ⟨areaIndex (3, 5, 9), true, ((mkRat (127067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 9, 0, 3, true⟩, [47, 35, 16, 86, 5, 49], ⟨areaIndex (0, 3, 9), false, ((mkRat (58433) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [48, 93, 88, 9, 5, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (102137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [48, 93, 88, 9, 48], ⟨areaIndex (0, 4, 5), false, ((mkRat (123383) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [50, 38, 81, 92, 10, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (98037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [98, 39, 80, 12, 6, 78], ⟨areaIndex (2, 4, 6), true, ((mkRat (128059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [98, 39, 80, 12, 8, 93], ⟨areaIndex (3, 4, 6), true, ((mkRat (90717) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 7, false⟩, [98, 39, 80, 12, 10, 90, 94], ⟨areaIndex (3, 6, 7), true, ((mkRat (3401) 10000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 2, 5, true⟩, [53, 102, 28, 21, 19, 31, 82], ⟨areaIndex (2, 5, 6), true, ((mkRat (53581) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 4, 8, true⟩, [53, 102, 28, 21, 26, 77, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (119033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [53, 99, 83, 70, 26, 77, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (36283) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 7, false⟩, [55, 39, 27, 25, 22, 90, 94], ⟨areaIndex (3, 6, 7), true, ((mkRat (180727) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [48, 101, 12], ⟨areaIndex (0, 3, 6), false, ((mkRat (710617) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [95, 9, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (313067) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 38, 105], ⟨areaIndex (3, 4, 8), true, ((mkRat (82783) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [33, 8, 36, 5, 96], ⟨areaIndex (2, 3, 4), true, ((mkRat (40641) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [37, 108, 38, 10, 50], ⟨areaIndex (3, 7, 9), true, ((mkRat (100559) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 7⟩), [91, 79, 31, 22, 60], ⟨areaIndex (1, 2, 3), true, ((mkRat (91419) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [37, 85, 76, 10, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (175493) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [39, 5, 103, 8, 100, 9, 107], ⟨areaIndex (2, 4, 5), true, ((mkRat (21117) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [112, 88, 31, 1, 19, 8, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (187273) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [88, 21, 39, 0, 12, 115, 52], ⟨areaIndex (0, 5, 6), true, ((mkRat (219037) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [22, 97, 10, 19, 85, 31, 43], ⟨areaIndex (2, 5, 7), true, ((mkRat (215607) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 7 8), [10, 104, 37, 12, 113, 101, 50], ⟨areaIndex (4, 6, 7), true, ((mkRat (13217) 100000))⟩⟩,
    ⟨.relation (.six 4 6 1 2 5 7), [19, 118, 117, 25, 20, 39, 56], ⟨areaIndex (2, 4, 6), true, ((mkRat (32471) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [5, 39, 110, 116, 8, 103, 46], ⟨areaIndex (3, 5, 6), true, ((mkRat (80839) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 41, 109, 16, 87, 111, 50], ⟨areaIndex (4, 7, 9), true, ((mkRat (31749) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [119, 46, 12], ⟨areaIndex (0, 2, 6), false, ((mkRat (333103) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [109, 8, 50], ⟨areaIndex (0, 4, 8), true, ((mkRat (65637) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [120, 9, 116], ⟨areaIndex (0, 3, 6), true, ((mkRat (94743) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [39, 12, 116], ⟨areaIndex (0, 4, 5), true, ((mkRat (405037) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 111, 121], ⟨areaIndex (3, 4, 7), true, ((mkRat (22019) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 7, false⟩, [42, 19, 97, 2, 10, 22, 91], ⟨areaIndex (3, 5, 7), true, ((mkRat (120693) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [46, 114, 125, 97, 108, 33, 36], ⟨areaIndex (3, 5, 9), true, ((mkRat (67407) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [122, 103, 116, 97, 8, 110, 101], ⟨areaIndex (3, 4, 5), true, ((mkRat (144323) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [48, 129, 125, 9, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (294751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [48, 129, 125, 9, 48], ⟨areaIndex (0, 4, 5), false, ((mkRat (120681) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [48, 129, 125, 9, 48], ⟨areaIndex (3, 4, 5), false, ((mkRat (243507) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [48, 101, 12, 124, 45, 46], ⟨areaIndex (0, 2, 6), false, ((mkRat (656609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [49, 111, 16, 108, 123, 109, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (37873) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [131, 39, 116, 12, 6, 114], ⟨areaIndex (2, 4, 6), true, ((mkRat (133) 1000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [131, 39, 116, 12, 8, 129], ⟨areaIndex (3, 4, 6), true, ((mkRat (187579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [131, 39, 116, 12, 108, 36, 128], ⟨areaIndex (3, 6, 9), true, ((mkRat (66681) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 2, 5, true⟩, [53, 106, 28, 21, 19, 31, 117], ⟨areaIndex (2, 5, 6), true, ((mkRat (107821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 7, false⟩, [55, 39, 27, 25, 22, 126, 127], ⟨areaIndex (3, 6, 7), true, ((mkRat (11451) 31250))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [48, 136, 12], ⟨areaIndex (0, 3, 6), false, ((mkRat (88059) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [128, 9, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (160407) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 38, 134], ⟨areaIndex (3, 4, 8), true, ((mkRat (84373) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [37, 141, 38, 10, 50], ⟨areaIndex (3, 7, 9), true, ((mkRat (101333) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 7⟩), [91, 115, 31, 22, 60], ⟨areaIndex (1, 2, 3), true, ((mkRat (18367) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [31, 125, 114, 9, 132], ⟨areaIndex (0, 2, 5), true, ((mkRat (21921) 200000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [39, 5, 138, 8, 135, 9, 140], ⟨areaIndex (2, 4, 5), true, ((mkRat (17193) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [144, 125, 31, 1, 19, 8, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (191189) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [125, 21, 39, 0, 12, 147, 52], ⟨areaIndex (0, 5, 6), true, ((mkRat (222681) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [22, 145, 10, 19, 85, 31, 43], ⟨areaIndex (2, 5, 7), true, ((mkRat (221437) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [5, 39, 110, 148, 8, 138, 46], ⟨areaIndex (3, 5, 6), true, ((mkRat (163033) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 41, 142, 16, 123, 143, 50], ⟨areaIndex (4, 7, 9), true, ((mkRat (2533) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [142, 8, 50], ⟨areaIndex (0, 4, 8), true, ((mkRat (66909) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [150, 9, 148], ⟨areaIndex (0, 3, 6), true, ((mkRat (239357) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [39, 12, 148], ⟨areaIndex (0, 4, 5), true, ((mkRat (408681) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 143, 151], ⟨areaIndex (3, 4, 7), true, ((mkRat (71289) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 7, false⟩, [42, 19, 145, 130, 10, 22, 91], ⟨areaIndex (3, 5, 7), true, ((mkRat (247063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [133, 138, 148, 145, 8, 110, 136], ⟨areaIndex (3, 4, 5), true, ((mkRat (146249) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [133, 138, 148, 145, 141, 33, 137], ⟨areaIndex (3, 5, 9), true, ((mkRat (68573) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [48, 157, 154, 9, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (148659) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [48, 157, 154, 9, 48], ⟨areaIndex (0, 4, 5), false, ((mkRat (599553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [48, 157, 154, 9, 48], ⟨areaIndex (3, 4, 5), false, ((mkRat (48337) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [48, 136, 12, 153, 45, 46], ⟨areaIndex (0, 2, 6), false, ((mkRat (651063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [49, 143, 16, 141, 152, 142, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (153303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [160, 39, 148, 12, 6, 146], ⟨areaIndex (2, 4, 6), true, ((mkRat (134319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [160, 39, 148, 12, 8, 157], ⟨areaIndex (3, 4, 6), true, ((mkRat (189381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [160, 39, 148, 12, 141, 36, 158], ⟨areaIndex (3, 6, 9), true, ((mkRat (27037) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 2, 5, true⟩, [53, 139, 28, 21, 19, 31, 149], ⟨areaIndex (2, 5, 6), true, ((mkRat (54263) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 7, false⟩, [55, 39, 27, 25, 22, 155, 156], ⟨areaIndex (3, 6, 7), true, ((mkRat (92627) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [48, 165, 12], ⟨areaIndex (0, 3, 6), false, ((mkRat (70267) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [158, 9, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (161573) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 38, 163], ⟨areaIndex (3, 4, 8), true, ((mkRat (339303) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [37, 170, 38, 10, 50], ⟨areaIndex (3, 7, 9), true, ((mkRat (50783) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 7⟩), [91, 147, 31, 22, 60], ⟨areaIndex (1, 2, 3), true, ((mkRat (92243) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [31, 154, 146, 9, 161], ⟨areaIndex (0, 2, 5), true, ((mkRat (111709) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [39, 5, 167, 8, 164, 9, 169], ⟨areaIndex (2, 4, 5), true, ((mkRat (173477) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [173, 154, 31, 1, 19, 8, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (192317) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [154, 21, 39, 0, 12, 176, 52], ⟨areaIndex (0, 5, 6), true, ((mkRat (44701) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [22, 174, 10, 19, 85, 31, 43], ⟨areaIndex (2, 5, 7), true, ((mkRat (223079) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [5, 39, 110, 177, 8, 167, 46], ⟨areaIndex (3, 5, 6), true, ((mkRat (163919) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 41, 171, 16, 152, 172, 50], ⟨areaIndex (4, 7, 9), true, ((mkRat (163069) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [171, 8, 50], ⟨areaIndex (0, 4, 8), true, ((mkRat (84089) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [179, 9, 177], ⟨areaIndex (0, 3, 6), true, ((mkRat (60053) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [39, 12, 177], ⟨areaIndex (0, 4, 5), true, ((mkRat (81901) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 172, 180], ⟨areaIndex (3, 4, 7), true, ((mkRat (71527) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 7, false⟩, [42, 19, 174, 159, 10, 22, 91], ⟨areaIndex (3, 5, 7), true, ((mkRat (248663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [162, 167, 177, 174, 8, 110, 165], ⟨areaIndex (3, 4, 5), true, ((mkRat (36853) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [162, 167, 177, 174, 170, 33, 166], ⟨areaIndex (3, 5, 9), true, ((mkRat (138601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [48, 186, 183, 9, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (297899) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [48, 186, 183, 9, 48], ⟨areaIndex (0, 4, 5), false, ((mkRat (597227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [48, 186, 183, 9, 48], ⟨areaIndex (3, 4, 5), false, ((mkRat (241273) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, true⟩, [48, 186, 183, 9, 49, 59], ⟨areaIndex (3, 5, 7), false, ((mkRat (445767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [48, 165, 12, 182, 45, 46], ⟨areaIndex (0, 2, 6), false, ((mkRat (162359) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [49, 172, 16, 170, 181, 171, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (6153) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [189, 39, 177, 12, 8, 186], ⟨areaIndex (3, 4, 6), true, ((mkRat (190481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [189, 39, 177, 12, 170, 36, 187], ⟨areaIndex (3, 6, 9), true, ((mkRat (135939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 2, 5, true⟩, [53, 168, 28, 21, 19, 31, 178], ⟨areaIndex (2, 5, 6), true, ((mkRat (27181) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 7, false⟩, [55, 39, 27, 25, 22, 184, 185], ⟨areaIndex (3, 6, 7), true, ((mkRat (185831) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [175, 174, 183], ⟨areaIndex (0, 2, 4), true, ((mkRat (694691) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [48, 194, 12], ⟨areaIndex (0, 3, 6), false, ((mkRat (70157) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [187, 9, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (324601) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 38, 193], ⟨areaIndex (3, 4, 8), true, ((mkRat (13593) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [37, 200, 38, 10, 50], ⟨areaIndex (3, 7, 9), true, ((mkRat (101711) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 7⟩), [91, 176, 31, 22, 191], ⟨areaIndex (1, 2, 3), true, ((mkRat (7397) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [175, 12, 39, 198, 189], ⟨areaIndex (2, 4, 6), true, ((mkRat (13519) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [31, 183, 175, 9, 190], ⟨areaIndex (0, 2, 5), true, ((mkRat (28089) 250000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [39, 5, 196, 8, 204, 9, 199], ⟨areaIndex (2, 4, 5), true, ((mkRat (87063) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [203, 183, 31, 1, 19, 8, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (19269) 100000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [183, 21, 39, 0, 12, 207, 52], ⟨areaIndex (0, 5, 6), true, ((mkRat (6991) 31250))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [22, 205, 10, 19, 85, 31, 43], ⟨areaIndex (2, 5, 7), true, ((mkRat (6987) 31250))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [5, 39, 110, 208, 8, 196, 46], ⟨areaIndex (3, 5, 6), true, ((mkRat (41041) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 41, 201, 16, 181, 202, 50], ⟨areaIndex (4, 7, 9), true, ((mkRat (163371) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [206, 205, 183], ⟨areaIndex (0, 2, 4), true, ((mkRat (695987) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [201, 8, 50], ⟨areaIndex (0, 4, 8), true, ((mkRat (168439) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [210, 9, 208], ⟨areaIndex (0, 3, 6), true, ((mkRat (120219) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [39, 12, 208], ⟨areaIndex (0, 4, 5), true, ((mkRat (25607) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 202, 211], ⟨areaIndex (3, 4, 7), true, ((mkRat (179041) 500000))⟩⟩,
    ⟨.relation (.contact 0), [212], ⟨areaIndex (0, 1, 3), true, ((mkRat (695987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 7, false⟩, [42, 19, 205, 188, 10, 22, 91], ⟨areaIndex (3, 5, 7), true, ((mkRat (49831) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [192, 196, 208, 205, 8, 110, 194], ⟨areaIndex (3, 4, 5), true, ((mkRat (147803) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [192, 196, 208, 205, 200, 33, 195], ⟨areaIndex (3, 5, 9), true, ((mkRat (139201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [48, 219, 215, 9, 217, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (298871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [48, 219, 215, 9, 48], ⟨areaIndex (0, 4, 5), false, ((mkRat (119289) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [48, 219, 215, 9, 48], ⟨areaIndex (3, 4, 5), false, ((mkRat (482339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, true⟩, [48, 219, 215, 9, 49, 59], ⟨areaIndex (3, 5, 7), false, ((mkRat (222801) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [48, 194, 12, 214, 45, 46], ⟨areaIndex (0, 2, 6), false, ((mkRat (162111) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [49, 202, 16, 200, 213, 201, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (77) 500))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [222, 39, 208, 12, 8, 219], ⟨areaIndex (3, 4, 6), true, ((mkRat (190853) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [222, 39, 208, 12, 200, 36, 220], ⟨areaIndex (3, 6, 9), true, ((mkRat (27263) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 2, 5, true⟩, [53, 197, 28, 21, 19, 31, 209], ⟨areaIndex (2, 5, 6), true, ((mkRat (21757) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 7, false⟩, [55, 39, 27, 25, 22, 216, 218], ⟨areaIndex (3, 6, 7), true, ((mkRat (74407) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [206, 205, 215], ⟨areaIndex (0, 2, 4), true, ((mkRat (348097) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [48, 227, 12], ⟨areaIndex (0, 3, 6), false, ((mkRat (350599) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [220, 9, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (325201) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 38, 226], ⟨areaIndex (3, 4, 8), true, ((mkRat (17) 50))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [37, 233, 38, 10, 50], ⟨areaIndex (3, 7, 9), true, ((mkRat (101771) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 7⟩), [91, 207, 31, 22, 224], ⟨areaIndex (1, 2, 3), true, ((mkRat (185071) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [206, 12, 39, 231, 222], ⟨areaIndex (2, 4, 6), true, ((mkRat (135703) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [31, 215, 206, 9, 223], ⟨areaIndex (0, 2, 5), true, ((mkRat (11257) 100000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [39, 5, 229, 8, 237, 9, 232], ⟨areaIndex (2, 4, 5), true, ((mkRat (5449) 31250))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [236, 215, 31, 1, 19, 8, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (241) 1250))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [215, 21, 39, 217, 12, 240, 52], ⟨areaIndex (0, 5, 6), true, ((mkRat (224109) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [22, 238, 10, 19, 85, 31, 43], ⟨areaIndex (2, 5, 7), true, ((mkRat (223751) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [5, 39, 110, 241, 8, 229, 46], ⟨areaIndex (3, 5, 6), true, ((mkRat (1643) 10000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 41, 234, 16, 213, 235, 50], ⟨areaIndex (4, 7, 9), true, ((mkRat (163467) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 7)), [22, 49, 217], ⟨areaIndex (0, 1, 7), true, ((mkRat (607039) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [239, 238, 215], ⟨areaIndex (0, 2, 4), true, ((mkRat (13933) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [234, 8, 50], ⟨areaIndex (0, 4, 8), true, ((mkRat (337053) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [243, 9, 241], ⟨areaIndex (0, 3, 6), true, ((mkRat (481409) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [39, 12, 241], ⟨areaIndex (0, 4, 5), true, ((mkRat (410109) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 235, 244], ⟨areaIndex (3, 4, 7), true, ((mkRat (179119) 500000))⟩⟩,
    ⟨.relation (.contact 0), [246], ⟨areaIndex (0, 1, 3), true, ((mkRat (13933) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 7, false⟩, [42, 19, 238, 221, 10, 22, 91], ⟨areaIndex (3, 5, 7), true, ((mkRat (249317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [225, 229, 241, 238, 8, 110, 227], ⟨areaIndex (3, 4, 5), true, ((mkRat (59191) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [225, 229, 241, 238, 233, 33, 228], ⟨areaIndex (3, 5, 9), true, ((mkRat (69737) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [48, 253, 249, 9, 251, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (299427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [48, 253, 249, 9, 48], ⟨areaIndex (0, 4, 5), false, ((mkRat (9314) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [48, 253, 249, 9, 48], ⟨areaIndex (3, 4, 5), false, ((mkRat (240971) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, true⟩, [48, 253, 249, 9, 49, 59], ⟨areaIndex (3, 5, 7), false, ((mkRat (445287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [48, 227, 12, 248, 45, 46], ⟨areaIndex (0, 2, 6), false, ((mkRat (162027) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [49, 235, 16, 233, 247, 234, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (77031) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [256, 39, 241, 12, 8, 253], ⟨areaIndex (3, 4, 6), true, ((mkRat (191019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [256, 39, 241, 12, 233, 36, 254], ⟨areaIndex (3, 6, 9), true, ((mkRat (136477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 2, 5, true⟩, [53, 230, 28, 21, 19, 31, 242], ⟨areaIndex (2, 5, 6), true, ((mkRat (21761) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 7, false⟩, [55, 39, 27, 25, 22, 250, 252], ⟨areaIndex (3, 6, 7), true, ((mkRat (1163) 3125))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [239, 238, 249], ⟨areaIndex (0, 2, 4), true, ((mkRat (697047) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [48, 261, 12], ⟨areaIndex (0, 3, 6), false, ((mkRat (87629) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [254, 9, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (162737) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 38, 260], ⟨areaIndex (3, 4, 8), true, ((mkRat (170031) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [37, 267, 38, 10, 50], ⟨areaIndex (3, 7, 9), true, ((mkRat (50899) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 7⟩), [91, 240, 31, 22, 258], ⟨areaIndex (1, 2, 3), true, ((mkRat (7409) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [239, 12, 39, 265, 256], ⟨areaIndex (2, 4, 6), true, ((mkRat (135953) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [31, 249, 239, 9, 257], ⟨areaIndex (0, 2, 5), true, ((mkRat (56393) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [39, 5, 263, 8, 271, 9, 266], ⟨areaIndex (2, 4, 5), true, ((mkRat (174469) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [270, 249, 31, 1, 19, 8, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (96477) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [249, 21, 39, 251, 12, 274, 52], ⟨areaIndex (0, 5, 6), true, ((mkRat (224319) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [22, 272, 10, 19, 245, 31, 43], ⟨areaIndex (2, 5, 7), true, ((mkRat (3502) 15625))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [5, 39, 110, 275, 8, 263, 46], ⟨areaIndex (3, 5, 6), true, ((mkRat (4109) 25000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 41, 268, 16, 247, 269, 50], ⟨areaIndex (4, 7, 9), true, ((mkRat (81751) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 7)), [22, 49, 251], ⟨areaIndex (0, 1, 7), true, ((mkRat (303851) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [273, 272, 249], ⟨areaIndex (0, 2, 4), true, ((mkRat (174341) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [268, 8, 50], ⟨areaIndex (0, 4, 8), true, ((mkRat (67423) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [277, 9, 275], ⟨areaIndex (0, 3, 6), true, ((mkRat (481679) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [39, 12, 275], ⟨areaIndex (0, 4, 5), true, ((mkRat (410319) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 269, 278], ⟨areaIndex (3, 4, 7), true, ((mkRat (3583) 10000))⟩⟩,
    ⟨.relation (.contact 0), [280], ⟨areaIndex (0, 1, 3), true, ((mkRat (174341) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 7, false⟩, [42, 19, 272, 255, 10, 22, 91], ⟨areaIndex (3, 5, 7), true, ((mkRat (124741) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [259, 263, 275, 272, 8, 110, 261], ⟨areaIndex (3, 4, 5), true, ((mkRat (148043) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [259, 263, 275, 272, 267, 33, 262], ⟨areaIndex (3, 5, 9), true, ((mkRat (139593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [48, 287, 283, 9, 285, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (299873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [48, 287, 283, 9, 48], ⟨areaIndex (0, 4, 5), false, ((mkRat (119193) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [48, 287, 283, 9, 48], ⟨areaIndex (3, 4, 5), false, ((mkRat (120433) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, true⟩, [48, 287, 283, 9, 49, 59], ⟨areaIndex (3, 5, 7), false, ((mkRat (1391) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [48, 261, 12, 282, 45, 46], ⟨areaIndex (0, 2, 6), false, ((mkRat (323979) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [49, 269, 16, 267, 281, 268, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (77043) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [290, 39, 275, 12, 8, 287], ⟨areaIndex (3, 4, 6), true, ((mkRat (95541) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [290, 39, 275, 12, 267, 36, 288], ⟨areaIndex (3, 6, 9), true, ((mkRat (34137) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 2, 5, true⟩, [53, 264, 28, 21, 19, 31, 276], ⟨areaIndex (2, 5, 6), true, ((mkRat (108851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 7, false⟩, [55, 39, 27, 25, 22, 284, 286], ⟨areaIndex (3, 6, 7), true, ((mkRat (74453) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [273, 272, 283], ⟨areaIndex (0, 2, 4), true, ((mkRat (348787) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [48, 295, 12], ⟨areaIndex (0, 3, 6), false, ((mkRat (700969) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [288, 9, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (325593) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 38, 294], ⟨areaIndex (3, 4, 8), true, ((mkRat (170043) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [37, 301, 38, 10, 50], ⟨areaIndex (3, 7, 9), true, ((mkRat (10181) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 7⟩), [91, 274, 31, 22, 292], ⟨areaIndex (1, 2, 3), true, ((mkRat (185327) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [273, 12, 39, 299, 290], ⟨areaIndex (2, 4, 6), true, ((mkRat (136081) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [31, 283, 273, 9, 291], ⟨areaIndex (0, 2, 5), true, ((mkRat (22579) 200000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [39, 5, 297, 8, 305, 9, 300], ⟨areaIndex (2, 4, 5), true, ((mkRat (87281) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [304, 283, 31, 1, 19, 8, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (38609) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [283, 21, 39, 285, 12, 308, 52], ⟨areaIndex (0, 5, 6), true, ((mkRat (112247) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [22, 306, 10, 19, 279, 31, 43], ⟨areaIndex (2, 5, 7), true, ((mkRat (112141) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [5, 39, 110, 309, 8, 297, 46], ⟨areaIndex (3, 5, 6), true, ((mkRat (4111) 25000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 41, 302, 16, 281, 303, 50], ⟨areaIndex (4, 7, 9), true, ((mkRat (40879) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 7)), [22, 49, 285], ⟨areaIndex (0, 1, 7), true, ((mkRat (19013) 31250))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [307, 306, 283], ⟨areaIndex (0, 2, 4), true, ((mkRat (43611) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [302, 8, 50], ⟨areaIndex (0, 4, 8), true, ((mkRat (337139) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [311, 9, 309], ⟨areaIndex (0, 3, 6), true, ((mkRat (240967) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [39, 12, 309], ⟨areaIndex (0, 4, 5), true, ((mkRat (205247) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 303, 312], ⟨areaIndex (3, 4, 7), true, ((mkRat (179163) 500000))⟩⟩,
    ⟨.relation (.contact 0), [314], ⟨areaIndex (0, 1, 3), true, ((mkRat (43611) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 7, false⟩, [42, 19, 306, 289, 10, 22, 91], ⟨areaIndex (3, 5, 7), true, ((mkRat (62391) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [293, 297, 309, 306, 8, 110, 295], ⟨areaIndex (3, 4, 5), true, ((mkRat (296187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [293, 297, 309, 306, 301, 33, 296], ⟨areaIndex (3, 5, 9), true, ((mkRat (6983) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [48, 321, 317, 9, 319, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (300169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [48, 321, 317, 9, 48], ⟨areaIndex (0, 4, 5), false, ((mkRat (74483) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [48, 321, 317, 9, 48], ⟨areaIndex (3, 4, 5), false, ((mkRat (481557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, true⟩, [48, 321, 317, 9, 49, 59], ⟨areaIndex (3, 5, 7), false, ((mkRat (444981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [48, 295, 12, 316, 45, 46], ⟨areaIndex (0, 2, 6), false, ((mkRat (647901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [49, 303, 16, 301, 315, 302, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (30819) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [324, 39, 309, 12, 8, 321], ⟨areaIndex (3, 4, 6), true, ((mkRat (19113) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [324, 39, 309, 12, 301, 36, 322], ⟨areaIndex (3, 6, 9), true, ((mkRat (17073) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 2, 5, true⟩, [53, 298, 28, 21, 19, 31, 310], ⟨areaIndex (2, 5, 6), true, ((mkRat (108869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 7, false⟩, [55, 39, 27, 25, 22, 318, 320], ⟨areaIndex (3, 6, 7), true, ((mkRat (372317) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [307, 306, 317], ⟨areaIndex (0, 2, 4), true, ((mkRat (697951) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [48, 329, 12], ⟨areaIndex (0, 3, 6), false, ((mkRat (700921) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [322, 9, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (16283) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 38, 328], ⟨areaIndex (3, 4, 8), true, ((mkRat (68019) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [37, 335, 38, 10, 50], ⟨areaIndex (3, 7, 9), true, ((mkRat (101817) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 7⟩), [91, 308, 31, 22, 326], ⟨areaIndex (1, 2, 3), true, ((mkRat (46351) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [307, 12, 39, 333, 324], ⟨areaIndex (2, 4, 6), true, ((mkRat (68089) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [31, 317, 307, 9, 325], ⟨areaIndex (0, 2, 5), true, ((mkRat (28247) 250000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [39, 5, 331, 8, 339, 9, 334], ⟨areaIndex (2, 4, 5), true, ((mkRat (174611) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [338, 317, 31, 1, 19, 8, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (193117) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [317, 21, 39, 319, 12, 342, 52], ⟨areaIndex (0, 5, 6), true, ((mkRat (7019) 31250))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [22, 340, 10, 19, 313, 31, 43], ⟨areaIndex (2, 5, 7), true, ((mkRat (224429) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 41, 336, 16, 315, 337, 50], ⟨areaIndex (4, 7, 9), true, ((mkRat (81761) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 7)), [22, 49, 319], ⟨areaIndex (0, 1, 7), true, ((mkRat (152207) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 8)), [23, 50, 319], ⟨areaIndex (0, 1, 8), true, ((mkRat (230209) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [341, 340, 317], ⟨areaIndex (0, 2, 4), true, ((mkRat (698093) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [39, 12, 343], ⟨areaIndex (0, 4, 5), true, ((mkRat (25663) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 337, 345], ⟨areaIndex (3, 4, 7), true, ((mkRat (358339) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [348], ⟨areaIndex (0, 1, 3), true, ((mkRat (698093) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 7, false⟩, [42, 19, 340, 323, 10, 22, 91], ⟨areaIndex (3, 5, 7), true, ((mkRat (49927) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [327, 331, 343, 340, 8, 110, 329], ⟨areaIndex (3, 4, 5), true, ((mkRat (296233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [327, 331, 343, 340, 335, 33, 330], ⟨areaIndex (3, 5, 9), true, ((mkRat (27939) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [48, 353, 349, 9, 48], ⟨areaIndex (0, 4, 5), false, ((mkRat (297909) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [48, 353, 349, 9, 48], ⟨areaIndex (3, 4, 5), false, ((mkRat (481443) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, true⟩, [48, 353, 349, 9, 49, 59], ⟨areaIndex (3, 5, 7), false, ((mkRat (44489) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [355, 39, 343, 12, 8, 353], ⟨areaIndex (3, 4, 6), true, ((mkRat (11947) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 1, true⟩, [53, 332, 28, 21, 351, 346], ⟨areaIndex (0, 1, 6), true, ((mkRat (78993) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 2, 5, true⟩, [53, 332, 28, 21, 19, 31, 344], ⟨areaIndex (2, 5, 6), true, ((mkRat (108887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 7, false⟩, [55, 39, 27, 25, 22, 350, 352], ⟨areaIndex (3, 6, 7), true, ((mkRat (372359) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [341, 340, 349], ⟨areaIndex (0, 2, 4), true, ((mkRat (698207) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [48, 358, 12], ⟨areaIndex (0, 3, 6), false, ((mkRat (700899) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [354, 9, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (65139) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [358, 21, 25], ⟨areaIndex (1, 3, 4), true, ((mkRat (5893) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [37, 364, 38, 10, 50], ⟨areaIndex (3, 7, 9), true, ((mkRat (5091) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 7⟩), [91, 342, 31, 22, 357], ⟨areaIndex (1, 2, 3), true, ((mkRat (185457) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [341, 12, 39, 362, 355], ⟨areaIndex (2, 4, 6), true, ((mkRat (34059) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [31, 349, 341, 9, 356], ⟨areaIndex (0, 2, 5), true, ((mkRat (56523) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [39, 5, 360, 8, 368, 9, 363], ⟨areaIndex (2, 4, 5), true, ((mkRat (21831) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [367, 349, 31, 1, 19, 8, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (38633) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [349, 21, 39, 351, 12, 371, 52], ⟨areaIndex (0, 5, 6), true, ((mkRat (22469) 100000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 7), [5, 28, 91, 359, 7, 21, 49], ⟨areaIndex (1, 2, 6), true, ((mkRat (112253) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [351, 41, 23, 16, 347, 366, 50], ⟨areaIndex (1, 7, 9), true, ((mkRat (189341) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 7)), [22, 49, 351], ⟨areaIndex (0, 1, 7), true, ((mkRat (121829) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [370, 369, 349], ⟨areaIndex (0, 2, 4), true, ((mkRat (349151) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [39, 12, 372], ⟨areaIndex (0, 4, 5), true, ((mkRat (41069) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [368, 373, 25], ⟨areaIndex (1, 2, 4), true, ((mkRat (341489) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [376], ⟨areaIndex (0, 1, 3), true, ((mkRat (349151) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 1, true⟩, [53, 361, 28, 21, 379, 375], ⟨areaIndex (0, 1, 6), true, ((mkRat (3161) 20000))⟩⟩]⟩,
   ⟨[⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 7 (0, 2, 7) true, [((mkRat (-347) 500), []), (1, [1, 9])]⟩,
    ⟨.endpoint 379 (0, 1, 3) false, [((mkRat (-349151) 500000), []), (1, [0])]⟩,
    ⟨.endpoint 37 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 22 (1, 3, 7) true, [((mkRat (-347) 500), []), (-1, [0]), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 23 (1, 3, 8) true, [((mkRat (-347) 500), []), (-1, [0]), (1, [0, 10]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 40 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 26 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 19 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 24 (1, 4, 5) false, [((mkRat (-279) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 380 (0, 1, 6) false, [((mkRat (-3161) 20000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 36 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 38 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 39 (4, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [3, 7]), (1, [4]), (-1, [4, 7]), (1, [5, 6]), (-1, [6])]⟩,
    ⟨.endpoint 9 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 377 (0, 4, 5) false, [((mkRat (-41069) 100000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 21 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 363 (0, 3, 6) true, [((mkRat (700899) 1000000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 374 (1, 7, 9) false, [((mkRat (-189341) 1000000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 370 (2, 4, 5) true, [((mkRat (-21831) 125000), []), (1, [1]), (-1, [1, 5]), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (0, 2, 3, 9) [5] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.relation (.quad (1, 3, 9, 4) [6] false), [((mkRat (-449) 1000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    ⟨.endpoint 378 (1, 2, 4) true, [((mkRat (-341489) 1000000), []), (-1, [0, 1]), (1, [0, 3]), (1, [1])]⟩,
    ⟨.endpoint 365 (1, 3, 4) true, [((mkRat (9732) 15625), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 12 (0, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 28 (1, 6, 7) true, [((mkRat (-93) 1000), []), (-1, [0, 6]), (1, [0, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.endpoint 10 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 31 (2, 3, 5) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩],
    [⟨0, 2, true, ((mkRat (104601) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (794367) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (349151) 500000))⟩,
    ⟨3, 10, false, ((mkRat (27471) 31250))⟩,
    ⟨4, 2, false, ((mkRat (179651) 1000000))⟩,
    ⟨4, 8, true, ((mkRat (873589) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (798601) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (660773) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (436801) 500000))⟩,
    ⟨7, 0, false, ((mkRat (444137) 500000))⟩,
    ⟨8, 4, false, ((mkRat (161899) 250000))⟩,
    ⟨8, 5, false, ((mkRat (364121) 1000000))⟩,
    ⟨9, 3, true, ((mkRat (14889) 100000))⟩,
    ⟨10, 6, true, ((mkRat (177929) 1000000))⟩,
    ⟨11, 12, true, ((mkRat (536177) 1000000))⟩,
    ⟨12, 12, false, ((mkRat (858449) 1000000))⟩,
    ⟨13, 6, false, ((mkRat (218959) 500000))⟩,
    ⟨14, 5, true, ((mkRat (5477) 40000))⟩,
    ⟨15, 4, true, ((mkRat (107769) 250000))⟩,
    ⟨16, 7, true, ((mkRat (531309) 1000000))⟩,
    ⟨17, 7, false, ((mkRat (194893) 250000))⟩,
    ⟨18, 13, false, ((mkRat (691067) 1000000))⟩,
    ⟨19, 4, false, ((mkRat (646771) 1000000))⟩,
    ⟨20, 0, true, ((mkRat (794367) 1000000))⟩,
    ⟨20, 1, false, ((mkRat (444137) 500000))⟩,
    ⟨21, 3, false, ((mkRat (394679) 1000000))⟩,
    ⟨22, 13, true, ((mkRat (77149) 200000))⟩,
    ⟨23, 12, true, ((mkRat (285643) 500000))⟩,
    ⟨24, 9, false, ((mkRat (174527) 200000))⟩,
    ⟨24, 11, true, ((mkRat (462983) 500000))⟩,
    ⟨0, 2, true, ((mkRat (104697) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (198823) 250000))⟩,
    ⟨25, 3, true, ((mkRat (99973) 500000))⟩,
    ⟨3, 10, false, ((mkRat (878897) 1000000))⟩,
    ⟨4, 2, false, ((mkRat (35727) 200000))⟩,
    ⟨4, 8, true, ((mkRat (111599) 125000))⟩,
    ⟨4, 9, true, ((mkRat (798697) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (177029) 250000))⟩,
    ⟨26, 3, true, ((mkRat (248697) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (213107) 250000))⟩,
    ⟨6, 10, true, ((mkRat (710687) 1000000))⟩,
    ⟨6, 11, true, ((mkRat (236857) 250000))⟩,
    ⟨7, 0, false, ((mkRat (34927) 40000))⟩,
    ⟨8, 4, false, ((mkRat (321237) 500000))⟩,
    ⟨8, 5, false, ((mkRat (34473) 100000))⟩,
    ⟨10, 6, true, ((mkRat (90503) 500000))⟩,
    ⟨11, 12, true, ((mkRat (76477) 125000))⟩,
    ⟨11, 13, true, ((mkRat (397163) 1000000))⟩,
    ⟨12, 12, false, ((mkRat (171313) 200000))⟩,
    ⟨13, 6, false, ((mkRat (53749) 125000))⟩,
    ⟨14, 5, true, ((mkRat (34533) 250000))⟩,
    ⟨15, 4, true, ((mkRat (445043) 1000000))⟩,
    ⟨27, 6, true, ((mkRat (112567) 500000))⟩,
    ⟨16, 7, true, ((mkRat (295407) 500000))⟩,
    ⟨17, 7, false, ((mkRat (777711) 1000000))⟩,
    ⟨28, 7, false, ((mkRat (155101) 200000))⟩,
    ⟨18, 13, false, ((mkRat (671141) 1000000))⟩,
    ⟨20, 0, true, ((mkRat (198823) 250000))⟩,
    ⟨20, 1, false, ((mkRat (34927) 40000))⟩,
    ⟨21, 3, false, ((mkRat (197307) 500000))⟩,
    ⟨22, 13, true, ((mkRat (50289) 125000))⟩,
    ⟨29, 10, false, ((mkRat (109453) 125000))⟩,
    ⟨24, 9, false, ((mkRat (425829) 500000))⟩,
    ⟨0, 2, true, ((mkRat (106507) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (814881) 1000000))⟩,
    ⟨30, 2, false, ((mkRat (17659) 100000))⟩,
    ⟨3, 10, false, ((mkRat (437597) 500000))⟩,
    ⟨4, 2, false, ((mkRat (78829) 500000))⟩,
    ⟨4, 8, true, ((mkRat (925737) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (800507) 1000000))⟩,
    ⟨26, 3, true, ((mkRat (250359) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (851161) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (35827) 50000))⟩,
    ⟨6, 11, true, ((mkRat (953137) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (434969) 500000))⟩,
    ⟨8, 4, false, ((mkRat (5021) 8000))⟩,
    ⟨8, 5, false, ((mkRat (320037) 1000000))⟩,
    ⟨31, 4, false, ((mkRat (300389) 500000))⟩,
    ⟨31, 5, true, ((mkRat (46851) 250000))⟩,
    ⟨9, 3, true, ((mkRat (64163) 250000))⟩,
    ⟨11, 12, true, ((mkRat (317167) 500000))⟩,
    ⟨11, 13, true, ((mkRat (404023) 1000000))⟩,
    ⟨12, 12, false, ((mkRat (854357) 1000000))⟩,
    ⟨13, 6, false, ((mkRat (383981) 1000000))⟩,
    ⟨15, 4, true, ((mkRat (458787) 1000000))⟩,
    ⟨27, 6, true, ((mkRat (244633) 1000000))⟩,
    ⟨16, 7, true, ((mkRat (623811) 1000000))⟩,
    ⟨17, 7, false, ((mkRat (761437) 1000000))⟩,
    ⟨18, 13, false, ((mkRat (668687) 1000000))⟩,
    ⟨20, 0, true, ((mkRat (814881) 1000000))⟩,
    ⟨20, 1, false, ((mkRat (434969) 500000))⟩,
    ⟨21, 3, false, ((mkRat (98347) 250000))⟩,
    ⟨22, 13, true, ((mkRat (82371) 200000))⟩,
    ⟨29, 10, false, ((mkRat (87511) 100000))⟩,
    ⟨24, 9, false, ((mkRat (849627) 1000000))⟩,
    ⟨24, 10, true, ((mkRat (722833) 1000000))⟩],
    [((mkRat (814881) 1000000), (mkRat (434969) 500000)), ((mkRat (814881) 1000000), (mkRat (434969) 500000)), ((mkRat (106507) 1000000), (mkRat (78829) 500000)), ((mkRat (64163) 250000), (mkRat (98347) 250000)), ((mkRat (458787) 1000000), (mkRat (300389) 500000)), ((mkRat (46851) 250000), (mkRat (320037) 1000000)), ((mkRat (244633) 1000000), (mkRat (383981) 1000000)), ((mkRat (623811) 1000000), (mkRat (761437) 1000000)), ((mkRat (925737) 1000000), 1), ((mkRat (800507) 1000000), (mkRat (849627) 1000000)), ((mkRat (722833) 1000000), (mkRat (87511) 100000)), ((mkRat (953137) 1000000), 1), ((mkRat (317167) 500000), (mkRat (854357) 1000000)), ((mkRat (82371) 200000), (mkRat (668687) 1000000))]⟩⟩

def bittt_node_rpmmpmmppmmmmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-281636661751) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-138579392047) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-92820139611) 250000000000)),
    .box (0, 5, 8) true ((mkRat (-157219285749) 1000000000000)),
    .box (0, 8, 9) false ((mkRat (-4858131297) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-76663721219) 500000000000)),
    .box (1, 3, 5) false ((mkRat (-17317121257) 250000000000)),
    .box (1, 3, 9) true ((mkRat (78244731) 12500000000)),
    .box (1, 5, 6) true ((mkRat (13343755473) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-14045619283) 31250000000)),
    .box (1, 5, 8) true ((mkRat (-105279907131) 250000000000)),
    .box (1, 5, 9) true ((mkRat (-17941804917) 250000000000)),
    .box (1, 6, 7) true ((mkRat (-21977872667) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-724530669) 10000000000)),
    .box (1, 7, 9) false ((mkRat (-6152833373) 50000000000)),
    .box (1, 8, 9) false ((mkRat (-96687164553) 500000000000)),
    .box (2, 4, 5) true ((mkRat (-35449065527) 1000000000000)),
    .box (2, 4, 6) true ((mkRat (-5843784927) 1000000000000)),
    .box (2, 4, 9) false ((mkRat (157337999) 4000000000)),
    .box (2, 5, 6) false ((mkRat (48940652643) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-38433161609) 200000000000)),
    .box (2, 5, 8) false ((mkRat (-34922145067) 200000000000)),
    .box (2, 5, 9) false ((mkRat (-15198835413) 500000000000)),
    .box (2, 6, 7) false ((mkRat (-103522914629) 250000000000)),
    .box (2, 6, 8) false ((mkRat (-85154495081) 250000000000)),
    .box (2, 6, 9) false ((mkRat (-20746217287) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (-3029180607) 250000000000)),
    .box (3, 4, 5) true ((mkRat (-98987482003) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-54513323409) 200000000000)),
    .box (3, 5, 9) false ((mkRat (-1052613883) 25000000000)),
    .box (3, 6, 8) false ((mkRat (-40335320501) 125000000000)),
    .box (3, 6, 9) false ((mkRat (64191270071) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-320604769817) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-5232371681) 125000000000)),
    .box (4, 6, 7) true ((mkRat (-64206666649) 500000000000)),
    .box (4, 6, 9) true ((mkRat (-15213036261) 1000000000000)),
    .box (5, 6, 7) false ((mkRat (-4444732703) 25000000000)),
    .box (5, 6, 8) false ((mkRat (-31892497051) 250000000000)),
    .box (5, 6, 9) false ((mkRat (-3009930729) 100000000000)),
    .box (6, 7, 9) false ((mkRat (-4147976261) 250000000000)),
    .box (6, 8, 9) false ((mkRat (-30203923537) 500000000000)),
    .capacity ⟨(1, 5, 7), [6], 9, ((5, 7, 9), false)⟩ true ((mkRat (673215577243) 1000000000000)),
    .capacity ⟨(1, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (42214419811) 62500000000)),
    .capacity ⟨(2, 3, 8), [], 9, ((2, 8, 9), true)⟩ true ((mkRat (6238471987) 31250000000))],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (814881) 1000000))),
    (.floor (0, 1, 4) false, ((mkRat (52285209603) 250000000000))),
    (.floor (0, 1, 5) false, ((mkRat (373856809347) 1000000000000))),
    (.floor (0, 1, 7) false, ((mkRat (754365492297) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (814881) 1000000))),
    (.floor (0, 2, 5) true, ((mkRat (38177989731) 250000000000))),
    (.cost (0, 2, 7) true [5, 9], ((mkRat (347) 500))),
    (.floor (0, 2, 8) true, ((mkRat (776693231697) 1000000000000))),
    (.floor (0, 3, 4) true, ((mkRat (117247404337) 125000000000))),
    (.cost (0, 3, 7) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (147875983431) 250000000000))),
    (.floor (0, 5, 6) true, ((mkRat (4082706249) 25000000000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (49659884797) 250000000000))),
    (.floor (1, 2, 4) true, ((mkRat (164628190099) 500000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (148372200697) 200000000000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 4, 7) false, ((mkRat (62808032233) 500000000000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (3616358217) 20000000000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 7) false [9], ((mkRat (279) 1000))),
    (.cost (2, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (189198030961) 250000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (434969) 500000))),
    (.cap (0, 2, 7) true .box, ((mkRat (369561406563) 500000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (434969) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (243166191359) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (751029529341) 1000000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (923013225669) 1000000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (34542524287) 62500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (198637069359) 250000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (57973103889) 125000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (9289) 12500))),
    (.cap (1, 3, 8) true .box, ((mkRat (40251208557) 50000000000))),
    (.cap (1, 5, 7) true .box, ((mkRat (673215577243) 1000000000000))),
    (.cap (1, 7, 9) false .box, ((mkRat (222599521063) 500000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (136564133841) 500000000000))),
    (.cap (2, 5, 7) false .box, ((mkRat (390949642971) 1000000000000))),
    (.cap (2, 5, 8) false .box, ((mkRat (103201557841) 250000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (1726239893) 3125000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (5027327557) 12500000000)))], #[⟨.relation (.fan (0, 2, 9) 5), [31, 6, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (338711) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [38, 11, 13], ⟨areaIndex (0, 4, 5), true, ((mkRat (87327) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [49, 38, 11], ⟨areaIndex (0, 5, 6), false, ((mkRat (366681) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [51, 20, 23], ⟨areaIndex (3, 4, 6), false, ((mkRat (55557) 200000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 9), [57, 33, 40], ⟨areaIndex (2, 5, 9), false, ((mkRat (4099) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [16, 2, 18, 0, 42], ⟨areaIndex (1, 3, 5), true, ((mkRat (99133) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 5, 7⟩), [21, 22, 66, 24, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (5072) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 5⟩), [17, 6, 18, 5, 42], ⟨areaIndex (2, 4, 5), true, ((mkRat (83289) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 7, 8, 9⟩), [32, 61, 34, 7, 45], ⟨areaIndex (2, 7, 9), true, ((mkRat (110401) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [29, 9, 35, 4, 56], ⟨areaIndex (0, 3, 9), true, ((mkRat (351047) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [36, 70, 37, 10, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (21059) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 7⟩), [28, 66, 27, 21, 60], ⟨areaIndex (1, 2, 3), true, ((mkRat (51581) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 9⟩), [35, 21, 71, 67, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (35743) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 5⟩), [26, 62, 68, 9, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (25221) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [74, 11, 38, 9, 64], ⟨areaIndex (0, 4, 5), true, ((mkRat (6226) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 7, 9⟩), [30, 14, 6, 40, 65], ⟨areaIndex (0, 5, 7), true, ((mkRat (195897) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 2, 9⟩), [69, 3, 19, 15, 44], ⟨areaIndex (1, 7, 9), true, ((mkRat (103011) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [36, 3, 25, 10, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (9063) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [39, 3, 24, 78, 50], ⟨areaIndex (1, 7, 8), true, ((mkRat (116953) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 5, 9⟩), [77, 76, 3, 40, 54], ⟨areaIndex (0, 7, 9), true, ((mkRat (513) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 8, 9⟩), [79, 80, 3, 41, 55], ⟨areaIndex (0, 7, 8), true, ((mkRat (200707) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 8⟩), [28, 81, 36, 7, 47], ⟨areaIndex (2, 7, 8), true, ((mkRat (110791) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 9⟩), [28, 80, 69, 10, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (31079) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 5, 9⟩), [83, 76, 10, 40, 60], ⟨areaIndex (0, 7, 9), true, ((mkRat (221029) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [36, 24, 39, 21, 59], ⟨areaIndex (1, 7, 8), true, ((mkRat (34497) 250000))⟩⟩,
    ⟨.relation (.six 0 3 2 7 8 9), [82, 70, 41, 4, 34, 10, 48], ⟨areaIndex (2, 7, 9), true, ((mkRat (15179) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [72, 76, 27, 3, 18, 10, 44], ⟨areaIndex (1, 3, 5), true, ((mkRat (59231) 250000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 9), [26, 84, 35, 7, 29, 12, 47], ⟨areaIndex (2, 4, 9), true, ((mkRat (106199) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 7 9), [7, 73, 86, 0, 84, 72, 52], ⟨areaIndex (0, 2, 9), true, ((mkRat (90357) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [75, 20, 38, 0, 11, 87, 63], ⟨areaIndex (1, 3, 4), true, ((mkRat (183913) 500000))⟩⟩,
    ⟨.relation (.six 2 8 0 5 7 9), [76, 34, 40, 8, 14, 82, 58], ⟨areaIndex (0, 7, 9), true, ((mkRat (30509) 125000))⟩⟩,
    ⟨.relation (.six 2 9 0 1 3 4), [0, 88, 90, 89, 1, 29, 46], ⟨areaIndex (1, 2, 9), true, ((mkRat (167309) 500000))⟩⟩,
    ⟨.relation (.six 2 9 1 3 7 8), [21, 34, 36, 92, 85, 29, 53], ⟨areaIndex (2, 7, 9), true, ((mkRat (134771) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 7 9), [7, 35, 93, 9, 91, 26, 59], ⟨areaIndex (0, 2, 9), true, ((mkRat (53197) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 7, 9)), [93, 94, 91], ⟨areaIndex (0, 2, 7), true, ((mkRat (804419) 1000000))⟩⟩]⟩, .interval 95 44⟩

def bittt_node_rpmmpmmppmmmmpStage0Input : Box := [((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (6019) 62500), (mkRat (308301) 1000000)), ((mkRat (6019) 62500), (mkRat (400237) 1000000)), ((mkRat (172517) 500000), (mkRat (185761) 250000)), ((mkRat (63113) 500000), (mkRat (65489) 125000)), ((mkRat (130269) 1000000), (mkRat (579469) 1000000)), ((mkRat (19351) 50000), (mkRat (861107) 1000000)), ((mkRat (19021) 31250), 1), ((mkRat (376299) 500000), (mkRat (88157) 100000)), ((mkRat (47221) 100000), (mkRat (881573) 1000000)), ((mkRat (809797) 1000000), 1), ((mkRat (442149) 1000000), (mkRat (863481) 1000000)), ((mkRat (44117) 125000), (mkRat (98861) 125000))]

def bittt_node_rpmmpmmppmmmmpStage0Facts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))

def bittt_node_rpmmpmmppmmmmpStage0SignData1 : List SignStep := (bittt_node_rpmmpmmppmmmmpStage0.signs.drop 0).take 8
def bittt_node_rpmmpmmppmmmmpStage0Facts1 : List SFact := bittt_node_rpmmpmmppmmmmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmpStage0Facts0
theorem bittt_node_rpmmpmmppmmmmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts0 bittt_node_rpmmpmmppmmmmpStage0SignData1 = some bittt_node_rpmmpmmppmmmmpStage0Facts1 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage0SignData2 : List SignStep := (bittt_node_rpmmpmmppmmmmpStage0.signs.drop 8).take 8
def bittt_node_rpmmpmmppmmmmpStage0Facts2 : List SFact := bittt_node_rpmmpmmppmmmmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmpStage0Facts1
theorem bittt_node_rpmmpmmppmmmmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts1 bittt_node_rpmmpmmppmmmmpStage0SignData2 = some bittt_node_rpmmpmmppmmmmpStage0Facts2 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage0SignData3 : List SignStep := (bittt_node_rpmmpmmppmmmmpStage0.signs.drop 16).take 8
def bittt_node_rpmmpmmppmmmmpStage0Facts3 : List SFact := bittt_node_rpmmpmmppmmmmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmpStage0Facts2
theorem bittt_node_rpmmpmmppmmmmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts2 bittt_node_rpmmpmmppmmmmpStage0SignData3 = some bittt_node_rpmmpmmppmmmmpStage0Facts3 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage0SignData4 : List SignStep := (bittt_node_rpmmpmmppmmmmpStage0.signs.drop 24).take 8
def bittt_node_rpmmpmmppmmmmpStage0Facts4 : List SFact := bittt_node_rpmmpmmppmmmmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmpStage0Facts3
theorem bittt_node_rpmmpmmppmmmmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts3 bittt_node_rpmmpmmppmmmmpStage0SignData4 = some bittt_node_rpmmpmmppmmmmpStage0Facts4 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage0SignData5 : List SignStep := (bittt_node_rpmmpmmppmmmmpStage0.signs.drop 32).take 8
def bittt_node_rpmmpmmppmmmmpStage0Facts5 : List SFact := bittt_node_rpmmpmmppmmmmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmpStage0Facts4
theorem bittt_node_rpmmpmmppmmmmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts4 bittt_node_rpmmpmmppmmmmpStage0SignData5 = some bittt_node_rpmmpmmppmmmmpStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts0 bittt_node_rpmmpmmppmmmmpStage0.signs = some bittt_node_rpmmpmmppmmmmpStage0Facts5 := by
  let chunks := bittt_node_rpmmpmmppmmmmpStage0SignData1 ++ (bittt_node_rpmmpmmppmmmmpStage0SignData2 ++ (bittt_node_rpmmpmmppmmmmpStage0SignData3 ++ (bittt_node_rpmmpmmppmmmmpStage0SignData4 ++ (bittt_node_rpmmpmmppmmmmpStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmmpmmppmmmmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts0 steps = some bittt_node_rpmmpmmppmmmmpStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmmpmmppmmmmpStage0Signs1_checked (replaySigns_compose bittt_node_rpmmpmmppmmmmpStage0Signs2_checked (replaySigns_compose bittt_node_rpmmpmmppmmmmpStage0Signs3_checked (replaySigns_compose bittt_node_rpmmpmmppmmmmpStage0Signs4_checked (bittt_node_rpmmpmmppmmmmpStage0Signs5_checked)))))

theorem bittt_node_rpmmpmmppmmmmpStage0Seeds0_checked :
    (listSlice bittt_node_rpmmpmmppmmmmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Seeds1_checked :
    (listSlice bittt_node_rpmmpmmppmmmmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Seeds2_checked :
    (listSlice bittt_node_rpmmpmmppmmmmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Seeds3_checked :
    (listSlice bittt_node_rpmmpmmppmmmmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Seeds4_checked :
    (listSlice bittt_node_rpmmpmmppmmmmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Seeds5_checked :
    (listSlice bittt_node_rpmmpmmppmmmmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Seeds6_checked :
    (listSlice bittt_node_rpmmpmmppmmmmpStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Seeds_checked : bittt_node_rpmmpmmppmmmmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmmpStage0Seeds0_checked, bittt_node_rpmmpmmppmmmmpStage0Seeds1_checked, bittt_node_rpmmpmmppmmmmpStage0Seeds2_checked, bittt_node_rpmmpmmppmmmmpStage0Seeds3_checked, bittt_node_rpmmpmmppmmmmpStage0Seeds4_checked, bittt_node_rpmmpmmppmmmmpStage0Seeds5_checked, bittt_node_rpmmpmmppmmmmpStage0Seeds6_checked]

def bittt_node_rpmmpmmppmmmmpStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (59863399) 250000000))⟩,
    ⟨17, true, ((mkRat (6600287) 15625000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (876606532663) 1000000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (279) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (931169030841) 1000000000000))⟩,
    ⟨13, false, ((mkRat (964971) 1000000))⟩,
    ⟨14, false, ((mkRat (386217098127) 1000000000000))⟩,
    ⟨23, false, ((mkRat (297501524271) 1000000000000))⟩,
    ⟨24, false, ((mkRat (964971) 1000000))⟩,
    ⟨27, false, ((mkRat (85068948447) 100000000000))⟩,
    ⟨34, false, ((mkRat (3870021639) 3906250000))⟩,
    ⟨37, false, ((mkRat (6429316029) 7812500000))⟩,
    ⟨38, false, ((mkRat (5965776801) 6250000000))⟩,
    ⟨45, false, ((mkRat (22840247853) 31250000000))⟩,
    ⟨134, false, ((mkRat (8519063343) 15625000000))⟩,
    ⟨137, false, ((mkRat (392633) 500000))⟩,
    ⟨138, false, ((mkRat (13014260247) 15625000000))⟩,
    ⟨145, false, ((mkRat (227307813219) 500000000000))⟩,
    ⟨237, false, ((mkRat (18504195483) 62500000000))⟩,
    ⟨347, false, ((mkRat (22176304473) 31250000000))⟩,
    ⟨39, false, ((mkRat (636953) 1000000))⟩,
    ⟨346, false, ((mkRat (359221) 1000000))⟩,
    ⟨57, true, ((mkRat (28727) 250000))⟩,
    ⟨147, true, ((mkRat (108641) 1000000))⟩,
    ⟨245, true, ((mkRat (97177) 1000000))⟩,
    ⟨123, true, ((mkRat (78427) 500000))⟩,
    ⟨234, true, ((mkRat (141569) 1000000))⟩,
    ⟨379, true, ((mkRat (237) 2500))⟩,
    ⟨345, true, ((mkRat (129209) 1000000))⟩,
    ⟨346, true, ((mkRat (63991) 500000))⟩,
    ⟨178, true, ((mkRat (105187) 1000000))⟩,
    ⟨245, true, ((mkRat (138261) 1000000))⟩,
    ⟨135, true, ((mkRat (143237) 1000000))⟩,
    ⟨56, true, ((mkRat (119) 625))⟩,
    ⟨135, true, ((mkRat (73251) 500000))⟩,
    ⟨257, true, ((mkRat (2181) 12500))⟩,
    ⟨15, true, ((mkRat (241677) 1000000))⟩,
    ⟨489, true, ((mkRat (95197) 1000000))⟩,
    ⟨479, true, ((mkRat (1403) 10000))⟩,
    ⟨17, true, ((mkRat (565047) 1000000))⟩,
    ⟨18, true, ((mkRat (17339) 40000))⟩,
    ⟨39, false, ((mkRat (635153) 1000000))⟩,
    ⟨45, true, ((mkRat (941) 2500))⟩,
    ⟨134, true, ((mkRat (156991) 500000))⟩,
    ⟨347, true, ((mkRat (3281) 10000))⟩,
    ⟨348, true, ((mkRat (281197) 1000000))⟩,
    ⟨345, true, ((mkRat (1161) 5000))⟩,
    ⟨357, true, ((mkRat (213049) 1000000))⟩,
    ⟨359, true, ((mkRat (2393) 20000))⟩,
    ⟨15, true, ((mkRat (68099) 250000))⟩,
    ⟨25, true, ((mkRat (100479) 1000000))⟩,
    ⟨45, false, ((mkRat (332763) 500000))⟩,
    ⟨489, true, ((mkRat (135693) 1000000))⟩,
    ⟨57, true, ((mkRat (115233) 1000000))⟩,
    ⟨246, true, ((mkRat (116299) 1000000))⟩,
    ⟨346, true, ((mkRat (154943) 1000000))⟩,
    ⟨367, true, ((mkRat (313171) 1000000))⟩,
    ⟨369, true, ((mkRat (24543) 200000))⟩,
    ⟨16, true, ((mkRat (14911) 100000))⟩,
    ⟨256, true, ((mkRat (102649) 1000000))⟩,
    ⟨468, true, ((mkRat (14411) 125000))⟩,
    ⟨367, true, ((mkRat (83743) 250000))⟩,
    ⟨127, true, ((mkRat (618253) 1000000))⟩,
    ⟨26, false, ((mkRat (94459) 125000))⟩,
    ⟨36, false, ((mkRat (742783) 1000000))⟩,
    ⟨39, true, ((mkRat (6113) 20000))⟩,
    ⟨48, true, ((mkRat (37661) 125000))⟩,
    ⟨134, true, ((mkRat (340943) 1000000))⟩,
    ⟨348, true, ((mkRat (321693) 1000000))⟩,
    ⟨147, true, ((mkRat (60273) 500000))⟩,
    ⟨139, true, ((mkRat (17033) 100000))⟩,
    ⟨234, true, ((mkRat (141971) 1000000))⟩,
    ⟨379, true, ((mkRat (24349) 250000))⟩,
    ⟨178, true, ((mkRat (106747) 1000000))⟩,
    ⟨245, true, ((mkRat (36837) 250000))⟩,
    ⟨135, true, ((mkRat (15889) 100000))⟩,
    ⟨56, true, ((mkRat (52421) 250000))⟩,
    ⟨257, true, ((mkRat (38721) 200000))⟩,
    ⟨179, true, ((mkRat (179463) 1000000))⟩,
    ⟨479, true, ((mkRat (147493) 1000000))⟩,
    ⟨39, false, ((mkRat (632557) 1000000))⟩,
    ⟨45, true, ((mkRat (98921) 250000))⟩,
    ⟨347, true, ((mkRat (337889) 1000000))⟩,
    ⟨357, true, ((mkRat (54469) 250000))⟩,
    ⟨25, false, ((mkRat (421939) 1000000))⟩,
    ⟨345, true, ((mkRat (243487) 1000000))⟩,
    ⟨359, true, ((mkRat (125837) 1000000))⟩,
    ⟨15, true, ((mkRat (57181) 200000))⟩,
    ⟨25, true, ((mkRat (102289) 1000000))⟩,
    ⟨45, false, ((mkRat (654239) 1000000))⟩,
    ⟨357, false, ((mkRat (483639) 1000000))⟩,
    ⟨26, false, ((mkRat (750609) 1000000))⟩,
    ⟨246, true, ((mkRat (119597) 1000000))⟩,
    ⟨346, true, ((mkRat (159221) 1000000))⟩,
    ⟨369, true, ((mkRat (25579) 200000))⟩,
    ⟨256, true, ((mkRat (52457) 500000))⟩,
    ⟨468, true, ((mkRat (30021) 250000))⟩,
    ⟨489, true, ((mkRat (29053) 200000))⟩,
    ⟨367, true, ((mkRat (169913) 500000))⟩,
    ⟨36, false, ((mkRat (147701) 200000))⟩,
    ⟨39, true, ((mkRat (311837) 1000000))⟩,
    ⟨48, true, ((mkRat (76521) 250000))⟩,
    ⟨134, true, ((mkRat (345221) 1000000))⟩,
    ⟨348, true, ((mkRat (66253) 200000))⟩,
    ⟨147, true, ((mkRat (121733) 1000000))⟩,
    ⟨139, true, ((mkRat (86903) 500000))⟩,
    ⟨234, true, ((mkRat (142553) 1000000))⟩,
    ⟨379, true, ((mkRat (97999) 1000000))⟩,
    ⟨123, true, ((mkRat (41001) 250000))⟩,
    ⟨178, true, ((mkRat (106903) 1000000))⟩,
    ⟨245, true, ((mkRat (30261) 200000))⟩,
    ⟨135, true, ((mkRat (20087) 125000))⟩,
    ⟨56, true, ((mkRat (213281) 1000000))⟩,
    ⟨257, true, ((mkRat (194907) 1000000))⟩,
    ⟨356, true, ((mkRat (135777) 1000000))⟩,
    ⟨179, true, ((mkRat (179737) 1000000))⟩,
    ⟨479, true, ((mkRat (37277) 250000))⟩,
    ⟨36, true, ((mkRat (221029) 500000))⟩,
    ⟨39, false, ((mkRat (315977) 500000))⟩,
    ⟨45, true, ((mkRat (399281) 1000000))⟩,
    ⟨347, true, ((mkRat (340107) 1000000))⟩,
    ⟨357, true, ((mkRat (54761) 250000))⟩,
    ⟨345, true, ((mkRat (3866) 15625))⟩,
    ⟨359, true, ((mkRat (64171) 500000))⟩,
    ⟨15, true, ((mkRat (11537) 40000))⟩,
    ⟨45, false, ((mkRat (325151) 500000))⟩,
    ⟨145, false, ((mkRat (454331) 1000000))⟩,
    ⟨345, false, ((mkRat (99689) 200000))⟩,
    ⟨357, false, ((mkRat (480651) 1000000))⟩,
    ⟨26, false, ((mkRat (373617) 500000))⟩,
    ⟨246, true, ((mkRat (120887) 1000000))⟩,
    ⟨346, true, ((mkRat (40187) 250000))⟩,
    ⟨369, true, ((mkRat (2587) 20000))⟩,
    ⟨256, true, ((mkRat (26267) 250000))⟩,
    ⟨468, true, ((mkRat (60609) 500000))⟩,
    ⟨489, true, ((mkRat (29507) 200000))⟩,
    ⟨367, true, ((mkRat (341047) 1000000))⟩,
    ⟨36, false, ((mkRat (368489) 500000))⟩,
    ⟨39, true, ((mkRat (157171) 500000))⟩,
    ⟨48, true, ((mkRat (153609) 500000))⟩,
    ⟨134, true, ((mkRat (86687) 250000))⟩,
    ⟨348, true, ((mkRat (66707) 200000))⟩,
    ⟨147, true, ((mkRat (60997) 500000))⟩,
    ⟨139, true, ((mkRat (43791) 250000))⟩,
    ⟨234, true, ((mkRat (142689) 1000000))⟩,
    ⟨379, true, ((mkRat (98243) 1000000))⟩,
    ⟨123, true, ((mkRat (165373) 1000000))⟩,
    ⟨25, true, ((mkRat (12841) 125000))⟩,
    ⟨178, true, ((mkRat (106937) 1000000))⟩,
    ⟨245, true, ((mkRat (37991) 250000))⟩,
    ⟨135, true, ((mkRat (161873) 1000000))⟩,
    ⟨56, true, ((mkRat (42819) 200000))⟩,
    ⟨257, true, ((mkRat (195223) 1000000))⟩,
    ⟨356, true, ((mkRat (136067) 1000000))⟩,
    ⟨179, true, ((mkRat (22481) 125000))⟩,
    ⟨479, true, ((mkRat (37381) 250000))⟩,
    ⟨36, true, ((mkRat (221581) 500000))⟩,
    ⟨39, false, ((mkRat (63171) 100000))⟩,
    ⟨45, true, ((mkRat (80019) 200000))⟩,
    ⟨347, true, ((mkRat (340767) 1000000))⟩,
    ⟨357, true, ((mkRat (219327) 1000000))⟩,
    ⟨345, true, ((mkRat (248367) 1000000))⟩,
    ⟨359, true, ((mkRat (807) 6250))⟩,
    ⟨15, true, ((mkRat (57799) 200000))⟩,
    ⟨45, false, ((mkRat (649359) 1000000))⟩,
    ⟨145, false, ((mkRat (22709) 50000))⟩,
    ⟨345, false, ((mkRat (497631) 1000000))⟩,
    ⟨357, false, ((mkRat (19199) 40000))⟩,
    ⟨26, false, ((mkRat (372873) 500000))⟩,
    ⟨246, true, ((mkRat (121157) 1000000))⟩,
    ⟨346, true, ((mkRat (40279) 250000))⟩,
    ⟨369, true, ((mkRat (129873) 1000000))⟩,
    ⟨256, true, ((mkRat (52553) 500000))⟩,
    ⟨468, true, ((mkRat (60743) 500000))⟩,
    ⟨489, true, ((mkRat (148089) 1000000))⟩,
    ⟨367, true, ((mkRat (341389) 1000000))⟩,
    ⟨36, false, ((mkRat (73661) 100000))⟩,
    ⟨39, true, ((mkRat (3939) 12500))⟩,
    ⟨48, true, ((mkRat (153743) 500000))⟩,
    ⟨134, true, ((mkRat (86779) 250000))⟩,
    ⟨348, true, ((mkRat (334089) 1000000))⟩,
    ⟨147, true, ((mkRat (24411) 200000))⟩,
    ⟨139, true, ((mkRat (175553) 1000000))⟩,
    ⟨234, true, ((mkRat (17843) 125000))⟩,
    ⟨379, true, ((mkRat (98319) 1000000))⟩,
    ⟨123, true, ((mkRat (82917) 500000))⟩,
    ⟨25, true, ((mkRat (103171) 1000000))⟩,
    ⟨178, true, ((mkRat (21389) 200000))⟩,
    ⟨245, true, ((mkRat (3803) 25000))⟩,
    ⟨135, true, ((mkRat (40551) 250000))⟩,
    ⟨56, true, ((mkRat (214291) 1000000))⟩,
    ⟨257, true, ((mkRat (195541) 1000000))⟩,
    ⟨356, true, ((mkRat (136143) 1000000))⟩,
    ⟨179, true, ((mkRat (179883) 1000000))⟩,
    ⟨479, true, ((mkRat (14963) 100000))⟩,
    ⟨36, true, ((mkRat (221717) 500000))⟩,
    ⟨39, false, ((mkRat (315817) 500000))⟩,
    ⟨45, true, ((mkRat (400291) 1000000))⟩,
    ⟨347, true, ((mkRat (340949) 1000000))⟩,
    ⟨357, true, ((mkRat (219613) 1000000))⟩,
    ⟨345, true, ((mkRat (62179) 250000))⟩,
    ⟨359, true, ((mkRat (64703) 500000))⟩,
    ⟨15, true, ((mkRat (72283) 250000))⟩,
    ⟨45, false, ((mkRat (64901) 100000))⟩,
    ⟨145, false, ((mkRat (113531) 250000))⟩,
    ⟨345, false, ((mkRat (99487) 200000))⟩,
    ⟨357, false, ((mkRat (119953) 250000))⟩,
    ⟨26, false, ((mkRat (186347) 250000))⟩,
    ⟨246, true, ((mkRat (30311) 250000))⟩,
    ⟨346, true, ((mkRat (161253) 1000000))⟩,
    ⟨369, true, ((mkRat (26009) 200000))⟩,
    ⟨256, true, ((mkRat (13143) 125000))⟩,
    ⟨468, true, ((mkRat (7597) 62500))⟩,
    ⟨489, true, ((mkRat (74113) 500000))⟩,
    ⟨367, true, ((mkRat (341611) 1000000))⟩,
    ⟨36, false, ((mkRat (736473) 1000000))⟩,
    ⟨39, true, ((mkRat (157703) 500000))⟩,
    ⟨48, true, ((mkRat (9611) 31250))⟩,
    ⟨134, true, ((mkRat (347253) 1000000))⟩,
    ⟨348, true, ((mkRat (167113) 500000))⟩,
    ⟨147, true, ((mkRat (30519) 250000))⟩,
    ⟨139, true, ((mkRat (175697) 1000000))⟩,
    ⟨234, true, ((mkRat (71381) 500000))⟩,
    ⟨379, true, ((mkRat (98347) 1000000))⟩,
    ⟨123, true, ((mkRat (82977) 500000))⟩,
    ⟨25, true, ((mkRat (51639) 500000))⟩,
    ⟨178, true, ((mkRat (26737) 250000))⟩,
    ⟨245, true, ((mkRat (38051) 250000))⟩,
    ⟨135, true, ((mkRat (10143) 62500))⟩,
    ⟨56, true, ((mkRat (107169) 500000))⟩,
    ⟨257, true, ((mkRat (97809) 500000))⟩,
    ⟨356, true, ((mkRat (34047) 250000))⟩,
    ⟨179, true, ((mkRat (35979) 200000))⟩,
    ⟨479, true, ((mkRat (7483) 50000))⟩,
    ⟨36, true, ((mkRat (221763) 500000))⟩,
    ⟨39, false, ((mkRat (315803) 500000))⟩,
    ⟨45, true, ((mkRat (200169) 500000))⟩,
    ⟨347, true, ((mkRat (341007) 1000000))⟩,
    ⟨357, true, ((mkRat (109841) 500000))⟩,
    ⟨345, true, ((mkRat (248839) 1000000))⟩,
    ⟨359, true, ((mkRat (25901) 200000))⟩,
    ⟨15, true, ((mkRat (57833) 200000))⟩,
    ⟨45, false, ((mkRat (648887) 1000000))⟩,
    ⟨145, false, ((mkRat (56763) 125000))⟩,
    ⟨345, false, ((mkRat (124347) 250000))⟩,
    ⟨357, false, ((mkRat (479773) 1000000))⟩,
    ⟨26, false, ((mkRat (149051) 200000))⟩,
    ⟨246, true, ((mkRat (121279) 1000000))⟩,
    ⟨346, true, ((mkRat (161301) 1000000))⟩,
    ⟨369, true, ((mkRat (130107) 1000000))⟩,
    ⟨256, true, ((mkRat (105153) 1000000))⟩,
    ⟨468, true, ((mkRat (3799) 31250))⟩,
    ⟨489, true, ((mkRat (148261) 1000000))⟩,
    ⟨367, true, ((mkRat (341669) 1000000))⟩,
    ⟨36, false, ((mkRat (29457) 40000))⟩,
    ⟨39, true, ((mkRat (63101) 200000))⟩,
    ⟨48, true, ((mkRat (19223) 62500))⟩,
    ⟨134, true, ((mkRat (347301) 1000000))⟩,
    ⟨348, true, ((mkRat (334261) 1000000))⟩,
    ⟨147, true, ((mkRat (122083) 1000000))⟩,
    ⟨139, true, ((mkRat (175747) 1000000))⟩,
    ⟨234, true, ((mkRat (8923) 62500))⟩,
    ⟨379, true, ((mkRat (24589) 250000))⟩,
    ⟨123, true, ((mkRat (5187) 31250))⟩,
    ⟨25, true, ((mkRat (6457) 62500))⟩,
    ⟨178, true, ((mkRat (106949) 1000000))⟩,
    ⟨245, true, ((mkRat (152229) 1000000))⟩,
    ⟨135, true, ((mkRat (40577) 250000))⟩,
    ⟨56, true, ((mkRat (4287) 20000))⟩,
    ⟨257, true, ((mkRat (195643) 1000000))⟩,
    ⟨356, true, ((mkRat (681) 5000))⟩,
    ⟨179, true, ((mkRat (179899) 1000000))⟩,
    ⟨479, true, ((mkRat (37417) 250000))⟩,
    ⟨36, true, ((mkRat (8871) 20000))⟩,
    ⟨39, false, ((mkRat (631597) 1000000))⟩,
    ⟨45, true, ((mkRat (8007) 20000))⟩,
    ⟨347, true, ((mkRat (10657) 31250))⟩,
    ⟨357, true, ((mkRat (27463) 125000))⟩,
    ⟨345, true, ((mkRat (248879) 1000000))⟩,
    ⟨359, true, ((mkRat (64769) 500000))⟩,
    ⟨15, true, ((mkRat (289173) 1000000))⟩,
    ⟨45, false, ((mkRat (648847) 1000000))⟩,
    ⟨145, false, ((mkRat (454097) 1000000))⟩,
    ⟨345, false, ((mkRat (15543) 31250))⟩,
    ⟨357, false, ((mkRat (479763) 1000000))⟩,
    ⟨26, false, ((mkRat (93151) 125000))⟩,
    ⟨246, true, ((mkRat (12129) 100000))⟩,
    ⟨346, true, ((mkRat (161317) 1000000))⟩,
    ⟨369, true, ((mkRat (8133) 62500))⟩,
    ⟨256, true, ((mkRat (26289) 250000))⟩,
    ⟨468, true, ((mkRat (30393) 250000))⟩,
    ⟨489, true, ((mkRat (148271) 1000000))⟩,
    ⟨367, true, ((mkRat (341687) 1000000))⟩,
    ⟨36, false, ((mkRat (736409) 1000000))⟩,
    ⟨39, true, ((mkRat (157769) 500000))⟩,
    ⟨48, true, ((mkRat (76893) 250000))⟩,
    ⟨134, true, ((mkRat (347317) 1000000))⟩,
    ⟨348, true, ((mkRat (334271) 1000000))⟩,
    ⟨139, true, ((mkRat (175763) 1000000))⟩,
    ⟨234, true, ((mkRat (14277) 100000))⟩,
    ⟨379, true, ((mkRat (2459) 25000))⟩,
    ⟨123, true, ((mkRat (165991) 1000000))⟩,
    ⟨25, true, ((mkRat (103321) 1000000))⟩,
    ⟨245, true, ((mkRat (152237) 1000000))⟩,
    ⟨135, true, ((mkRat (162313) 1000000))⟩,
    ⟨56, true, ((mkRat (214353) 1000000))⟩,
    ⟨356, true, ((mkRat (136203) 1000000))⟩,
    ⟨179, true, ((mkRat (179901) 1000000))⟩,
    ⟨479, true, ((mkRat (14967) 100000))⟩,
    ⟨36, true, ((mkRat (110889) 250000))⟩,
    ⟨39, false, ((mkRat (631593) 1000000))⟩,
    ⟨45, true, ((mkRat (400353) 1000000))⟩,
    ⟨347, true, ((mkRat (34103) 100000))⟩,
    ⟨357, true, ((mkRat (21971) 100000))⟩,
    ⟨345, true, ((mkRat (62223) 250000))⟩,
    ⟨359, true, ((mkRat (129549) 1000000))⟩,
    ⟨15, true, ((mkRat (11567) 40000))⟩,
    ⟨45, false, ((mkRat (324417) 500000))⟩,
    ⟨145, false, ((mkRat (90819) 200000))⟩,
    ⟨345, false, ((mkRat (497373) 1000000))⟩,
    ⟨357, false, ((mkRat (479761) 1000000))⟩,
    ⟨26, false, ((mkRat (93149) 125000))⟩,
    ⟨346, true, ((mkRat (80661) 500000))⟩,
    ⟨369, true, ((mkRat (26027) 200000))⟩,
    ⟨468, true, ((mkRat (60787) 500000))⟩,
    ⟨489, true, ((mkRat (74137) 500000))⟩,
    ⟨367, true, ((mkRat (85423) 250000))⟩,
    ⟨39, true, ((mkRat (315549) 1000000))⟩,
    ⟨48, true, ((mkRat (153787) 500000))⟩,
    ⟨348, true, ((mkRat (167137) 500000))⟩,
    ⟨234, true, ((mkRat (142771) 1000000))⟩,
    ⟨379, true, ((mkRat (98361) 1000000))⟩,
    ⟨123, true, ((mkRat (165993) 1000000))⟩,
    ⟨25, true, ((mkRat (25831) 250000))⟩,
    ⟨135, true, ((mkRat (81157) 500000))⟩,
    ⟨257, true, ((mkRat (195651) 1000000))⟩,
    ⟨179, true, ((mkRat (89951) 500000))⟩,
    ⟨479, true, ((mkRat (149671) 1000000))⟩,
    ⟨347, true, ((mkRat (42629) 125000))⟩,
    ⟨357, true, ((mkRat (3433) 15625))⟩,
    ⟨345, true, ((mkRat (3889) 15625))⟩,
    ⟨359, true, ((mkRat (129553) 1000000))⟩,
    ⟨45, false, ((mkRat (64883) 100000))⟩,
    ⟨26, false, ((mkRat (745187) 1000000))⟩,
    ⟨346, true, ((mkRat (161323) 1000000))⟩,
    ⟨256, true, ((mkRat (105157) 1000000))⟩,
    ⟨367, true, ((mkRat (170847) 500000))⟩,
    ⟨26, true, ((mkRat (211417) 500000))⟩,
    ⟨36, false, ((mkRat (736403) 1000000))⟩,
    ⟨39, true, ((mkRat (315553) 1000000))⟩,
    ⟨134, true, ((mkRat (347323) 1000000))⟩,
    ⟨147, true, ((mkRat (122087) 1000000))⟩,
    ⟨356, true, ((mkRat (34051) 250000))⟩,
    ⟨36, true, ((mkRat (443557) 1000000))⟩,
    ⟨345, true, ((mkRat (124449) 500000))⟩,
    ⟨35, false, ((mkRat (13659) 40000))⟩]
theorem bittt_node_rpmmpmmppmmmmpStage0Records_eq : bittt_node_rpmmpmmppmmmmpStage0Records = bittt_node_rpmmpmmppmmmmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmmppmmmmpStage0Area0_checked :
    bittt_node_rpmmpmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Area1_checked :
    bittt_node_rpmmpmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Area2_checked :
    bittt_node_rpmmpmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Area3_checked :
    bittt_node_rpmmpmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Area4_checked :
    bittt_node_rpmmpmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Area5_checked :
    bittt_node_rpmmpmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Area6_checked :
    bittt_node_rpmmpmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Area7_checked :
    bittt_node_rpmmpmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Area8_checked :
    bittt_node_rpmmpmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Area9_checked :
    bittt_node_rpmmpmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Area10_checked :
    bittt_node_rpmmpmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Area11_checked :
    bittt_node_rpmmpmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Area12_checked :
    bittt_node_rpmmpmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Area13_checked :
    bittt_node_rpmmpmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Area14_checked :
    bittt_node_rpmmpmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Area15_checked :
    bittt_node_rpmmpmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Area16_checked :
    bittt_node_rpmmpmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Area17_checked :
    bittt_node_rpmmpmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Area18_checked :
    bittt_node_rpmmpmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Area19_checked :
    bittt_node_rpmmpmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Area20_checked :
    bittt_node_rpmmpmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Area21_checked :
    bittt_node_rpmmpmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Area22_checked :
    bittt_node_rpmmpmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Area23_checked :
    bittt_node_rpmmpmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Area24_checked :
    bittt_node_rpmmpmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Area25_checked :
    bittt_node_rpmmpmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Area26_checked :
    bittt_node_rpmmpmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Area27_checked :
    bittt_node_rpmmpmmppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Area_checked :
    bittt_node_rpmmpmmppmmmmpStage0.area.check .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmmppmmmmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12)] bittt_node_rpmmpmmppmmmmpStage0Records_eq (by decide +kernel) bittt_node_rpmmpmmppmmmmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmmpStage0Area0_checked, bittt_node_rpmmpmmppmmmmpStage0Area1_checked, bittt_node_rpmmpmmppmmmmpStage0Area2_checked, bittt_node_rpmmpmmppmmmmpStage0Area3_checked, bittt_node_rpmmpmmppmmmmpStage0Area4_checked, bittt_node_rpmmpmmppmmmmpStage0Area5_checked, bittt_node_rpmmpmmppmmmmpStage0Area6_checked, bittt_node_rpmmpmmppmmmmpStage0Area7_checked, bittt_node_rpmmpmmppmmmmpStage0Area8_checked, bittt_node_rpmmpmmppmmmmpStage0Area9_checked, bittt_node_rpmmpmmppmmmmpStage0Area10_checked, bittt_node_rpmmpmmppmmmmpStage0Area11_checked, bittt_node_rpmmpmmppmmmmpStage0Area12_checked, bittt_node_rpmmpmmppmmmmpStage0Area13_checked, bittt_node_rpmmpmmppmmmmpStage0Area14_checked, bittt_node_rpmmpmmppmmmmpStage0Area15_checked, bittt_node_rpmmpmmppmmmmpStage0Area16_checked, bittt_node_rpmmpmmppmmmmpStage0Area17_checked, bittt_node_rpmmpmmppmmmmpStage0Area18_checked, bittt_node_rpmmpmmppmmmmpStage0Area19_checked, bittt_node_rpmmpmmppmmmmpStage0Area20_checked, bittt_node_rpmmpmmppmmmmpStage0Area21_checked, bittt_node_rpmmpmmppmmmmpStage0Area22_checked, bittt_node_rpmmpmmppmmmmpStage0Area23_checked, bittt_node_rpmmpmmppmmmmpStage0Area24_checked, bittt_node_rpmmpmmppmmmmpStage0Area25_checked, bittt_node_rpmmpmmppmmmmpStage0Area26_checked, bittt_node_rpmmpmmppmmmmpStage0Area27_checked]

theorem bittt_node_rpmmpmmppmmmmpStage0Factors0_checked :
    (listSlice bittt_node_rpmmpmmppmmmmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Factors1_checked :
    (listSlice bittt_node_rpmmpmmppmmmmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Factors2_checked :
    (listSlice bittt_node_rpmmpmmppmmmmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Factors3_checked :
    (listSlice bittt_node_rpmmpmmppmmmmpStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Factors4_checked :
    (listSlice bittt_node_rpmmpmmppmmmmpStage0.coordinate.factors (32,7)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Factors_checked : bittt_node_rpmmpmmppmmmmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmmpStage0Factors0_checked, bittt_node_rpmmpmmppmmmmpStage0Factors1_checked, bittt_node_rpmmpmmppmmmmpStage0Factors2_checked, bittt_node_rpmmpmmppmmmmpStage0Factors3_checked, bittt_node_rpmmpmmppmmmmpStage0Factors4_checked]

def bittt_node_rpmmpmmppmmmmpStage0CutData1 : List Cut := (bittt_node_rpmmpmmppmmmmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmmpmmppmmmmpStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (771) 8000), (mkRat (308163) 1000000)), ((mkRat (771) 8000), (mkRat (400237) 1000000)), ((mkRat (172517) 500000), (mkRat (185761) 250000)), ((mkRat (63113) 500000), (mkRat (65489) 125000)), ((mkRat (130269) 1000000), (mkRat (579469) 1000000)), ((mkRat (19351) 50000), (mkRat (861107) 1000000)), ((mkRat (19689) 31250), 1), ((mkRat (37633) 50000), (mkRat (88157) 100000)), ((mkRat (47221) 100000), (mkRat (881573) 1000000)), ((mkRat (809797) 1000000), 1), ((mkRat (442149) 1000000), (mkRat (863481) 1000000)), ((mkRat (44117) 125000), (mkRat (98861) 125000))]
theorem bittt_node_rpmmpmmppmmmmpStage0Cut1_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0CutData1 = some bittt_node_rpmmpmmppmmmmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage0CutData2 : List Cut := (bittt_node_rpmmpmmppmmmmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmmpmmppmmmmpStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (771) 8000), (mkRat (18757) 100000)), ((mkRat (771) 8000), (mkRat (400237) 1000000)), ((mkRat (172517) 500000), (mkRat (185761) 250000)), ((mkRat (63113) 500000), (mkRat (65489) 125000)), ((mkRat (130269) 1000000), (mkRat (579469) 1000000)), ((mkRat (19351) 50000), (mkRat (861107) 1000000)), ((mkRat (211851) 250000), 1), ((mkRat (6323) 8000), (mkRat (88157) 100000)), ((mkRat (162309) 250000), (mkRat (881559) 1000000)), ((mkRat (809797) 1000000), 1), ((mkRat (442149) 1000000), (mkRat (863481) 1000000)), ((mkRat (44117) 125000), (mkRat (98861) 125000))]
theorem bittt_node_rpmmpmmppmmmmpStage0Cut2_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage0CutBox1 bittt_node_rpmmpmmppmmmmpStage0CutData2 = some bittt_node_rpmmpmmppmmmmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage0CutData3 : List Cut := (bittt_node_rpmmpmmppmmmmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmmpmmppmmmmpStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (446629) 500000)), ((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (771) 8000), (mkRat (18757) 100000)), ((mkRat (771) 8000), (mkRat (400237) 1000000)), ((mkRat (172517) 500000), (mkRat (185761) 250000)), ((mkRat (63113) 500000), (mkRat (65489) 125000)), ((mkRat (130269) 1000000), (mkRat (579469) 1000000)), ((mkRat (19351) 50000), (mkRat (861107) 1000000)), ((mkRat (211851) 250000), 1), ((mkRat (6323) 8000), (mkRat (881557) 1000000)), ((mkRat (162309) 250000), (mkRat (881559) 1000000)), ((mkRat (904671) 1000000), 1), ((mkRat (442149) 1000000), (mkRat (863481) 1000000)), ((mkRat (44117) 125000), (mkRat (98861) 125000))]
theorem bittt_node_rpmmpmmppmmmmpStage0Cut3_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage0CutBox2 bittt_node_rpmmpmmppmmmmpStage0CutData3 = some bittt_node_rpmmpmmppmmmmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage0CutData4 : List Cut := (bittt_node_rpmmpmmppmmmmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmmpmmppmmmmpStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (446629) 500000)), ((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (771) 8000), (mkRat (18757) 100000)), ((mkRat (20651) 200000), (mkRat (400237) 1000000)), ((mkRat (172517) 500000), (mkRat (720177) 1000000)), ((mkRat (63113) 500000), (mkRat (47749) 100000)), ((mkRat (130269) 1000000), (mkRat (579469) 1000000)), ((mkRat (438183) 1000000), (mkRat (861107) 1000000)), ((mkRat (211851) 250000), 1), ((mkRat (6323) 8000), (mkRat (881557) 1000000)), ((mkRat (162309) 250000), (mkRat (881559) 1000000)), ((mkRat (904671) 1000000), 1), ((mkRat (442149) 1000000), (mkRat (863481) 1000000)), ((mkRat (44117) 125000), (mkRat (98861) 125000))]
theorem bittt_node_rpmmpmmppmmmmpStage0Cut4_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage0CutBox3 bittt_node_rpmmpmmppmmmmpStage0CutData4 = some bittt_node_rpmmpmmppmmmmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage0CutData5 : List Cut := (bittt_node_rpmmpmmppmmmmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmmpmmppmmmmpStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (446629) 500000)), ((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (771) 8000), (mkRat (18757) 100000)), ((mkRat (20651) 200000), (mkRat (400237) 1000000)), ((mkRat (172517) 500000), (mkRat (720177) 1000000)), ((mkRat (63113) 500000), (mkRat (47749) 100000)), ((mkRat (10433) 62500), (mkRat (282411) 500000)), ((mkRat (438183) 1000000), (mkRat (843797) 1000000)), ((mkRat (211851) 250000), 1), ((mkRat (6323) 8000), (mkRat (881557) 1000000)), ((mkRat (162309) 250000), (mkRat (881559) 1000000)), ((mkRat (904671) 1000000), 1), ((mkRat (442149) 1000000), (mkRat (863453) 1000000)), ((mkRat (44117) 125000), (mkRat (394167) 500000))]
theorem bittt_node_rpmmpmmppmmmmpStage0Cut5_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage0CutBox4 bittt_node_rpmmpmmppmmmmpStage0CutData5 = some bittt_node_rpmmpmmppmmmmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage0CutData6 : List Cut := (bittt_node_rpmmpmmppmmmmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmmpmmppmmmmpStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (446629) 500000)), ((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (771) 8000), (mkRat (18757) 100000)), ((mkRat (20651) 200000), (mkRat (400237) 1000000)), ((mkRat (413389) 1000000), (mkRat (720177) 1000000)), ((mkRat (31563) 250000), (mkRat (476559) 1000000)), ((mkRat (10433) 62500), (mkRat (282411) 500000)), ((mkRat (56181) 125000), (mkRat (843797) 1000000)), ((mkRat (211851) 250000), 1), ((mkRat (6323) 8000), (mkRat (881557) 1000000)), ((mkRat (162309) 250000), (mkRat (881559) 1000000)), ((mkRat (904671) 1000000), 1), ((mkRat (444757) 1000000), (mkRat (863453) 1000000)), ((mkRat (44117) 125000), (mkRat (394167) 500000))]
theorem bittt_node_rpmmpmmppmmmmpStage0Cut6_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage0CutBox5 bittt_node_rpmmpmmppmmmmpStage0CutData6 = some bittt_node_rpmmpmmppmmmmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage0CutData7 : List Cut := (bittt_node_rpmmpmmppmmmmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmmpmmppmmmmpStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (446629) 500000)), ((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (771) 8000), (mkRat (18757) 100000)), ((mkRat (20651) 200000), (mkRat (400237) 1000000)), ((mkRat (413389) 1000000), (mkRat (720177) 1000000)), ((mkRat (31563) 250000), (mkRat (439221) 1000000)), ((mkRat (10433) 62500), (mkRat (282411) 500000)), ((mkRat (114911) 250000), (mkRat (842347) 1000000)), ((mkRat (211851) 250000), 1), ((mkRat (6323) 8000), (mkRat (881557) 1000000)), ((mkRat (162309) 250000), (mkRat (881559) 1000000)), ((mkRat (904671) 1000000), 1), ((mkRat (444757) 1000000), (mkRat (863453) 1000000)), ((mkRat (22401) 62500), (mkRat (88519) 125000))]
theorem bittt_node_rpmmpmmppmmmmpStage0Cut7_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage0CutBox6 bittt_node_rpmmpmmppmmmmpStage0CutData7 = some bittt_node_rpmmpmmppmmmmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage0CutData8 : List Cut := (bittt_node_rpmmpmmppmmmmpStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmmpmmppmmmmpStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (446629) 500000)), ((mkRat (347) 500), (mkRat (446629) 500000)), ((mkRat (771) 8000), (mkRat (18757) 100000)), ((mkRat (20651) 200000), (mkRat (40019) 100000)), ((mkRat (413389) 1000000), (mkRat (720177) 1000000)), ((mkRat (31563) 250000), (mkRat (439221) 1000000)), ((mkRat (10433) 62500), (mkRat (282411) 500000)), ((mkRat (114911) 250000), (mkRat (159661) 200000)), ((mkRat (211851) 250000), 1), ((mkRat (6323) 8000), (mkRat (881557) 1000000)), ((mkRat (162309) 250000), (mkRat (881559) 1000000)), ((mkRat (904671) 1000000), 1), ((mkRat (482843) 1000000), (mkRat (863453) 1000000)), ((mkRat (182437) 500000), (mkRat (88519) 125000))]
theorem bittt_node_rpmmpmmppmmmmpStage0Cut8_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage0CutBox7 bittt_node_rpmmpmmppmmmmpStage0CutData8 = some bittt_node_rpmmpmmppmmmmpStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage0CutData9 : List Cut := (bittt_node_rpmmpmmppmmmmpStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmmpmmppmmmmpStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (446629) 500000)), ((mkRat (347) 500), (mkRat (446629) 500000)), ((mkRat (104113) 1000000), (mkRat (18757) 100000)), ((mkRat (104113) 1000000), (mkRat (40019) 100000)), ((mkRat (413389) 1000000), (mkRat (720177) 1000000)), ((mkRat (31563) 250000), (mkRat (439221) 1000000)), ((mkRat (10433) 62500), (mkRat (282411) 500000)), ((mkRat (114911) 250000), (mkRat (159661) 200000)), ((mkRat (211851) 250000), 1), ((mkRat (6323) 8000), (mkRat (88051) 100000)), ((mkRat (162309) 250000), (mkRat (881559) 1000000)), ((mkRat (181973) 200000), 1), ((mkRat (100777) 200000), (mkRat (863453) 1000000)), ((mkRat (182437) 500000), (mkRat (88519) 125000))]
theorem bittt_node_rpmmpmmppmmmmpStage0Cut9_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage0CutBox8 bittt_node_rpmmpmmppmmmmpStage0CutData9 = some bittt_node_rpmmpmmppmmmmpStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage0CutData10 : List Cut := (bittt_node_rpmmpmmppmmmmpStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmmpmmppmmmmpStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (446629) 500000)), ((mkRat (347) 500), (mkRat (446629) 500000)), ((mkRat (104113) 1000000), (mkRat (18651) 100000)), ((mkRat (104113) 1000000), (mkRat (40019) 100000)), ((mkRat (413389) 1000000), (mkRat (720177) 1000000)), ((mkRat (31563) 250000), (mkRat (439221) 1000000)), ((mkRat (10433) 62500), (mkRat (282411) 500000)), ((mkRat (114911) 250000), (mkRat (159661) 200000)), ((mkRat (860317) 1000000), 1), ((mkRat (798113) 1000000), (mkRat (88051) 100000)), ((mkRat (657753) 1000000), (mkRat (110027) 125000)), ((mkRat (181973) 200000), 1), ((mkRat (100777) 200000), (mkRat (863453) 1000000)), ((mkRat (182437) 500000), (mkRat (88519) 125000))]
theorem bittt_node_rpmmpmmppmmmmpStage0Cut10_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage0CutBox9 bittt_node_rpmmpmmppmmmmpStage0CutData10 = some bittt_node_rpmmpmmppmmmmpStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage0CutData11 : List Cut := (bittt_node_rpmmpmmppmmmmpStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmmpmmppmmmmpStage0CutBox11 : Box := [((mkRat (347) 500), (mkRat (891469) 1000000)), ((mkRat (347) 500), (mkRat (446629) 500000)), ((mkRat (104113) 1000000), (mkRat (18651) 100000)), ((mkRat (104113) 1000000), (mkRat (40019) 100000)), ((mkRat (413389) 1000000), (mkRat (662431) 1000000)), ((mkRat (31563) 250000), (mkRat (74959) 200000)), ((mkRat (10433) 62500), (mkRat (282411) 500000)), ((mkRat (114911) 250000), (mkRat (159661) 200000)), ((mkRat (860317) 1000000), 1), ((mkRat (798113) 1000000), (mkRat (880171) 1000000)), ((mkRat (657753) 1000000), (mkRat (110027) 125000)), ((mkRat (915783) 1000000), 1), ((mkRat (100777) 200000), (mkRat (863453) 1000000)), ((mkRat (182437) 500000), (mkRat (88519) 125000))]
theorem bittt_node_rpmmpmmppmmmmpStage0Cut11_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage0CutBox10 bittt_node_rpmmpmmppmmmmpStage0CutData11 = some bittt_node_rpmmpmmppmmmmpStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage0CutData12 : List Cut := (bittt_node_rpmmpmmppmmmmpStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmmpmmppmmmmpStage0CutBox12 : Box := [((mkRat (347) 500), (mkRat (891469) 1000000)), ((mkRat (347) 500), (mkRat (446629) 500000)), ((mkRat (104113) 1000000), (mkRat (18651) 100000)), ((mkRat (134383) 1000000), (mkRat (40019) 100000)), ((mkRat (413389) 1000000), (mkRat (662431) 1000000)), ((mkRat (31563) 250000), (mkRat (74959) 200000)), ((mkRat (167263) 1000000), (mkRat (279853) 500000)), ((mkRat (473361) 1000000), (mkRat (159661) 200000)), ((mkRat (860317) 1000000), 1), ((mkRat (798113) 1000000), (mkRat (880171) 1000000)), ((mkRat (657753) 1000000), (mkRat (110027) 125000)), ((mkRat (915783) 1000000), 1), ((mkRat (520177) 1000000), (mkRat (863453) 1000000)), ((mkRat (182437) 500000), (mkRat (88519) 125000))]
theorem bittt_node_rpmmpmmppmmmmpStage0Cut12_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage0CutBox11 bittt_node_rpmmpmmppmmmmpStage0CutData12 = some bittt_node_rpmmpmmppmmmmpStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage0CutData13 : List Cut := (bittt_node_rpmmpmmppmmmmpStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmmpmmppmmmmpStage0CutBox13 : Box := [((mkRat (347) 500), (mkRat (891469) 1000000)), ((mkRat (347) 500), (mkRat (446629) 500000)), ((mkRat (104113) 1000000), (mkRat (18651) 100000)), ((mkRat (134383) 1000000), (mkRat (40019) 100000)), ((mkRat (209317) 500000), (mkRat (662431) 1000000)), ((mkRat (136039) 1000000), (mkRat (74959) 200000)), ((mkRat (167263) 1000000), (mkRat (472337) 1000000)), ((mkRat (254187) 500000), (mkRat (159661) 200000)), ((mkRat (860317) 1000000), 1), ((mkRat (798113) 1000000), (mkRat (880171) 1000000)), ((mkRat (657753) 1000000), (mkRat (110027) 125000)), ((mkRat (915783) 1000000), 1), ((mkRat (520177) 1000000), (mkRat (53833) 62500)), ((mkRat (182437) 500000), (mkRat (88519) 125000))]
theorem bittt_node_rpmmpmmppmmmmpStage0Cut13_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage0CutBox12 bittt_node_rpmmpmmppmmmmpStage0CutData13 = some bittt_node_rpmmpmmppmmmmpStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage0CutData14 : List Cut := (bittt_node_rpmmpmmppmmmmpStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmmpmmppmmmmpStage0CutBox14 : Box := [((mkRat (347) 500), (mkRat (891469) 1000000)), ((mkRat (347) 500), (mkRat (891469) 1000000)), ((mkRat (104113) 1000000), (mkRat (18651) 100000)), ((mkRat (134383) 1000000), (mkRat (395009) 1000000)), ((mkRat (209317) 500000), (mkRat (662431) 1000000)), ((mkRat (136039) 1000000), (mkRat (74959) 200000)), ((mkRat (167263) 1000000), (mkRat (472337) 1000000)), ((mkRat (254187) 500000), (mkRat (39829) 50000)), ((mkRat (860317) 1000000), 1), ((mkRat (798113) 1000000), (mkRat (880171) 1000000)), ((mkRat (657753) 1000000), (mkRat (110027) 125000)), ((mkRat (915783) 1000000), 1), ((mkRat (520177) 1000000), (mkRat (53833) 62500)), ((mkRat (36971) 100000), (mkRat (705691) 1000000))]
theorem bittt_node_rpmmpmmppmmmmpStage0Cut14_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage0CutBox13 bittt_node_rpmmpmmppmmmmpStage0CutData14 = some bittt_node_rpmmpmmppmmmmpStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage0CutData15 : List Cut := (bittt_node_rpmmpmmppmmmmpStage0.coordinate.updates.drop 70).take 5
def bittt_node_rpmmpmmppmmmmpStage0CutBox15 : Box := [((mkRat (347) 500), (mkRat (891469) 1000000)), ((mkRat (347) 500), (mkRat (891469) 1000000)), ((mkRat (52161) 500000), (mkRat (18651) 100000)), ((mkRat (134383) 1000000), (mkRat (395009) 1000000)), ((mkRat (209317) 500000), (mkRat (662431) 1000000)), ((mkRat (136039) 1000000), (mkRat (74959) 200000)), ((mkRat (167263) 1000000), (mkRat (472337) 1000000)), ((mkRat (254187) 500000), (mkRat (39829) 50000)), ((mkRat (860317) 1000000), 1), ((mkRat (798113) 1000000), (mkRat (875299) 1000000)), ((mkRat (657753) 1000000), (mkRat (220041) 250000)), ((mkRat (461407) 500000), 1), ((mkRat (520177) 1000000), (mkRat (53833) 62500)), ((mkRat (1519) 4000), (mkRat (705691) 1000000))]
theorem bittt_node_rpmmpmmppmmmmpStage0Cut15_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage0CutBox14 bittt_node_rpmmpmmppmmmmpStage0CutData15 = some bittt_node_rpmmpmmppmmmmpStage0CutBox15 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage0CutData16 : List Cut := (bittt_node_rpmmpmmppmmmmpStage0.coordinate.updates.drop 75).take 5
def bittt_node_rpmmpmmppmmmmpStage0CutBox16 : Box := [((mkRat (347) 500), (mkRat (891469) 1000000)), ((mkRat (347) 500), (mkRat (891469) 1000000)), ((mkRat (52161) 500000), (mkRat (181299) 1000000)), ((mkRat (134383) 1000000), (mkRat (395009) 1000000)), ((mkRat (209317) 500000), (mkRat (662431) 1000000)), ((mkRat (136039) 1000000), (mkRat (74959) 200000)), ((mkRat (167263) 1000000), (mkRat (472337) 1000000)), ((mkRat (254187) 500000), (mkRat (39829) 50000)), ((mkRat (869459) 1000000), 1), ((mkRat (399161) 500000), (mkRat (875299) 1000000)), ((mkRat (328993) 500000), (mkRat (439687) 500000)), ((mkRat (461407) 500000), 1), ((mkRat (520177) 1000000), (mkRat (53833) 62500)), ((mkRat (1519) 4000), (mkRat (705691) 1000000))]
theorem bittt_node_rpmmpmmppmmmmpStage0Cut16_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage0CutBox15 bittt_node_rpmmpmmppmmmmpStage0CutData16 = some bittt_node_rpmmpmmppmmmmpStage0CutBox16 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage0CutData17 : List Cut := (bittt_node_rpmmpmmppmmmmpStage0.coordinate.updates.drop 80).take 5
def bittt_node_rpmmpmmppmmmmpStage0CutBox17 : Box := [((mkRat (347) 500), (mkRat (88909) 100000)), ((mkRat (347) 500), (mkRat (891469) 1000000)), ((mkRat (52161) 500000), (mkRat (181299) 1000000)), ((mkRat (143303) 1000000), (mkRat (395009) 1000000)), ((mkRat (209317) 500000), (mkRat (130093) 200000)), ((mkRat (136039) 1000000), (mkRat (367251) 1000000)), ((mkRat (167263) 1000000), (mkRat (472337) 1000000)), ((mkRat (254187) 500000), (mkRat (39829) 50000)), ((mkRat (869459) 1000000), 1), ((mkRat (399161) 500000), (mkRat (875167) 1000000)), ((mkRat (328993) 500000), (mkRat (439687) 500000)), ((mkRat (461407) 500000), 1), ((mkRat (520177) 1000000), (mkRat (53833) 62500)), ((mkRat (1519) 4000), (mkRat (705691) 1000000))]
theorem bittt_node_rpmmpmmppmmmmpStage0Cut17_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage0CutBox16 bittt_node_rpmmpmmppmmmmpStage0CutData17 = some bittt_node_rpmmpmmppmmmmpStage0CutBox17 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage0CutData18 : List Cut := (bittt_node_rpmmpmmppmmmmpStage0.coordinate.updates.drop 85).take 5
def bittt_node_rpmmpmmppmmmmpStage0CutBox18 : Box := [((mkRat (347) 500), (mkRat (88909) 100000)), ((mkRat (347) 500), (mkRat (891469) 1000000)), ((mkRat (52161) 500000), (mkRat (181299) 1000000)), ((mkRat (143303) 1000000), (mkRat (395009) 1000000)), ((mkRat (209317) 500000), (mkRat (130093) 200000)), ((mkRat (4271) 31250), (mkRat (367251) 1000000)), ((mkRat (16771) 100000), (mkRat (446513) 1000000)), ((mkRat (254187) 500000), (mkRat (39829) 50000)), ((mkRat (869459) 1000000), 1), ((mkRat (399161) 500000), (mkRat (875167) 1000000)), ((mkRat (328993) 500000), (mkRat (439687) 500000)), ((mkRat (461407) 500000), 1), ((mkRat (105727) 200000), (mkRat (34363) 40000)), ((mkRat (1519) 4000), (mkRat (705691) 1000000))]
theorem bittt_node_rpmmpmmppmmmmpStage0Cut18_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage0CutBox17 bittt_node_rpmmpmmppmmmmpStage0CutData18 = some bittt_node_rpmmpmmppmmmmpStage0CutBox18 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage0CutData19 : List Cut := (bittt_node_rpmmpmmppmmmmpStage0.coordinate.updates.drop 90).take 5
def bittt_node_rpmmpmmppmmmmpStage0CutBox19 : Box := [((mkRat (347) 500), (mkRat (88909) 100000)), ((mkRat (347) 500), (mkRat (88909) 100000)), ((mkRat (52161) 500000), (mkRat (181299) 1000000)), ((mkRat (143303) 1000000), (mkRat (395009) 1000000)), ((mkRat (209969) 500000), (mkRat (130093) 200000)), ((mkRat (4271) 31250), (mkRat (367251) 1000000)), ((mkRat (16771) 100000), (mkRat (446513) 1000000)), ((mkRat (523701) 1000000), (mkRat (158751) 200000)), ((mkRat (869459) 1000000), 1), ((mkRat (399161) 500000), (mkRat (875167) 1000000)), ((mkRat (328993) 500000), (mkRat (439687) 500000)), ((mkRat (461407) 500000), 1), ((mkRat (105727) 200000), (mkRat (34363) 40000)), ((mkRat (1519) 4000), (mkRat (175457) 250000))]
theorem bittt_node_rpmmpmmppmmmmpStage0Cut19_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage0CutBox18 bittt_node_rpmmpmmppmmmmpStage0CutData19 = some bittt_node_rpmmpmmppmmmmpStage0CutBox19 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage0CutData20 : List Cut := (bittt_node_rpmmpmmppmmmmpStage0.coordinate.updates.drop 95).take 5
def bittt_node_rpmmpmmppmmmmpStage0CutBox20 : Box := [((mkRat (347) 500), (mkRat (88909) 100000)), ((mkRat (347) 500), (mkRat (88909) 100000)), ((mkRat (52161) 500000), (mkRat (181299) 1000000)), ((mkRat (143303) 1000000), (mkRat (98717) 250000)), ((mkRat (209969) 500000), (mkRat (130093) 200000)), ((mkRat (4271) 31250), (mkRat (367251) 1000000)), ((mkRat (16771) 100000), (mkRat (446513) 1000000)), ((mkRat (523701) 1000000), (mkRat (158751) 200000)), ((mkRat (869459) 1000000), 1), ((mkRat (399161) 500000), (mkRat (873651) 1000000)), ((mkRat (328993) 500000), (mkRat (439677) 500000)), ((mkRat (924671) 1000000), 1), ((mkRat (105727) 200000), (mkRat (34363) 40000)), ((mkRat (383649) 1000000), (mkRat (175457) 250000))]
theorem bittt_node_rpmmpmmppmmmmpStage0Cut20_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage0CutBox19 bittt_node_rpmmpmmppmmmmpStage0CutData20 = some bittt_node_rpmmpmmppmmmmpStage0CutBox20 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmmppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0.coordinate.updates = some bittt_node_rpmmpmmppmmmmpStage0.coordinate.final := by
  let chunks := bittt_node_rpmmpmmppmmmmpStage0CutData1 ++ (bittt_node_rpmmpmmppmmmmpStage0CutData2 ++ (bittt_node_rpmmpmmppmmmmpStage0CutData3 ++ (bittt_node_rpmmpmmppmmmmpStage0CutData4 ++ (bittt_node_rpmmpmmppmmmmpStage0CutData5 ++ (bittt_node_rpmmpmmppmmmmpStage0CutData6 ++ (bittt_node_rpmmpmmppmmmmpStage0CutData7 ++ (bittt_node_rpmmpmmppmmmmpStage0CutData8 ++ (bittt_node_rpmmpmmppmmmmpStage0CutData9 ++ (bittt_node_rpmmpmmppmmmmpStage0CutData10 ++ (bittt_node_rpmmpmmppmmmmpStage0CutData11 ++ (bittt_node_rpmmpmmppmmmmpStage0CutData12 ++ (bittt_node_rpmmpmmppmmmmpStage0CutData13 ++ (bittt_node_rpmmpmmppmmmmpStage0CutData14 ++ (bittt_node_rpmmpmmppmmmmpStage0CutData15 ++ (bittt_node_rpmmpmmppmmmmpStage0CutData16 ++ (bittt_node_rpmmpmmppmmmmpStage0CutData17 ++ (bittt_node_rpmmpmmppmmmmpStage0CutData18 ++ (bittt_node_rpmmpmmppmmmmpStage0CutData19 ++ (bittt_node_rpmmpmmppmmmmpStage0CutData20)))))))))))))))))))
  have hUpdates : chunks = bittt_node_rpmmpmmppmmmmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmmpmmppmmmmpStage0CutBox20 = bittt_node_rpmmpmmppmmmmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmmpmmppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage0Input updates = some bittt_node_rpmmpmmppmmmmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmmpmmppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage0Cut14_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage0Cut15_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage0Cut16_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage0Cut17_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage0Cut18_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage0Cut19_checked (bittt_node_rpmmpmmppmmmmpStage0Cut20_checked)))))))))))))))))))))

theorem bittt_node_rpmmpmmppmmmmpStage0Coordinate_checked :
    bittt_node_rpmmpmmppmmmmpStage0.coordinate.check .bittt bittt_node_rpmmpmmppmmmmpStage0Input bittt_node_rpmmpmmppmmmmpStage0Facts5 bittt_node_rpmmpmmppmmmmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmmppmmmmpStage0Factors_checked bittt_node_rpmmpmmppmmmmpStage0Cuts_checked

theorem bittt_node_rpmmpmmppmmmmpStage0_checked : bittt_node_rpmmpmmppmmmmpStage0.check .bittt bittt_node_rpmmpmmppmmmmpStage0Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmmppmmmmpStage0Signs_checked bittt_node_rpmmpmmppmmmmpStage0Area_checked (bittt_node_rpmmpmmppmmmmpStage0Records_eq ▸ bittt_node_rpmmpmmppmmmmpStage0Coordinate_checked)

def bittt_node_rpmmpmmppmmmmpStage1Input : Box := [((mkRat (347) 500), (mkRat (88909) 100000)), ((mkRat (347) 500), (mkRat (88909) 100000)), ((mkRat (52161) 500000), (mkRat (181299) 1000000)), ((mkRat (143303) 1000000), (mkRat (98717) 250000)), ((mkRat (209969) 500000), (mkRat (130093) 200000)), ((mkRat (4271) 31250), (mkRat (367251) 1000000)), ((mkRat (16771) 100000), (mkRat (446513) 1000000)), ((mkRat (523701) 1000000), (mkRat (158751) 200000)), ((mkRat (869459) 1000000), 1), ((mkRat (399161) 500000), (mkRat (873651) 1000000)), ((mkRat (328993) 500000), (mkRat (439677) 500000)), ((mkRat (924671) 1000000), 1), ((mkRat (105727) 200000), (mkRat (34363) 40000)), ((mkRat (383649) 1000000), (mkRat (175457) 250000))]

def bittt_node_rpmmpmmppmmmmpStage1Facts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))

def bittt_node_rpmmpmmppmmmmpStage1SignData1 : List SignStep := (bittt_node_rpmmpmmppmmmmpStage1.signs.drop 0).take 8
def bittt_node_rpmmpmmppmmmmpStage1Facts1 : List SFact := bittt_node_rpmmpmmppmmmmpStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmpStage1Facts0
theorem bittt_node_rpmmpmmppmmmmpStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts0 bittt_node_rpmmpmmppmmmmpStage1SignData1 = some bittt_node_rpmmpmmppmmmmpStage1Facts1 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage1SignData2 : List SignStep := (bittt_node_rpmmpmmppmmmmpStage1.signs.drop 8).take 8
def bittt_node_rpmmpmmppmmmmpStage1Facts2 : List SFact := bittt_node_rpmmpmmppmmmmpStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmpStage1Facts1
theorem bittt_node_rpmmpmmppmmmmpStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts1 bittt_node_rpmmpmmppmmmmpStage1SignData2 = some bittt_node_rpmmpmmppmmmmpStage1Facts2 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage1SignData3 : List SignStep := (bittt_node_rpmmpmmppmmmmpStage1.signs.drop 16).take 8
def bittt_node_rpmmpmmppmmmmpStage1Facts3 : List SFact := bittt_node_rpmmpmmppmmmmpStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmpStage1Facts2
theorem bittt_node_rpmmpmmppmmmmpStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts2 bittt_node_rpmmpmmppmmmmpStage1SignData3 = some bittt_node_rpmmpmmppmmmmpStage1Facts3 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage1SignData4 : List SignStep := (bittt_node_rpmmpmmppmmmmpStage1.signs.drop 24).take 8
def bittt_node_rpmmpmmppmmmmpStage1Facts4 : List SFact := bittt_node_rpmmpmmppmmmmpStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmpStage1Facts3
theorem bittt_node_rpmmpmmppmmmmpStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts3 bittt_node_rpmmpmmppmmmmpStage1SignData4 = some bittt_node_rpmmpmmppmmmmpStage1Facts4 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage1SignData5 : List SignStep := (bittt_node_rpmmpmmppmmmmpStage1.signs.drop 32).take 8
def bittt_node_rpmmpmmppmmmmpStage1Facts5 : List SFact := bittt_node_rpmmpmmppmmmmpStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmpStage1Facts4
theorem bittt_node_rpmmpmmppmmmmpStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts4 bittt_node_rpmmpmmppmmmmpStage1SignData5 = some bittt_node_rpmmpmmppmmmmpStage1Facts5 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage1SignData6 : List SignStep := (bittt_node_rpmmpmmppmmmmpStage1.signs.drop 40).take 1
def bittt_node_rpmmpmmppmmmmpStage1Facts6 : List SFact := bittt_node_rpmmpmmppmmmmpStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmpStage1Facts5
theorem bittt_node_rpmmpmmppmmmmpStage1Signs6_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts5 bittt_node_rpmmpmmppmmmmpStage1SignData6 = some bittt_node_rpmmpmmppmmmmpStage1Facts6 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts0 bittt_node_rpmmpmmppmmmmpStage1.signs = some bittt_node_rpmmpmmppmmmmpStage1Facts6 := by
  let chunks := bittt_node_rpmmpmmppmmmmpStage1SignData1 ++ (bittt_node_rpmmpmmppmmmmpStage1SignData2 ++ (bittt_node_rpmmpmmppmmmmpStage1SignData3 ++ (bittt_node_rpmmpmmppmmmmpStage1SignData4 ++ (bittt_node_rpmmpmmppmmmmpStage1SignData5 ++ (bittt_node_rpmmpmmppmmmmpStage1SignData6)))))
  have hSteps : chunks = bittt_node_rpmmpmmppmmmmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts0 steps = some bittt_node_rpmmpmmppmmmmpStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rpmmpmmppmmmmpStage1Signs1_checked (replaySigns_compose bittt_node_rpmmpmmppmmmmpStage1Signs2_checked (replaySigns_compose bittt_node_rpmmpmmppmmmmpStage1Signs3_checked (replaySigns_compose bittt_node_rpmmpmmppmmmmpStage1Signs4_checked (replaySigns_compose bittt_node_rpmmpmmppmmmmpStage1Signs5_checked (bittt_node_rpmmpmmppmmmmpStage1Signs6_checked))))))

theorem bittt_node_rpmmpmmppmmmmpStage1Seeds0_checked :
    (listSlice bittt_node_rpmmpmmppmmmmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Seeds1_checked :
    (listSlice bittt_node_rpmmpmmppmmmmpStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Seeds2_checked :
    (listSlice bittt_node_rpmmpmmppmmmmpStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Seeds3_checked :
    (listSlice bittt_node_rpmmpmmppmmmmpStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Seeds4_checked :
    (listSlice bittt_node_rpmmpmmppmmmmpStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Seeds5_checked :
    (listSlice bittt_node_rpmmpmmppmmmmpStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Seeds6_checked :
    (listSlice bittt_node_rpmmpmmppmmmmpStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Seeds7_checked :
    (listSlice bittt_node_rpmmpmmppmmmmpStage1.area.seeds (56,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Seeds_checked : bittt_node_rpmmpmmppmmmmpStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmmpStage1Seeds0_checked, bittt_node_rpmmpmmppmmmmpStage1Seeds1_checked, bittt_node_rpmmpmmppmmmmpStage1Seeds2_checked, bittt_node_rpmmpmmppmmmmpStage1Seeds3_checked, bittt_node_rpmmpmmppmmmmpStage1Seeds4_checked, bittt_node_rpmmpmmppmmmmpStage1Seeds5_checked, bittt_node_rpmmpmmppmmmmpStage1Seeds6_checked, bittt_node_rpmmpmmppmmmmpStage1Seeds7_checked]

def bittt_node_rpmmpmmppmmmmpStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (49726141) 500000000))⟩,
    ⟨15, true, ((mkRat (72859243) 250000000))⟩,
    ⟨17, true, ((mkRat (301702273) 500000000))⟩,
    ⟨18, true, ((mkRat (114160571) 250000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨27, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (232102706617) 250000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (131120544233) 250000000000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (8486159349) 50000000000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (40617056871) 250000000000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨259, true, ((mkRat (93) 1000))⟩,
    ⟨279, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (7904810281) 10000000000))⟩,
    ⟨13, false, ((mkRat (88909) 100000))⟩,
    ⟨19, false, ((mkRat (3055179967) 4000000000))⟩,
    ⟨23, false, ((mkRat (16119112791) 100000000000))⟩,
    ⟨24, false, ((mkRat (88909) 100000))⟩,
    ⟨27, false, ((mkRat (77675436759) 100000000000))⟩,
    ⟨34, false, ((mkRat (492525172217) 500000000000))⟩,
    ⟨37, false, ((mkRat (391473649101) 500000000000))⟩,
    ⟨38, false, ((mkRat (232839396127) 250000000000))⟩,
    ⟨45, false, ((mkRat (19714984137) 31250000000))⟩,
    ⟨134, false, ((mkRat (67355621563) 125000000000))⟩,
    ⟨137, false, ((mkRat (769329) 1000000))⟩,
    ⟨138, false, ((mkRat (206133927003) 250000000000))⟩,
    ⟨145, false, ((mkRat (26194580169) 62500000000))⟩,
    ⟨157, false, ((mkRat (372967288609) 500000000000))⟩,
    ⟨158, false, ((mkRat (366892425561) 500000000000))⟩,
    ⟨178, false, ((mkRat (59339396127) 250000000000))⟩,
    ⟨347, false, ((mkRat (659081846313) 1000000000000))⟩,
    ⟨357, false, ((mkRat (223129259199) 500000000000))⟩,
    ⟨29, false, ((mkRat (118151) 200000))⟩,
    ⟨346, false, ((mkRat (70569) 200000))⟩,
    ⟨57, true, ((mkRat (27239) 250000))⟩,
    ⟨25, true, ((mkRat (5961) 62500))⟩,
    ⟨57, true, ((mkRat (31067) 250000))⟩,
    ⟨135, true, ((mkRat (144223) 1000000))⟩,
    ⟨134, true, ((mkRat (282151) 1000000))⟩,
    ⟨147, true, ((mkRat (1101) 10000))⟩,
    ⟨345, true, ((mkRat (90057) 500000))⟩,
    ⟨139, true, ((mkRat (36359) 250000))⟩,
    ⟨379, true, ((mkRat (48579) 500000))⟩,
    ⟨123, true, ((mkRat (34937) 200000))⟩,
    ⟨346, true, ((mkRat (163411) 1000000))⟩,
    ⟨45, true, ((mkRat (11687) 40000))⟩,
    ⟨78, true, ((mkRat (85967) 500000))⟩,
    ⟨178, true, ((mkRat (56731) 500000))⟩,
    ⟨348, true, ((mkRat (308357) 1000000))⟩,
    ⟨245, true, ((mkRat (3887) 25000))⟩,
    ⟨135, true, ((mkRat (183283) 1000000))⟩,
    ⟨56, true, ((mkRat (100919) 500000))⟩,
    ⟨89, true, ((mkRat (20029) 100000))⟩,
    ⟨257, true, ((mkRat (105079) 500000))⟩,
    ⟨179, true, ((mkRat (93117) 500000))⟩,
    ⟨479, true, ((mkRat (152601) 1000000))⟩,
    ⟨17, true, ((mkRat (151263) 250000))⟩,
    ⟨29, true, ((mkRat (8793) 31250))⟩,
    ⟨48, true, ((mkRat (30541) 100000))⟩,
    ⟨45, true, ((mkRat (193919) 500000))⟩,
    ⟨134, true, ((mkRat (349411) 1000000))⟩,
    ⟨347, true, ((mkRat (342759) 1000000))⟩,
    ⟨237, true, ((mkRat (11629) 125000))⟩,
    ⟨39, true, ((mkRat (4497) 15625))⟩,
    ⟨345, true, ((mkRat (4299) 15625))⟩,
    ⟨357, true, ((mkRat (47249) 200000))⟩,
    ⟨359, true, ((mkRat (127067) 1000000))⟩,
    ⟨39, false, ((mkRat (58433) 100000))⟩,
    ⟨25, true, ((mkRat (102137) 1000000))⟩,
    ⟨45, false, ((mkRat (123383) 200000))⟩,
    ⟨379, true, ((mkRat (98037) 1000000))⟩,
    ⟨246, true, ((mkRat (128059) 1000000))⟩,
    ⟨346, true, ((mkRat (90717) 500000))⟩,
    ⟨367, true, ((mkRat (3401) 10000))⟩,
    ⟨256, true, ((mkRat (53581) 500000))⟩,
    ⟨468, true, ((mkRat (119033) 1000000))⟩,
    ⟨489, true, ((mkRat (36283) 250000))⟩,
    ⟨367, true, ((mkRat (180727) 500000))⟩,
    ⟨36, false, ((mkRat (710617) 1000000))⟩,
    ⟨39, true, ((mkRat (313067) 1000000))⟩,
    ⟨348, true, ((mkRat (82783) 250000))⟩,
    ⟨234, true, ((mkRat (40641) 250000))⟩,
    ⟨379, true, ((mkRat (100559) 1000000))⟩,
    ⟨123, true, ((mkRat (91419) 500000))⟩,
    ⟨78, true, ((mkRat (175493) 1000000))⟩,
    ⟨245, true, ((mkRat (21117) 125000))⟩,
    ⟨135, true, ((mkRat (187273) 1000000))⟩,
    ⟨56, true, ((mkRat (219037) 1000000))⟩,
    ⟨257, true, ((mkRat (215607) 1000000))⟩,
    ⟨467, true, ((mkRat (13217) 100000))⟩,
    ⟨246, true, ((mkRat (32471) 250000))⟩,
    ⟨356, true, ((mkRat (80839) 500000))⟩,
    ⟨479, true, ((mkRat (31749) 200000))⟩,
    ⟨26, false, ((mkRat (333103) 500000))⟩,
    ⟨48, true, ((mkRat (65637) 200000))⟩,
    ⟨36, true, ((mkRat (94743) 200000))⟩,
    ⟨45, true, ((mkRat (405037) 1000000))⟩,
    ⟨347, true, ((mkRat (22019) 62500))⟩,
    ⟨357, true, ((mkRat (120693) 500000))⟩,
    ⟨359, true, ((mkRat (67407) 500000))⟩,
    ⟨345, true, ((mkRat (144323) 500000))⟩,
    ⟨15, true, ((mkRat (294751) 1000000))⟩,
    ⟨45, false, ((mkRat (120681) 200000))⟩,
    ⟨345, false, ((mkRat (243507) 500000))⟩,
    ⟨26, false, ((mkRat (656609) 1000000))⟩,
    ⟨489, true, ((mkRat (37873) 250000))⟩,
    ⟨246, true, ((mkRat (133) 1000))⟩,
    ⟨346, true, ((mkRat (187579) 1000000))⟩,
    ⟨369, true, ((mkRat (66681) 500000))⟩,
    ⟨256, true, ((mkRat (107821) 1000000))⟩,
    ⟨367, true, ((mkRat (11451) 31250))⟩,
    ⟨36, false, ((mkRat (88059) 125000))⟩,
    ⟨39, true, ((mkRat (160407) 500000))⟩,
    ⟨348, true, ((mkRat (84373) 250000))⟩,
    ⟨379, true, ((mkRat (101333) 1000000))⟩,
    ⟨123, true, ((mkRat (18367) 100000))⟩,
    ⟨25, true, ((mkRat (21921) 200000))⟩,
    ⟨245, true, ((mkRat (17193) 100000))⟩,
    ⟨135, true, ((mkRat (191189) 1000000))⟩,
    ⟨56, true, ((mkRat (222681) 1000000))⟩,
    ⟨257, true, ((mkRat (221437) 1000000))⟩,
    ⟨356, true, ((mkRat (163033) 1000000))⟩,
    ⟨479, true, ((mkRat (2533) 15625))⟩,
    ⟨48, true, ((mkRat (66909) 200000))⟩,
    ⟨36, true, ((mkRat (239357) 500000))⟩,
    ⟨45, true, ((mkRat (408681) 1000000))⟩,
    ⟨347, true, ((mkRat (71289) 200000))⟩,
    ⟨357, true, ((mkRat (247063) 1000000))⟩,
    ⟨345, true, ((mkRat (146249) 500000))⟩,
    ⟨359, true, ((mkRat (68573) 500000))⟩,
    ⟨15, true, ((mkRat (148659) 500000))⟩,
    ⟨45, false, ((mkRat (599553) 1000000))⟩,
    ⟨345, false, ((mkRat (48337) 100000))⟩,
    ⟨26, false, ((mkRat (651063) 1000000))⟩,
    ⟨489, true, ((mkRat (153303) 1000000))⟩,
    ⟨246, true, ((mkRat (134319) 1000000))⟩,
    ⟨346, true, ((mkRat (189381) 1000000))⟩,
    ⟨369, true, ((mkRat (27037) 200000))⟩,
    ⟨256, true, ((mkRat (54263) 500000))⟩,
    ⟨367, true, ((mkRat (92627) 250000))⟩,
    ⟨36, false, ((mkRat (70267) 100000))⟩,
    ⟨39, true, ((mkRat (161573) 500000))⟩,
    ⟨348, true, ((mkRat (339303) 1000000))⟩,
    ⟨379, true, ((mkRat (50783) 500000))⟩,
    ⟨123, true, ((mkRat (92243) 500000))⟩,
    ⟨25, true, ((mkRat (111709) 1000000))⟩,
    ⟨245, true, ((mkRat (173477) 1000000))⟩,
    ⟨135, true, ((mkRat (192317) 1000000))⟩,
    ⟨56, true, ((mkRat (44701) 200000))⟩,
    ⟨257, true, ((mkRat (223079) 1000000))⟩,
    ⟨356, true, ((mkRat (163919) 1000000))⟩,
    ⟨479, true, ((mkRat (163069) 1000000))⟩,
    ⟨48, true, ((mkRat (84089) 250000))⟩,
    ⟨36, true, ((mkRat (60053) 125000))⟩,
    ⟨45, true, ((mkRat (81901) 200000))⟩,
    ⟨347, true, ((mkRat (71527) 200000))⟩,
    ⟨357, true, ((mkRat (248663) 1000000))⟩,
    ⟨345, true, ((mkRat (36853) 125000))⟩,
    ⟨359, true, ((mkRat (138601) 1000000))⟩,
    ⟨15, true, ((mkRat (297899) 1000000))⟩,
    ⟨45, false, ((mkRat (597227) 1000000))⟩,
    ⟨345, false, ((mkRat (241273) 500000))⟩,
    ⟨357, false, ((mkRat (445767) 1000000))⟩,
    ⟨26, false, ((mkRat (162359) 250000))⟩,
    ⟨489, true, ((mkRat (6153) 40000))⟩,
    ⟨346, true, ((mkRat (190481) 1000000))⟩,
    ⟨369, true, ((mkRat (135939) 1000000))⟩,
    ⟨256, true, ((mkRat (27181) 250000))⟩,
    ⟨367, true, ((mkRat (185831) 500000))⟩,
    ⟨24, true, ((mkRat (694691) 1000000))⟩,
    ⟨36, false, ((mkRat (70157) 100000))⟩,
    ⟨39, true, ((mkRat (324601) 1000000))⟩,
    ⟨348, true, ((mkRat (13593) 40000))⟩,
    ⟨379, true, ((mkRat (101711) 1000000))⟩,
    ⟨123, true, ((mkRat (7397) 40000))⟩,
    ⟨246, true, ((mkRat (13519) 100000))⟩,
    ⟨25, true, ((mkRat (28089) 250000))⟩,
    ⟨245, true, ((mkRat (87063) 500000))⟩,
    ⟨135, true, ((mkRat (19269) 100000))⟩,
    ⟨56, true, ((mkRat (6991) 31250))⟩,
    ⟨257, true, ((mkRat (6987) 31250))⟩,
    ⟨356, true, ((mkRat (41041) 250000))⟩,
    ⟨479, true, ((mkRat (163371) 1000000))⟩,
    ⟨24, true, ((mkRat (695987) 1000000))⟩,
    ⟨48, true, ((mkRat (168439) 500000))⟩,
    ⟨36, true, ((mkRat (120219) 250000))⟩,
    ⟨45, true, ((mkRat (25607) 62500))⟩,
    ⟨347, true, ((mkRat (179041) 500000))⟩,
    ⟨13, true, ((mkRat (695987) 1000000))⟩,
    ⟨357, true, ((mkRat (49831) 200000))⟩,
    ⟨345, true, ((mkRat (147803) 500000))⟩,
    ⟨359, true, ((mkRat (139201) 1000000))⟩,
    ⟨15, true, ((mkRat (298871) 1000000))⟩,
    ⟨45, false, ((mkRat (119289) 200000))⟩,
    ⟨345, false, ((mkRat (482339) 1000000))⟩,
    ⟨357, false, ((mkRat (222801) 500000))⟩,
    ⟨26, false, ((mkRat (162111) 250000))⟩,
    ⟨489, true, ((mkRat (77) 500))⟩,
    ⟨346, true, ((mkRat (190853) 1000000))⟩,
    ⟨369, true, ((mkRat (27263) 200000))⟩,
    ⟨256, true, ((mkRat (21757) 200000))⟩,
    ⟨367, true, ((mkRat (74407) 200000))⟩,
    ⟨24, true, ((mkRat (348097) 500000))⟩,
    ⟨36, false, ((mkRat (350599) 500000))⟩,
    ⟨39, true, ((mkRat (325201) 1000000))⟩,
    ⟨348, true, ((mkRat (17) 50))⟩,
    ⟨379, true, ((mkRat (101771) 1000000))⟩,
    ⟨123, true, ((mkRat (185071) 1000000))⟩,
    ⟨246, true, ((mkRat (135703) 1000000))⟩,
    ⟨25, true, ((mkRat (11257) 100000))⟩,
    ⟨245, true, ((mkRat (5449) 31250))⟩,
    ⟨135, true, ((mkRat (241) 1250))⟩,
    ⟨56, true, ((mkRat (224109) 1000000))⟩,
    ⟨257, true, ((mkRat (223751) 1000000))⟩,
    ⟨356, true, ((mkRat (1643) 10000))⟩,
    ⟨479, true, ((mkRat (163467) 1000000))⟩,
    ⟨17, true, ((mkRat (607039) 1000000))⟩,
    ⟨24, true, ((mkRat (13933) 20000))⟩,
    ⟨48, true, ((mkRat (337053) 1000000))⟩,
    ⟨36, true, ((mkRat (481409) 1000000))⟩,
    ⟨45, true, ((mkRat (410109) 1000000))⟩,
    ⟨347, true, ((mkRat (179119) 500000))⟩,
    ⟨13, true, ((mkRat (13933) 20000))⟩,
    ⟨357, true, ((mkRat (249317) 1000000))⟩,
    ⟨345, true, ((mkRat (59191) 200000))⟩,
    ⟨359, true, ((mkRat (69737) 500000))⟩,
    ⟨15, true, ((mkRat (299427) 1000000))⟩,
    ⟨45, false, ((mkRat (9314) 15625))⟩,
    ⟨345, false, ((mkRat (240971) 500000))⟩,
    ⟨357, false, ((mkRat (445287) 1000000))⟩,
    ⟨26, false, ((mkRat (162027) 250000))⟩,
    ⟨489, true, ((mkRat (77031) 500000))⟩,
    ⟨346, true, ((mkRat (191019) 1000000))⟩,
    ⟨369, true, ((mkRat (136477) 1000000))⟩,
    ⟨256, true, ((mkRat (21761) 200000))⟩,
    ⟨367, true, ((mkRat (1163) 3125))⟩,
    ⟨24, true, ((mkRat (697047) 1000000))⟩,
    ⟨36, false, ((mkRat (87629) 125000))⟩,
    ⟨39, true, ((mkRat (162737) 500000))⟩,
    ⟨348, true, ((mkRat (170031) 500000))⟩,
    ⟨379, true, ((mkRat (50899) 500000))⟩,
    ⟨123, true, ((mkRat (7409) 40000))⟩,
    ⟨246, true, ((mkRat (135953) 1000000))⟩,
    ⟨25, true, ((mkRat (56393) 500000))⟩,
    ⟨245, true, ((mkRat (174469) 1000000))⟩,
    ⟨135, true, ((mkRat (96477) 500000))⟩,
    ⟨56, true, ((mkRat (224319) 1000000))⟩,
    ⟨257, true, ((mkRat (3502) 15625))⟩,
    ⟨356, true, ((mkRat (4109) 25000))⟩,
    ⟨479, true, ((mkRat (81751) 500000))⟩,
    ⟨17, true, ((mkRat (303851) 500000))⟩,
    ⟨24, true, ((mkRat (174341) 250000))⟩,
    ⟨48, true, ((mkRat (67423) 200000))⟩,
    ⟨36, true, ((mkRat (481679) 1000000))⟩,
    ⟨45, true, ((mkRat (410319) 1000000))⟩,
    ⟨347, true, ((mkRat (3583) 10000))⟩,
    ⟨13, true, ((mkRat (174341) 250000))⟩,
    ⟨357, true, ((mkRat (124741) 500000))⟩,
    ⟨345, true, ((mkRat (148043) 500000))⟩,
    ⟨359, true, ((mkRat (139593) 1000000))⟩,
    ⟨15, true, ((mkRat (299873) 1000000))⟩,
    ⟨45, false, ((mkRat (119193) 200000))⟩,
    ⟨345, false, ((mkRat (120433) 250000))⟩,
    ⟨357, false, ((mkRat (1391) 3125))⟩,
    ⟨26, false, ((mkRat (323979) 500000))⟩,
    ⟨489, true, ((mkRat (77043) 500000))⟩,
    ⟨346, true, ((mkRat (95541) 500000))⟩,
    ⟨369, true, ((mkRat (34137) 250000))⟩,
    ⟨256, true, ((mkRat (108851) 1000000))⟩,
    ⟨367, true, ((mkRat (74453) 200000))⟩,
    ⟨24, true, ((mkRat (348787) 500000))⟩,
    ⟨36, false, ((mkRat (700969) 1000000))⟩,
    ⟨39, true, ((mkRat (325593) 1000000))⟩,
    ⟨348, true, ((mkRat (170043) 500000))⟩,
    ⟨379, true, ((mkRat (10181) 100000))⟩,
    ⟨123, true, ((mkRat (185327) 1000000))⟩,
    ⟨246, true, ((mkRat (136081) 1000000))⟩,
    ⟨25, true, ((mkRat (22579) 200000))⟩,
    ⟨245, true, ((mkRat (87281) 500000))⟩,
    ⟨135, true, ((mkRat (38609) 200000))⟩,
    ⟨56, true, ((mkRat (112247) 500000))⟩,
    ⟨257, true, ((mkRat (112141) 500000))⟩,
    ⟨356, true, ((mkRat (4111) 25000))⟩,
    ⟨479, true, ((mkRat (40879) 250000))⟩,
    ⟨17, true, ((mkRat (19013) 31250))⟩,
    ⟨24, true, ((mkRat (43611) 62500))⟩,
    ⟨48, true, ((mkRat (337139) 1000000))⟩,
    ⟨36, true, ((mkRat (240967) 500000))⟩,
    ⟨45, true, ((mkRat (205247) 500000))⟩,
    ⟨347, true, ((mkRat (179163) 500000))⟩,
    ⟨13, true, ((mkRat (43611) 62500))⟩,
    ⟨357, true, ((mkRat (62391) 250000))⟩,
    ⟨345, true, ((mkRat (296187) 1000000))⟩,
    ⟨359, true, ((mkRat (6983) 50000))⟩,
    ⟨15, true, ((mkRat (300169) 1000000))⟩,
    ⟨45, false, ((mkRat (74483) 125000))⟩,
    ⟨345, false, ((mkRat (481557) 1000000))⟩,
    ⟨357, false, ((mkRat (444981) 1000000))⟩,
    ⟨26, false, ((mkRat (647901) 1000000))⟩,
    ⟨489, true, ((mkRat (30819) 200000))⟩,
    ⟨346, true, ((mkRat (19113) 100000))⟩,
    ⟨369, true, ((mkRat (17073) 125000))⟩,
    ⟨256, true, ((mkRat (108869) 1000000))⟩,
    ⟨367, true, ((mkRat (372317) 1000000))⟩,
    ⟨24, true, ((mkRat (697951) 1000000))⟩,
    ⟨36, false, ((mkRat (700921) 1000000))⟩,
    ⟨39, true, ((mkRat (16283) 50000))⟩,
    ⟨348, true, ((mkRat (68019) 200000))⟩,
    ⟨379, true, ((mkRat (101817) 1000000))⟩,
    ⟨123, true, ((mkRat (46351) 250000))⟩,
    ⟨246, true, ((mkRat (68089) 500000))⟩,
    ⟨25, true, ((mkRat (28247) 250000))⟩,
    ⟨245, true, ((mkRat (174611) 1000000))⟩,
    ⟨135, true, ((mkRat (193117) 1000000))⟩,
    ⟨56, true, ((mkRat (7019) 31250))⟩,
    ⟨257, true, ((mkRat (224429) 1000000))⟩,
    ⟨479, true, ((mkRat (81761) 500000))⟩,
    ⟨17, true, ((mkRat (152207) 250000))⟩,
    ⟨18, true, ((mkRat (230209) 500000))⟩,
    ⟨24, true, ((mkRat (698093) 1000000))⟩,
    ⟨45, true, ((mkRat (25663) 62500))⟩,
    ⟨347, true, ((mkRat (358339) 1000000))⟩,
    ⟨13, true, ((mkRat (698093) 1000000))⟩,
    ⟨357, true, ((mkRat (49927) 200000))⟩,
    ⟨345, true, ((mkRat (296233) 1000000))⟩,
    ⟨359, true, ((mkRat (27939) 200000))⟩,
    ⟨45, false, ((mkRat (297909) 500000))⟩,
    ⟨345, false, ((mkRat (481443) 1000000))⟩,
    ⟨357, false, ((mkRat (44489) 100000))⟩,
    ⟨346, true, ((mkRat (11947) 62500))⟩,
    ⟨16, true, ((mkRat (78993) 500000))⟩,
    ⟨256, true, ((mkRat (108887) 1000000))⟩,
    ⟨367, true, ((mkRat (372359) 1000000))⟩,
    ⟨24, true, ((mkRat (698207) 1000000))⟩,
    ⟨36, false, ((mkRat (700899) 1000000))⟩,
    ⟨39, true, ((mkRat (65139) 200000))⟩,
    ⟨134, true, ((mkRat (5893) 15625))⟩,
    ⟨379, true, ((mkRat (5091) 50000))⟩,
    ⟨123, true, ((mkRat (185457) 1000000))⟩,
    ⟨246, true, ((mkRat (34059) 250000))⟩,
    ⟨25, true, ((mkRat (56523) 500000))⟩,
    ⟨245, true, ((mkRat (21831) 125000))⟩,
    ⟨135, true, ((mkRat (38633) 200000))⟩,
    ⟨56, true, ((mkRat (22469) 100000))⟩,
    ⟨126, true, ((mkRat (112253) 1000000))⟩,
    ⟨179, true, ((mkRat (189341) 1000000))⟩,
    ⟨17, true, ((mkRat (121829) 200000))⟩,
    ⟨24, true, ((mkRat (349151) 500000))⟩,
    ⟨45, true, ((mkRat (41069) 100000))⟩,
    ⟨124, true, ((mkRat (341489) 1000000))⟩,
    ⟨13, true, ((mkRat (349151) 500000))⟩,
    ⟨16, true, ((mkRat (3161) 20000))⟩]
theorem bittt_node_rpmmpmmppmmmmpStage1Records_eq : bittt_node_rpmmpmmppmmmmpStage1Records = bittt_node_rpmmpmmppmmmmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmmppmmmmpStage1Area0_checked :
    bittt_node_rpmmpmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 bittt_node_rpmmpmmppmmmmpStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Area1_checked :
    bittt_node_rpmmpmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 bittt_node_rpmmpmmppmmmmpStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Area2_checked :
    bittt_node_rpmmpmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 bittt_node_rpmmpmmppmmmmpStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Area3_checked :
    bittt_node_rpmmpmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 bittt_node_rpmmpmmppmmmmpStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Area4_checked :
    bittt_node_rpmmpmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 bittt_node_rpmmpmmppmmmmpStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Area5_checked :
    bittt_node_rpmmpmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 bittt_node_rpmmpmmppmmmmpStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Area6_checked :
    bittt_node_rpmmpmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 bittt_node_rpmmpmmppmmmmpStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Area7_checked :
    bittt_node_rpmmpmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 bittt_node_rpmmpmmppmmmmpStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Area8_checked :
    bittt_node_rpmmpmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 bittt_node_rpmmpmmppmmmmpStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Area9_checked :
    bittt_node_rpmmpmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 bittt_node_rpmmpmmppmmmmpStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Area10_checked :
    bittt_node_rpmmpmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 bittt_node_rpmmpmmppmmmmpStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Area11_checked :
    bittt_node_rpmmpmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 bittt_node_rpmmpmmppmmmmpStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Area12_checked :
    bittt_node_rpmmpmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 bittt_node_rpmmpmmppmmmmpStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Area13_checked :
    bittt_node_rpmmpmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 bittt_node_rpmmpmmppmmmmpStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Area14_checked :
    bittt_node_rpmmpmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 bittt_node_rpmmpmmppmmmmpStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Area15_checked :
    bittt_node_rpmmpmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 bittt_node_rpmmpmmppmmmmpStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Area16_checked :
    bittt_node_rpmmpmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 bittt_node_rpmmpmmppmmmmpStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Area17_checked :
    bittt_node_rpmmpmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 bittt_node_rpmmpmmppmmmmpStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Area18_checked :
    bittt_node_rpmmpmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 bittt_node_rpmmpmmppmmmmpStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Area19_checked :
    bittt_node_rpmmpmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 bittt_node_rpmmpmmppmmmmpStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Area20_checked :
    bittt_node_rpmmpmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 bittt_node_rpmmpmmppmmmmpStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Area21_checked :
    bittt_node_rpmmpmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 bittt_node_rpmmpmmppmmmmpStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Area22_checked :
    bittt_node_rpmmpmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 bittt_node_rpmmpmmppmmmmpStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Area23_checked :
    bittt_node_rpmmpmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 bittt_node_rpmmpmmppmmmmpStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Area24_checked :
    bittt_node_rpmmpmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 bittt_node_rpmmpmmppmmmmpStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Area25_checked :
    bittt_node_rpmmpmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 bittt_node_rpmmpmmppmmmmpStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Area26_checked :
    bittt_node_rpmmpmmppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 bittt_node_rpmmpmmppmmmmpStage1Records (312,8) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Area_checked :
    bittt_node_rpmmpmmppmmmmpStage1.area.check .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmmppmmmmpStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 8)] bittt_node_rpmmpmmppmmmmpStage1Records_eq (by decide +kernel) bittt_node_rpmmpmmppmmmmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmmpStage1Area0_checked, bittt_node_rpmmpmmppmmmmpStage1Area1_checked, bittt_node_rpmmpmmppmmmmpStage1Area2_checked, bittt_node_rpmmpmmppmmmmpStage1Area3_checked, bittt_node_rpmmpmmppmmmmpStage1Area4_checked, bittt_node_rpmmpmmppmmmmpStage1Area5_checked, bittt_node_rpmmpmmppmmmmpStage1Area6_checked, bittt_node_rpmmpmmppmmmmpStage1Area7_checked, bittt_node_rpmmpmmppmmmmpStage1Area8_checked, bittt_node_rpmmpmmppmmmmpStage1Area9_checked, bittt_node_rpmmpmmppmmmmpStage1Area10_checked, bittt_node_rpmmpmmppmmmmpStage1Area11_checked, bittt_node_rpmmpmmppmmmmpStage1Area12_checked, bittt_node_rpmmpmmppmmmmpStage1Area13_checked, bittt_node_rpmmpmmppmmmmpStage1Area14_checked, bittt_node_rpmmpmmppmmmmpStage1Area15_checked, bittt_node_rpmmpmmppmmmmpStage1Area16_checked, bittt_node_rpmmpmmppmmmmpStage1Area17_checked, bittt_node_rpmmpmmppmmmmpStage1Area18_checked, bittt_node_rpmmpmmppmmmmpStage1Area19_checked, bittt_node_rpmmpmmppmmmmpStage1Area20_checked, bittt_node_rpmmpmmppmmmmpStage1Area21_checked, bittt_node_rpmmpmmppmmmmpStage1Area22_checked, bittt_node_rpmmpmmppmmmmpStage1Area23_checked, bittt_node_rpmmpmmppmmmmpStage1Area24_checked, bittt_node_rpmmpmmppmmmmpStage1Area25_checked, bittt_node_rpmmpmmppmmmmpStage1Area26_checked]

theorem bittt_node_rpmmpmmppmmmmpStage1Factors0_checked :
    (listSlice bittt_node_rpmmpmmppmmmmpStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 bittt_node_rpmmpmmppmmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Factors1_checked :
    (listSlice bittt_node_rpmmpmmppmmmmpStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 bittt_node_rpmmpmmppmmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Factors2_checked :
    (listSlice bittt_node_rpmmpmmppmmmmpStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 bittt_node_rpmmpmmppmmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Factors3_checked :
    (listSlice bittt_node_rpmmpmmppmmmmpStage1.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 bittt_node_rpmmpmmppmmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Factors_checked : bittt_node_rpmmpmmppmmmmpStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 bittt_node_rpmmpmmppmmmmpStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmmpStage1Factors0_checked, bittt_node_rpmmpmmppmmmmpStage1Factors1_checked, bittt_node_rpmmpmmppmmmmpStage1Factors2_checked, bittt_node_rpmmpmmppmmmmpStage1Factors3_checked]

def bittt_node_rpmmpmmppmmmmpStage1CutData1 : List Cut := (bittt_node_rpmmpmmppmmmmpStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmmpmmppmmmmpStage1CutBox1 : Box := [((mkRat (349151) 500000), (mkRat (88909) 100000)), ((mkRat (794367) 1000000), (mkRat (88909) 100000)), ((mkRat (104601) 1000000), (mkRat (179651) 1000000)), ((mkRat (143303) 1000000), (mkRat (98717) 250000)), ((mkRat (209969) 500000), (mkRat (130093) 200000)), ((mkRat (4271) 31250), (mkRat (367251) 1000000)), ((mkRat (16771) 100000), (mkRat (446513) 1000000)), ((mkRat (523701) 1000000), (mkRat (158751) 200000)), ((mkRat (869459) 1000000), 1), ((mkRat (399161) 500000), (mkRat (873651) 1000000)), ((mkRat (328993) 500000), (mkRat (27471) 31250)), ((mkRat (924671) 1000000), 1), ((mkRat (105727) 200000), (mkRat (34363) 40000)), ((mkRat (383649) 1000000), (mkRat (175457) 250000))]
theorem bittt_node_rpmmpmmppmmmmpStage1Cut1_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1CutData1 = some bittt_node_rpmmpmmppmmmmpStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage1CutData2 : List Cut := (bittt_node_rpmmpmmppmmmmpStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmmpmmppmmmmpStage1CutBox2 : Box := [((mkRat (349151) 500000), (mkRat (444137) 500000)), ((mkRat (794367) 1000000), (mkRat (88909) 100000)), ((mkRat (104601) 1000000), (mkRat (179651) 1000000)), ((mkRat (143303) 1000000), (mkRat (98717) 250000)), ((mkRat (209969) 500000), (mkRat (130093) 200000)), ((mkRat (4271) 31250), (mkRat (367251) 1000000)), ((mkRat (16771) 100000), (mkRat (446513) 1000000)), ((mkRat (523701) 1000000), (mkRat (158751) 200000)), ((mkRat (873589) 1000000), 1), ((mkRat (798601) 1000000), (mkRat (436801) 500000)), ((mkRat (660773) 1000000), (mkRat (27471) 31250)), ((mkRat (924671) 1000000), 1), ((mkRat (105727) 200000), (mkRat (34363) 40000)), ((mkRat (383649) 1000000), (mkRat (175457) 250000))]
theorem bittt_node_rpmmpmmppmmmmpStage1Cut2_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage1CutBox1 bittt_node_rpmmpmmppmmmmpStage1CutData2 = some bittt_node_rpmmpmmppmmmmpStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage1CutData3 : List Cut := (bittt_node_rpmmpmmppmmmmpStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmmpmmppmmmmpStage1CutBox3 : Box := [((mkRat (349151) 500000), (mkRat (444137) 500000)), ((mkRat (794367) 1000000), (mkRat (88909) 100000)), ((mkRat (104601) 1000000), (mkRat (179651) 1000000)), ((mkRat (14889) 100000), (mkRat (98717) 250000)), ((mkRat (209969) 500000), (mkRat (161899) 250000)), ((mkRat (4271) 31250), (mkRat (364121) 1000000)), ((mkRat (177929) 1000000), (mkRat (446513) 1000000)), ((mkRat (523701) 1000000), (mkRat (158751) 200000)), ((mkRat (873589) 1000000), 1), ((mkRat (798601) 1000000), (mkRat (436801) 500000)), ((mkRat (660773) 1000000), (mkRat (27471) 31250)), ((mkRat (924671) 1000000), 1), ((mkRat (536177) 1000000), (mkRat (34363) 40000)), ((mkRat (383649) 1000000), (mkRat (175457) 250000))]
theorem bittt_node_rpmmpmmppmmmmpStage1Cut3_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage1CutBox2 bittt_node_rpmmpmmppmmmmpStage1CutData3 = some bittt_node_rpmmpmmppmmmmpStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage1CutData4 : List Cut := (bittt_node_rpmmpmmppmmmmpStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmmpmmppmmmmpStage1CutBox4 : Box := [((mkRat (349151) 500000), (mkRat (444137) 500000)), ((mkRat (794367) 1000000), (mkRat (88909) 100000)), ((mkRat (104601) 1000000), (mkRat (179651) 1000000)), ((mkRat (14889) 100000), (mkRat (98717) 250000)), ((mkRat (107769) 250000), (mkRat (161899) 250000)), ((mkRat (5477) 40000), (mkRat (364121) 1000000)), ((mkRat (177929) 1000000), (mkRat (218959) 500000)), ((mkRat (531309) 1000000), (mkRat (158751) 200000)), ((mkRat (873589) 1000000), 1), ((mkRat (798601) 1000000), (mkRat (436801) 500000)), ((mkRat (660773) 1000000), (mkRat (27471) 31250)), ((mkRat (924671) 1000000), 1), ((mkRat (536177) 1000000), (mkRat (858449) 1000000)), ((mkRat (383649) 1000000), (mkRat (175457) 250000))]
theorem bittt_node_rpmmpmmppmmmmpStage1Cut4_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage1CutBox3 bittt_node_rpmmpmmppmmmmpStage1CutData4 = some bittt_node_rpmmpmmppmmmmpStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage1CutData5 : List Cut := (bittt_node_rpmmpmmppmmmmpStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmmpmmppmmmmpStage1CutBox5 : Box := [((mkRat (794367) 1000000), (mkRat (444137) 500000)), ((mkRat (794367) 1000000), (mkRat (444137) 500000)), ((mkRat (104601) 1000000), (mkRat (179651) 1000000)), ((mkRat (14889) 100000), (mkRat (98717) 250000)), ((mkRat (107769) 250000), (mkRat (646771) 1000000)), ((mkRat (5477) 40000), (mkRat (364121) 1000000)), ((mkRat (177929) 1000000), (mkRat (218959) 500000)), ((mkRat (531309) 1000000), (mkRat (194893) 250000)), ((mkRat (873589) 1000000), 1), ((mkRat (798601) 1000000), (mkRat (436801) 500000)), ((mkRat (660773) 1000000), (mkRat (27471) 31250)), ((mkRat (924671) 1000000), 1), ((mkRat (536177) 1000000), (mkRat (858449) 1000000)), ((mkRat (383649) 1000000), (mkRat (691067) 1000000))]
theorem bittt_node_rpmmpmmppmmmmpStage1Cut5_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage1CutBox4 bittt_node_rpmmpmmppmmmmpStage1CutData5 = some bittt_node_rpmmpmmppmmmmpStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage1CutData6 : List Cut := (bittt_node_rpmmpmmppmmmmpStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmmpmmppmmmmpStage1CutBox6 : Box := [((mkRat (794367) 1000000), (mkRat (444137) 500000)), ((mkRat (794367) 1000000), (mkRat (444137) 500000)), ((mkRat (104601) 1000000), (mkRat (179651) 1000000)), ((mkRat (14889) 100000), (mkRat (394679) 1000000)), ((mkRat (107769) 250000), (mkRat (646771) 1000000)), ((mkRat (5477) 40000), (mkRat (364121) 1000000)), ((mkRat (177929) 1000000), (mkRat (218959) 500000)), ((mkRat (531309) 1000000), (mkRat (194893) 250000)), ((mkRat (873589) 1000000), 1), ((mkRat (798601) 1000000), (mkRat (174527) 200000)), ((mkRat (660773) 1000000), (mkRat (27471) 31250)), ((mkRat (462983) 500000), 1), ((mkRat (285643) 500000), (mkRat (858449) 1000000)), ((mkRat (77149) 200000), (mkRat (691067) 1000000))]
theorem bittt_node_rpmmpmmppmmmmpStage1Cut6_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage1CutBox5 bittt_node_rpmmpmmppmmmmpStage1CutData6 = some bittt_node_rpmmpmmppmmmmpStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage1CutData7 : List Cut := (bittt_node_rpmmpmmppmmmmpStage1.coordinate.updates.drop 30).take 5
def bittt_node_rpmmpmmppmmmmpStage1CutBox7 : Box := [((mkRat (794367) 1000000), (mkRat (444137) 500000)), ((mkRat (198823) 250000), (mkRat (444137) 500000)), ((mkRat (104697) 1000000), (mkRat (35727) 200000)), ((mkRat (99973) 500000), (mkRat (394679) 1000000)), ((mkRat (107769) 250000), (mkRat (646771) 1000000)), ((mkRat (5477) 40000), (mkRat (364121) 1000000)), ((mkRat (177929) 1000000), (mkRat (218959) 500000)), ((mkRat (531309) 1000000), (mkRat (194893) 250000)), ((mkRat (873589) 1000000), 1), ((mkRat (798601) 1000000), (mkRat (174527) 200000)), ((mkRat (660773) 1000000), (mkRat (878897) 1000000)), ((mkRat (462983) 500000), 1), ((mkRat (285643) 500000), (mkRat (858449) 1000000)), ((mkRat (77149) 200000), (mkRat (691067) 1000000))]
theorem bittt_node_rpmmpmmppmmmmpStage1Cut7_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage1CutBox6 bittt_node_rpmmpmmppmmmmpStage1CutData7 = some bittt_node_rpmmpmmppmmmmpStage1CutBox7 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage1CutData8 : List Cut := (bittt_node_rpmmpmmppmmmmpStage1.coordinate.updates.drop 35).take 5
def bittt_node_rpmmpmmppmmmmpStage1CutBox8 : Box := [((mkRat (794367) 1000000), (mkRat (444137) 500000)), ((mkRat (198823) 250000), (mkRat (444137) 500000)), ((mkRat (104697) 1000000), (mkRat (35727) 200000)), ((mkRat (248697) 1000000), (mkRat (394679) 1000000)), ((mkRat (107769) 250000), (mkRat (646771) 1000000)), ((mkRat (5477) 40000), (mkRat (364121) 1000000)), ((mkRat (177929) 1000000), (mkRat (218959) 500000)), ((mkRat (531309) 1000000), (mkRat (194893) 250000)), ((mkRat (111599) 125000), 1), ((mkRat (798697) 1000000), (mkRat (213107) 250000)), ((mkRat (177029) 250000), (mkRat (878897) 1000000)), ((mkRat (462983) 500000), 1), ((mkRat (285643) 500000), (mkRat (858449) 1000000)), ((mkRat (77149) 200000), (mkRat (691067) 1000000))]
theorem bittt_node_rpmmpmmppmmmmpStage1Cut8_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage1CutBox7 bittt_node_rpmmpmmppmmmmpStage1CutData8 = some bittt_node_rpmmpmmppmmmmpStage1CutBox8 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage1CutData9 : List Cut := (bittt_node_rpmmpmmppmmmmpStage1.coordinate.updates.drop 40).take 5
def bittt_node_rpmmpmmppmmmmpStage1CutBox9 : Box := [((mkRat (794367) 1000000), (mkRat (34927) 40000)), ((mkRat (198823) 250000), (mkRat (444137) 500000)), ((mkRat (104697) 1000000), (mkRat (35727) 200000)), ((mkRat (248697) 1000000), (mkRat (394679) 1000000)), ((mkRat (107769) 250000), (mkRat (321237) 500000)), ((mkRat (5477) 40000), (mkRat (34473) 100000)), ((mkRat (177929) 1000000), (mkRat (218959) 500000)), ((mkRat (531309) 1000000), (mkRat (194893) 250000)), ((mkRat (111599) 125000), 1), ((mkRat (798697) 1000000), (mkRat (213107) 250000)), ((mkRat (710687) 1000000), (mkRat (878897) 1000000)), ((mkRat (236857) 250000), 1), ((mkRat (285643) 500000), (mkRat (858449) 1000000)), ((mkRat (77149) 200000), (mkRat (691067) 1000000))]
theorem bittt_node_rpmmpmmppmmmmpStage1Cut9_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage1CutBox8 bittt_node_rpmmpmmppmmmmpStage1CutData9 = some bittt_node_rpmmpmmppmmmmpStage1CutBox9 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage1CutData10 : List Cut := (bittt_node_rpmmpmmppmmmmpStage1.coordinate.updates.drop 45).take 5
def bittt_node_rpmmpmmppmmmmpStage1CutBox10 : Box := [((mkRat (794367) 1000000), (mkRat (34927) 40000)), ((mkRat (198823) 250000), (mkRat (444137) 500000)), ((mkRat (104697) 1000000), (mkRat (35727) 200000)), ((mkRat (248697) 1000000), (mkRat (394679) 1000000)), ((mkRat (107769) 250000), (mkRat (321237) 500000)), ((mkRat (5477) 40000), (mkRat (34473) 100000)), ((mkRat (90503) 500000), (mkRat (53749) 125000)), ((mkRat (531309) 1000000), (mkRat (194893) 250000)), ((mkRat (111599) 125000), 1), ((mkRat (798697) 1000000), (mkRat (213107) 250000)), ((mkRat (710687) 1000000), (mkRat (878897) 1000000)), ((mkRat (236857) 250000), 1), ((mkRat (76477) 125000), (mkRat (171313) 200000)), ((mkRat (397163) 1000000), (mkRat (691067) 1000000))]
theorem bittt_node_rpmmpmmppmmmmpStage1Cut10_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage1CutBox9 bittt_node_rpmmpmmppmmmmpStage1CutData10 = some bittt_node_rpmmpmmppmmmmpStage1CutBox10 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage1CutData11 : List Cut := (bittt_node_rpmmpmmppmmmmpStage1.coordinate.updates.drop 50).take 5
def bittt_node_rpmmpmmppmmmmpStage1CutBox11 : Box := [((mkRat (794367) 1000000), (mkRat (34927) 40000)), ((mkRat (198823) 250000), (mkRat (444137) 500000)), ((mkRat (104697) 1000000), (mkRat (35727) 200000)), ((mkRat (248697) 1000000), (mkRat (394679) 1000000)), ((mkRat (445043) 1000000), (mkRat (321237) 500000)), ((mkRat (34533) 250000), (mkRat (34473) 100000)), ((mkRat (112567) 500000), (mkRat (53749) 125000)), ((mkRat (295407) 500000), (mkRat (777711) 1000000)), ((mkRat (111599) 125000), 1), ((mkRat (798697) 1000000), (mkRat (213107) 250000)), ((mkRat (710687) 1000000), (mkRat (878897) 1000000)), ((mkRat (236857) 250000), 1), ((mkRat (76477) 125000), (mkRat (171313) 200000)), ((mkRat (397163) 1000000), (mkRat (691067) 1000000))]
theorem bittt_node_rpmmpmmppmmmmpStage1Cut11_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage1CutBox10 bittt_node_rpmmpmmppmmmmpStage1CutData11 = some bittt_node_rpmmpmmppmmmmpStage1CutBox11 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage1CutData12 : List Cut := (bittt_node_rpmmpmmppmmmmpStage1.coordinate.updates.drop 55).take 5
def bittt_node_rpmmpmmppmmmmpStage1CutBox12 : Box := [((mkRat (198823) 250000), (mkRat (34927) 40000)), ((mkRat (198823) 250000), (mkRat (34927) 40000)), ((mkRat (104697) 1000000), (mkRat (35727) 200000)), ((mkRat (248697) 1000000), (mkRat (197307) 500000)), ((mkRat (445043) 1000000), (mkRat (321237) 500000)), ((mkRat (34533) 250000), (mkRat (34473) 100000)), ((mkRat (112567) 500000), (mkRat (53749) 125000)), ((mkRat (295407) 500000), (mkRat (155101) 200000)), ((mkRat (111599) 125000), 1), ((mkRat (798697) 1000000), (mkRat (213107) 250000)), ((mkRat (710687) 1000000), (mkRat (878897) 1000000)), ((mkRat (236857) 250000), 1), ((mkRat (76477) 125000), (mkRat (171313) 200000)), ((mkRat (397163) 1000000), (mkRat (671141) 1000000))]
theorem bittt_node_rpmmpmmppmmmmpStage1Cut12_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage1CutBox11 bittt_node_rpmmpmmppmmmmpStage1CutData12 = some bittt_node_rpmmpmmppmmmmpStage1CutBox12 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage1CutData13 : List Cut := (bittt_node_rpmmpmmppmmmmpStage1.coordinate.updates.drop 60).take 5
def bittt_node_rpmmpmmppmmmmpStage1CutBox13 : Box := [((mkRat (198823) 250000), (mkRat (34927) 40000)), ((mkRat (814881) 1000000), (mkRat (34927) 40000)), ((mkRat (106507) 1000000), (mkRat (35727) 200000)), ((mkRat (248697) 1000000), (mkRat (197307) 500000)), ((mkRat (445043) 1000000), (mkRat (321237) 500000)), ((mkRat (34533) 250000), (mkRat (34473) 100000)), ((mkRat (112567) 500000), (mkRat (53749) 125000)), ((mkRat (295407) 500000), (mkRat (155101) 200000)), ((mkRat (111599) 125000), 1), ((mkRat (798697) 1000000), (mkRat (425829) 500000)), ((mkRat (710687) 1000000), (mkRat (109453) 125000)), ((mkRat (236857) 250000), 1), ((mkRat (76477) 125000), (mkRat (171313) 200000)), ((mkRat (50289) 125000), (mkRat (671141) 1000000))]
theorem bittt_node_rpmmpmmppmmmmpStage1Cut13_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage1CutBox12 bittt_node_rpmmpmmppmmmmpStage1CutData13 = some bittt_node_rpmmpmmppmmmmpStage1CutBox13 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage1CutData14 : List Cut := (bittt_node_rpmmpmmppmmmmpStage1.coordinate.updates.drop 65).take 5
def bittt_node_rpmmpmmppmmmmpStage1CutBox14 : Box := [((mkRat (198823) 250000), (mkRat (34927) 40000)), ((mkRat (814881) 1000000), (mkRat (34927) 40000)), ((mkRat (106507) 1000000), (mkRat (78829) 500000)), ((mkRat (248697) 1000000), (mkRat (197307) 500000)), ((mkRat (445043) 1000000), (mkRat (321237) 500000)), ((mkRat (34533) 250000), (mkRat (34473) 100000)), ((mkRat (112567) 500000), (mkRat (53749) 125000)), ((mkRat (295407) 500000), (mkRat (155101) 200000)), ((mkRat (925737) 1000000), 1), ((mkRat (800507) 1000000), (mkRat (425829) 500000)), ((mkRat (710687) 1000000), (mkRat (437597) 500000)), ((mkRat (236857) 250000), 1), ((mkRat (76477) 125000), (mkRat (171313) 200000)), ((mkRat (50289) 125000), (mkRat (671141) 1000000))]
theorem bittt_node_rpmmpmmppmmmmpStage1Cut14_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage1CutBox13 bittt_node_rpmmpmmppmmmmpStage1CutData14 = some bittt_node_rpmmpmmppmmmmpStage1CutBox14 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage1CutData15 : List Cut := (bittt_node_rpmmpmmppmmmmpStage1.coordinate.updates.drop 70).take 5
def bittt_node_rpmmpmmppmmmmpStage1CutBox15 : Box := [((mkRat (198823) 250000), (mkRat (434969) 500000)), ((mkRat (814881) 1000000), (mkRat (34927) 40000)), ((mkRat (106507) 1000000), (mkRat (78829) 500000)), ((mkRat (250359) 1000000), (mkRat (197307) 500000)), ((mkRat (445043) 1000000), (mkRat (321237) 500000)), ((mkRat (34533) 250000), (mkRat (34473) 100000)), ((mkRat (112567) 500000), (mkRat (53749) 125000)), ((mkRat (295407) 500000), (mkRat (155101) 200000)), ((mkRat (925737) 1000000), 1), ((mkRat (800507) 1000000), (mkRat (851161) 1000000)), ((mkRat (35827) 50000), (mkRat (437597) 500000)), ((mkRat (953137) 1000000), 1), ((mkRat (76477) 125000), (mkRat (171313) 200000)), ((mkRat (50289) 125000), (mkRat (671141) 1000000))]
theorem bittt_node_rpmmpmmppmmmmpStage1Cut15_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage1CutBox14 bittt_node_rpmmpmmppmmmmpStage1CutData15 = some bittt_node_rpmmpmmppmmmmpStage1CutBox15 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage1CutData16 : List Cut := (bittt_node_rpmmpmmppmmmmpStage1.coordinate.updates.drop 75).take 5
def bittt_node_rpmmpmmppmmmmpStage1CutBox16 : Box := [((mkRat (198823) 250000), (mkRat (434969) 500000)), ((mkRat (814881) 1000000), (mkRat (34927) 40000)), ((mkRat (106507) 1000000), (mkRat (78829) 500000)), ((mkRat (64163) 250000), (mkRat (197307) 500000)), ((mkRat (445043) 1000000), (mkRat (300389) 500000)), ((mkRat (46851) 250000), (mkRat (320037) 1000000)), ((mkRat (112567) 500000), (mkRat (53749) 125000)), ((mkRat (295407) 500000), (mkRat (155101) 200000)), ((mkRat (925737) 1000000), 1), ((mkRat (800507) 1000000), (mkRat (851161) 1000000)), ((mkRat (35827) 50000), (mkRat (437597) 500000)), ((mkRat (953137) 1000000), 1), ((mkRat (76477) 125000), (mkRat (171313) 200000)), ((mkRat (50289) 125000), (mkRat (671141) 1000000))]
theorem bittt_node_rpmmpmmppmmmmpStage1Cut16_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage1CutBox15 bittt_node_rpmmpmmppmmmmpStage1CutData16 = some bittt_node_rpmmpmmppmmmmpStage1CutBox16 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage1CutData17 : List Cut := (bittt_node_rpmmpmmppmmmmpStage1.coordinate.updates.drop 80).take 5
def bittt_node_rpmmpmmppmmmmpStage1CutBox17 : Box := [((mkRat (198823) 250000), (mkRat (434969) 500000)), ((mkRat (814881) 1000000), (mkRat (34927) 40000)), ((mkRat (106507) 1000000), (mkRat (78829) 500000)), ((mkRat (64163) 250000), (mkRat (197307) 500000)), ((mkRat (458787) 1000000), (mkRat (300389) 500000)), ((mkRat (46851) 250000), (mkRat (320037) 1000000)), ((mkRat (112567) 500000), (mkRat (383981) 1000000)), ((mkRat (295407) 500000), (mkRat (155101) 200000)), ((mkRat (925737) 1000000), 1), ((mkRat (800507) 1000000), (mkRat (851161) 1000000)), ((mkRat (35827) 50000), (mkRat (437597) 500000)), ((mkRat (953137) 1000000), 1), ((mkRat (317167) 500000), (mkRat (854357) 1000000)), ((mkRat (404023) 1000000), (mkRat (671141) 1000000))]
theorem bittt_node_rpmmpmmppmmmmpStage1Cut17_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage1CutBox16 bittt_node_rpmmpmmppmmmmpStage1CutData17 = some bittt_node_rpmmpmmppmmmmpStage1CutBox17 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage1CutData18 : List Cut := (bittt_node_rpmmpmmppmmmmpStage1.coordinate.updates.drop 85).take 5
def bittt_node_rpmmpmmppmmmmpStage1CutBox18 : Box := [((mkRat (814881) 1000000), (mkRat (434969) 500000)), ((mkRat (814881) 1000000), (mkRat (34927) 40000)), ((mkRat (106507) 1000000), (mkRat (78829) 500000)), ((mkRat (64163) 250000), (mkRat (197307) 500000)), ((mkRat (458787) 1000000), (mkRat (300389) 500000)), ((mkRat (46851) 250000), (mkRat (320037) 1000000)), ((mkRat (244633) 1000000), (mkRat (383981) 1000000)), ((mkRat (623811) 1000000), (mkRat (761437) 1000000)), ((mkRat (925737) 1000000), 1), ((mkRat (800507) 1000000), (mkRat (851161) 1000000)), ((mkRat (35827) 50000), (mkRat (437597) 500000)), ((mkRat (953137) 1000000), 1), ((mkRat (317167) 500000), (mkRat (854357) 1000000)), ((mkRat (404023) 1000000), (mkRat (668687) 1000000))]
theorem bittt_node_rpmmpmmppmmmmpStage1Cut18_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage1CutBox17 bittt_node_rpmmpmmppmmmmpStage1CutData18 = some bittt_node_rpmmpmmppmmmmpStage1CutBox18 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage1CutData19 : List Cut := (bittt_node_rpmmpmmppmmmmpStage1.coordinate.updates.drop 90).take 5
def bittt_node_rpmmpmmppmmmmpStage1CutBox19 : Box := [((mkRat (814881) 1000000), (mkRat (434969) 500000)), ((mkRat (814881) 1000000), (mkRat (434969) 500000)), ((mkRat (106507) 1000000), (mkRat (78829) 500000)), ((mkRat (64163) 250000), (mkRat (98347) 250000)), ((mkRat (458787) 1000000), (mkRat (300389) 500000)), ((mkRat (46851) 250000), (mkRat (320037) 1000000)), ((mkRat (244633) 1000000), (mkRat (383981) 1000000)), ((mkRat (623811) 1000000), (mkRat (761437) 1000000)), ((mkRat (925737) 1000000), 1), ((mkRat (800507) 1000000), (mkRat (849627) 1000000)), ((mkRat (35827) 50000), (mkRat (87511) 100000)), ((mkRat (953137) 1000000), 1), ((mkRat (317167) 500000), (mkRat (854357) 1000000)), ((mkRat (82371) 200000), (mkRat (668687) 1000000))]
theorem bittt_node_rpmmpmmppmmmmpStage1Cut19_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage1CutBox18 bittt_node_rpmmpmmppmmmmpStage1CutData19 = some bittt_node_rpmmpmmppmmmmpStage1CutBox19 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpStage1CutData20 : List Cut := (bittt_node_rpmmpmmppmmmmpStage1.coordinate.updates.drop 95).take 1
def bittt_node_rpmmpmmppmmmmpStage1CutBox20 : Box := [((mkRat (814881) 1000000), (mkRat (434969) 500000)), ((mkRat (814881) 1000000), (mkRat (434969) 500000)), ((mkRat (106507) 1000000), (mkRat (78829) 500000)), ((mkRat (64163) 250000), (mkRat (98347) 250000)), ((mkRat (458787) 1000000), (mkRat (300389) 500000)), ((mkRat (46851) 250000), (mkRat (320037) 1000000)), ((mkRat (244633) 1000000), (mkRat (383981) 1000000)), ((mkRat (623811) 1000000), (mkRat (761437) 1000000)), ((mkRat (925737) 1000000), 1), ((mkRat (800507) 1000000), (mkRat (849627) 1000000)), ((mkRat (722833) 1000000), (mkRat (87511) 100000)), ((mkRat (953137) 1000000), 1), ((mkRat (317167) 500000), (mkRat (854357) 1000000)), ((mkRat (82371) 200000), (mkRat (668687) 1000000))]
theorem bittt_node_rpmmpmmppmmmmpStage1Cut20_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage1CutBox19 bittt_node_rpmmpmmppmmmmpStage1CutData20 = some bittt_node_rpmmpmmppmmmmpStage1CutBox20 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmmppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1.coordinate.updates = some bittt_node_rpmmpmmppmmmmpStage1.coordinate.final := by
  let chunks := bittt_node_rpmmpmmppmmmmpStage1CutData1 ++ (bittt_node_rpmmpmmppmmmmpStage1CutData2 ++ (bittt_node_rpmmpmmppmmmmpStage1CutData3 ++ (bittt_node_rpmmpmmppmmmmpStage1CutData4 ++ (bittt_node_rpmmpmmppmmmmpStage1CutData5 ++ (bittt_node_rpmmpmmppmmmmpStage1CutData6 ++ (bittt_node_rpmmpmmppmmmmpStage1CutData7 ++ (bittt_node_rpmmpmmppmmmmpStage1CutData8 ++ (bittt_node_rpmmpmmppmmmmpStage1CutData9 ++ (bittt_node_rpmmpmmppmmmmpStage1CutData10 ++ (bittt_node_rpmmpmmppmmmmpStage1CutData11 ++ (bittt_node_rpmmpmmppmmmmpStage1CutData12 ++ (bittt_node_rpmmpmmppmmmmpStage1CutData13 ++ (bittt_node_rpmmpmmppmmmmpStage1CutData14 ++ (bittt_node_rpmmpmmppmmmmpStage1CutData15 ++ (bittt_node_rpmmpmmppmmmmpStage1CutData16 ++ (bittt_node_rpmmpmmppmmmmpStage1CutData17 ++ (bittt_node_rpmmpmmppmmmmpStage1CutData18 ++ (bittt_node_rpmmpmmppmmmmpStage1CutData19 ++ (bittt_node_rpmmpmmppmmmmpStage1CutData20)))))))))))))))))))
  have hUpdates : chunks = bittt_node_rpmmpmmppmmmmpStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmmpmmppmmmmpStage1CutBox20 = bittt_node_rpmmpmmppmmmmpStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmmpmmppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage1Input updates = some bittt_node_rpmmpmmppmmmmpStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmmpmmppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmpStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage1Cut6_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage1Cut7_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage1Cut8_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage1Cut9_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage1Cut10_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage1Cut11_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage1Cut12_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage1Cut13_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage1Cut14_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage1Cut15_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage1Cut16_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage1Cut17_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage1Cut18_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmpStage1Cut19_checked (bittt_node_rpmmpmmppmmmmpStage1Cut20_checked)))))))))))))))))))))

theorem bittt_node_rpmmpmmppmmmmpStage1Coordinate_checked :
    bittt_node_rpmmpmmppmmmmpStage1.coordinate.check .bittt bittt_node_rpmmpmmppmmmmpStage1Input bittt_node_rpmmpmmppmmmmpStage1Facts6 bittt_node_rpmmpmmppmmmmpStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmmppmmmmpStage1Factors_checked bittt_node_rpmmpmmppmmmmpStage1Cuts_checked

theorem bittt_node_rpmmpmmppmmmmpStage1_checked : bittt_node_rpmmpmmppmmmmpStage1.check .bittt bittt_node_rpmmpmmppmmmmpStage1Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmmppmmmmpStage1Signs_checked bittt_node_rpmmpmmppmmmmpStage1Area_checked (bittt_node_rpmmpmmppmmmmpStage1Records_eq ▸ bittt_node_rpmmpmmppmmmmpStage1Coordinate_checked)

def bittt_node_rpmmpmmppmmmmpEndInput : Box := [((mkRat (814881) 1000000), (mkRat (434969) 500000)), ((mkRat (814881) 1000000), (mkRat (434969) 500000)), ((mkRat (106507) 1000000), (mkRat (78829) 500000)), ((mkRat (64163) 250000), (mkRat (98347) 250000)), ((mkRat (458787) 1000000), (mkRat (300389) 500000)), ((mkRat (46851) 250000), (mkRat (320037) 1000000)), ((mkRat (244633) 1000000), (mkRat (383981) 1000000)), ((mkRat (623811) 1000000), (mkRat (761437) 1000000)), ((mkRat (925737) 1000000), 1), ((mkRat (800507) 1000000), (mkRat (849627) 1000000)), ((mkRat (722833) 1000000), (mkRat (87511) 100000)), ((mkRat (953137) 1000000), 1), ((mkRat (317167) 500000), (mkRat (854357) 1000000)), ((mkRat (82371) 200000), (mkRat (668687) 1000000))]

def bittt_node_rpmmpmmppmmmmpEndFacts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))

def bittt_node_rpmmpmmppmmmmpEndSignData1 : List SignStep := (bittt_node_rpmmpmmppmmmmpEnd.signs.drop 0).take 8
def bittt_node_rpmmpmmppmmmmpEndFacts1 : List SFact := bittt_node_rpmmpmmppmmmmpEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmpEndFacts0
theorem bittt_node_rpmmpmmppmmmmpEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmpEndInput bittt_node_rpmmpmmppmmmmpEndFacts0 bittt_node_rpmmpmmppmmmmpEndSignData1 = some bittt_node_rpmmpmmppmmmmpEndFacts1 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpEndSignData2 : List SignStep := (bittt_node_rpmmpmmppmmmmpEnd.signs.drop 8).take 8
def bittt_node_rpmmpmmppmmmmpEndFacts2 : List SFact := bittt_node_rpmmpmmppmmmmpEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmpEndFacts1
theorem bittt_node_rpmmpmmppmmmmpEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmpEndInput bittt_node_rpmmpmmppmmmmpEndFacts1 bittt_node_rpmmpmmppmmmmpEndSignData2 = some bittt_node_rpmmpmmppmmmmpEndFacts2 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpEndSignData3 : List SignStep := (bittt_node_rpmmpmmppmmmmpEnd.signs.drop 16).take 8
def bittt_node_rpmmpmmppmmmmpEndFacts3 : List SFact := bittt_node_rpmmpmmppmmmmpEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmpEndFacts2
theorem bittt_node_rpmmpmmppmmmmpEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmpEndInput bittt_node_rpmmpmmppmmmmpEndFacts2 bittt_node_rpmmpmmppmmmmpEndSignData3 = some bittt_node_rpmmpmmppmmmmpEndFacts3 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpEndSignData4 : List SignStep := (bittt_node_rpmmpmmppmmmmpEnd.signs.drop 24).take 8
def bittt_node_rpmmpmmppmmmmpEndFacts4 : List SFact := bittt_node_rpmmpmmppmmmmpEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmpEndFacts3
theorem bittt_node_rpmmpmmppmmmmpEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmpEndInput bittt_node_rpmmpmmppmmmmpEndFacts3 bittt_node_rpmmpmmppmmmmpEndSignData4 = some bittt_node_rpmmpmmppmmmmpEndFacts4 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpEndSignData5 : List SignStep := (bittt_node_rpmmpmmppmmmmpEnd.signs.drop 32).take 8
def bittt_node_rpmmpmmppmmmmpEndFacts5 : List SFact := bittt_node_rpmmpmmppmmmmpEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmpEndFacts4
theorem bittt_node_rpmmpmmppmmmmpEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmpEndInput bittt_node_rpmmpmmppmmmmpEndFacts4 bittt_node_rpmmpmmppmmmmpEndSignData5 = some bittt_node_rpmmpmmppmmmmpEndFacts5 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmpEndSignData6 : List SignStep := (bittt_node_rpmmpmmppmmmmpEnd.signs.drop 40).take 4
def bittt_node_rpmmpmmppmmmmpEndFacts6 : List SFact := bittt_node_rpmmpmmppmmmmpEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmpEndFacts5
theorem bittt_node_rpmmpmmppmmmmpEndSigns6_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmpEndInput bittt_node_rpmmpmmppmmmmpEndFacts5 bittt_node_rpmmpmmppmmmmpEndSignData6 = some bittt_node_rpmmpmmppmmmmpEndFacts6 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpEndSigns_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmpEndInput bittt_node_rpmmpmmppmmmmpEndFacts0 bittt_node_rpmmpmmppmmmmpEnd.signs = some bittt_node_rpmmpmmppmmmmpEndFacts6 := by
  let chunks := bittt_node_rpmmpmmppmmmmpEndSignData1 ++ (bittt_node_rpmmpmmppmmmmpEndSignData2 ++ (bittt_node_rpmmpmmppmmmmpEndSignData3 ++ (bittt_node_rpmmpmmppmmmmpEndSignData4 ++ (bittt_node_rpmmpmmppmmmmpEndSignData5 ++ (bittt_node_rpmmpmmppmmmmpEndSignData6)))))
  have hSteps : chunks = bittt_node_rpmmpmmppmmmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmppmmmmpEndInput bittt_node_rpmmpmmppmmmmpEndFacts0 steps = some bittt_node_rpmmpmmppmmmmpEndFacts6)
    hSteps (replaySigns_compose bittt_node_rpmmpmmppmmmmpEndSigns1_checked (replaySigns_compose bittt_node_rpmmpmmppmmmmpEndSigns2_checked (replaySigns_compose bittt_node_rpmmpmmppmmmmpEndSigns3_checked (replaySigns_compose bittt_node_rpmmpmmppmmmmpEndSigns4_checked (replaySigns_compose bittt_node_rpmmpmmppmmmmpEndSigns5_checked (bittt_node_rpmmpmmppmmmmpEndSigns6_checked))))))

theorem bittt_node_rpmmpmmppmmmmpEndSeeds0_checked :
    (listSlice bittt_node_rpmmpmmppmmmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmpEndInput bittt_node_rpmmpmmppmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpEndSeeds1_checked :
    (listSlice bittt_node_rpmmpmmppmmmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmpEndInput bittt_node_rpmmpmmppmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpEndSeeds2_checked :
    (listSlice bittt_node_rpmmpmmppmmmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmpEndInput bittt_node_rpmmpmmppmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpEndSeeds3_checked :
    (listSlice bittt_node_rpmmpmmppmmmmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmpEndInput bittt_node_rpmmpmmppmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpEndSeeds4_checked :
    (listSlice bittt_node_rpmmpmmppmmmmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmpEndInput bittt_node_rpmmpmmppmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpEndSeeds5_checked :
    (listSlice bittt_node_rpmmpmmppmmmmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmpEndInput bittt_node_rpmmpmmppmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpEndSeeds6_checked :
    (listSlice bittt_node_rpmmpmmppmmmmpEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmpEndInput bittt_node_rpmmpmmppmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpEndSeeds7_checked :
    (listSlice bittt_node_rpmmpmmppmmmmpEnd.area.seeds (56,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmpEndInput bittt_node_rpmmpmmppmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpEndSeeds_checked : bittt_node_rpmmpmmppmmmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmpEndInput bittt_node_rpmmpmmppmmmmpEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmmpEndSeeds0_checked, bittt_node_rpmmpmmppmmmmpEndSeeds1_checked, bittt_node_rpmmpmmppmmmmpEndSeeds2_checked, bittt_node_rpmmpmmppmmmmpEndSeeds3_checked, bittt_node_rpmmpmmppmmmmpEndSeeds4_checked, bittt_node_rpmmpmmppmmmmpEndSeeds5_checked, bittt_node_rpmmpmmppmmmmpEndSeeds6_checked, bittt_node_rpmmpmmppmmmmpEndSeeds7_checked]

def bittt_node_rpmmpmmppmmmmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (814881) 1000000))⟩,
    ⟨14, true, ((mkRat (52285209603) 250000000000))⟩,
    ⟨15, true, ((mkRat (373856809347) 1000000000000))⟩,
    ⟨17, true, ((mkRat (754365492297) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (814881) 1000000))⟩,
    ⟨25, true, ((mkRat (38177989731) 250000000000))⟩,
    ⟨27, true, ((mkRat (347) 500))⟩,
    ⟨28, true, ((mkRat (776693231697) 1000000000000))⟩,
    ⟨34, true, ((mkRat (117247404337) 125000000000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (147875983431) 250000000000))⟩,
    ⟨56, true, ((mkRat (4082706249) 25000000000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (49659884797) 250000000000))⟩,
    ⟨124, true, ((mkRat (164628190099) 500000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (148372200697) 200000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (62808032233) 500000000000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (3616358217) 20000000000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨257, true, ((mkRat (279) 1000))⟩,
    ⟨259, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨279, true, ((mkRat (93) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (189198030961) 250000000000))⟩,
    ⟨24, false, ((mkRat (434969) 500000))⟩,
    ⟨27, false, ((mkRat (369561406563) 500000000000))⟩,
    ⟨28, false, ((mkRat (434969) 500000))⟩,
    ⟨34, false, ((mkRat (243166191359) 250000000000))⟩,
    ⟨37, false, ((mkRat (751029529341) 1000000000000))⟩,
    ⟨38, false, ((mkRat (923013225669) 1000000000000))⟩,
    ⟨45, false, ((mkRat (34542524287) 62500000000))⟩,
    ⟨47, false, ((mkRat (198637069359) 250000000000))⟩,
    ⟨134, false, ((mkRat (57973103889) 125000000000))⟩,
    ⟨137, false, ((mkRat (9289) 12500))⟩,
    ⟨138, false, ((mkRat (40251208557) 50000000000))⟩,
    ⟨157, false, ((mkRat (673215577243) 1000000000000))⟩,
    ⟨179, false, ((mkRat (222599521063) 500000000000))⟩,
    ⟨234, false, ((mkRat (136564133841) 500000000000))⟩,
    ⟨257, false, ((mkRat (390949642971) 1000000000000))⟩,
    ⟨258, false, ((mkRat (103201557841) 250000000000))⟩,
    ⟨347, false, ((mkRat (1726239893) 3125000000))⟩,
    ⟨357, false, ((mkRat (5027327557) 12500000000))⟩,
    ⟨29, true, ((mkRat (338711) 1000000))⟩,
    ⟨45, true, ((mkRat (87327) 250000))⟩,
    ⟨56, false, ((mkRat (366681) 1000000))⟩,
    ⟨346, false, ((mkRat (55557) 200000))⟩,
    ⟨259, false, ((mkRat (4099) 20000))⟩,
    ⟨135, true, ((mkRat (99133) 500000))⟩,
    ⟨134, true, ((mkRat (5072) 15625))⟩,
    ⟨245, true, ((mkRat (83289) 500000))⟩,
    ⟨279, true, ((mkRat (110401) 1000000))⟩,
    ⟨39, true, ((mkRat (351047) 1000000))⟩,
    ⟨379, true, ((mkRat (21059) 200000))⟩,
    ⟨123, true, ((mkRat (51581) 250000))⟩,
    ⟨139, true, ((mkRat (35743) 200000))⟩,
    ⟨345, true, ((mkRat (25221) 100000))⟩,
    ⟨45, true, ((mkRat (6226) 15625))⟩,
    ⟨57, true, ((mkRat (195897) 1000000))⟩,
    ⟨179, true, ((mkRat (103011) 500000))⟩,
    ⟨78, true, ((mkRat (9063) 50000))⟩,
    ⟨178, true, ((mkRat (116953) 1000000))⟩,
    ⟨79, true, ((mkRat (513) 3125))⟩,
    ⟨78, true, ((mkRat (200707) 1000000))⟩,
    ⟨278, true, ((mkRat (110791) 1000000))⟩,
    ⟨379, true, ((mkRat (31079) 250000))⟩,
    ⟨79, true, ((mkRat (221029) 1000000))⟩,
    ⟨178, true, ((mkRat (34497) 250000))⟩,
    ⟨279, true, ((mkRat (15179) 125000))⟩,
    ⟨135, true, ((mkRat (59231) 250000))⟩,
    ⟨249, true, ((mkRat (106199) 500000))⟩,
    ⟨29, true, ((mkRat (90357) 250000))⟩,
    ⟨134, true, ((mkRat (183913) 500000))⟩,
    ⟨79, true, ((mkRat (30509) 125000))⟩,
    ⟨129, true, ((mkRat (167309) 500000))⟩,
    ⟨279, true, ((mkRat (134771) 1000000))⟩,
    ⟨29, true, ((mkRat (53197) 125000))⟩,
    ⟨27, true, ((mkRat (804419) 1000000))⟩]
theorem bittt_node_rpmmpmmppmmmmpEndRecords_eq : bittt_node_rpmmpmmppmmmmpEndRecords = bittt_node_rpmmpmmppmmmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmmppmmmmpEndArea0_checked :
    bittt_node_rpmmpmmppmmmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpEndInput bittt_node_rpmmpmmppmmmmpEndFacts6 bittt_node_rpmmpmmppmmmmpEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpEndArea1_checked :
    bittt_node_rpmmpmmppmmmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpEndInput bittt_node_rpmmpmmppmmmmpEndFacts6 bittt_node_rpmmpmmppmmmmpEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpEndArea2_checked :
    bittt_node_rpmmpmmppmmmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmpEndInput bittt_node_rpmmpmmppmmmmpEndFacts6 bittt_node_rpmmpmmppmmmmpEndRecords (24,11) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmpEndArea_checked :
    bittt_node_rpmmpmmppmmmmpEnd.area.check .bittt bittt_node_rpmmpmmppmmmmpEndInput bittt_node_rpmmpmmppmmmmpEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmmppmmmmpEndRecords [(0, 12), (12, 12), (24, 11)] bittt_node_rpmmpmmppmmmmpEndRecords_eq (by decide +kernel) bittt_node_rpmmpmmppmmmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmmpEndArea0_checked, bittt_node_rpmmpmmppmmmmpEndArea1_checked, bittt_node_rpmmpmmppmmmmpEndArea2_checked]

theorem bittt_node_rpmmpmmppmmmmpEnd_checked : bittt_node_rpmmpmmppmmmmpEnd.check .bittt bittt_node_rpmmpmmppmmmmpEndInput (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rpmmpmmppmmmmpEndSigns_checked bittt_node_rpmmpmmppmmmmpEndArea_checked
  rw [← bittt_node_rpmmpmmppmmmmpEndRecords_eq]
  decide +kernel

def bittt_node_rpmmpmmppmmmmp : Branch :=
  .refine bittt_node_rpmmpmmppmmmmpStage0 (.refine bittt_node_rpmmpmmppmmmmpStage1 (.area bittt_node_rpmmpmmppmmmmpEnd))

theorem bittt_node_rpmmpmmppmmmmp_checked : bittt_node_rpmmpmmppmmmmp.check .bittt [((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (6019) 62500), (mkRat (308301) 1000000)), ((mkRat (6019) 62500), (mkRat (400237) 1000000)), ((mkRat (172517) 500000), (mkRat (185761) 250000)), ((mkRat (63113) 500000), (mkRat (65489) 125000)), ((mkRat (130269) 1000000), (mkRat (579469) 1000000)), ((mkRat (19351) 50000), (mkRat (861107) 1000000)), ((mkRat (19021) 31250), 1), ((mkRat (376299) 500000), (mkRat (88157) 100000)), ((mkRat (47221) 100000), (mkRat (881573) 1000000)), ((mkRat (809797) 1000000), 1), ((mkRat (442149) 1000000), (mkRat (863481) 1000000)), ((mkRat (44117) 125000), (mkRat (98861) 125000))] (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  change bittt_node_rpmmpmmppmmmmpStage0.check .bittt bittt_node_rpmmpmmppmmmmpStage0Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) && (bittt_node_rpmmpmmppmmmmpStage1.check .bittt bittt_node_rpmmpmmppmmmmpStage1Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) && (bittt_node_rpmmpmmppmmmmpEnd.check .bittt bittt_node_rpmmpmmppmmmmpEndInput (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))) = true
  rw [bittt_node_rpmmpmmppmmmmpStage0_checked, bittt_node_rpmmpmmppmmmmpStage1_checked, bittt_node_rpmmpmmppmmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
