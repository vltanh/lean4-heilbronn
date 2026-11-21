module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmppppmpp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmppppmppStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-102288927451) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-64421060427) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-207632957701) 1000000000000)),
    .box (0, 5, 7) false ((mkRat (-200772183313) 1000000000000)),
    .box (0, 5, 8) false ((mkRat (-34254815201) 500000000000)),
    .box (0, 5, 9) false ((mkRat (-78675459143) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-36936937) 5000000000)),
    .box (1, 5, 8) true ((mkRat (11754194111) 250000000000)),
    .box (1, 6, 8) true ((mkRat (-24356581061) 1000000000000)),
    .box (2, 4, 5) true ((mkRat (-18444208001) 200000000000)),
    .box (2, 5, 7) false ((mkRat (-265151104383) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-28266794083) 125000000000)),
    .box (2, 5, 9) false ((mkRat (-1253575407) 200000000000)),
    .box (3, 4, 5) true ((mkRat (-222054106253) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-188158176963) 1000000000000)),
    .box (4, 5, 6) true ((mkRat (-12270868463) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-124737619857) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-65902988697) 1000000000000)),
    .box (5, 6, 8) true ((mkRat (1083229993) 20000000000)),
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (243808167083) 1000000000000)),
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨1, 0, 3, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 3, 6, 7⟩ ((5, 6, 7), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨6, 0, 1, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨7, 0, 2, 3, 9⟩ ((2, 7, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (705843) 1000000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 5) true, ((mkRat (17627487801) 100000000000))),
    (.floor (0, 3, 4) true, ((mkRat (901885514973) 1000000000000))),
    (.floor (0, 3, 5) true, ((mkRat (418607675747) 1000000000000))),
    (.floor (0, 3, 7) true, ((mkRat (242521) 1000000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 4, 6) false, ((mkRat (114518619) 1000000000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (895777) 1000000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (395207) 1000000))),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (48551711) 50000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (37753187) 50000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (431535911) 500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (166002479) 250000000))),
    (.cap (0, 5, 7) false .box, ((mkRat (359538137) 500000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (143678962381) 200000000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (54816297791) 100000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (533516207) 1000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [17, 6, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (181137) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [41, 33, 14], ⟨areaIndex (0, 4, 9), false, ((mkRat (7673) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 7⟩), [9, 3, 0, 12, 38], ⟨areaIndex (0, 3, 6), true, ((mkRat (66653) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [15, 2, 17, 0, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (51123) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [27, 1, 21, 7, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (48709) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [32, 1, 21, 11, 42], ⟨areaIndex (1, 4, 7), true, ((mkRat (34069) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [28, 11, 33, 7, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (302231) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [28, 11, 33, 7, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (278187) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [53, 14, 33, 9, 41], ⟨areaIndex (3, 7, 9), true, ((mkRat (123833) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [51, 14, 28, 4, 22, 9, 41], ⟨areaIndex (1, 3, 9), true, ((mkRat (179643) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [50, 12, 29, 4, 23, 9, 43], ⟨areaIndex (1, 3, 6), true, ((mkRat (67173) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [8, 18, 29, 47, 49, 17, 44], ⟨areaIndex (0, 5, 6), true, ((mkRat (59173) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [53, 3, 11, 57, 9, 20, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (3304) 15625))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 33, 9, 22, 4, 28, 48], ⟨areaIndex (1, 3, 7), true, ((mkRat (311033) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [51, 58, 7, 23, 1, 29, 36], ⟨areaIndex (4, 5, 6), true, ((mkRat (34661) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [53, 58, 11, 29, 9, 61, 39], ⟨areaIndex (5, 6, 7), true, ((mkRat (137929) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [23, 2, 58], ⟨areaIndex (0, 1, 6), true, ((mkRat (152173) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [59, 38, 12], ⟨areaIndex (0, 1, 6), false, ((mkRat (86943) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [53, 7, 41], ⟨areaIndex (0, 3, 7), true, ((mkRat (85261) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [28, 7, 48], ⟨areaIndex (0, 3, 9), true, ((mkRat (503813) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [33, 41, 54], ⟨areaIndex (0, 7, 9), false, ((mkRat (98377) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 55, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (309833) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [63, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (18677) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [36, 57, 49, 63, 54, 22, 28], ⟨areaIndex (4, 6, 9), true, ((mkRat (117879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [37, 19, 10, 2, 65, 60, 68], ⟨areaIndex (3, 5, 7), true, ((mkRat (317459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 9, false⟩, [37, 19, 10, 2, 66, 56, 28], ⟨areaIndex (3, 5, 9), true, ((mkRat (210061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [64, 23, 58, 2, 11, 52, 31], ⟨areaIndex (4, 5, 7), true, ((mkRat (229931) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [64, 23, 58, 2, 54, 22, 70], ⟨areaIndex (4, 5, 9), true, ((mkRat (121087) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [38, 59, 12, 63, 0, 65], ⟨areaIndex (0, 3, 6), true, ((mkRat (84719) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [40, 29, 58, 75, 11, 68, 73], ⟨areaIndex (4, 6, 7), true, ((mkRat (299613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [40, 29, 58, 75, 54, 28, 74], ⟨areaIndex (4, 6, 9), true, ((mkRat (122111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [41, 76, 12, 69, 37, 38], ⟨areaIndex (0, 1, 6), false, ((mkRat (146921) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [41, 76, 12, 69, 7, 65], ⟨areaIndex (0, 3, 6), true, ((mkRat (21373) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [41, 33, 14, 54, 65, 68], ⟨areaIndex (3, 7, 9), true, ((mkRat (68453) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [43, 62, 12, 58, 5, 24, 25], ⟨areaIndex (2, 3, 6), true, ((mkRat (23411) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [45, 29, 26, 81, 5, 40], ⟨areaIndex (0, 3, 6), false, ((mkRat (241541) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [45, 29, 26, 81, 16, 51, 19], ⟨areaIndex (1, 4, 6), true, ((mkRat (150097) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [81, 26, 29], ⟨areaIndex (2, 3, 5), true, ((mkRat (60611) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [28, 80, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (161453) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [57, 2, 23, 0, 78], ⟨areaIndex (1, 3, 5), true, ((mkRat (66479) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [85, 1, 52, 7, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (61697) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [85, 10, 73, 7, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (55013) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [28, 14, 33, 66, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (593) 4000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [86, 12, 29, 4, 23, 65, 43], ⟨areaIndex (1, 3, 6), true, ((mkRat (7553) 50000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [88, 12, 61, 65, 29, 11, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (191087) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [8, 18, 29, 47, 79, 17, 44], ⟨areaIndex (0, 5, 6), true, ((mkRat (15403) 125000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [85, 63, 11, 90, 65, 83, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (130943) 500000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [12, 72, 14, 29, 13, 71, 40], ⟨areaIndex (6, 7, 9), true, ((mkRat (99337) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 7), [1, 89, 52, 66, 4, 28, 41], ⟨areaIndex (1, 3, 9), true, ((mkRat (40451) 200000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 33, 65, 22, 4, 28, 48], ⟨areaIndex (1, 3, 7), true, ((mkRat (329691) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [87, 92, 7, 23, 1, 29, 36], ⟨areaIndex (4, 5, 6), true, ((mkRat (17529) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [85, 92, 11, 29, 65, 97, 39], ⟨areaIndex (5, 6, 7), true, ((mkRat (31339) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [23, 2, 92], ⟨areaIndex (0, 1, 6), true, ((mkRat (38653) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [85, 7, 41], ⟨areaIndex (0, 3, 7), true, ((mkRat (361719) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 13, 94], ⟨areaIndex (0, 7, 9), true, ((mkRat (285337) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 89, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (1337) 4000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [33, 77, 94], ⟨areaIndex (4, 6, 7), true, ((mkRat (19653) 62500))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [99, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (47441) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [37, 19, 10, 2, 100, 96, 102], ⟨areaIndex (3, 5, 7), true, ((mkRat (3383) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 9, false⟩, [37, 19, 10, 2, 66, 95, 28], ⟨areaIndex (3, 5, 9), true, ((mkRat (107691) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [78, 23, 92, 2, 7, 87, 91], ⟨areaIndex (3, 4, 5), true, ((mkRat (19703) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [78, 23, 92, 2, 11, 52, 103], ⟨areaIndex (4, 5, 7), true, ((mkRat (25273) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [38, 93, 12, 99, 0, 100], ⟨areaIndex (0, 3, 6), true, ((mkRat (35499) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [40, 29, 92, 109, 11, 102, 108], ⟨areaIndex (4, 6, 7), true, ((mkRat (5006) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [41, 110, 12, 104, 37, 38], ⟨areaIndex (0, 1, 6), false, ((mkRat (281809) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [41, 33, 101, 54, 41], ⟨areaIndex (0, 4, 9), false, ((mkRat (96947) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [41, 33, 101, 54, 100, 102], ⟨areaIndex (3, 7, 9), true, ((mkRat (74741) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [43, 98, 12, 92, 5, 84, 25], ⟨areaIndex (2, 3, 6), true, ((mkRat (60083) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [45, 29, 26, 114, 16, 87, 19], ⟨areaIndex (1, 4, 6), true, ((mkRat (150647) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [114, 26, 29], ⟨areaIndex (2, 3, 5), true, ((mkRat (153083) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [28, 113, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (167741) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [90, 2, 23, 0, 111], ⟨areaIndex (1, 3, 5), true, ((mkRat (141393) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [117, 1, 52, 7, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (250853) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [28, 101, 33, 66, 112], ⟨areaIndex (3, 7, 9), true, ((mkRat (37851) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [118, 12, 29, 4, 23, 100, 43], ⟨areaIndex (1, 3, 6), true, ((mkRat (6193) 40000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [107, 12, 97, 100, 29, 11, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (201069) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [8, 18, 29, 47, 109, 17, 44], ⟨areaIndex (0, 5, 6), true, ((mkRat (62033) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [117, 99, 11, 121, 100, 115, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (68401) 250000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [12, 106, 101, 29, 13, 105, 40], ⟨areaIndex (6, 7, 9), true, ((mkRat (5167) 50000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 7), [1, 120, 52, 66, 4, 28, 41], ⟨areaIndex (1, 3, 9), true, ((mkRat (8131) 40000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 33, 100, 22, 4, 28, 112], ⟨areaIndex (1, 3, 7), true, ((mkRat (21123) 62500))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [119, 123, 7, 23, 1, 29, 36], ⟨areaIndex (4, 5, 6), true, ((mkRat (8809) 62500))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [117, 123, 11, 29, 100, 128, 39], ⟨areaIndex (5, 6, 7), true, ((mkRat (161833) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [23, 2, 123], ⟨areaIndex (0, 1, 6), true, ((mkRat (155033) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [117, 7, 41], ⟨areaIndex (0, 3, 7), true, ((mkRat (74859) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [28, 7, 112], ⟨areaIndex (0, 3, 9), true, ((mkRat (10203) 20000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [67, 13, 125], ⟨areaIndex (0, 6, 7), false, ((mkRat (59109) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 13, 125], ⟨areaIndex (0, 7, 9), true, ((mkRat (14467) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 120, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (84351) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [130, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (4757) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [37, 19, 10, 2, 131, 127, 135], ⟨areaIndex (3, 5, 7), true, ((mkRat (346217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 9, false⟩, [37, 19, 10, 2, 132, 126, 28], ⟨areaIndex (3, 5, 9), true, ((mkRat (217113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [111, 23, 123, 2, 36, 82], ⟨areaIndex (0, 3, 5), false, ((mkRat (749701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 7, true⟩, [111, 23, 123, 2, 38, 133], ⟨areaIndex (0, 5, 7), false, ((mkRat (179689) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [111, 23, 123, 2, 7, 119, 122], ⟨areaIndex (3, 4, 5), true, ((mkRat (163833) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [111, 23, 123, 2, 11, 52, 110], ⟨areaIndex (4, 5, 7), true, ((mkRat (129341) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [38, 124, 12, 130, 0, 131], ⟨areaIndex (0, 3, 6), true, ((mkRat (181699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [139, 29, 123, 143, 11, 135, 142], ⟨areaIndex (4, 6, 7), true, ((mkRat (32571) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [41, 144, 12, 136, 37, 38], ⟨areaIndex (0, 1, 6), false, ((mkRat (557447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [41, 33, 134, 54, 41], ⟨areaIndex (0, 4, 9), false, ((mkRat (120183) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [41, 33, 134, 54, 131, 135], ⟨areaIndex (3, 7, 9), true, ((mkRat (38361) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [140, 129, 12, 123, 5, 116, 25], ⟨areaIndex (2, 3, 6), true, ((mkRat (120581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [45, 29, 26, 148, 5, 139], ⟨areaIndex (0, 3, 6), false, ((mkRat (239769) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [45, 29, 26, 148, 16, 119, 19], ⟨areaIndex (1, 4, 6), true, ((mkRat (151337) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [148, 26, 29], ⟨areaIndex (2, 3, 5), true, ((mkRat (306581) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [28, 147, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (84861) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [121, 2, 23, 0, 145], ⟨areaIndex (1, 3, 5), true, ((mkRat (71793) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [152, 0, 119, 131, 39], ⟨areaIndex (1, 3, 7), true, ((mkRat (68687) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [152, 1, 52, 7, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (126067) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [28, 134, 33, 132, 146], ⟨areaIndex (3, 7, 9), true, ((mkRat (30933) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [153, 12, 29, 4, 23, 131, 140], ⟨areaIndex (1, 3, 6), true, ((mkRat (31361) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [141, 12, 128, 131, 29, 11, 140], ⟨areaIndex (3, 4, 6), true, ((mkRat (20559) 100000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [8, 18, 29, 47, 143, 17, 44], ⟨areaIndex (0, 5, 6), true, ((mkRat (124611) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [152, 130, 11, 157, 131, 150, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (34849) 125000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [12, 138, 134, 29, 13, 137, 139], ⟨areaIndex (6, 7, 9), true, ((mkRat (105773) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 7), [1, 156, 52, 132, 4, 28, 41], ⟨areaIndex (1, 3, 9), true, ((mkRat (20533) 100000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [155, 159, 7, 23, 1, 29, 36], ⟨areaIndex (4, 5, 6), true, ((mkRat (141241) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [152, 159, 11, 29, 131, 163, 39], ⟨areaIndex (5, 6, 7), true, ((mkRat (16447) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [23, 2, 159], ⟨areaIndex (0, 1, 6), true, ((mkRat (310611) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [152, 7, 41], ⟨areaIndex (0, 3, 7), true, ((mkRat (378257) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [28, 7, 146], ⟨areaIndex (0, 3, 9), true, ((mkRat (514153) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [67, 13, 161], ⟨areaIndex (0, 6, 7), false, ((mkRat (36639) 125000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 13, 161], ⟨areaIndex (0, 7, 9), true, ((mkRat (291773) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 156, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (68133) 200000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [165, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (38123) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [37, 19, 10, 2, 166, 154, 170], ⟨areaIndex (3, 5, 7), true, ((mkRat (175081) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 9, false⟩, [37, 19, 10, 2, 167, 162, 28], ⟨areaIndex (3, 5, 9), true, ((mkRat (218539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [145, 23, 159, 2, 36, 149], ⟨areaIndex (0, 3, 5), false, ((mkRat (746339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 7, true⟩, [145, 23, 159, 2, 38, 168], ⟨areaIndex (0, 5, 7), false, ((mkRat (715237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [145, 23, 159, 2, 7, 155, 158], ⟨areaIndex (3, 4, 5), true, ((mkRat (166079) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [145, 23, 159, 2, 11, 52, 144], ⟨areaIndex (4, 5, 7), true, ((mkRat (10437) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [38, 160, 12, 165, 0, 166], ⟨areaIndex (0, 3, 6), true, ((mkRat (91567) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [174, 29, 159, 178, 11, 170, 177], ⟨areaIndex (4, 6, 7), true, ((mkRat (328203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [41, 179, 12, 171, 37, 38], ⟨areaIndex (0, 1, 6), false, ((mkRat (277279) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [41, 33, 169, 54, 41], ⟨areaIndex (0, 4, 9), false, ((mkRat (478299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [41, 33, 169, 54, 166, 170], ⟨areaIndex (3, 7, 9), true, ((mkRat (6237) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [175, 164, 12, 159, 5, 151, 25], ⟨areaIndex (2, 3, 6), true, ((mkRat (120771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [45, 29, 26, 183, 5, 174], ⟨areaIndex (0, 3, 6), false, ((mkRat (477317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [45, 29, 26, 183, 16, 155, 19], ⟨areaIndex (1, 4, 6), true, ((mkRat (75777) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [183, 26, 29], ⟨areaIndex (2, 3, 5), true, ((mkRat (306771) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [28, 182, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (13677) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [157, 2, 23, 0, 180], ⟨areaIndex (1, 3, 5), true, ((mkRat (144667) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [187, 0, 155, 166, 39], ⟨areaIndex (1, 3, 7), true, ((mkRat (346761) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [187, 1, 52, 7, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (31617) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [28, 169, 33, 167, 181], ⟨areaIndex (3, 7, 9), true, ((mkRat (156703) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [188, 12, 29, 4, 23, 166, 175], ⟨areaIndex (1, 3, 6), true, ((mkRat (19779) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [176, 12, 163, 166, 29, 11, 175], ⟨areaIndex (3, 4, 6), true, ((mkRat (52031) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [8, 18, 29, 47, 178, 17, 44], ⟨areaIndex (0, 5, 6), true, ((mkRat (31199) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [187, 165, 11, 192, 166, 185, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (140749) 500000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [12, 173, 169, 29, 13, 172, 174], ⟨areaIndex (6, 7, 9), true, ((mkRat (53611) 500000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 7), [1, 191, 52, 167, 4, 28, 41], ⟨areaIndex (1, 3, 9), true, ((mkRat (206621) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [190, 194, 7, 23, 1, 29, 36], ⟨areaIndex (4, 5, 6), true, ((mkRat (141387) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [187, 194, 11, 29, 166, 198, 39], ⟨areaIndex (5, 6, 7), true, ((mkRat (82743) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [23, 2, 194], ⟨areaIndex (0, 1, 6), true, ((mkRat (77699) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [187, 7, 41], ⟨areaIndex (0, 3, 7), true, ((mkRat (190369) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [28, 7, 181], ⟨areaIndex (0, 3, 9), true, ((mkRat (258293) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [67, 13, 196], ⟨areaIndex (0, 6, 7), false, ((mkRat (291663) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 13, 196], ⟨areaIndex (0, 7, 9), true, ((mkRat (146611) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 191, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (342703) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [200, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (23841) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [37, 19, 10, 2, 201, 189, 205], ⟨areaIndex (3, 5, 7), true, ((mkRat (11019) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 9, false⟩, [37, 19, 10, 2, 202, 197, 28], ⟨areaIndex (3, 5, 9), true, ((mkRat (43883) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [180, 23, 194, 2, 36, 184], ⟨areaIndex (0, 3, 5), false, ((mkRat (148929) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 7, true⟩, [180, 23, 194, 2, 38, 203], ⟨areaIndex (0, 5, 7), false, ((mkRat (71351) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [180, 23, 194, 2, 7, 190, 193], ⟨areaIndex (3, 4, 5), true, ((mkRat (41819) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [180, 23, 194, 2, 11, 52, 179], ⟨areaIndex (4, 5, 7), true, ((mkRat (261993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [38, 195, 12, 200, 0, 201], ⟨areaIndex (0, 3, 6), true, ((mkRat (7359) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [209, 29, 194, 213, 11, 205, 212], ⟨areaIndex (4, 6, 7), true, ((mkRat (329473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [41, 214, 12, 206, 37, 38], ⟨areaIndex (0, 1, 6), false, ((mkRat (553087) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [41, 33, 204, 54, 41], ⟨areaIndex (0, 4, 9), false, ((mkRat (9537) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [41, 33, 204, 54, 201, 205], ⟨areaIndex (3, 7, 9), true, ((mkRat (9841) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [210, 199, 12, 194, 5, 186, 25], ⟨areaIndex (2, 3, 6), true, ((mkRat (120863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [45, 29, 26, 218, 5, 209], ⟨areaIndex (0, 3, 6), false, ((mkRat (238099) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [45, 29, 26, 218, 16, 190, 19], ⟨areaIndex (1, 4, 6), true, ((mkRat (15169) 100000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [218, 26, 29], ⟨areaIndex (2, 3, 5), true, ((mkRat (306863) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [28, 217, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (10733) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [192, 2, 23, 0, 215], ⟨areaIndex (1, 3, 5), true, ((mkRat (145291) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [222, 0, 190, 201, 39], ⟨areaIndex (1, 3, 7), true, ((mkRat (10901) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [222, 1, 52, 7, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (253431) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [28, 204, 33, 202, 216], ⟨areaIndex (3, 7, 9), true, ((mkRat (9871) 62500))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [223, 12, 29, 4, 23, 201, 210], ⟨areaIndex (1, 3, 6), true, ((mkRat (7951) 50000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [211, 12, 198, 201, 29, 11, 210], ⟨areaIndex (3, 4, 6), true, ((mkRat (52377) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [8, 18, 29, 47, 213, 17, 44], ⟨areaIndex (0, 5, 6), true, ((mkRat (24981) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [222, 200, 11, 227, 201, 220, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (283057) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [12, 208, 204, 29, 13, 207, 209], ⟨areaIndex (6, 7, 9), true, ((mkRat (108061) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 7), [1, 226, 52, 202, 4, 28, 41], ⟨areaIndex (1, 3, 9), true, ((mkRat (207403) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [225, 229, 7, 23, 1, 29, 36], ⟨areaIndex (4, 5, 6), true, ((mkRat (141477) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [222, 229, 11, 29, 201, 233, 39], ⟨areaIndex (5, 6, 7), true, ((mkRat (83059) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [23, 2, 229], ⟨areaIndex (0, 1, 6), true, ((mkRat (62181) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [222, 7, 41], ⟨areaIndex (0, 3, 7), true, ((mkRat (382269) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [28, 7, 216], ⟨areaIndex (0, 3, 9), true, ((mkRat (103607) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [67, 13, 231], ⟨areaIndex (0, 6, 7), false, ((mkRat (36353) 125000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 13, 231], ⟨areaIndex (0, 7, 9), true, ((mkRat (294061) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 226, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (5374) 15625))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [235, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (38159) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [37, 19, 10, 2, 236, 224, 240], ⟨areaIndex (3, 5, 7), true, ((mkRat (88527) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 9, false⟩, [37, 19, 10, 2, 237, 232, 28], ⟨areaIndex (3, 5, 9), true, ((mkRat (10997) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [215, 23, 229, 2, 36, 219], ⟨areaIndex (0, 3, 5), false, ((mkRat (371889) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 7, true⟩, [215, 23, 229, 2, 38, 238], ⟨areaIndex (0, 5, 7), false, ((mkRat (712607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [215, 23, 229, 2, 7, 225, 228], ⟨areaIndex (3, 4, 5), true, ((mkRat (41981) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [215, 23, 229, 2, 11, 52, 214], ⟨areaIndex (4, 5, 7), true, ((mkRat (262541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [38, 230, 12, 235, 0, 236], ⟨areaIndex (0, 3, 6), true, ((mkRat (46123) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [244, 29, 229, 248, 11, 240, 247], ⟨areaIndex (4, 6, 7), true, ((mkRat (165079) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [41, 249, 12, 241, 37, 38], ⟨areaIndex (0, 1, 6), false, ((mkRat (552293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [41, 33, 239, 54, 41], ⟨areaIndex (0, 4, 9), false, ((mkRat (476011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [41, 33, 239, 54, 236, 240], ⟨areaIndex (3, 7, 9), true, ((mkRat (1267) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [245, 234, 12, 229, 5, 221, 25], ⟨areaIndex (2, 3, 6), true, ((mkRat (12091) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [45, 29, 26, 253, 5, 244], ⟨areaIndex (0, 3, 6), false, ((mkRat (761) 1600))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [45, 29, 26, 253, 16, 225, 19], ⟨areaIndex (1, 4, 6), true, ((mkRat (75887) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [253, 26, 29], ⟨areaIndex (2, 3, 5), true, ((mkRat (30691) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [28, 252, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (551) 1600))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [227, 2, 23, 0, 250], ⟨areaIndex (1, 3, 5), true, ((mkRat (145633) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [257, 0, 225, 236, 39], ⟨areaIndex (1, 3, 7), true, ((mkRat (175047) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [257, 1, 52, 7, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (7929) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [28, 239, 33, 237, 251], ⟨areaIndex (3, 7, 9), true, ((mkRat (79331) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [258, 12, 29, 4, 23, 236, 245], ⟨areaIndex (1, 3, 6), true, ((mkRat (79733) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [246, 12, 233, 236, 29, 11, 245], ⟨areaIndex (3, 4, 6), true, ((mkRat (42059) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [8, 18, 29, 47, 248, 17, 44], ⟨areaIndex (0, 5, 6), true, ((mkRat (31243) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [257, 235, 11, 262, 236, 255, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (283981) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [12, 243, 239, 29, 13, 242, 244], ⟨areaIndex (6, 7, 9), true, ((mkRat (54273) 500000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 7), [1, 261, 52, 237, 4, 28, 41], ⟨areaIndex (1, 3, 9), true, ((mkRat (207867) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [260, 264, 7, 23, 1, 29, 36], ⟨areaIndex (4, 5, 6), true, ((mkRat (141531) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [257, 264, 11, 29, 236, 268, 39], ⟨areaIndex (5, 6, 7), true, ((mkRat (33301) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [23, 2, 264], ⟨areaIndex (0, 1, 6), true, ((mkRat (77743) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [257, 7, 41], ⟨areaIndex (0, 3, 7), true, ((mkRat (95797) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [28, 7, 251], ⟨areaIndex (0, 3, 9), true, ((mkRat (259437) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [67, 13, 266], ⟨areaIndex (0, 6, 7), false, ((mkRat (290339) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 13, 266], ⟨areaIndex (0, 7, 9), true, ((mkRat (147273) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 261, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (172331) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [270, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (47709) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [37, 19, 10, 2, 271, 259, 275], ⟨areaIndex (3, 5, 7), true, ((mkRat (177503) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 9, false⟩, [37, 19, 10, 2, 272, 267, 28], ⟨areaIndex (3, 5, 9), true, ((mkRat (220247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [250, 23, 264, 2, 36, 254], ⟨areaIndex (0, 3, 5), false, ((mkRat (743313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 7, true⟩, [250, 23, 264, 2, 38, 273], ⟨areaIndex (0, 5, 7), false, ((mkRat (712113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [250, 23, 264, 2, 7, 260, 263], ⟨areaIndex (3, 4, 5), true, ((mkRat (336579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [250, 23, 264, 2, 11, 52, 249], ⟨areaIndex (4, 5, 7), true, ((mkRat (131419) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [38, 265, 12, 270, 0, 271], ⟨areaIndex (0, 3, 6), true, ((mkRat (46201) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [279, 29, 264, 283, 11, 275, 282], ⟨areaIndex (4, 6, 7), true, ((mkRat (330539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [41, 284, 12, 276, 37, 38], ⟨areaIndex (0, 1, 6), false, ((mkRat (137963) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [41, 33, 274, 54, 41], ⟨areaIndex (0, 4, 9), false, ((mkRat (237763) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [41, 33, 274, 54, 271, 275], ⟨areaIndex (3, 7, 9), true, ((mkRat (31783) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [280, 269, 12, 264, 5, 256, 25], ⟨areaIndex (2, 3, 6), true, ((mkRat (15117) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [45, 29, 26, 288, 5, 279], ⟨areaIndex (0, 3, 6), false, ((mkRat (237659) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [45, 29, 26, 288, 16, 260, 19], ⟨areaIndex (1, 4, 6), true, ((mkRat (6073) 40000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [288, 26, 29], ⟨areaIndex (2, 3, 5), true, ((mkRat (38367) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [28, 287, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (68983) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [262, 2, 23, 0, 285], ⟨areaIndex (1, 3, 5), true, ((mkRat (4557) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [292, 0, 260, 271, 39], ⟨areaIndex (1, 3, 7), true, ((mkRat (350843) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [292, 1, 52, 7, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (253903) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [28, 274, 33, 272, 286], ⟨areaIndex (3, 7, 9), true, ((mkRat (79541) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [293, 12, 29, 4, 23, 271, 280], ⟨areaIndex (1, 3, 6), true, ((mkRat (79861) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [281, 12, 268, 271, 29, 11, 280], ⟨areaIndex (3, 4, 6), true, ((mkRat (52687) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [8, 18, 29, 47, 283, 17, 44], ⟨areaIndex (0, 5, 6), true, ((mkRat (125013) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [292, 270, 11, 297, 271, 290, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (71131) 250000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [12, 278, 274, 29, 13, 277, 279], ⟨areaIndex (6, 7, 9), true, ((mkRat (4353) 40000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 7), [1, 296, 52, 272, 4, 28, 41], ⟨areaIndex (1, 3, 9), true, ((mkRat (41627) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [295, 299, 7, 23, 1, 29, 36], ⟨areaIndex (4, 5, 6), true, ((mkRat (141563) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [292, 299, 11, 29, 271, 303, 39], ⟨areaIndex (5, 6, 7), true, ((mkRat (33347) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [23, 2, 299], ⟨areaIndex (0, 1, 6), true, ((mkRat (311013) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [292, 7, 41], ⟨areaIndex (0, 3, 7), true, ((mkRat (23983) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [28, 7, 286], ⟨areaIndex (0, 3, 9), true, ((mkRat (519359) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [67, 13, 301], ⟨areaIndex (0, 6, 7), false, ((mkRat (14503) 50000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 13, 301], ⟨areaIndex (0, 7, 9), true, ((mkRat (11793) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 296, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (172541) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [305, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (190861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [37, 19, 10, 2, 306, 294, 310], ⟨areaIndex (3, 5, 7), true, ((mkRat (355531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 9, false⟩, [37, 19, 10, 2, 307, 302, 28], ⟨areaIndex (3, 5, 9), true, ((mkRat (27553) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [285, 23, 299, 2, 36, 289], ⟨areaIndex (0, 3, 5), false, ((mkRat (46441) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 7, true⟩, [285, 23, 299, 2, 38, 308], ⟨areaIndex (0, 5, 7), false, ((mkRat (177959) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [285, 23, 299, 2, 7, 295, 298], ⟨areaIndex (3, 4, 5), true, ((mkRat (84249) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [285, 23, 299, 2, 11, 52, 284], ⟨areaIndex (4, 5, 7), true, ((mkRat (263003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [38, 300, 12, 305, 0, 306], ⟨areaIndex (0, 3, 6), true, ((mkRat (184987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [314, 29, 299, 318, 11, 310, 317], ⟨areaIndex (4, 6, 7), true, ((mkRat (66151) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [41, 319, 12, 311, 37, 38], ⟨areaIndex (0, 1, 6), false, ((mkRat (551601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [41, 33, 309, 54, 41], ⟨areaIndex (0, 4, 9), false, ((mkRat (475247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [41, 33, 309, 54, 306, 310], ⟨areaIndex (3, 7, 9), true, ((mkRat (39807) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [315, 304, 12, 299, 5, 291, 25], ⟨areaIndex (2, 3, 6), true, ((mkRat (2419) 20000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [45, 29, 26, 323, 5, 314], ⟨areaIndex (0, 3, 6), false, ((mkRat (118787) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [45, 29, 26, 323, 16, 295, 19], ⟨areaIndex (1, 4, 6), true, ((mkRat (75927) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [323, 26, 29], ⟨areaIndex (2, 3, 5), true, ((mkRat (6139) 20000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [28, 322, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (86307) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [297, 2, 23, 0, 320], ⟨areaIndex (1, 3, 5), true, ((mkRat (72967) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [327, 0, 295, 306, 39], ⟨areaIndex (1, 3, 7), true, ((mkRat (351281) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [327, 1, 52, 7, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (63501) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [28, 309, 33, 307, 321], ⟨areaIndex (3, 7, 9), true, ((mkRat (6373) 40000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [328, 12, 29, 4, 23, 306, 315], ⟨areaIndex (1, 3, 6), true, ((mkRat (159869) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [316, 12, 303, 306, 29, 11, 315], ⟨areaIndex (3, 4, 6), true, ((mkRat (211009) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [8, 18, 29, 47, 318, 17, 44], ⟨areaIndex (0, 5, 6), true, ((mkRat (31259) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [327, 305, 11, 332, 306, 325, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (7121) 25000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [12, 313, 309, 29, 13, 312, 314], ⟨areaIndex (6, 7, 9), true, ((mkRat (21797) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [330, 334, 7, 23, 1, 29, 36], ⟨areaIndex (4, 5, 6), true, ((mkRat (141581) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [327, 334, 11, 29, 306, 337, 39], ⟨areaIndex (5, 6, 7), true, ((mkRat (16687) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [23, 2, 334], ⟨areaIndex (0, 1, 6), true, ((mkRat (77759) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [327, 7, 41], ⟨areaIndex (0, 3, 7), true, ((mkRat (384041) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [28, 7, 321], ⟨areaIndex (0, 3, 9), true, ((mkRat (259819) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [67, 13, 336], ⟨areaIndex (0, 6, 7), false, ((mkRat (2899) 10000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 13, 336], ⟨areaIndex (0, 7, 9), true, ((mkRat (58997) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 331, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (13813) 40000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [339, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (47719) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [37, 19, 10, 2, 340, 329, 344], ⟨areaIndex (3, 5, 7), true, ((mkRat (355837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [320, 23, 334, 2, 36, 324], ⟨areaIndex (0, 3, 5), false, ((mkRat (74291) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 7, true⟩, [320, 23, 334, 2, 38, 342], ⟨areaIndex (0, 5, 7), false, ((mkRat (711677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [320, 23, 334, 2, 7, 330, 333], ⟨areaIndex (3, 4, 5), true, ((mkRat (84309) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [320, 23, 334, 2, 11, 52, 319], ⟨areaIndex (4, 5, 7), true, ((mkRat (263097) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [38, 335, 12, 339, 0, 340], ⟨areaIndex (0, 3, 6), true, ((mkRat (185093) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [347, 29, 334, 351, 11, 344, 350], ⟨areaIndex (4, 6, 7), true, ((mkRat (165439) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [41, 352, 12, 345, 37, 38], ⟨areaIndex (0, 1, 6), false, ((mkRat (551459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [41, 33, 343, 54, 41], ⟨areaIndex (0, 4, 9), false, ((mkRat (475087) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [41, 33, 343, 54, 340, 344], ⟨areaIndex (3, 7, 9), true, ((mkRat (159409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [348, 338, 12, 334, 5, 326, 25], ⟨areaIndex (2, 3, 6), true, ((mkRat (60479) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [45, 29, 26, 356, 5, 347], ⟨areaIndex (0, 3, 6), false, ((mkRat (118763) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [45, 29, 26, 356, 16, 330, 19], ⟨areaIndex (1, 4, 6), true, ((mkRat (151871) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [28, 355, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (345409) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [332, 2, 23, 0, 353], ⟨areaIndex (1, 3, 5), true, ((mkRat (36499) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 9⟩), [28, 8, 349, 341, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (220559) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [28, 343, 33, 341, 354], ⟨areaIndex (3, 7, 9), true, ((mkRat (31893) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [360, 12, 29, 4, 23, 340, 348], ⟨areaIndex (1, 3, 6), true, ((mkRat (159953) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [349, 12, 337, 340, 29, 11, 348], ⟨areaIndex (3, 4, 6), true, ((mkRat (5279) 25000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [8, 18, 29, 47, 351, 17, 44], ⟨areaIndex (0, 5, 6), true, ((mkRat (2501) 20000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [359, 339, 11, 363, 340, 358, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (142511) 500000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [12, 361, 343, 29, 13, 346, 347], ⟨areaIndex (6, 7, 9), true, ((mkRat (54541) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [23, 2, 365], ⟨areaIndex (0, 1, 6), true, ((mkRat (6221) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [359, 7, 41], ⟨areaIndex (0, 3, 7), true, ((mkRat (192111) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [28, 7, 354], ⟨areaIndex (0, 3, 9), true, ((mkRat (259899) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 13, 367], ⟨areaIndex (0, 7, 9), true, ((mkRat (147541) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [356, 18, 363], ⟨areaIndex (1, 2, 3), true, ((mkRat (373911) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 362, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (69093) 200000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [368, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (47721) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [353, 23, 365, 2, 36, 357], ⟨areaIndex (0, 3, 5), false, ((mkRat (185707) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [353, 23, 365, 2, 11, 52, 352], ⟨areaIndex (4, 5, 7), true, ((mkRat (5263) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [38, 366, 12, 368, 0, 369], ⟨areaIndex (0, 3, 6), true, ((mkRat (37031) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [375, 29, 365, 377, 11, 373, 376], ⟨areaIndex (4, 6, 7), true, ((mkRat (82737) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [41, 378, 12, 374, 41], ⟨areaIndex (0, 4, 6), false, ((mkRat (109781) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 3, 7, false⟩, [41, 378, 12, 374, 369, 373], ⟨areaIndex (3, 6, 7), true, ((mkRat (46139) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [41, 33, 371, 54, 369, 373], ⟨areaIndex (3, 7, 9), true, ((mkRat (31903) 200000))⟩⟩]⟩,
   ⟨[⟨.endpoint 11 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-279) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 372 (1, 2, 3) true, [((mkRat (-373911) 1000000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 373 (3, 4, 7) false, [((mkRat (-269093) 200000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 19 (1, 4, 5) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 364 (3, 4, 6) true, [((mkRat (19721) 25000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 380 (3, 6, 7) false, [((mkRat (-46139) 250000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 368 (0, 1, 6) false, [((mkRat (-6221) 20000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 381 (3, 7, 9) true, [((mkRat (-31903) 200000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 28 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 29 (3, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    ⟨.endpoint 377 (0, 3, 6) true, [((mkRat (-37031) 200000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 10 (0, 4, 5) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 12 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 370 (0, 3, 9) true, [((mkRat (-259899) 500000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 379 (0, 4, 6) false, [((mkRat (109781) 250000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 378 (4, 6, 7) true, [((mkRat (-82737) 250000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 371 (0, 7, 9) true, [((mkRat (-147541) 500000), []), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.relation (.quad (0, 7, 4, 1) [5, 6, 9] false), [((mkRat (-93) 91), []), (1, [0, 3]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 30 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 27 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 32 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 34 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 33 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.endpoint 21 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 17 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩],
    [⟨0, 8, true, ((mkRat (51933) 62500))⟩,
    ⟨1, 0, true, ((mkRat (705959) 1000000))⟩,
    ⟨2, 1, false, ((mkRat (166571) 200000))⟩,
    ⟨3, 9, true, ((mkRat (582967) 1000000))⟩,
    ⟨4, 5, false, ((mkRat (764681) 1000000))⟩,
    ⟨5, 6, false, ((mkRat (838403) 1000000))⟩,
    ⟨6, 6, false, ((mkRat (750589) 1000000))⟩,
    ⟨7, 6, true, ((mkRat (6221) 20000))⟩,
    ⟨8, 12, false, ((mkRat (78443) 100000))⟩,
    ⟨9, 12, true, ((mkRat (265179) 500000))⟩,
    ⟨9, 13, true, ((mkRat (250377) 500000))⟩,
    ⟨10, 7, false, ((mkRat (290299) 500000))⟩,
    ⟨11, 7, true, ((mkRat (27181) 125000))⟩,
    ⟨12, 4, false, ((mkRat (26151) 125000))⟩,
    ⟨12, 5, true, ((mkRat (470639) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (274331) 1000000))⟩,
    ⟨14, 13, true, ((mkRat (574859) 1000000))⟩,
    ⟨15, 6, false, ((mkRat (668581) 1000000))⟩,
    ⟨16, 7, false, ((mkRat (133511) 250000))⟩,
    ⟨17, 13, true, ((mkRat (604263) 1000000))⟩,
    ⟨18, 8, true, ((mkRat (857163) 1000000))⟩,
    ⟨19, 2, true, ((mkRat (6979) 62500))⟩,
    ⟨20, 10, false, ((mkRat (872973) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (590811) 1000000))⟩,
    ⟨21, 10, true, ((mkRat (59307) 100000))⟩,
    ⟨22, 9, false, ((mkRat (210857) 250000))⟩,
    ⟨8, 12, false, ((mkRat (391007) 500000))⟩,
    ⟨23, 11, true, ((mkRat (99059) 125000))⟩,
    ⟨9, 12, true, ((mkRat (532577) 1000000))⟩,
    ⟨24, 13, false, ((mkRat (407973) 500000))⟩,
    ⟨13, 7, true, ((mkRat (276771) 1000000))⟩,
    ⟨15, 6, false, ((mkRat (325091) 500000))⟩,
    ⟨16, 7, false, ((mkRat (133507) 250000))⟩,
    ⟨17, 13, true, ((mkRat (304867) 500000))⟩,
    ⟨25, 3, false, ((mkRat (194933) 500000))⟩,
    ⟨18, 8, true, ((mkRat (862449) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (71563) 100000))⟩,
    ⟨20, 10, false, ((mkRat (87291) 100000))⟩,
    ⟨22, 9, false, ((mkRat (843411) 1000000))⟩,
    ⟨26, 0, false, ((mkRat (121871) 125000))⟩,
    ⟨27, 4, true, ((mkRat (95387) 1000000))⟩,
    ⟨28, 5, false, ((mkRat (751641) 1000000))⟩,
    ⟨4, 5, false, ((mkRat (374929) 500000))⟩,
    ⟨7, 6, true, ((mkRat (79759) 250000))⟩,
    ⟨23, 11, true, ((mkRat (794919) 1000000))⟩,
    ⟨9, 12, true, ((mkRat (533073) 1000000))⟩,
    ⟨24, 13, false, ((mkRat (815833) 1000000))⟩,
    ⟨12, 4, false, ((mkRat (39869) 200000))⟩,
    ⟨12, 5, true, ((mkRat (483209) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (281489) 1000000))⟩,
    ⟨15, 6, false, ((mkRat (161831) 250000))⟩,
    ⟨16, 7, false, ((mkRat (532293) 1000000))⟩,
    ⟨17, 13, true, ((mkRat (610027) 1000000))⟩,
    ⟨18, 8, true, ((mkRat (54513) 62500))⟩],
    [((mkRat (71563) 100000), (mkRat (121871) 125000)), ((mkRat (74921) 200000), (mkRat (166571) 200000)), ((mkRat (6979) 62500), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (194933) 500000)), ((mkRat (95387) 1000000), (mkRat (39869) 200000)), ((mkRat (483209) 1000000), (mkRat (374929) 500000)), ((mkRat (79759) 250000), (mkRat (161831) 250000)), ((mkRat (281489) 1000000), (mkRat (532293) 1000000)), ((mkRat (54513) 62500), 1), ((mkRat (590811) 1000000), (mkRat (843411) 1000000)), ((mkRat (59307) 100000), (mkRat (87291) 100000)), ((mkRat (794919) 1000000), 1), ((mkRat (533073) 1000000), (mkRat (391007) 500000)), ((mkRat (610027) 1000000), (mkRat (815833) 1000000))]⟩⟩

def bittt_node_rmppppmppStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-207941711173) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-55756528631) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-107503725811) 500000000000)),
    .box (0, 5, 7) false ((mkRat (-253328989677) 1000000000000)),
    .box (0, 5, 8) false ((mkRat (-8723176163) 100000000000)),
    .box (0, 5, 9) false ((mkRat (-5934590117) 62500000000)),
    .box (1, 2, 9) true ((mkRat (-215786180109) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-22446880611) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (11822008711) 200000000000)),
    .box (1, 5, 8) true ((mkRat (22314823637) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (47818205227) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (-3955483187) 50000000000)),
    .box (1, 6, 8) true ((mkRat (-67013859997) 500000000000)),
    .box (1, 6, 9) true ((mkRat (256977609) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (11605661059) 250000000000)),
    .box (2, 4, 5) true ((mkRat (-10356982591) 100000000000)),
    .box (2, 4, 9) false ((mkRat (29546749297) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-343991783887) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-391810813) 1600000000)),
    .box (2, 5, 9) false ((mkRat (-80832136907) 500000000000)),
    .box (2, 6, 7) false ((mkRat (44972216821) 500000000000)),
    .box (2, 7, 9) true ((mkRat (20030983409) 500000000000)),
    .box (3, 4, 5) true ((mkRat (-48046430409) 200000000000)),
    .box (3, 5, 8) false ((mkRat (-11678479689) 50000000000)),
    .box (3, 5, 9) false ((mkRat (-55440574311) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-6980108141) 100000000000)),
    .box (3, 6, 9) false ((mkRat (4128473539) 200000000000)),
    .box (4, 5, 6) true ((mkRat (-47269886197) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-150487485433) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-70909766401) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-15030718529) 125000000000)),
    .box (4, 6, 9) true ((mkRat (6684550457) 200000000000)),
    .box (5, 6, 7) true ((mkRat (13210179519) 500000000000)),
    .box (5, 6, 8) true ((mkRat (-84952343) 20000000000)),
    .box (5, 6, 9) true ((mkRat (6710375979) 500000000000)),
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨6, 0, 1, 7, 9⟩ ((6, 7, 9), true),
    .capacity ⟨(0, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (693502311143) 1000000000000)),
    .capacity ⟨(0, 7, 8), [6], 9, ((0, 8, 9), true)⟩ true ((mkRat (64960772023) 100000000000)),
    .plucker ⟨8, 0, 1, 2, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (71563) 100000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 8) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (74921) 200000))),
    (.floor (0, 2, 5) true, ((mkRat (36202501489) 200000000000))),
    (.floor (0, 2, 7) true, ((mkRat (44264150931) 200000000000))),
    (.floor (0, 3, 4) true, ((mkRat (451605738487) 500000000000))),
    (.floor (0, 3, 5) true, ((mkRat (86743882191) 200000000000))),
    (.floor (0, 3, 7) true, ((mkRat (6851) 20000))),
    (.floor (0, 3, 8) true, ((mkRat (57820949049) 100000000000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 9) false, ((mkRat (107503725811) 500000000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (121871) 125000))),
    (.cap (0, 1, 4) false .box, ((mkRat (23756679643) 62500000000))),
    (.cap (0, 1, 6) false .box, ((mkRat (19722505801) 31250000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (121871) 125000))),
    (.cap (0, 1, 8) false .box, ((mkRat (10638241461) 12500000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (41353083031) 200000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (60552859) 62500000))),
    (.cap (0, 3, 8) true .box, ((mkRat (5836096447) 6250000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (835163731) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (651127599) 1000000000))),
    (.cap (0, 5, 7) false .box, ((mkRat (693502311143) 1000000000000))),
    (.cap (0, 7, 9) true .box, ((mkRat (500887607797) 1000000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (140547984853) 200000000000))),
    (.cap (1, 3, 5) false .box, ((mkRat (422440599391) 1000000000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (8410568497) 15625000000))),
    (.cap (2, 3, 6) true .box, ((mkRat (86672249061) 250000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (527589587) 1000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (3297447711) 6250000000))),
    (.cap (4, 6, 8) true .box, ((mkRat (42673086801) 100000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [23, 8, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (91753) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [55, 39, 17], ⟨areaIndex (0, 4, 6), false, ((mkRat (115791) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [55, 42, 21], ⟨areaIndex (0, 4, 9), false, ((mkRat (115791) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [43, 16, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (401007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [7, 2, 14, 66, 48], ⟨areaIndex (0, 2, 5), true, ((mkRat (181449) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 6, 8⟩), [69, 3, 1, 18, 51], ⟨areaIndex (0, 4, 6), true, ((mkRat (40487) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [10, 17, 12, 71, 55], ⟨areaIndex (0, 3, 6), true, ((mkRat (167001) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 9⟩), [15, 19, 16, 17, 58], ⟨areaIndex (0, 4, 6), true, ((mkRat (6751) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [25, 2, 29, 0, 49], ⟨areaIndex (1, 3, 5), true, ((mkRat (119157) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [34, 1, 27, 10, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (31069) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 6, 8⟩), [40, 1, 27, 73, 56], ⟨areaIndex (1, 4, 6), true, ((mkRat (143653) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [33, 14, 38, 10, 55], ⟨areaIndex (3, 4, 5), true, ((mkRat (208) 625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [35, 15, 42, 10, 68], ⟨areaIndex (3, 4, 7), true, ((mkRat (80177) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [35, 15, 42, 10, 63], ⟨areaIndex (0, 4, 9), true, ((mkRat (56309) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [35, 38, 77, 42, 63], ⟨areaIndex (4, 5, 9), true, ((mkRat (26961) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 3, 4, 6⟩), [77, 29, 36, 26, 60], ⟨areaIndex (4, 5, 6), true, ((mkRat (93739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 7, 8⟩), [39, 18, 40, 17, 67], ⟨areaIndex (6, 7, 8), true, ((mkRat (56021) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [74, 17, 36, 4, 29, 12, 57], ⟨areaIndex (1, 3, 6), true, ((mkRat (77491) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [30, 17, 36, 9, 32, 12, 57], ⟨areaIndex (2, 3, 6), true, ((mkRat (11303) 100000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [77, 17, 81, 12, 36, 15, 57], ⟨areaIndex (3, 4, 6), true, ((mkRat (183997) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [78, 22, 42, 13, 35, 20, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (2103) 12500))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [11, 24, 36, 66, 72, 23, 59], ⟨areaIndex (0, 5, 6), true, ((mkRat (32017) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [78, 3, 15, 83, 12, 76, 53], ⟨areaIndex (1, 6, 7), true, ((mkRat (254161) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 6 7 8 9), [82, 35, 46, 85, 45, 78, 64], ⟨areaIndex (6, 7, 9), true, ((mkRat (21743) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [75, 87, 10, 29, 1, 36, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (145417) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [78, 87, 15, 36, 12, 90, 53], ⟨areaIndex (5, 6, 7), true, ((mkRat (20053) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [10, 46, 78, 22, 12, 43, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (87217) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [23, 70, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (367449) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [29, 2, 87], ⟨areaIndex (0, 1, 6), true, ((mkRat (78517) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [88, 50, 17], ⟨areaIndex (0, 1, 6), false, ((mkRat (627807) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [78, 10, 55], ⟨areaIndex (0, 3, 7), true, ((mkRat (77751) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [42, 55, 79], ⟨areaIndex (0, 7, 9), false, ((mkRat (460619) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [17, 19, 89], ⟨areaIndex (0, 7, 9), true, ((mkRat (58943) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [84, 32, 36], ⟨areaIndex (2, 3, 5), true, ((mkRat (29903) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 86, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (1107) 3125))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 92, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (180217) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [42, 80, 44], ⟨areaIndex (4, 5, 7), true, ((mkRat (73461) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [94, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (49343) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [47, 83, 72, 94, 79, 28, 35], ⟨areaIndex (4, 6, 9), true, ((mkRat (122971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [48, 26, 14, 2, 93, 7], ⟨areaIndex (0, 2, 5), true, ((mkRat (45389) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, true⟩, [48, 26, 14, 2, 47, 53], ⟨areaIndex (0, 3, 5), false, ((mkRat (734927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [95, 29, 87, 2, 79, 28, 104], ⟨areaIndex (4, 5, 9), true, ((mkRat (125369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [50, 88, 17, 94, 0, 96], ⟨areaIndex (0, 3, 6), true, ((mkRat (48373) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [106, 36, 87, 108, 15, 100, 102], ⟨areaIndex (4, 6, 7), true, ((mkRat (71001) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [106, 36, 87, 108, 79, 35, 107], ⟨areaIndex (4, 6, 9), true, ((mkRat (125381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [106, 36, 87, 108, 98, 86, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (32909) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [55, 109, 17, 103, 48, 50], ⟨areaIndex (0, 1, 6), false, ((mkRat (61787) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 3, 7, false⟩, [55, 109, 17, 103, 96, 100], ⟨areaIndex (3, 6, 7), true, ((mkRat (40939) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [57, 91, 17, 87, 6, 99, 31], ⟨areaIndex (2, 3, 6), true, ((mkRat (120629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 0, 7, true⟩, [97, 111, 19, 17, 97], ⟨areaIndex (0, 6, 7), false, ((mkRat (235983) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [61, 36, 32, 114, 6, 106], ⟨areaIndex (0, 3, 6), false, ((mkRat (464907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 3, 7, false⟩, [65, 45, 43, 110, 100, 113, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (6971) 40000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 8, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (568788569) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (176668170493) 500000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [94, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (221561) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 8, 6, 0), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 6, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (176668170493) 500000000000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (568788569) 1000000000))⟩⟩) ⟨areaIndex (0, 1, 4), areaIndex (0, 1, 6), areaIndex (1, 4, 6), (mkRat (20164) 15625)⟩, [1, 112], ⟨areaIndex (1, 4, 6), true, ((mkRat (34427) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 105, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (91889) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [17, 19, 111], ⟨areaIndex (0, 7, 9), true, ((mkRat (79409) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [114, 32, 36], ⟨areaIndex (2, 3, 5), true, ((mkRat (306629) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [35, 117, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (14411) 40000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [42, 107, 44], ⟨areaIndex (4, 5, 7), true, ((mkRat (311369) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [7, 2, 14, 120, 48], ⟨areaIndex (0, 2, 5), true, ((mkRat (181583) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [10, 17, 96, 118, 55], ⟨areaIndex (0, 3, 6), true, ((mkRat (20371) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [83, 2, 29, 0, 112], ⟨areaIndex (1, 3, 5), true, ((mkRat (81901) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [101, 1, 27, 10, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (141723) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [123, 121, 42, 96, 55], ⟨areaIndex (3, 7, 9), true, ((mkRat (22539) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [127, 17, 36, 4, 29, 96, 57], ⟨areaIndex (1, 3, 6), true, ((mkRat (33433) 200000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [122, 17, 36, 9, 32, 96, 57], ⟨areaIndex (2, 3, 6), true, ((mkRat (122931) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [11, 24, 36, 120, 126, 23, 59], ⟨areaIndex (0, 5, 6), true, ((mkRat (66499) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [123, 94, 15, 130, 96, 119, 53], ⟨areaIndex (1, 6, 7), true, ((mkRat (152801) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [128, 132, 10, 29, 1, 36, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (75717) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [123, 132, 15, 36, 96, 134, 53], ⟨areaIndex (5, 6, 7), true, ((mkRat (176837) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [10, 46, 123, 22, 96, 43, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (91993) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [23, 125, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (367583) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [29, 2, 132], ⟨areaIndex (0, 1, 6), true, ((mkRat (159499) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [133, 138, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (897) 1250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [123, 10, 55], ⟨areaIndex (0, 3, 7), true, ((mkRat (214161) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [42, 55, 121], ⟨areaIndex (0, 4, 9), false, ((mkRat (26533) 62500))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [131, 32, 36], ⟨areaIndex (2, 3, 5), true, ((mkRat (308931) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 129, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (45789) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 136, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (184993) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [48, 26, 14, 2, 137, 7], ⟨areaIndex (0, 2, 5), true, ((mkRat (181589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [112, 29, 132, 2, 47, 116], ⟨areaIndex (0, 3, 5), false, ((mkRat (347783) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 7, true⟩, [112, 29, 132, 2, 50, 115], ⟨areaIndex (0, 5, 7), false, ((mkRat (326247) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [112, 29, 132, 2, 79, 28, 110], ⟨areaIndex (4, 5, 9), true, ((mkRat (67283) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [50, 133, 17, 138, 0, 140], ⟨areaIndex (0, 3, 6), true, ((mkRat (52101) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [146, 36, 132, 149, 15, 143, 124], ⟨areaIndex (4, 6, 7), true, ((mkRat (373033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [146, 36, 132, 149, 79, 35, 148], ⟨areaIndex (4, 6, 9), true, ((mkRat (130663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [146, 36, 132, 149, 121, 129, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (139729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [55, 150, 17, 118, 48, 50], ⟨areaIndex (0, 1, 6), false, ((mkRat (1893) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [55, 150, 17, 118, 10, 140], ⟨areaIndex (0, 3, 6), true, ((mkRat (214207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [55, 150, 17, 118, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (369131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [55, 42, 121, 79, 140, 143], ⟨areaIndex (3, 7, 9), true, ((mkRat (93507) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [147, 135, 17, 132, 6, 142, 31], ⟨areaIndex (2, 3, 6), true, ((mkRat (1934) 15625))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [61, 36, 32, 157, 6, 146], ⟨areaIndex (0, 3, 6), false, ((mkRat (109787) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 8, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (568788569) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (176668170493) 500000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [138, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (225039) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 8, 6, 0), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 6, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (176668170493) 500000000000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (568788569) 1000000000))⟩⟩) ⟨areaIndex (0, 1, 4), areaIndex (0, 1, 6), areaIndex (1, 4, 6), (mkRat (20164) 15625)⟩, [1, 153], ⟨areaIndex (1, 4, 6), true, ((mkRat (35337) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 145, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (367589) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [36, 154, 132], ⟨areaIndex (0, 3, 5), true, ((mkRat (88041) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [17, 19, 152], ⟨areaIndex (0, 7, 9), true, ((mkRat (325729) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [157, 32, 36], ⟨areaIndex (2, 3, 5), true, ((mkRat (19361) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [35, 156, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (186507) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [42, 148, 44], ⟨areaIndex (4, 5, 7), true, ((mkRat (160283) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [43, 151, 45], ⟨areaIndex (4, 6, 8), true, ((mkRat (316663) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [7, 2, 14, 161, 48], ⟨areaIndex (0, 2, 5), true, ((mkRat (181591) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [6, 15, 7, 140, 53], ⟨areaIndex (0, 2, 7), true, ((mkRat (58057) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [10, 17, 140, 159, 55], ⟨areaIndex (0, 3, 6), true, ((mkRat (21599) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [130, 2, 29, 0, 153], ⟨areaIndex (1, 3, 5), true, ((mkRat (173481) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [144, 1, 27, 10, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (287539) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [165, 14, 166, 10, 55], ⟨areaIndex (3, 4, 5), true, ((mkRat (194111) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 7, 8⟩), [150, 18, 167, 17, 155], ⟨areaIndex (6, 7, 8), true, ((mkRat (43441) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [165, 163, 42, 140, 55], ⟨areaIndex (3, 7, 9), true, ((mkRat (96589) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [171, 17, 36, 139, 29, 140, 147], ⟨areaIndex (1, 3, 6), true, ((mkRat (94027) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [164, 17, 36, 169, 32, 140, 147], ⟨areaIndex (2, 3, 6), true, ((mkRat (1383) 10000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [173, 17, 134, 140, 36, 15, 147], ⟨areaIndex (3, 4, 6), true, ((mkRat (31707) 125000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [162, 24, 36, 161, 170, 23, 59], ⟨areaIndex (0, 5, 6), true, ((mkRat (67743) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [165, 138, 15, 176, 140, 160, 53], ⟨areaIndex (1, 6, 7), true, ((mkRat (167817) 500000))⟩⟩,
    ⟨.relation (.six 3 4 6 7 8 9), [174, 35, 46, 178, 45, 165, 64], ⟨areaIndex (6, 7, 9), true, ((mkRat (70547) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [172, 179, 10, 29, 1, 36, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (76363) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [10, 46, 165, 22, 140, 43, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (18981) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [23, 168, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (367591) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [29, 2, 179], ⟨areaIndex (0, 1, 6), true, ((mkRat (160743) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [180, 185, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (18753) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [165, 10, 55], ⟨areaIndex (0, 3, 7), true, ((mkRat (441061) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [35, 10, 141], ⟨areaIndex (0, 3, 9), true, ((mkRat (571683) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [42, 79, 163], ⟨areaIndex (0, 4, 7), true, ((mkRat (350137) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [97, 19, 181], ⟨areaIndex (0, 6, 7), false, ((mkRat (9061) 40000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [17, 19, 181], ⟨areaIndex (0, 7, 9), true, ((mkRat (163547) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [177, 32, 36], ⟨areaIndex (2, 3, 5), true, ((mkRat (3243) 10000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 175, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (189589) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 183, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (37581) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [153, 29, 179, 2, 47, 158], ⟨areaIndex (0, 3, 5), false, ((mkRat (339039) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 7, true⟩, [153, 29, 179, 2, 50, 190], ⟨areaIndex (0, 5, 7), false, ((mkRat (127259) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 2, 3, true⟩, [153, 29, 179, 2, 52, 59, 62], ⟨areaIndex (2, 3, 5), false, ((mkRat (267653) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [153, 29, 179, 2, 79, 28, 151], ⟨areaIndex (4, 5, 9), true, ((mkRat (34363) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [195, 36, 179, 170, 189, 193, 166], ⟨areaIndex (4, 6, 7), true, ((mkRat (76871) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [195, 36, 179, 170, 79, 35, 198], ⟨areaIndex (4, 6, 9), true, ((mkRat (66509) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [195, 36, 179, 170, 191, 175, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (72561) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [55, 199, 17, 159, 48, 50], ⟨areaIndex (0, 1, 6), false, ((mkRat (7188) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [55, 199, 17, 159, 10, 187], ⟨areaIndex (0, 3, 6), true, ((mkRat (219423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [55, 199, 17, 159, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (357809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 42, 191, 79, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (41507) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [55, 42, 191, 79, 187, 193], ⟨areaIndex (3, 7, 9), true, ((mkRat (9881) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [197, 36, 32, 177, 6, 195], ⟨areaIndex (0, 3, 6), false, ((mkRat (426313) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 8, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (568788569) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (176668170493) 500000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [185, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (113397) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 8, 6, 0), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 6, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (176668170493) 500000000000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (568788569) 1000000000))⟩⟩) ⟨areaIndex (0, 1, 4), areaIndex (0, 1, 6), areaIndex (1, 4, 6), (mkRat (20164) 15625)⟩, [1, 202], ⟨areaIndex (1, 4, 6), true, ((mkRat (89771) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [176, 203, 185], ⟨areaIndex (0, 1, 3), true, ((mkRat (728963) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [36, 203, 179], ⟨areaIndex (0, 3, 5), true, ((mkRat (447909) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [199, 208, 17], ⟨areaIndex (0, 4, 7), true, ((mkRat (704149) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [17, 19, 201], ⟨areaIndex (0, 7, 9), true, ((mkRat (165561) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [35, 206, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (19181) 50000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [42, 198, 44], ⟨areaIndex (4, 5, 7), true, ((mkRat (80863) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [43, 200, 45], ⟨areaIndex (4, 6, 8), true, ((mkRat (159509) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [6, 212, 7, 187, 53], ⟨areaIndex (0, 2, 7), true, ((mkRat (14883) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [10, 17, 187, 208, 55], ⟨areaIndex (0, 3, 6), true, ((mkRat (4407) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [176, 2, 29, 210, 202], ⟨areaIndex (1, 3, 5), true, ((mkRat (23173) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [194, 1, 27, 10, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (145017) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [214, 14, 215, 10, 55], ⟨areaIndex (3, 4, 5), true, ((mkRat (98131) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [35, 212, 42, 10, 63], ⟨areaIndex (0, 4, 9), true, ((mkRat (141667) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 7, 8⟩), [199, 18, 216, 17, 204], ⟨areaIndex (6, 7, 8), true, ((mkRat (182817) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [35, 213, 42, 188, 205], ⟨areaIndex (3, 7, 9), true, ((mkRat (202281) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [219, 17, 36, 186, 29, 187, 196], ⟨areaIndex (1, 3, 6), true, ((mkRat (50299) 250000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [192, 17, 36, 217, 32, 187, 196], ⟨areaIndex (2, 3, 6), true, ((mkRat (36667) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [221, 17, 182, 187, 36, 212, 196], ⟨areaIndex (3, 4, 6), true, ((mkRat (266153) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [211, 24, 36, 184, 218, 23, 59], ⟨areaIndex (0, 5, 6), true, ((mkRat (137083) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [214, 185, 212, 225, 187, 209, 53], ⟨areaIndex (1, 6, 7), true, ((mkRat (355257) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 6 7 8 9), [223, 35, 46, 227, 45, 214, 64], ⟨areaIndex (6, 7, 9), true, ((mkRat (73381) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [220, 228, 10, 29, 1, 36, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (38387) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [214, 228, 212, 36, 187, 231, 53], ⟨areaIndex (5, 6, 7), true, ((mkRat (47943) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [10, 46, 214, 22, 187, 43, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (19241) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [225, 218, 185], ⟨areaIndex (0, 1, 3), true, ((mkRat (92879) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [29, 2, 228], ⟨areaIndex (0, 1, 6), true, ((mkRat (323083) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [229, 235, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (38567) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [214, 10, 55], ⟨areaIndex (0, 3, 7), true, ((mkRat (451667) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [35, 10, 205], ⟨areaIndex (0, 3, 9), true, ((mkRat (581141) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [42, 222, 213], ⟨areaIndex (0, 4, 7), true, ((mkRat (11054) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [42, 55, 222], ⟨areaIndex (0, 7, 9), false, ((mkRat (45883) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [228, 17, 232], ⟨areaIndex (0, 5, 7), true, ((mkRat (84371) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [17, 18, 223], ⟨areaIndex (0, 7, 8), true, ((mkRat (368817) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [240, 19, 230], ⟨areaIndex (0, 6, 7), false, ((mkRat (54767) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [17, 19, 230], ⟨areaIndex (0, 7, 9), true, ((mkRat (166381) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [226, 32, 36], ⟨areaIndex (2, 3, 5), true, ((mkRat (83167) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 224, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (388281) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 233, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (37841) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [202, 29, 228, 2, 47, 207], ⟨areaIndex (0, 3, 5), false, ((mkRat (666953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 7, true⟩, [202, 29, 228, 2, 50, 243], ⟨areaIndex (0, 5, 7), false, ((mkRat (19533) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 7, true⟩, [202, 29, 228, 2, 236, 229], ⟨areaIndex (1, 5, 7), true, ((mkRat (28469) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 2, 3, true⟩, [202, 29, 228, 2, 52, 59, 62], ⟨areaIndex (2, 3, 5), false, ((mkRat (106099) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [202, 29, 228, 2, 10, 220, 227], ⟨areaIndex (3, 4, 5), true, ((mkRat (50257) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [202, 29, 228, 2, 222, 28, 200], ⟨areaIndex (4, 5, 9), true, ((mkRat (139567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 0, 2, false⟩, [50, 250, 241, 2, 184, 217], ⟨areaIndex (0, 2, 5), true, ((mkRat (36353) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [50, 229, 17, 235, 234, 237], ⟨areaIndex (0, 3, 6), true, ((mkRat (55137) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [248, 36, 228, 255, 239, 246, 215], ⟨areaIndex (4, 6, 7), true, ((mkRat (195161) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [248, 36, 228, 255, 222, 35, 253], ⟨areaIndex (4, 6, 9), true, ((mkRat (67469) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [248, 36, 228, 255, 244, 224, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (148893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [55, 256, 17, 208, 48, 50], ⟨areaIndex (0, 1, 6), false, ((mkRat (453067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [55, 256, 17, 208, 10, 237], ⟨areaIndex (0, 3, 6), true, ((mkRat (22323) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [55, 256, 17, 208, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (175921) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 42, 244, 222, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (204701) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [55, 42, 244, 222, 237, 246], ⟨areaIndex (3, 7, 9), true, ((mkRat (205001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [251, 36, 32, 226, 6, 248], ⟨areaIndex (0, 3, 6), false, ((mkRat (208403) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 2, 3, true⟩, [251, 36, 32, 226, 251], ⟨areaIndex (2, 3, 6), false, ((mkRat (68899) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 8, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (568788569) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (176668170493) 500000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [235, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (227921) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 8, 6, 0), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 6, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (176668170493) 500000000000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (568788569) 1000000000))⟩⟩) ⟨areaIndex (0, 1, 4), areaIndex (0, 1, 6), areaIndex (1, 4, 6), (mkRat (20164) 15625)⟩, [1, 259], ⟨areaIndex (1, 4, 6), true, ((mkRat (22631) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 254, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (73553) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [225, 260, 235], ⟨areaIndex (0, 1, 3), true, ((mkRat (747509) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [36, 260, 228], ⟨areaIndex (0, 3, 5), true, ((mkRat (453313) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [256, 266, 17], ⟨areaIndex (0, 4, 7), true, ((mkRat (711243) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [17, 19, 258], ⟨areaIndex (0, 7, 9), true, ((mkRat (334893) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [35, 263, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (391001) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [42, 253, 44], ⟨areaIndex (4, 5, 7), true, ((mkRat (325567) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [43, 257, 45], ⟨areaIndex (4, 6, 8), true, ((mkRat (160469) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 7⟩), [6, 236, 237, 268, 47], ⟨areaIndex (0, 2, 7), true, ((mkRat (60987) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 5, 7⟩), [276, 2, 268, 241, 50], ⟨areaIndex (0, 2, 5), true, ((mkRat (45599) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [10, 17, 237, 266, 55], ⟨areaIndex (0, 3, 6), true, ((mkRat (1399) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [225, 2, 29, 269, 259], ⟨areaIndex (1, 3, 5), true, ((mkRat (97369) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 5, 6⟩), [267, 2, 29, 1, 259], ⟨areaIndex (1, 4, 5), true, ((mkRat (2951) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [247, 1, 27, 10, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (72787) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [35, 271, 42, 10, 63], ⟨areaIndex (0, 4, 9), true, ((mkRat (56917) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 7, 8⟩), [256, 18, 275, 17, 261], ⟨areaIndex (6, 7, 8), true, ((mkRat (94001) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [35, 272, 42, 238, 262], ⟨areaIndex (3, 7, 9), true, ((mkRat (104043) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [279, 17, 36, 236, 29, 237, 249], ⟨areaIndex (1, 3, 6), true, ((mkRat (210941) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [245, 17, 36, 276, 32, 237, 249], ⟨areaIndex (2, 3, 6), true, ((mkRat (76497) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [252, 17, 231, 237, 36, 271, 249], ⟨areaIndex (3, 4, 6), true, ((mkRat (138299) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [287, 242, 275, 237, 247, 17, 55], ⟨areaIndex (3, 6, 8), true, ((mkRat (337853) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [270, 24, 36, 268, 278, 23, 59], ⟨areaIndex (0, 5, 6), true, ((mkRat (138283) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [273, 235, 271, 285, 237, 267, 53], ⟨areaIndex (1, 6, 7), true, ((mkRat (73929) 200000))⟩⟩,
    ⟨.relation (.six 3 4 6 7 8 9), [283, 35, 46, 287, 45, 273, 64], ⟨areaIndex (6, 7, 9), true, ((mkRat (150819) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [281, 289, 10, 29, 1, 36, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (77031) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [273, 289, 271, 36, 237, 292, 53], ⟨areaIndex (5, 6, 7), true, ((mkRat (97951) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [10, 46, 273, 22, 237, 43, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (194413) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [23, 277, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (92099) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [285, 278, 235], ⟨areaIndex (0, 1, 3), true, ((mkRat (94733) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 5)), [280, 14, 2], ⟨areaIndex (0, 1, 4), true, ((mkRat (17527) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [29, 2, 289], ⟨areaIndex (0, 1, 6), true, ((mkRat (324283) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [290, 298, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (49183) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [273, 10, 55], ⟨areaIndex (0, 3, 7), true, ((mkRat (57381) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [35, 10, 262], ⟨areaIndex (0, 3, 9), true, ((mkRat (586809) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [42, 282, 272], ⟨areaIndex (0, 4, 7), true, ((mkRat (356239) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [42, 55, 282], ⟨areaIndex (0, 7, 9), false, ((mkRat (457579) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [43, 282, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (94117) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [289, 17, 293], ⟨areaIndex (0, 5, 7), true, ((mkRat (85437) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [17, 18, 283], ⟨areaIndex (0, 7, 8), true, ((mkRat (187001) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [303, 19, 291], ⟨areaIndex (0, 6, 7), false, ((mkRat (668) 3125))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [17, 19, 291], ⟨areaIndex (0, 7, 9), true, ((mkRat (336819) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [286, 32, 36], ⟨areaIndex (2, 3, 5), true, ((mkRat (169497) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 284, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (197043) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 294, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (380413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [259, 29, 289, 2, 47, 264], ⟨areaIndex (0, 3, 5), false, ((mkRat (660267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 7, true⟩, [259, 29, 289, 2, 50, 307], ⟨areaIndex (0, 5, 7), false, ((mkRat (154647) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 4, true⟩, [259, 29, 289, 2, 297, 267], ⟨areaIndex (1, 4, 5), true, ((mkRat (47363) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 7, true⟩, [259, 29, 289, 2, 299, 290], ⟨areaIndex (1, 5, 7), true, ((mkRat (237407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 2, 3, true⟩, [259, 29, 289, 2, 52, 59, 265], ⟨areaIndex (2, 3, 5), false, ((mkRat (527397) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [259, 29, 289, 2, 10, 281, 287], ⟨areaIndex (3, 4, 5), true, ((mkRat (204831) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [259, 29, 289, 2, 304, 27, 275], ⟨areaIndex (4, 5, 8), true, ((mkRat (108647) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [259, 29, 289, 2, 282, 28, 257], ⟨areaIndex (4, 5, 9), true, ((mkRat (70467) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 0, 2, false⟩, [50, 315, 305, 2, 295, 276], ⟨areaIndex (0, 2, 5), true, ((mkRat (184683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [50, 290, 17, 298, 296, 300], ⟨areaIndex (0, 3, 6), true, ((mkRat (112487) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [312, 36, 289, 321, 302, 310, 274], ⟨areaIndex (4, 6, 7), true, ((mkRat (197207) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [312, 36, 289, 321, 282, 35, 319], ⟨areaIndex (4, 6, 9), true, ((mkRat (136317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [312, 36, 289, 321, 308, 284, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (30289) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 4, 5, false⟩, [54, 288, 18, 321, 14, 317, 318], ⟨areaIndex (4, 5, 6), true, ((mkRat (38621) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [55, 322, 17, 266, 48, 50], ⟨areaIndex (0, 1, 6), false, ((mkRat (44829) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [55, 322, 17, 266, 10, 300], ⟨areaIndex (0, 3, 6), true, ((mkRat (112927) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [55, 322, 17, 266, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (1391) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 42, 308, 282, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (81069) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [55, 42, 308, 282, 300, 310], ⟨areaIndex (3, 7, 9), true, ((mkRat (210051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [316, 36, 32, 286, 6, 312], ⟨areaIndex (0, 3, 6), false, ((mkRat (6422) 15625))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 2, 3, true⟩, [316, 36, 32, 286, 316], ⟨areaIndex (2, 3, 6), false, ((mkRat (341397) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 8, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (568788569) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (176668170493) 500000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [298, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (228767) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 8, 6, 0), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 6, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (176668170493) 500000000000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (568788569) 1000000000))⟩⟩) ⟨areaIndex (0, 1, 4), areaIndex (0, 1, 6), areaIndex (1, 4, 6), (mkRat (20164) 15625)⟩, [297, 326], ⟨areaIndex (1, 4, 6), true, ((mkRat (22877) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 320, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (370683) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [285, 327, 298], ⟨areaIndex (0, 1, 3), true, ((mkRat (380539) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 5), [314, 14, 2], ⟨areaIndex (0, 1, 4), true, ((mkRat (140363) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [36, 327, 289], ⟨areaIndex (0, 3, 5), true, ((mkRat (457137) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [322, 333, 17], ⟨areaIndex (0, 4, 7), true, ((mkRat (716181) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [17, 19, 324], ⟨areaIndex (0, 7, 9), true, ((mkRat (67489) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [35, 330, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (396051) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [42, 319, 44], ⟨areaIndex (4, 5, 7), true, ((mkRat (163467) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [43, 323, 45], ⟨areaIndex (4, 6, 8), true, ((mkRat (322317) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 7⟩), [6, 299, 300, 335, 47], ⟨areaIndex (0, 2, 7), true, ((mkRat (249593) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 5, 7⟩), [344, 2, 335, 305, 50], ⟨areaIndex (0, 2, 5), true, ((mkRat (186223) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [10, 17, 300, 333, 55], ⟨areaIndex (0, 3, 6), true, ((mkRat (226319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [285, 2, 29, 336, 326], ⟨areaIndex (1, 3, 5), true, ((mkRat (4033) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 5, 6⟩), [334, 2, 29, 337, 326], ⟨areaIndex (1, 4, 5), true, ((mkRat (19241) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [311, 337, 27, 10, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (58603) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [35, 339, 42, 10, 63], ⟨areaIndex (0, 4, 9), true, ((mkRat (57091) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 7, 8⟩), [322, 18, 343, 17, 328], ⟨areaIndex (6, 7, 8), true, ((mkRat (191677) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [35, 340, 42, 301, 329], ⟨areaIndex (3, 7, 9), true, ((mkRat (42411) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [347, 17, 36, 299, 29, 300, 313], ⟨areaIndex (1, 3, 6), true, ((mkRat (217639) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [309, 17, 36, 344, 32, 300, 313], ⟨areaIndex (2, 3, 6), true, ((mkRat (157503) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [317, 17, 325, 300, 36, 339, 313], ⟨areaIndex (3, 4, 6), true, ((mkRat (141951) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [355, 306, 343, 300, 311, 17, 55], ⟨areaIndex (3, 6, 8), true, ((mkRat (346659) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [338, 24, 36, 335, 346, 23, 59], ⟨areaIndex (0, 5, 6), true, ((mkRat (139503) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [341, 298, 339, 353, 300, 334, 53], ⟨areaIndex (1, 6, 7), true, ((mkRat (190079) 500000))⟩⟩,
    ⟨.relation (.six 3 4 6 7 8 9), [351, 35, 46, 355, 45, 341, 64], ⟨areaIndex (6, 7, 9), true, ((mkRat (38411) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [349, 357, 10, 29, 337, 36, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (154859) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [341, 357, 339, 36, 300, 360, 53], ⟨areaIndex (5, 6, 7), true, ((mkRat (199147) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [10, 46, 341, 22, 300, 43, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (195797) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [23, 345, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (372223) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [353, 346, 298], ⟨areaIndex (0, 1, 3), true, ((mkRat (768241) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 5)), [348, 14, 2], ⟨areaIndex (0, 1, 4), true, ((mkRat (56441) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [29, 2, 357], ⟨areaIndex (0, 1, 6), true, ((mkRat (325503) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [358, 366, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (798661) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [341, 10, 55], ⟨areaIndex (0, 3, 7), true, ((mkRat (232049) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [35, 10, 329], ⟨areaIndex (0, 3, 9), true, ((mkRat (295433) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [42, 55, 350], ⟨areaIndex (0, 7, 9), false, ((mkRat (456709) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [43, 350, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (94291) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [357, 17, 361], ⟨areaIndex (0, 5, 7), true, ((mkRat (8633) 20000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [17, 18, 351], ⟨areaIndex (0, 7, 8), true, ((mkRat (377677) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [370, 19, 359], ⟨areaIndex (0, 6, 7), false, ((mkRat (42013) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [17, 19, 359], ⟨areaIndex (0, 7, 9), true, ((mkRat (84911) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [354, 32, 36], ⟨areaIndex (2, 3, 5), true, ((mkRat (343503) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 352, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (79611) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 362, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (381797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [326, 29, 357, 2, 47, 331], ⟨areaIndex (0, 3, 5), false, ((mkRat (65571) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 7, true⟩, [326, 29, 357, 2, 50, 374], ⟨areaIndex (0, 5, 7), false, ((mkRat (76753) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 4, true⟩, [326, 29, 357, 2, 365, 334], ⟨areaIndex (1, 4, 5), true, ((mkRat (1508) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 7, true⟩, [326, 29, 357, 2, 367, 358], ⟨areaIndex (1, 5, 7), true, ((mkRat (244551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 2, 3, true⟩, [326, 29, 357, 2, 52, 59, 332], ⟨areaIndex (2, 3, 5), false, ((mkRat (262443) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [326, 29, 357, 2, 10, 349, 355], ⟨areaIndex (3, 4, 5), true, ((mkRat (25951) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [326, 29, 357, 2, 371, 27, 343], ⟨areaIndex (4, 5, 8), true, ((mkRat (43817) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [326, 29, 357, 2, 350, 28, 323], ⟨areaIndex (4, 5, 9), true, ((mkRat (17739) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 0, 2, false⟩, [50, 382, 372, 2, 363, 344], ⟨areaIndex (0, 2, 5), true, ((mkRat (188603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [50, 358, 17, 366, 364, 368], ⟨areaIndex (0, 3, 6), true, ((mkRat (3566) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [379, 36, 357, 388, 339, 377, 342], ⟨areaIndex (4, 6, 7), true, ((mkRat (49659) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [379, 36, 357, 388, 350, 35, 386], ⟨areaIndex (4, 6, 9), true, ((mkRat (3433) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 4, 5, false⟩, [54, 356, 18, 388, 14, 384, 385], ⟨areaIndex (4, 5, 6), true, ((mkRat (155907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [55, 389, 17, 333, 48, 50], ⟨areaIndex (0, 1, 6), false, ((mkRat (444953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [55, 389, 17, 333, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (86223) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 42, 375, 350, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (10063) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [55, 42, 375, 350, 368, 377], ⟨areaIndex (3, 7, 9), true, ((mkRat (5339) 25000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [383, 36, 32, 354, 6, 379], ⟨areaIndex (0, 3, 6), false, ((mkRat (406873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 2, 3, true⟩, [383, 36, 32, 354, 383], ⟨areaIndex (2, 3, 6), false, ((mkRat (169443) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 8, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (568788569) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (176668170493) 500000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [366, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (57407) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 8, 6, 0), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 6, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (176668170493) 500000000000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (568788569) 1000000000))⟩⟩) ⟨areaIndex (0, 1, 4), areaIndex (0, 1, 6), areaIndex (1, 4, 6), (mkRat (20164) 15625)⟩, [365, 392], ⟨areaIndex (1, 4, 6), true, ((mkRat (92451) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 387, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (374603) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [353, 388, 366], ⟨areaIndex (0, 1, 3), true, ((mkRat (385683) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 5), [381, 14, 2], ⟨areaIndex (0, 1, 4), true, ((mkRat (17657) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [36, 388, 357], ⟨areaIndex (0, 3, 5), true, ((mkRat (460727) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [389, 398, 17], ⟨areaIndex (0, 4, 7), true, ((mkRat (7199) 10000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [35, 395, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (9989) 25000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [42, 386, 44], ⟨areaIndex (4, 5, 7), true, ((mkRat (40989) 125000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [43, 390, 45], ⟨areaIndex (4, 6, 8), true, ((mkRat (8083) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 7⟩), [6, 367, 368, 400, 47], ⟨areaIndex (0, 2, 7), true, ((mkRat (127249) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 5, 7⟩), [408, 2, 400, 372, 50], ⟨areaIndex (0, 2, 5), true, ((mkRat (47531) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 7⟩), [368, 366, 401, 17, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (114261) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [353, 2, 29, 401, 392], ⟨areaIndex (1, 3, 5), true, ((mkRat (25839) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 5, 6⟩), [399, 2, 29, 402, 392], ⟨areaIndex (1, 4, 5), true, ((mkRat (48847) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [378, 402, 27, 10, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (294659) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [35, 404, 42, 10, 63], ⟨areaIndex (0, 4, 9), true, ((mkRat (286111) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 7, 8⟩), [389, 18, 407, 17, 393], ⟨areaIndex (6, 7, 8), true, ((mkRat (194307) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [35, 375, 42, 369, 394], ⟨areaIndex (3, 7, 9), true, ((mkRat (214989) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [411, 17, 36, 367, 29, 368, 380], ⟨areaIndex (1, 3, 6), true, ((mkRat (44513) 200000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [376, 17, 36, 408, 32, 368, 380], ⟨areaIndex (2, 3, 6), true, ((mkRat (32173) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [384, 17, 391, 368, 36, 404, 380], ⟨areaIndex (3, 4, 6), true, ((mkRat (289763) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [419, 373, 407, 368, 378, 17, 55], ⟨areaIndex (3, 6, 8), true, ((mkRat (353219) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [403, 24, 36, 400, 410, 23, 59], ⟨areaIndex (0, 5, 6), true, ((mkRat (140789) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [405, 366, 404, 417, 368, 399, 53], ⟨areaIndex (1, 6, 7), true, ((mkRat (97047) 250000))⟩⟩,
    ⟨.relation (.six 3 4 6 7 8 9), [415, 35, 46, 419, 45, 405, 64], ⟨areaIndex (6, 7, 9), true, ((mkRat (155759) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [405, 421, 404, 36, 368, 391, 53], ⟨areaIndex (5, 6, 7), true, ((mkRat (25231) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [10, 46, 405, 22, 368, 43, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (787) 4000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [23, 409, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (94031) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [417, 410, 366], ⟨areaIndex (0, 1, 3), true, ((mkRat (77659) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 5)), [412, 14, 2], ⟨areaIndex (0, 1, 4), true, ((mkRat (141847) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [29, 2, 421], ⟨areaIndex (0, 1, 6), true, ((mkRat (326789) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [422, 429, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (807977) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [405, 10, 55], ⟨areaIndex (0, 3, 7), true, ((mkRat (467607) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [35, 10, 394], ⟨areaIndex (0, 3, 9), true, ((mkRat (593691) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [42, 55, 414], ⟨areaIndex (0, 7, 9), false, ((mkRat (456053) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [43, 414, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (472111) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [421, 17, 424], ⟨areaIndex (0, 5, 7), true, ((mkRat (435637) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [17, 18, 415], ⟨areaIndex (0, 7, 8), true, ((mkRat (380307) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [433, 19, 423], ⟨areaIndex (0, 6, 7), false, ((mkRat (103647) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [17, 19, 423], ⟨areaIndex (0, 7, 9), true, ((mkRat (341759) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [418, 32, 36], ⟨areaIndex (2, 3, 5), true, ((mkRat (69373) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 416, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (400989) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 425, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (1531) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [392, 29, 421, 2, 47, 396], ⟨areaIndex (0, 3, 5), false, ((mkRat (163113) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 7, true⟩, [392, 29, 421, 2, 50, 437], ⟨areaIndex (0, 5, 7), false, ((mkRat (610737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 4, true⟩, [392, 29, 421, 2, 428, 399], ⟨areaIndex (1, 4, 5), true, ((mkRat (97941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 7, true⟩, [392, 29, 421, 2, 430, 422], ⟨areaIndex (1, 5, 7), true, ((mkRat (250011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 2, 3, true⟩, [392, 29, 421, 2, 52, 59, 397], ⟨areaIndex (2, 3, 5), false, ((mkRat (523027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [392, 29, 421, 2, 10, 413, 419], ⟨areaIndex (3, 4, 5), true, ((mkRat (419529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [392, 29, 421, 2, 434, 27, 407], ⟨areaIndex (4, 5, 8), true, ((mkRat (220377) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [392, 29, 421, 2, 414, 28, 390], ⟨areaIndex (4, 5, 9), true, ((mkRat (1141) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 0, 2, false⟩, [50, 445, 435, 2, 426, 408], ⟨areaIndex (0, 2, 5), true, ((mkRat (12021) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [50, 422, 17, 429, 427, 431], ⟨areaIndex (0, 3, 6), true, ((mkRat (230809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [442, 36, 421, 451, 404, 440, 406], ⟨areaIndex (4, 6, 7), true, ((mkRat (199777) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [442, 36, 421, 451, 414, 35, 449], ⟨areaIndex (4, 6, 9), true, ((mkRat (138081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 4, 5, false⟩, [54, 420, 18, 451, 14, 447, 448], ⟨areaIndex (4, 5, 6), true, ((mkRat (31401) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [55, 452, 17, 398, 48, 50], ⟨areaIndex (0, 1, 6), false, ((mkRat (442289) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [55, 452, 17, 398, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (34261) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 42, 438, 414, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (80081) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [55, 42, 438, 414, 431, 440], ⟨areaIndex (3, 7, 9), true, ((mkRat (1351) 6250))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [446, 36, 32, 418, 6, 442], ⟨areaIndex (0, 3, 6), false, ((mkRat (40389) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 2, 3, true⟩, [446, 36, 32, 418, 446], ⟨areaIndex (2, 3, 6), false, ((mkRat (337027) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 8, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (568788569) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (176668170493) 500000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [429, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (46107) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 8, 6, 0), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 6, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (176668170493) 500000000000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (568788569) 1000000000))⟩⟩) ⟨areaIndex (0, 1, 4), areaIndex (0, 1, 6), areaIndex (1, 4, 6), (mkRat (20164) 15625)⟩, [428, 455], ⟨areaIndex (1, 4, 6), true, ((mkRat (5827) 31250))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 450, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (11823) 31250))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [417, 451, 429], ⟨areaIndex (0, 1, 3), true, ((mkRat (780163) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 5), [444, 14, 2], ⟨areaIndex (0, 1, 4), true, ((mkRat (283941) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [36, 451, 421], ⟨areaIndex (0, 3, 5), true, ((mkRat (232299) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [452, 461, 17], ⟨areaIndex (0, 4, 7), true, ((mkRat (723089) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [55, 452, 461], ⟨areaIndex (0, 6, 7), false, ((mkRat (8203) 40000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [35, 458, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (5027) 12500))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [42, 449, 44], ⟨areaIndex (4, 5, 7), true, ((mkRat (2629) 8000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [43, 453, 45], ⟨areaIndex (4, 6, 8), true, ((mkRat (324081) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 7⟩), [6, 430, 431, 463, 47], ⟨areaIndex (0, 2, 7), true, ((mkRat (10341) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 5, 7⟩), [472, 2, 463, 435, 50], ⟨areaIndex (0, 2, 5), true, ((mkRat (48427) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 7⟩), [431, 429, 464, 17, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (4623) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [417, 2, 29, 464, 455], ⟨areaIndex (1, 3, 5), true, ((mkRat (210843) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 5, 6⟩), [462, 2, 29, 465, 455], ⟨areaIndex (1, 4, 5), true, ((mkRat (98911) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [441, 465, 27, 10, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (36989) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [35, 467, 42, 10, 63], ⟨areaIndex (0, 4, 9), true, ((mkRat (286673) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 7, 8⟩), [452, 18, 471, 17, 456], ⟨areaIndex (6, 7, 8), true, ((mkRat (196427) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [35, 438, 42, 432, 457], ⟨areaIndex (3, 7, 9), true, ((mkRat (27159) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [475, 17, 36, 430, 29, 431, 443], ⟨areaIndex (1, 3, 6), true, ((mkRat (45269) 200000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [439, 17, 36, 472, 32, 431, 443], ⟨areaIndex (2, 3, 6), true, ((mkRat (16339) 100000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [447, 17, 454, 431, 36, 467, 443], ⟨areaIndex (3, 4, 6), true, ((mkRat (147101) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [483, 436, 471, 431, 441, 17, 55], ⟨areaIndex (3, 6, 8), true, ((mkRat (89511) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [466, 24, 36, 463, 474, 23, 59], ⟨areaIndex (0, 5, 6), true, ((mkRat (142143) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [469, 429, 467, 481, 431, 462, 53], ⟨areaIndex (1, 6, 7), true, ((mkRat (394573) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 6 7 8 9), [479, 35, 46, 483, 45, 469, 64], ⟨areaIndex (6, 7, 9), true, ((mkRat (78687) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [464, 42, 431, 28, 430, 35, 457], ⟨areaIndex (1, 3, 7), true, ((mkRat (477477) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [469, 485, 467, 36, 431, 454, 53], ⟨areaIndex (5, 6, 7), true, ((mkRat (204189) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [10, 46, 469, 22, 431, 43, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (19743) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [23, 473, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (94927) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [481, 474, 429], ⟨areaIndex (0, 1, 3), true, ((mkRat (196071) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 5)), [476, 14, 2], ⟨areaIndex (0, 1, 4), true, ((mkRat (284911) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [29, 2, 485], ⟨areaIndex (0, 1, 6), true, ((mkRat (328143) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [486, 494, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (203929) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [50, 494, 17], ⟨areaIndex (1, 6, 7), false, ((mkRat (22153) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [469, 10, 55], ⟨areaIndex (0, 3, 7), true, ((mkRat (470207) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [35, 10, 457], ⟨areaIndex (0, 3, 9), true, ((mkRat (297903) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [43, 478, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (472673) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [485, 17, 489], ⟨areaIndex (0, 5, 7), true, ((mkRat (109833) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [17, 18, 479], ⟨areaIndex (0, 7, 8), true, ((mkRat (382427) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [17, 19, 487], ⟨areaIndex (0, 7, 9), true, ((mkRat (171687) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [482, 32, 36], ⟨areaIndex (2, 3, 5), true, ((mkRat (34939) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 480, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (50409) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 490, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (38343) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [48, 476, 14, 2, 497, 488, 504], ⟨areaIndex (3, 5, 7), true, ((mkRat (87769) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [455, 29, 485, 2, 47, 459], ⟨areaIndex (0, 3, 5), false, ((mkRat (324941) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 7, true⟩, [455, 29, 485, 2, 50, 468], ⟨areaIndex (0, 5, 7), false, ((mkRat (608077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 4, true⟩, [455, 29, 485, 2, 493, 462], ⟨areaIndex (1, 4, 5), true, ((mkRat (19823) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 7, true⟩, [455, 29, 485, 2, 495, 486], ⟨areaIndex (1, 5, 7), true, ((mkRat (254487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 2, 3, true⟩, [455, 29, 485, 2, 52, 59, 460], ⟨areaIndex (2, 3, 5), false, ((mkRat (260777) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [455, 29, 485, 2, 10, 477, 483], ⟨areaIndex (3, 4, 5), true, ((mkRat (422807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [455, 29, 485, 2, 499, 27, 471], ⟨areaIndex (4, 5, 8), true, ((mkRat (221423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [455, 29, 485, 2, 478, 28, 453], ⟨areaIndex (4, 5, 9), true, ((mkRat (71601) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 6, 7, true⟩, [455, 29, 485, 2, 17, 496], ⟨areaIndex (5, 6, 7), false, ((mkRat (60273) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 0, 2, false⟩, [50, 510, 500, 2, 491, 472], ⟨areaIndex (0, 2, 5), true, ((mkRat (2447) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [50, 486, 17, 494, 492, 497], ⟨areaIndex (0, 3, 6), true, ((mkRat (233067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [507, 36, 485, 517, 467, 504, 470], ⟨areaIndex (4, 6, 7), true, ((mkRat (2007) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [507, 36, 485, 517, 478, 35, 514], ⟨areaIndex (4, 6, 9), true, ((mkRat (138719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 4, 5, false⟩, [54, 484, 18, 517, 14, 512, 513], ⟨areaIndex (4, 5, 6), true, ((mkRat (157901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [55, 518, 17, 461, 48, 50], ⟨areaIndex (0, 1, 6), false, ((mkRat (220067) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [55, 518, 17, 461, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (85191) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 42, 502, 478, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (39879) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [55, 42, 502, 478, 497, 504], ⟨areaIndex (3, 7, 9), true, ((mkRat (218163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [511, 36, 32, 482, 6, 507], ⟨areaIndex (0, 3, 6), false, ((mkRat (200767) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 2, 3, true⟩, [511, 36, 32, 482, 511], ⟨areaIndex (2, 3, 6), false, ((mkRat (167777) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 8, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (568788569) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (176668170493) 500000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [494, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (23149) 100000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 8, 6, 0), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 6, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (176668170493) 500000000000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (568788569) 1000000000))⟩⟩) ⟨areaIndex (0, 1, 4), areaIndex (0, 1, 6), areaIndex (1, 4, 6), (mkRat (20164) 15625)⟩, [493, 521], ⟨areaIndex (1, 4, 6), true, ((mkRat (187739) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 516, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (1193) 3125))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [481, 517, 494], ⟨areaIndex (0, 1, 3), true, ((mkRat (157511) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 5), [509, 14, 2], ⟨areaIndex (0, 1, 4), true, ((mkRat (57023) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [36, 517, 485], ⟨areaIndex (0, 3, 5), true, ((mkRat (46821) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [518, 527, 17], ⟨areaIndex (0, 4, 7), true, ((mkRat (72589) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [55, 518, 527], ⟨areaIndex (0, 6, 7), false, ((mkRat (101137) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [35, 524, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (404163) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [42, 514, 44], ⟨areaIndex (4, 5, 7), true, ((mkRat (164601) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [43, 519, 45], ⟨areaIndex (4, 6, 8), true, ((mkRat (324719) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 7⟩), [6, 495, 497, 529, 47], ⟨areaIndex (0, 2, 7), true, ((mkRat (65481) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 5, 7⟩), [538, 2, 529, 500, 50], ⟨areaIndex (0, 2, 5), true, ((mkRat (197009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 7⟩), [497, 494, 530, 17, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (233379) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 5, 6⟩), [528, 2, 29, 531, 521], ⟨areaIndex (1, 4, 5), true, ((mkRat (99913) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 7⟩), [29, 495, 486, 2, 521], ⟨areaIndex (1, 5, 7), true, ((mkRat (255733) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [505, 531, 27, 10, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (2969) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [35, 533, 42, 10, 63], ⟨areaIndex (0, 4, 9), true, ((mkRat (287167) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 3, 6, 7⟩), [506, 29, 36, 542, 515], ⟨areaIndex (1, 3, 5), true, ((mkRat (214343) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 7, 8⟩), [518, 18, 537, 17, 522], ⟨areaIndex (6, 7, 8), true, ((mkRat (198169) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [35, 502, 42, 498, 523], ⟨areaIndex (3, 7, 9), true, ((mkRat (219021) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [545, 17, 36, 495, 29, 497, 508], ⟨areaIndex (1, 3, 6), true, ((mkRat (57363) 250000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [503, 17, 36, 538, 32, 497, 508], ⟨areaIndex (2, 3, 6), true, ((mkRat (165409) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [512, 17, 520, 497, 36, 533, 508], ⟨areaIndex (3, 4, 6), true, ((mkRat (148891) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [550, 501, 537, 497, 505, 17, 55], ⟨areaIndex (3, 6, 8), true, ((mkRat (361873) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [532, 24, 36, 529, 540, 23, 59], ⟨areaIndex (0, 5, 6), true, ((mkRat (143369) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [535, 494, 533, 548, 497, 528, 53], ⟨areaIndex (1, 6, 7), true, ((mkRat (79983) 200000))⟩⟩,
    ⟨.relation (.six 3 4 6 7 8 9), [546, 35, 46, 550, 45, 535, 64], ⟨areaIndex (6, 7, 9), true, ((mkRat (31733) 200000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [530, 42, 497, 28, 495, 35, 523], ⟨areaIndex (1, 3, 7), true, ((mkRat (241773) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [535, 552, 533, 36, 497, 520, 53], ⟨areaIndex (5, 6, 7), true, ((mkRat (206119) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [23, 539, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (383009) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [548, 540, 494], ⟨areaIndex (0, 1, 3), true, ((mkRat (395487) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 5)), [541, 14, 2], ⟨areaIndex (0, 1, 4), true, ((mkRat (285913) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [29, 2, 552], ⟨areaIndex (0, 1, 6), true, ((mkRat (329369) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [553, 560, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (205571) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [50, 560, 17], ⟨areaIndex (1, 6, 7), false, ((mkRat (552599) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [535, 10, 55], ⟨areaIndex (0, 3, 7), true, ((mkRat (47221) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [35, 10, 523], ⟨areaIndex (0, 3, 9), true, ((mkRat (597421) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [43, 544, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (473167) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [552, 17, 556], ⟨areaIndex (0, 5, 7), true, ((mkRat (55311) 125000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [17, 18, 546], ⟨areaIndex (0, 7, 8), true, ((mkRat (384169) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [17, 19, 554], ⟨areaIndex (0, 7, 9), true, ((mkRat (68933) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [549, 24, 548], ⟨areaIndex (1, 2, 3), true, ((mkRat (487861) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [549, 32, 36], ⟨areaIndex (2, 3, 5), true, ((mkRat (351409) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 547, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (405021) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad false), [569], ⟨areaIndex (1, 3, 4), false, ((mkRat (512139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [48, 541, 14, 2, 563, 555, 571], ⟨areaIndex (3, 5, 7), true, ((mkRat (220947) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [521, 29, 552, 2, 47, 525], ⟨areaIndex (0, 3, 5), false, ((mkRat (40487) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 7, true⟩, [521, 29, 552, 2, 50, 534], ⟨areaIndex (0, 5, 7), false, ((mkRat (605689) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 4, true⟩, [521, 29, 552, 2, 559, 528], ⟨areaIndex (1, 4, 5), true, ((mkRat (50041) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 7, true⟩, [521, 29, 552, 2, 561, 553], ⟨areaIndex (1, 5, 7), true, ((mkRat (258249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 2, 3, true⟩, [521, 29, 552, 2, 52, 59, 526], ⟨areaIndex (2, 3, 5), false, ((mkRat (104071) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [521, 29, 552, 2, 10, 543, 550], ⟨areaIndex (3, 4, 5), true, ((mkRat (425199) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [521, 29, 552, 2, 565, 27, 537], ⟨areaIndex (4, 5, 8), true, ((mkRat (222291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [521, 29, 552, 2, 544, 28, 519], ⟨areaIndex (4, 5, 9), true, ((mkRat (143687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 6, 7, true⟩, [521, 29, 552, 2, 17, 562], ⟨areaIndex (5, 6, 7), false, ((mkRat (299421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 0, 2, false⟩, [50, 577, 566, 2, 557, 538], ⟨areaIndex (0, 2, 5), true, ((mkRat (49703) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [50, 553, 17, 560, 558, 563], ⟨areaIndex (0, 3, 6), true, ((mkRat (234973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [574, 36, 552, 584, 533, 571, 536], ⟨areaIndex (4, 6, 7), true, ((mkRat (100733) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [574, 36, 552, 584, 544, 35, 581], ⟨areaIndex (4, 6, 9), true, ((mkRat (139261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 4, 5, false⟩, [54, 551, 18, 584, 14, 579, 580], ⟨areaIndex (4, 5, 6), true, ((mkRat (7931) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [55, 585, 17, 527, 48, 50], ⟨areaIndex (0, 1, 6), false, ((mkRat (219173) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [55, 585, 17, 527, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (10601) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 42, 568, 544, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (397499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [55, 42, 568, 544, 563, 571], ⟨areaIndex (3, 7, 9), true, ((mkRat (219731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [578, 36, 32, 549, 6, 574], ⟨areaIndex (0, 3, 6), false, ((mkRat (399619) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 8, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (568788569) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (176668170493) 500000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [560, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (46471) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 8, 6, 0), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 6, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (176668170493) 500000000000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (568788569) 1000000000))⟩⟩) ⟨areaIndex (0, 1, 4), areaIndex (0, 1, 6), areaIndex (1, 4, 6), (mkRat (20164) 15625)⟩, [559, 588], ⟨areaIndex (1, 4, 6), true, ((mkRat (47199) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 583, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (96203) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [548, 584, 560], ⟨areaIndex (0, 1, 3), true, ((mkRat (396897) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 5), [576, 14, 2], ⟨areaIndex (0, 1, 4), true, ((mkRat (143041) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [36, 584, 552], ⟨areaIndex (0, 3, 5), true, ((mkRat (235671) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [585, 593, 17], ⟨areaIndex (0, 4, 7), true, ((mkRat (728287) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [35, 591, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (405731) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [42, 581, 44], ⟨areaIndex (4, 5, 7), true, ((mkRat (329687) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [43, 586, 45], ⟨areaIndex (4, 6, 8), true, ((mkRat (325261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 597, 10, 595, 47], ⟨areaIndex (0, 2, 4), true, ((mkRat (191889) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 7⟩), [6, 561, 563, 595, 47], ⟨areaIndex (0, 2, 7), true, ((mkRat (264813) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 5, 7⟩), [604, 2, 595, 566, 50], ⟨areaIndex (0, 2, 5), true, ((mkRat (99953) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 7⟩), [563, 560, 596, 17, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (117621) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 5, 6⟩), [594, 2, 29, 597, 588], ⟨areaIndex (1, 4, 5), true, ((mkRat (403) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 7⟩), [29, 561, 553, 2, 588], ⟨areaIndex (1, 5, 7), true, ((mkRat (259303) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [569, 10, 572, 52, 47], ⟨areaIndex (2, 3, 4), true, ((mkRat (343343) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [41, 597, 27, 599, 56], ⟨areaIndex (1, 4, 7), true, ((mkRat (144881) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [35, 599, 42, 10, 63], ⟨areaIndex (0, 4, 9), true, ((mkRat (287589) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 3, 6, 7⟩), [573, 29, 36, 608, 582], ⟨areaIndex (1, 3, 5), true, ((mkRat (217791) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 7, 8⟩), [585, 18, 602, 17, 589], ⟨areaIndex (6, 7, 8), true, ((mkRat (199633) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [41, 561, 610, 567, 55], ⟨areaIndex (1, 7, 8), true, ((mkRat (158209) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [35, 568, 42, 564, 590], ⟨areaIndex (3, 7, 9), true, ((mkRat (220413) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [612, 17, 36, 561, 29, 563, 575], ⟨areaIndex (1, 3, 6), true, ((mkRat (116101) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [570, 17, 36, 604, 32, 563, 575], ⟨areaIndex (2, 3, 6), true, ((mkRat (83561) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [579, 17, 587, 563, 36, 599, 575], ⟨areaIndex (3, 4, 6), true, ((mkRat (12031) 40000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [598, 24, 36, 595, 606, 23, 59], ⟨areaIndex (0, 5, 6), true, ((mkRat (72217) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [600, 560, 599, 616, 563, 594, 53], ⟨areaIndex (1, 6, 7), true, ((mkRat (202249) 500000))⟩⟩,
    ⟨.relation (.six 3 4 6 7 8 9), [613, 35, 46, 618, 45, 600, 64], ⟨areaIndex (6, 7, 9), true, ((mkRat (159727) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [600, 619, 599, 36, 563, 587, 53], ⟨areaIndex (5, 6, 7), true, ((mkRat (25963) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [10, 46, 600, 22, 563, 43, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (9917) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [23, 605, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (192953) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [616, 606, 560], ⟨areaIndex (0, 1, 3), true, ((mkRat (796813) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 5)), [607, 14, 2], ⟨areaIndex (0, 1, 4), true, ((mkRat (1147) 4000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [29, 2, 619], ⟨areaIndex (0, 1, 6), true, ((mkRat (165217) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [620, 627, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (206983) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [609, 52, 53], ⟨areaIndex (0, 2, 4), false, ((mkRat (832269) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [600, 10, 55], ⟨areaIndex (0, 3, 7), true, ((mkRat (236889) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [35, 10, 590], ⟨areaIndex (0, 3, 9), true, ((mkRat (74839) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 606, 619], ⟨areaIndex (0, 3, 5), true, ((mkRat (118169) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [43, 611, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (473589) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [619, 17, 622], ⟨areaIndex (0, 5, 7), true, ((mkRat (222569) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [17, 18, 613], ⟨areaIndex (0, 7, 8), true, ((mkRat (385633) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [17, 19, 621], ⟨areaIndex (0, 7, 9), true, ((mkRat (345727) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [617, 24, 616], ⟨areaIndex (1, 2, 3), true, ((mkRat (123081) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [617, 32, 36], ⟨areaIndex (2, 3, 5), true, ((mkRat (176561) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 615, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (406413) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 623, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (19217) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [588, 29, 619, 2, 47, 592], ⟨areaIndex (0, 3, 5), false, ((mkRat (646051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 7, 8, false⟩, [588, 29, 619, 2, 635, 614, 613], ⟨areaIndex (5, 7, 8), true, ((mkRat (13453) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [50, 620, 17, 627, 625, 630], ⟨areaIndex (0, 3, 6), true, ((mkRat (236577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [641, 36, 619, 643, 599, 639, 601], ⟨areaIndex (4, 6, 7), true, ((mkRat (404219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [55, 644, 17, 593, 48, 50], ⟨areaIndex (0, 1, 6), false, ((mkRat (436843) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [55, 42, 636, 611, 630, 639], ⟨areaIndex (3, 7, 9), true, ((mkRat (220997) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 603 (0, 2, 4) true, [((mkRat (-191889) 500000), []), (1, [1])]⟩,
    ⟨.endpoint 629 (0, 2, 4) true, [((mkRat (832269) 1000000), []), (-1, [1])]⟩,
    ⟨.endpoint 624 (0, 1, 2) false, [((mkRat (-192953) 500000), []), (1, [0, 1])]⟩,
    ⟨.endpoint 625 (0, 1, 3) false, [((mkRat (-796813) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 599 (0, 4, 7) false, [((mkRat (-728287) 1000000), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 628 (0, 1, 7) false, [((mkRat (-206983) 250000), []), (1, [0, 8])]⟩,
    ⟨.endpoint 633 (0, 4, 8) false, [((mkRat (-473589) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 5 (0, 1, 8) false, [((mkRat (-347) 500), []), (1, [0, 10])]⟩,
    ⟨.endpoint 626 (0, 1, 4) false, [((mkRat (-1147) 4000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 609 (2, 3, 4) true, [((mkRat (656657) 1000000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 637 (1, 2, 3) true, [((mkRat (-123081) 250000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 639 (3, 4, 7) false, [((mkRat (-1406413) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 640 (3, 4, 8) false, [((mkRat (-69217) 50000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 41 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 614 (1, 7, 8) true, [((mkRat (-158209) 1000000), []), (-1, [0, 8]), (1, [0, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 610 (1, 4, 7) false, [((mkRat (-144881) 1000000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 27 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 23 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 642 (5, 7, 8) true, [((mkRat (-13453) 62500), []), (1, [4, 9]), (-1, [4, 11]), (-1, [5, 8]), (1, [5, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 618 (3, 4, 6) true, [((mkRat (27969) 40000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 602 (4, 6, 8) true, [((mkRat (-325261) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 627 (0, 1, 6) false, [((mkRat (-165217) 500000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 645 (0, 1, 6) false, [((mkRat (436843) 1000000), []), (-1, [0, 6])]⟩,
    ⟨.endpoint 646 (3, 7, 9) true, [((mkRat (-220997) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 35 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 42 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 632 (0, 3, 5) true, [((mkRat (-118169) 250000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 14 (0, 4, 5) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 17 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 631 (0, 3, 9) true, [((mkRat (-74839) 125000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 634 (0, 5, 7) false, [((mkRat (-222569) 500000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 601 (4, 5, 7) true, [((mkRat (-329687) 1000000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 644 (4, 6, 7) true, [((mkRat (-404219) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 636 (0, 7, 9) true, [((mkRat (-345727) 1000000), []), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 45 (6, 8, 9) true, [((mkRat (-93) 1000), []), (1, [6, 11]), (-1, [6, 13]), (-1, [7, 10]), (1, [7, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (0, 7, 4, 1) [5, 6, 9] false), [((mkRat (-93) 91), []), (1, [0, 3]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.relation (.quad (0, 7, 8, 9) [6] false), [((mkRat (-449) 1000), []), (1, [8, 11]), (-1, [9, 10]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 6 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 635 (0, 7, 8) true, [((mkRat (-385633) 1000000), []), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 37 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 638 (2, 3, 5) true, [((mkRat (-176561) 500000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 24 (1, 2, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 1]), (1, [0, 6]), (1, [1, 7])]⟩,
    ⟨.endpoint 46 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 36 (3, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    ⟨.endpoint 18 (0, 6, 8) true, [((mkRat (-93) 1000), []), (1, [6, 11]), (-1, [7, 10])]⟩],
    [⟨0, 1, true, ((mkRat (191889) 500000))⟩,
    ⟨1, 1, false, ((mkRat (832269) 1000000))⟩,
    ⟨2, 1, true, ((mkRat (197907) 500000))⟩,
    ⟨3, 0, true, ((mkRat (796813) 1000000))⟩,
    ⟨4, 8, true, ((mkRat (893123) 1000000))⟩,
    ⟨5, 0, true, ((mkRat (206983) 250000))⟩,
    ⟨6, 10, true, ((mkRat (695371) 1000000))⟩,
    ⟨7, 10, true, ((mkRat (355909) 500000))⟩,
    ⟨8, 3, true, ((mkRat (9191) 31250))⟩,
    ⟨9, 1, false, ((mkRat (194097) 250000))⟩,
    ⟨10, 1, false, ((mkRat (664153) 1000000))⟩,
    ⟨11, 9, true, ((mkRat (687411) 1000000))⟩,
    ⟨12, 10, true, ((mkRat (726763) 1000000))⟩,
    ⟨12, 11, true, ((mkRat (816079) 1000000))⟩,
    ⟨13, 9, false, ((mkRat (839323) 1000000))⟩,
    ⟨13, 11, true, ((mkRat (426607) 500000))⟩,
    ⟨14, 11, true, ((mkRat (431739) 500000))⟩,
    ⟨15, 0, false, ((mkRat (481141) 500000))⟩,
    ⟨16, 0, false, ((mkRat (917659) 1000000))⟩,
    ⟨17, 4, true, ((mkRat (3167) 31250))⟩,
    ⟨18, 1, true, ((mkRat (137) 320))⟩,
    ⟨18, 5, false, ((mkRat (127521) 200000))⟩,
    ⟨19, 11, true, ((mkRat (172969) 200000))⟩,
    ⟨20, 6, false, ((mkRat (286463) 500000))⟩,
    ⟨21, 7, false, ((mkRat (438041) 1000000))⟩,
    ⟨21, 10, true, ((mkRat (746799) 1000000))⟩,
    ⟨22, 6, true, ((mkRat (360083) 1000000))⟩,
    ⟨23, 6, false, ((mkRat (32977) 62500))⟩,
    ⟨24, 12, false, ((mkRat (696291) 1000000))⟩,
    ⟨25, 12, true, ((mkRat (68143) 125000))⟩,
    ⟨25, 13, true, ((mkRat (31281) 50000))⟩,
    ⟨26, 13, false, ((mkRat (811111) 1000000))⟩,
    ⟨27, 5, true, ((mkRat (60499) 125000))⟩,
    ⟨28, 3, true, ((mkRat (304803) 1000000))⟩,
    ⟨28, 4, false, ((mkRat (155581) 1000000))⟩,
    ⟨28, 5, true, ((mkRat (498489) 1000000))⟩,
    ⟨29, 6, false, ((mkRat (501943) 1000000))⟩,
    ⟨29, 7, true, ((mkRat (13621) 40000))⟩,
    ⟨30, 13, true, ((mkRat (10306) 15625))⟩,
    ⟨31, 5, true, ((mkRat (257401) 500000))⟩,
    ⟨32, 5, false, ((mkRat (617249) 1000000))⟩,
    ⟨33, 7, false, ((mkRat (405779) 1000000))⟩,
    ⟨33, 8, true, ((mkRat (232803) 250000))⟩,
    ⟨34, 12, false, ((mkRat (67701) 100000))⟩,
    ⟨34, 13, true, ((mkRat (45029) 62500))⟩,
    ⟨35, 10, true, ((mkRat (373851) 500000))⟩,
    ⟨35, 12, false, ((mkRat (8219) 12500))⟩,
    ⟨36, 2, false, ((mkRat (5509) 25000))⟩,
    ⟨37, 8, true, ((mkRat (233053) 250000))⟩,
    ⟨38, 9, false, ((mkRat (818943) 1000000))⟩,
    ⟨39, 2, true, ((mkRat (140027) 1000000))⟩,
    ⟨40, 11, true, ((mkRat (899611) 1000000))⟩,
    ⟨4, 8, true, ((mkRat (937811) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (747793) 1000000))⟩,
    ⟨7, 10, true, ((mkRat (47267) 62500))⟩,
    ⟨8, 3, true, ((mkRat (312479) 1000000))⟩,
    ⟨10, 1, false, ((mkRat (76247) 125000))⟩,
    ⟨41, 10, false, ((mkRat (863017) 1000000))⟩,
    ⟨11, 9, true, ((mkRat (146231) 200000))⟩,
    ⟨12, 10, true, ((mkRat (3797) 5000))⟩,
    ⟨13, 11, true, ((mkRat (912031) 1000000))⟩,
    ⟨16, 0, false, ((mkRat (176201) 200000))⟩,
    ⟨17, 4, true, ((mkRat (105561) 1000000))⟩,
    ⟨18, 1, true, ((mkRat (253957) 500000))⟩,
    ⟨18, 4, false, ((mkRat (29597) 200000))⟩,
    ⟨18, 5, false, ((mkRat (144019) 250000))⟩,
    ⟨42, 1, false, ((mkRat (561383) 1000000))⟩,
    ⟨42, 2, true, ((mkRat (173089) 1000000))⟩,
    ⟨42, 5, true, ((mkRat (21497) 40000))⟩,
    ⟨19, 11, true, ((mkRat (919693) 1000000))⟩,
    ⟨43, 6, true, ((mkRat (371307) 1000000))⟩,
    ⟨21, 3, false, ((mkRat (73961) 200000))⟩,
    ⟨21, 10, true, ((mkRat (805691) 1000000))⟩,
    ⟨22, 6, true, ((mkRat (46883) 125000))⟩,
    ⟨44, 11, true, ((mkRat (116381) 125000))⟩,
    ⟨25, 12, true, ((mkRat (290997) 500000))⟩,
    ⟨26, 13, false, ((mkRat (198439) 250000))⟩,
    ⟨45, 6, false, ((mkRat (90147) 200000))⟩,
    ⟨45, 7, false, ((mkRat (186059) 500000))⟩,
    ⟨28, 3, true, ((mkRat (172339) 500000))⟩,
    ⟨28, 4, false, ((mkRat (30009) 250000))⟩,
    ⟨29, 6, false, ((mkRat (1527) 4000))⟩,
    ⟨29, 7, true, ((mkRat (367229) 1000000))⟩,
    ⟨29, 8, true, ((mkRat (61679) 62500))⟩,
    ⟨29, 9, false, ((mkRat (186047) 250000))⟩],
    [((mkRat (206983) 250000), (mkRat (176201) 200000)), ((mkRat (253957) 500000), (mkRat (561383) 1000000)), ((mkRat (173089) 1000000), (mkRat (5509) 25000)), ((mkRat (172339) 500000), (mkRat (73961) 200000)), ((mkRat (105561) 1000000), (mkRat (30009) 250000)), ((mkRat (21497) 40000), (mkRat (144019) 250000)), ((mkRat (46883) 125000), (mkRat (1527) 4000)), ((mkRat (367229) 1000000), (mkRat (186059) 500000)), ((mkRat (61679) 62500), 1), ((mkRat (146231) 200000), (mkRat (186047) 250000)), ((mkRat (805691) 1000000), (mkRat (863017) 1000000)), ((mkRat (116381) 125000), 1), ((mkRat (290997) 500000), (mkRat (8219) 12500)), ((mkRat (45029) 62500), (mkRat (198439) 250000))]⟩⟩

def bittt_node_rmppppmppEnd : CoordinateLeaf := ⟨bittt_node_rmppppmppStage1, 46⟩

def bittt_node_rmppppmppStage0Input : Box := [((mkRat (705843) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (209273) 1000000)), ((mkRat (235281) 500000), (mkRat (764719) 1000000)), ((mkRat (297411) 1000000), (mkRat (88523) 100000)), ((mkRat (123877) 1000000), (mkRat (589539) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (590321) 1000000), (mkRat (874319) 1000000)), ((mkRat (188449) 250000), 1), ((mkRat (265171) 500000), (mkRat (426209) 500000)), ((mkRat (2081) 5000), (mkRat (816557) 1000000))]

def bittt_node_rmppppmppStage0Facts0 : List SFact := (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmppppmppStage0SignData1 : List SignStep := (bittt_node_rmppppmppStage0.signs.drop 0).take 8
def bittt_node_rmppppmppStage0Facts1 : List SFact := bittt_node_rmppppmppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmppStage0Facts0
theorem bittt_node_rmppppmppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts0 bittt_node_rmppppmppStage0SignData1 = some bittt_node_rmppppmppStage0Facts1 := by
  decide +kernel

def bittt_node_rmppppmppStage0SignData2 : List SignStep := (bittt_node_rmppppmppStage0.signs.drop 8).take 8
def bittt_node_rmppppmppStage0Facts2 : List SFact := bittt_node_rmppppmppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmppStage0Facts1
theorem bittt_node_rmppppmppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts1 bittt_node_rmppppmppStage0SignData2 = some bittt_node_rmppppmppStage0Facts2 := by
  decide +kernel

def bittt_node_rmppppmppStage0SignData3 : List SignStep := (bittt_node_rmppppmppStage0.signs.drop 16).take 8
def bittt_node_rmppppmppStage0Facts3 : List SFact := bittt_node_rmppppmppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmppStage0Facts2
theorem bittt_node_rmppppmppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts2 bittt_node_rmppppmppStage0SignData3 = some bittt_node_rmppppmppStage0Facts3 := by
  decide +kernel

def bittt_node_rmppppmppStage0SignData4 : List SignStep := (bittt_node_rmppppmppStage0.signs.drop 24).take 8
def bittt_node_rmppppmppStage0Facts4 : List SFact := bittt_node_rmppppmppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmppStage0Facts3
theorem bittt_node_rmppppmppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts3 bittt_node_rmppppmppStage0SignData4 = some bittt_node_rmppppmppStage0Facts4 := by
  decide +kernel

def bittt_node_rmppppmppStage0SignData5 : List SignStep := (bittt_node_rmppppmppStage0.signs.drop 32).take 8
def bittt_node_rmppppmppStage0Facts5 : List SFact := bittt_node_rmppppmppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmppStage0Facts4
theorem bittt_node_rmppppmppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts4 bittt_node_rmppppmppStage0SignData5 = some bittt_node_rmppppmppStage0Facts5 := by
  decide +kernel

def bittt_node_rmppppmppStage0SignData6 : List SignStep := (bittt_node_rmppppmppStage0.signs.drop 40).take 1
def bittt_node_rmppppmppStage0Facts6 : List SFact := bittt_node_rmppppmppStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmppStage0Facts5
theorem bittt_node_rmppppmppStage0Signs6_checked :
    replaySigns .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts5 bittt_node_rmppppmppStage0SignData6 = some bittt_node_rmppppmppStage0Facts6 := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Signs_checked :
    replaySigns .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts0 bittt_node_rmppppmppStage0.signs = some bittt_node_rmppppmppStage0Facts6 := by
  let chunks := bittt_node_rmppppmppStage0SignData1 ++ (bittt_node_rmppppmppStage0SignData2 ++ (bittt_node_rmppppmppStage0SignData3 ++ (bittt_node_rmppppmppStage0SignData4 ++ (bittt_node_rmppppmppStage0SignData5 ++ (bittt_node_rmppppmppStage0SignData6)))))
  have hSteps : chunks = bittt_node_rmppppmppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts0 steps = some bittt_node_rmppppmppStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rmppppmppStage0Signs1_checked (replaySigns_compose bittt_node_rmppppmppStage0Signs2_checked (replaySigns_compose bittt_node_rmppppmppStage0Signs3_checked (replaySigns_compose bittt_node_rmppppmppStage0Signs4_checked (replaySigns_compose bittt_node_rmppppmppStage0Signs5_checked (bittt_node_rmppppmppStage0Signs6_checked))))))

theorem bittt_node_rmppppmppStage0Seeds0_checked :
    (listSlice bittt_node_rmppppmppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Seeds1_checked :
    (listSlice bittt_node_rmppppmppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Seeds2_checked :
    (listSlice bittt_node_rmppppmppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Seeds3_checked :
    (listSlice bittt_node_rmppppmppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Seeds4_checked :
    (listSlice bittt_node_rmppppmppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Seeds5_checked :
    (listSlice bittt_node_rmppppmppStage0.area.seeds (40,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Seeds_checked : bittt_node_rmppppmppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppmppStage0Seeds0_checked, bittt_node_rmppppmppStage0Seeds1_checked, bittt_node_rmppppmppStage0Seeds2_checked, bittt_node_rmppppmppStage0Seeds3_checked, bittt_node_rmppppmppStage0Seeds4_checked, bittt_node_rmppppmppStage0Seeds5_checked]

def bittt_node_rmppppmppStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (705843) 1000000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (17627487801) 100000000000))⟩,
    ⟨34, true, ((mkRat (901885514973) 1000000000000))⟩,
    ⟨35, true, ((mkRat (418607675747) 1000000000000))⟩,
    ⟨37, true, ((mkRat (242521) 1000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (114518619) 1000000000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (895777) 1000000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (395207) 1000000))⟩,
    ⟨17, false, (1)⟩,
    ⟨34, false, ((mkRat (48551711) 50000000))⟩,
    ⟨35, false, ((mkRat (37753187) 50000000))⟩,
    ⟨47, false, ((mkRat (431535911) 500000000))⟩,
    ⟨48, false, ((mkRat (166002479) 250000000))⟩,
    ⟨57, false, ((mkRat (359538137) 500000000))⟩,
    ⟨123, false, ((mkRat (143678962381) 200000000000))⟩,
    ⟨235, false, ((mkRat (54816297791) 100000000000))⟩,
    ⟨347, false, ((mkRat (533516207) 1000000000))⟩,
    ⟨12, true, ((mkRat (181137) 500000))⟩,
    ⟨49, false, ((mkRat (7673) 15625))⟩,
    ⟨36, true, ((mkRat (66653) 500000))⟩,
    ⟨135, true, ((mkRat (51123) 500000))⟩,
    ⟨134, true, ((mkRat (48709) 200000))⟩,
    ⟨147, true, ((mkRat (34069) 250000))⟩,
    ⟨347, true, ((mkRat (302231) 1000000))⟩,
    ⟨49, true, ((mkRat (278187) 1000000))⟩,
    ⟨379, true, ((mkRat (123833) 1000000))⟩,
    ⟨139, true, ((mkRat (179643) 1000000))⟩,
    ⟨136, true, ((mkRat (67173) 500000))⟩,
    ⟨56, true, ((mkRat (59173) 500000))⟩,
    ⟨167, true, ((mkRat (3304) 15625))⟩,
    ⟨137, true, ((mkRat (311033) 1000000))⟩,
    ⟨456, true, ((mkRat (34661) 250000))⟩,
    ⟨567, true, ((mkRat (137929) 1000000))⟩,
    ⟨16, true, ((mkRat (152173) 500000))⟩,
    ⟨16, false, ((mkRat (86943) 125000))⟩,
    ⟨37, true, ((mkRat (85261) 250000))⟩,
    ⟨39, true, ((mkRat (503813) 1000000))⟩,
    ⟨79, false, ((mkRat (98377) 200000))⟩,
    ⟨347, true, ((mkRat (309833) 1000000))⟩,
    ⟨46, true, ((mkRat (18677) 100000))⟩,
    ⟨469, true, ((mkRat (117879) 1000000))⟩,
    ⟨357, true, ((mkRat (317459) 1000000))⟩,
    ⟨359, true, ((mkRat (210061) 1000000))⟩,
    ⟨457, true, ((mkRat (229931) 1000000))⟩,
    ⟨459, true, ((mkRat (121087) 1000000))⟩,
    ⟨36, true, ((mkRat (84719) 500000))⟩,
    ⟨467, true, ((mkRat (299613) 1000000))⟩,
    ⟨469, true, ((mkRat (122111) 1000000))⟩,
    ⟨16, false, ((mkRat (146921) 250000))⟩,
    ⟨36, true, ((mkRat (21373) 125000))⟩,
    ⟨379, true, ((mkRat (68453) 500000))⟩,
    ⟨236, true, ((mkRat (23411) 200000))⟩,
    ⟨36, false, ((mkRat (241541) 500000))⟩,
    ⟨146, true, ((mkRat (150097) 1000000))⟩,
    ⟨235, true, ((mkRat (60611) 200000))⟩,
    ⟨347, true, ((mkRat (161453) 500000))⟩,
    ⟨135, true, ((mkRat (66479) 500000))⟩,
    ⟨134, true, ((mkRat (61697) 250000))⟩,
    ⟨345, true, ((mkRat (55013) 200000))⟩,
    ⟨379, true, ((mkRat (593) 4000))⟩,
    ⟨136, true, ((mkRat (7553) 50000))⟩,
    ⟨346, true, ((mkRat (191087) 1000000))⟩,
    ⟨56, true, ((mkRat (15403) 125000))⟩,
    ⟨167, true, ((mkRat (130943) 500000))⟩,
    ⟨679, true, ((mkRat (99337) 1000000))⟩,
    ⟨139, true, ((mkRat (40451) 200000))⟩,
    ⟨137, true, ((mkRat (329691) 1000000))⟩,
    ⟨456, true, ((mkRat (17529) 125000))⟩,
    ⟨567, true, ((mkRat (31339) 200000))⟩,
    ⟨16, true, ((mkRat (38653) 125000))⟩,
    ⟨37, true, ((mkRat (361719) 1000000))⟩,
    ⟨79, true, ((mkRat (285337) 1000000))⟩,
    ⟨347, true, ((mkRat (1337) 4000))⟩,
    ⟨467, true, ((mkRat (19653) 62500))⟩,
    ⟨46, true, ((mkRat (47441) 250000))⟩,
    ⟨357, true, ((mkRat (3383) 10000))⟩,
    ⟨359, true, ((mkRat (107691) 500000))⟩,
    ⟨345, true, ((mkRat (19703) 62500))⟩,
    ⟨457, true, ((mkRat (25273) 100000))⟩,
    ⟨36, true, ((mkRat (35499) 200000))⟩,
    ⟨467, true, ((mkRat (5006) 15625))⟩,
    ⟨16, false, ((mkRat (281809) 500000))⟩,
    ⟨49, false, ((mkRat (96947) 200000))⟩,
    ⟨379, true, ((mkRat (74741) 500000))⟩,
    ⟨236, true, ((mkRat (60083) 500000))⟩,
    ⟨146, true, ((mkRat (150647) 1000000))⟩,
    ⟨235, true, ((mkRat (153083) 500000))⟩,
    ⟨347, true, ((mkRat (167741) 500000))⟩,
    ⟨135, true, ((mkRat (141393) 1000000))⟩,
    ⟨134, true, ((mkRat (250853) 1000000))⟩,
    ⟨379, true, ((mkRat (37851) 250000))⟩,
    ⟨136, true, ((mkRat (6193) 40000))⟩,
    ⟨346, true, ((mkRat (201069) 1000000))⟩,
    ⟨56, true, ((mkRat (62033) 500000))⟩,
    ⟨167, true, ((mkRat (68401) 250000))⟩,
    ⟨679, true, ((mkRat (5167) 50000))⟩,
    ⟨139, true, ((mkRat (8131) 40000))⟩,
    ⟨137, true, ((mkRat (21123) 62500))⟩,
    ⟨456, true, ((mkRat (8809) 62500))⟩,
    ⟨567, true, ((mkRat (161833) 1000000))⟩,
    ⟨16, true, ((mkRat (155033) 500000))⟩,
    ⟨37, true, ((mkRat (74859) 200000))⟩,
    ⟨39, true, ((mkRat (10203) 20000))⟩,
    ⟨67, false, ((mkRat (59109) 200000))⟩,
    ⟨79, true, ((mkRat (14467) 50000))⟩,
    ⟨347, true, ((mkRat (84351) 250000))⟩,
    ⟨46, true, ((mkRat (4757) 25000))⟩,
    ⟨357, true, ((mkRat (346217) 1000000))⟩,
    ⟨359, true, ((mkRat (217113) 1000000))⟩,
    ⟨35, false, ((mkRat (749701) 1000000))⟩,
    ⟨57, false, ((mkRat (179689) 250000))⟩,
    ⟨345, true, ((mkRat (163833) 500000))⟩,
    ⟨457, true, ((mkRat (129341) 500000))⟩,
    ⟨36, true, ((mkRat (181699) 1000000))⟩,
    ⟨467, true, ((mkRat (32571) 100000))⟩,
    ⟨16, false, ((mkRat (557447) 1000000))⟩,
    ⟨49, false, ((mkRat (120183) 250000))⟩,
    ⟨379, true, ((mkRat (38361) 250000))⟩,
    ⟨236, true, ((mkRat (120581) 1000000))⟩,
    ⟨36, false, ((mkRat (239769) 500000))⟩,
    ⟨146, true, ((mkRat (151337) 1000000))⟩,
    ⟨235, true, ((mkRat (306581) 1000000))⟩,
    ⟨347, true, ((mkRat (84861) 250000))⟩,
    ⟨135, true, ((mkRat (71793) 500000))⟩,
    ⟨137, true, ((mkRat (68687) 200000))⟩,
    ⟨134, true, ((mkRat (126067) 500000))⟩,
    ⟨379, true, ((mkRat (30933) 200000))⟩,
    ⟨136, true, ((mkRat (31361) 200000))⟩,
    ⟨346, true, ((mkRat (20559) 100000))⟩,
    ⟨56, true, ((mkRat (124611) 1000000))⟩,
    ⟨167, true, ((mkRat (34849) 125000))⟩,
    ⟨679, true, ((mkRat (105773) 1000000))⟩,
    ⟨139, true, ((mkRat (20533) 100000))⟩,
    ⟨456, true, ((mkRat (141241) 1000000))⟩,
    ⟨567, true, ((mkRat (16447) 100000))⟩,
    ⟨16, true, ((mkRat (310611) 1000000))⟩,
    ⟨37, true, ((mkRat (378257) 1000000))⟩,
    ⟨39, true, ((mkRat (514153) 1000000))⟩,
    ⟨67, false, ((mkRat (36639) 125000))⟩,
    ⟨79, true, ((mkRat (291773) 1000000))⟩,
    ⟨347, true, ((mkRat (68133) 200000))⟩,
    ⟨46, true, ((mkRat (38123) 200000))⟩,
    ⟨357, true, ((mkRat (175081) 500000))⟩,
    ⟨359, true, ((mkRat (218539) 1000000))⟩,
    ⟨35, false, ((mkRat (746339) 1000000))⟩,
    ⟨57, false, ((mkRat (715237) 1000000))⟩,
    ⟨345, true, ((mkRat (166079) 500000))⟩,
    ⟨457, true, ((mkRat (10437) 40000))⟩,
    ⟨36, true, ((mkRat (91567) 500000))⟩,
    ⟨467, true, ((mkRat (328203) 1000000))⟩,
    ⟨16, false, ((mkRat (277279) 500000))⟩,
    ⟨49, false, ((mkRat (478299) 1000000))⟩,
    ⟨379, true, ((mkRat (6237) 40000))⟩,
    ⟨236, true, ((mkRat (120771) 1000000))⟩,
    ⟨36, false, ((mkRat (477317) 1000000))⟩,
    ⟨146, true, ((mkRat (75777) 500000))⟩,
    ⟨235, true, ((mkRat (306771) 1000000))⟩,
    ⟨347, true, ((mkRat (13677) 40000))⟩,
    ⟨135, true, ((mkRat (144667) 1000000))⟩,
    ⟨137, true, ((mkRat (346761) 1000000))⟩,
    ⟨134, true, ((mkRat (31617) 125000))⟩,
    ⟨379, true, ((mkRat (156703) 1000000))⟩,
    ⟨136, true, ((mkRat (19779) 125000))⟩,
    ⟨346, true, ((mkRat (52031) 250000))⟩,
    ⟨56, true, ((mkRat (31199) 250000))⟩,
    ⟨167, true, ((mkRat (140749) 500000))⟩,
    ⟨679, true, ((mkRat (53611) 500000))⟩,
    ⟨139, true, ((mkRat (206621) 1000000))⟩,
    ⟨456, true, ((mkRat (141387) 1000000))⟩,
    ⟨567, true, ((mkRat (82743) 500000))⟩,
    ⟨16, true, ((mkRat (77699) 250000))⟩,
    ⟨37, true, ((mkRat (190369) 500000))⟩,
    ⟨39, true, ((mkRat (258293) 500000))⟩,
    ⟨67, false, ((mkRat (291663) 1000000))⟩,
    ⟨79, true, ((mkRat (146611) 500000))⟩,
    ⟨347, true, ((mkRat (342703) 1000000))⟩,
    ⟨46, true, ((mkRat (23841) 125000))⟩,
    ⟨357, true, ((mkRat (11019) 31250))⟩,
    ⟨359, true, ((mkRat (43883) 200000))⟩,
    ⟨35, false, ((mkRat (148929) 200000))⟩,
    ⟨57, false, ((mkRat (71351) 100000))⟩,
    ⟨345, true, ((mkRat (41819) 125000))⟩,
    ⟨457, true, ((mkRat (261993) 1000000))⟩,
    ⟨36, true, ((mkRat (7359) 40000))⟩,
    ⟨467, true, ((mkRat (329473) 1000000))⟩,
    ⟨16, false, ((mkRat (553087) 1000000))⟩,
    ⟨49, false, ((mkRat (9537) 20000))⟩,
    ⟨379, true, ((mkRat (9841) 62500))⟩,
    ⟨236, true, ((mkRat (120863) 1000000))⟩,
    ⟨36, false, ((mkRat (238099) 500000))⟩,
    ⟨146, true, ((mkRat (15169) 100000))⟩,
    ⟨235, true, ((mkRat (306863) 1000000))⟩,
    ⟨347, true, ((mkRat (10733) 31250))⟩,
    ⟨135, true, ((mkRat (145291) 1000000))⟩,
    ⟨137, true, ((mkRat (10901) 31250))⟩,
    ⟨134, true, ((mkRat (253431) 1000000))⟩,
    ⟨379, true, ((mkRat (9871) 62500))⟩,
    ⟨136, true, ((mkRat (7951) 50000))⟩,
    ⟨346, true, ((mkRat (52377) 250000))⟩,
    ⟨56, true, ((mkRat (24981) 200000))⟩,
    ⟨167, true, ((mkRat (283057) 1000000))⟩,
    ⟨679, true, ((mkRat (108061) 1000000))⟩,
    ⟨139, true, ((mkRat (207403) 1000000))⟩,
    ⟨456, true, ((mkRat (141477) 1000000))⟩,
    ⟨567, true, ((mkRat (83059) 500000))⟩,
    ⟨16, true, ((mkRat (62181) 200000))⟩,
    ⟨37, true, ((mkRat (382269) 1000000))⟩,
    ⟨39, true, ((mkRat (103607) 200000))⟩,
    ⟨67, false, ((mkRat (36353) 125000))⟩,
    ⟨79, true, ((mkRat (294061) 1000000))⟩,
    ⟨347, true, ((mkRat (5374) 15625))⟩,
    ⟨46, true, ((mkRat (38159) 200000))⟩,
    ⟨357, true, ((mkRat (88527) 250000))⟩,
    ⟨359, true, ((mkRat (10997) 50000))⟩,
    ⟨35, false, ((mkRat (371889) 500000))⟩,
    ⟨57, false, ((mkRat (712607) 1000000))⟩,
    ⟨345, true, ((mkRat (41981) 125000))⟩,
    ⟨457, true, ((mkRat (262541) 1000000))⟩,
    ⟨36, true, ((mkRat (46123) 250000))⟩,
    ⟨467, true, ((mkRat (165079) 500000))⟩,
    ⟨16, false, ((mkRat (552293) 1000000))⟩,
    ⟨49, false, ((mkRat (476011) 1000000))⟩,
    ⟨379, true, ((mkRat (1267) 8000))⟩,
    ⟨236, true, ((mkRat (12091) 100000))⟩,
    ⟨36, false, ((mkRat (761) 1600))⟩,
    ⟨146, true, ((mkRat (75887) 500000))⟩,
    ⟨235, true, ((mkRat (30691) 100000))⟩,
    ⟨347, true, ((mkRat (551) 1600))⟩,
    ⟨135, true, ((mkRat (145633) 1000000))⟩,
    ⟨137, true, ((mkRat (175047) 500000))⟩,
    ⟨134, true, ((mkRat (7929) 31250))⟩,
    ⟨379, true, ((mkRat (79331) 500000))⟩,
    ⟨136, true, ((mkRat (79733) 500000))⟩,
    ⟨346, true, ((mkRat (42059) 200000))⟩,
    ⟨56, true, ((mkRat (31243) 250000))⟩,
    ⟨167, true, ((mkRat (283981) 1000000))⟩,
    ⟨679, true, ((mkRat (54273) 500000))⟩,
    ⟨139, true, ((mkRat (207867) 1000000))⟩,
    ⟨456, true, ((mkRat (141531) 1000000))⟩,
    ⟨567, true, ((mkRat (33301) 200000))⟩,
    ⟨16, true, ((mkRat (77743) 250000))⟩,
    ⟨37, true, ((mkRat (95797) 250000))⟩,
    ⟨39, true, ((mkRat (259437) 500000))⟩,
    ⟨67, false, ((mkRat (290339) 1000000))⟩,
    ⟨79, true, ((mkRat (147273) 500000))⟩,
    ⟨347, true, ((mkRat (172331) 500000))⟩,
    ⟨46, true, ((mkRat (47709) 250000))⟩,
    ⟨357, true, ((mkRat (177503) 500000))⟩,
    ⟨359, true, ((mkRat (220247) 1000000))⟩,
    ⟨35, false, ((mkRat (743313) 1000000))⟩,
    ⟨57, false, ((mkRat (712113) 1000000))⟩,
    ⟨345, true, ((mkRat (336579) 1000000))⟩,
    ⟨457, true, ((mkRat (131419) 500000))⟩,
    ⟨36, true, ((mkRat (46201) 250000))⟩,
    ⟨467, true, ((mkRat (330539) 1000000))⟩,
    ⟨16, false, ((mkRat (137963) 250000))⟩,
    ⟨49, false, ((mkRat (237763) 500000))⟩,
    ⟨379, true, ((mkRat (31783) 200000))⟩,
    ⟨236, true, ((mkRat (15117) 125000))⟩,
    ⟨36, false, ((mkRat (237659) 500000))⟩,
    ⟨146, true, ((mkRat (6073) 40000))⟩,
    ⟨235, true, ((mkRat (38367) 125000))⟩,
    ⟨347, true, ((mkRat (68983) 200000))⟩,
    ⟨135, true, ((mkRat (4557) 31250))⟩,
    ⟨137, true, ((mkRat (350843) 1000000))⟩,
    ⟨134, true, ((mkRat (253903) 1000000))⟩,
    ⟨379, true, ((mkRat (79541) 500000))⟩,
    ⟨136, true, ((mkRat (79861) 500000))⟩,
    ⟨346, true, ((mkRat (52687) 250000))⟩,
    ⟨56, true, ((mkRat (125013) 1000000))⟩,
    ⟨167, true, ((mkRat (71131) 250000))⟩,
    ⟨679, true, ((mkRat (4353) 40000))⟩,
    ⟨139, true, ((mkRat (41627) 200000))⟩,
    ⟨456, true, ((mkRat (141563) 1000000))⟩,
    ⟨567, true, ((mkRat (33347) 200000))⟩,
    ⟨16, true, ((mkRat (311013) 1000000))⟩,
    ⟨37, true, ((mkRat (23983) 62500))⟩,
    ⟨39, true, ((mkRat (519359) 1000000))⟩,
    ⟨67, false, ((mkRat (14503) 50000))⟩,
    ⟨79, true, ((mkRat (11793) 40000))⟩,
    ⟨347, true, ((mkRat (172541) 500000))⟩,
    ⟨46, true, ((mkRat (190861) 1000000))⟩,
    ⟨357, true, ((mkRat (355531) 1000000))⟩,
    ⟨359, true, ((mkRat (27553) 125000))⟩,
    ⟨35, false, ((mkRat (46441) 62500))⟩,
    ⟨57, false, ((mkRat (177959) 250000))⟩,
    ⟨345, true, ((mkRat (84249) 250000))⟩,
    ⟨457, true, ((mkRat (263003) 1000000))⟩,
    ⟨36, true, ((mkRat (184987) 1000000))⟩,
    ⟨467, true, ((mkRat (66151) 200000))⟩,
    ⟨16, false, ((mkRat (551601) 1000000))⟩,
    ⟨49, false, ((mkRat (475247) 1000000))⟩,
    ⟨379, true, ((mkRat (39807) 250000))⟩,
    ⟨236, true, ((mkRat (2419) 20000))⟩,
    ⟨36, false, ((mkRat (118787) 250000))⟩,
    ⟨146, true, ((mkRat (75927) 500000))⟩,
    ⟨235, true, ((mkRat (6139) 20000))⟩,
    ⟨347, true, ((mkRat (86307) 250000))⟩,
    ⟨135, true, ((mkRat (72967) 500000))⟩,
    ⟨137, true, ((mkRat (351281) 1000000))⟩,
    ⟨134, true, ((mkRat (63501) 250000))⟩,
    ⟨379, true, ((mkRat (6373) 40000))⟩,
    ⟨136, true, ((mkRat (159869) 1000000))⟩,
    ⟨346, true, ((mkRat (211009) 1000000))⟩,
    ⟨56, true, ((mkRat (31259) 250000))⟩,
    ⟨167, true, ((mkRat (7121) 25000))⟩,
    ⟨679, true, ((mkRat (21797) 200000))⟩,
    ⟨456, true, ((mkRat (141581) 1000000))⟩,
    ⟨567, true, ((mkRat (16687) 100000))⟩,
    ⟨16, true, ((mkRat (77759) 250000))⟩,
    ⟨37, true, ((mkRat (384041) 1000000))⟩,
    ⟨39, true, ((mkRat (259819) 500000))⟩,
    ⟨67, false, ((mkRat (2899) 10000))⟩,
    ⟨79, true, ((mkRat (58997) 200000))⟩,
    ⟨347, true, ((mkRat (13813) 40000))⟩,
    ⟨46, true, ((mkRat (47719) 250000))⟩,
    ⟨357, true, ((mkRat (355837) 1000000))⟩,
    ⟨35, false, ((mkRat (74291) 100000))⟩,
    ⟨57, false, ((mkRat (711677) 1000000))⟩,
    ⟨345, true, ((mkRat (84309) 250000))⟩,
    ⟨457, true, ((mkRat (263097) 1000000))⟩,
    ⟨36, true, ((mkRat (185093) 1000000))⟩,
    ⟨467, true, ((mkRat (165439) 500000))⟩,
    ⟨16, false, ((mkRat (551459) 1000000))⟩,
    ⟨49, false, ((mkRat (475087) 1000000))⟩,
    ⟨379, true, ((mkRat (159409) 1000000))⟩,
    ⟨236, true, ((mkRat (60479) 500000))⟩,
    ⟨36, false, ((mkRat (118763) 250000))⟩,
    ⟨146, true, ((mkRat (151871) 1000000))⟩,
    ⟨347, true, ((mkRat (345409) 1000000))⟩,
    ⟨135, true, ((mkRat (36499) 250000))⟩,
    ⟨359, true, ((mkRat (220559) 1000000))⟩,
    ⟨379, true, ((mkRat (31893) 200000))⟩,
    ⟨136, true, ((mkRat (159953) 1000000))⟩,
    ⟨346, true, ((mkRat (5279) 25000))⟩,
    ⟨56, true, ((mkRat (2501) 20000))⟩,
    ⟨167, true, ((mkRat (142511) 500000))⟩,
    ⟨679, true, ((mkRat (54541) 500000))⟩,
    ⟨16, true, ((mkRat (6221) 20000))⟩,
    ⟨37, true, ((mkRat (192111) 500000))⟩,
    ⟨39, true, ((mkRat (259899) 500000))⟩,
    ⟨79, true, ((mkRat (147541) 500000))⟩,
    ⟨123, true, ((mkRat (373911) 1000000))⟩,
    ⟨347, true, ((mkRat (69093) 200000))⟩,
    ⟨46, true, ((mkRat (47721) 250000))⟩,
    ⟨35, false, ((mkRat (185707) 250000))⟩,
    ⟨457, true, ((mkRat (5263) 20000))⟩,
    ⟨36, true, ((mkRat (37031) 200000))⟩,
    ⟨467, true, ((mkRat (82737) 250000))⟩,
    ⟨46, false, ((mkRat (109781) 250000))⟩,
    ⟨367, true, ((mkRat (46139) 250000))⟩,
    ⟨379, true, ((mkRat (31903) 200000))⟩]
theorem bittt_node_rmppppmppStage0Records_eq : bittt_node_rmppppmppStage0Records = bittt_node_rmppppmppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmppppmppStage0Area0_checked :
    bittt_node_rmppppmppStage0.area.checkSlice .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 bittt_node_rmppppmppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Area1_checked :
    bittt_node_rmppppmppStage0.area.checkSlice .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 bittt_node_rmppppmppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Area2_checked :
    bittt_node_rmppppmppStage0.area.checkSlice .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 bittt_node_rmppppmppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Area3_checked :
    bittt_node_rmppppmppStage0.area.checkSlice .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 bittt_node_rmppppmppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Area4_checked :
    bittt_node_rmppppmppStage0.area.checkSlice .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 bittt_node_rmppppmppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Area5_checked :
    bittt_node_rmppppmppStage0.area.checkSlice .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 bittt_node_rmppppmppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Area6_checked :
    bittt_node_rmppppmppStage0.area.checkSlice .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 bittt_node_rmppppmppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Area7_checked :
    bittt_node_rmppppmppStage0.area.checkSlice .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 bittt_node_rmppppmppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Area8_checked :
    bittt_node_rmppppmppStage0.area.checkSlice .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 bittt_node_rmppppmppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Area9_checked :
    bittt_node_rmppppmppStage0.area.checkSlice .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 bittt_node_rmppppmppStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Area10_checked :
    bittt_node_rmppppmppStage0.area.checkSlice .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 bittt_node_rmppppmppStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Area11_checked :
    bittt_node_rmppppmppStage0.area.checkSlice .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 bittt_node_rmppppmppStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Area12_checked :
    bittt_node_rmppppmppStage0.area.checkSlice .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 bittt_node_rmppppmppStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Area13_checked :
    bittt_node_rmppppmppStage0.area.checkSlice .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 bittt_node_rmppppmppStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Area14_checked :
    bittt_node_rmppppmppStage0.area.checkSlice .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 bittt_node_rmppppmppStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Area15_checked :
    bittt_node_rmppppmppStage0.area.checkSlice .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 bittt_node_rmppppmppStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Area16_checked :
    bittt_node_rmppppmppStage0.area.checkSlice .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 bittt_node_rmppppmppStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Area17_checked :
    bittt_node_rmppppmppStage0.area.checkSlice .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 bittt_node_rmppppmppStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Area18_checked :
    bittt_node_rmppppmppStage0.area.checkSlice .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 bittt_node_rmppppmppStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Area19_checked :
    bittt_node_rmppppmppStage0.area.checkSlice .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 bittt_node_rmppppmppStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Area20_checked :
    bittt_node_rmppppmppStage0.area.checkSlice .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 bittt_node_rmppppmppStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Area21_checked :
    bittt_node_rmppppmppStage0.area.checkSlice .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 bittt_node_rmppppmppStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Area22_checked :
    bittt_node_rmppppmppStage0.area.checkSlice .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 bittt_node_rmppppmppStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Area23_checked :
    bittt_node_rmppppmppStage0.area.checkSlice .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 bittt_node_rmppppmppStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Area24_checked :
    bittt_node_rmppppmppStage0.area.checkSlice .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 bittt_node_rmppppmppStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Area25_checked :
    bittt_node_rmppppmppStage0.area.checkSlice .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 bittt_node_rmppppmppStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Area26_checked :
    bittt_node_rmppppmppStage0.area.checkSlice .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 bittt_node_rmppppmppStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Area27_checked :
    bittt_node_rmppppmppStage0.area.checkSlice .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 bittt_node_rmppppmppStage0Records (324,11) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Area_checked :
    bittt_node_rmppppmppStage0.area.check .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmppppmppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 11)] bittt_node_rmppppmppStage0Records_eq (by decide +kernel) bittt_node_rmppppmppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppmppStage0Area0_checked, bittt_node_rmppppmppStage0Area1_checked, bittt_node_rmppppmppStage0Area2_checked, bittt_node_rmppppmppStage0Area3_checked, bittt_node_rmppppmppStage0Area4_checked, bittt_node_rmppppmppStage0Area5_checked, bittt_node_rmppppmppStage0Area6_checked, bittt_node_rmppppmppStage0Area7_checked, bittt_node_rmppppmppStage0Area8_checked, bittt_node_rmppppmppStage0Area9_checked, bittt_node_rmppppmppStage0Area10_checked, bittt_node_rmppppmppStage0Area11_checked, bittt_node_rmppppmppStage0Area12_checked, bittt_node_rmppppmppStage0Area13_checked, bittt_node_rmppppmppStage0Area14_checked, bittt_node_rmppppmppStage0Area15_checked, bittt_node_rmppppmppStage0Area16_checked, bittt_node_rmppppmppStage0Area17_checked, bittt_node_rmppppmppStage0Area18_checked, bittt_node_rmppppmppStage0Area19_checked, bittt_node_rmppppmppStage0Area20_checked, bittt_node_rmppppmppStage0Area21_checked, bittt_node_rmppppmppStage0Area22_checked, bittt_node_rmppppmppStage0Area23_checked, bittt_node_rmppppmppStage0Area24_checked, bittt_node_rmppppmppStage0Area25_checked, bittt_node_rmppppmppStage0Area26_checked, bittt_node_rmppppmppStage0Area27_checked]

theorem bittt_node_rmppppmppStage0Factors0_checked :
    (listSlice bittt_node_rmppppmppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 bittt_node_rmppppmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Factors1_checked :
    (listSlice bittt_node_rmppppmppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 bittt_node_rmppppmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Factors2_checked :
    (listSlice bittt_node_rmppppmppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 bittt_node_rmppppmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Factors3_checked :
    (listSlice bittt_node_rmppppmppStage0.coordinate.factors (24,5)).all (CoordinateFactor.check .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 bittt_node_rmppppmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Factors_checked : bittt_node_rmppppmppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 bittt_node_rmppppmppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppmppStage0Factors0_checked, bittt_node_rmppppmppStage0Factors1_checked, bittt_node_rmppppmppStage0Factors2_checked, bittt_node_rmppppmppStage0Factors3_checked]

def bittt_node_rmppppmppStage0CutData1 : List Cut := (bittt_node_rmppppmppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmppppmppStage0CutBox1 : Box := [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (166571) 200000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (209273) 1000000)), ((mkRat (235281) 500000), (mkRat (764681) 1000000)), ((mkRat (297411) 1000000), (mkRat (88523) 100000)), ((mkRat (123877) 1000000), (mkRat (589539) 1000000)), ((mkRat (51933) 62500), 1), ((mkRat (582967) 1000000), (mkRat (843787) 1000000)), ((mkRat (590321) 1000000), (mkRat (874319) 1000000)), ((mkRat (188449) 250000), 1), ((mkRat (265171) 500000), (mkRat (426209) 500000)), ((mkRat (2081) 5000), (mkRat (816557) 1000000))]
theorem bittt_node_rmppppmppStage0Cut1_checked : fastRefineBox (bittt_node_rmppppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0CutData1 = some bittt_node_rmppppmppStage0CutBox1 := by
  decide +kernel

def bittt_node_rmppppmppStage0CutData2 : List Cut := (bittt_node_rmppppmppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmppppmppStage0CutBox2 : Box := [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (166571) 200000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (209273) 1000000)), ((mkRat (235281) 500000), (mkRat (764681) 1000000)), ((mkRat (6221) 20000), (mkRat (750589) 1000000)), ((mkRat (123877) 1000000), (mkRat (589539) 1000000)), ((mkRat (51933) 62500), 1), ((mkRat (582967) 1000000), (mkRat (843787) 1000000)), ((mkRat (590321) 1000000), (mkRat (874319) 1000000)), ((mkRat (188449) 250000), 1), ((mkRat (265179) 500000), (mkRat (78443) 100000)), ((mkRat (2081) 5000), (mkRat (816557) 1000000))]
theorem bittt_node_rmppppmppStage0Cut2_checked : fastRefineBox (bittt_node_rmppppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmppStage0CutBox1 bittt_node_rmppppmppStage0CutData2 = some bittt_node_rmppppmppStage0CutBox2 := by
  decide +kernel

def bittt_node_rmppppmppStage0CutData3 : List Cut := (bittt_node_rmppppmppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmppppmppStage0CutBox3 : Box := [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (166571) 200000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (6221) 20000), (mkRat (750589) 1000000)), ((mkRat (27181) 125000), (mkRat (290299) 500000)), ((mkRat (51933) 62500), 1), ((mkRat (582967) 1000000), (mkRat (843787) 1000000)), ((mkRat (590321) 1000000), (mkRat (874319) 1000000)), ((mkRat (188449) 250000), 1), ((mkRat (265179) 500000), (mkRat (78443) 100000)), ((mkRat (250377) 500000), (mkRat (816557) 1000000))]
theorem bittt_node_rmppppmppStage0Cut3_checked : fastRefineBox (bittt_node_rmppppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmppStage0CutBox2 bittt_node_rmppppmppStage0CutData3 = some bittt_node_rmppppmppStage0CutBox3 := by
  decide +kernel

def bittt_node_rmppppmppStage0CutData4 : List Cut := (bittt_node_rmppppmppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmppppmppStage0CutBox4 : Box := [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (166571) 200000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (6221) 20000), (mkRat (668581) 1000000)), ((mkRat (274331) 1000000), (mkRat (133511) 250000)), ((mkRat (51933) 62500), 1), ((mkRat (582967) 1000000), (mkRat (843787) 1000000)), ((mkRat (590321) 1000000), (mkRat (874319) 1000000)), ((mkRat (188449) 250000), 1), ((mkRat (265179) 500000), (mkRat (78443) 100000)), ((mkRat (604263) 1000000), (mkRat (816557) 1000000))]
theorem bittt_node_rmppppmppStage0Cut4_checked : fastRefineBox (bittt_node_rmppppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmppStage0CutBox3 bittt_node_rmppppmppStage0CutData4 = some bittt_node_rmppppmppStage0CutBox4 := by
  decide +kernel

def bittt_node_rmppppmppStage0CutData5 : List Cut := (bittt_node_rmppppmppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmppppmppStage0CutBox5 : Box := [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (166571) 200000)), ((mkRat (6979) 62500), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (6221) 20000), (mkRat (668581) 1000000)), ((mkRat (274331) 1000000), (mkRat (133511) 250000)), ((mkRat (857163) 1000000), 1), ((mkRat (590811) 1000000), (mkRat (843787) 1000000)), ((mkRat (59307) 100000), (mkRat (872973) 1000000)), ((mkRat (188449) 250000), 1), ((mkRat (265179) 500000), (mkRat (78443) 100000)), ((mkRat (604263) 1000000), (mkRat (816557) 1000000))]
theorem bittt_node_rmppppmppStage0Cut5_checked : fastRefineBox (bittt_node_rmppppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmppStage0CutBox4 bittt_node_rmppppmppStage0CutData5 = some bittt_node_rmppppmppStage0CutBox5 := by
  decide +kernel

def bittt_node_rmppppmppStage0CutData6 : List Cut := (bittt_node_rmppppmppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmppppmppStage0CutBox6 : Box := [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (166571) 200000)), ((mkRat (6979) 62500), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (6221) 20000), (mkRat (668581) 1000000)), ((mkRat (274331) 1000000), (mkRat (133511) 250000)), ((mkRat (857163) 1000000), 1), ((mkRat (590811) 1000000), (mkRat (210857) 250000)), ((mkRat (59307) 100000), (mkRat (872973) 1000000)), ((mkRat (99059) 125000), 1), ((mkRat (532577) 1000000), (mkRat (391007) 500000)), ((mkRat (604263) 1000000), (mkRat (407973) 500000))]
theorem bittt_node_rmppppmppStage0Cut6_checked : fastRefineBox (bittt_node_rmppppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmppStage0CutBox5 bittt_node_rmppppmppStage0CutData6 = some bittt_node_rmppppmppStage0CutBox6 := by
  decide +kernel

def bittt_node_rmppppmppStage0CutData7 : List Cut := (bittt_node_rmppppmppStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmppppmppStage0CutBox7 : Box := [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (166571) 200000)), ((mkRat (6979) 62500), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (194933) 500000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (6221) 20000), (mkRat (325091) 500000)), ((mkRat (276771) 1000000), (mkRat (133507) 250000)), ((mkRat (857163) 1000000), 1), ((mkRat (590811) 1000000), (mkRat (210857) 250000)), ((mkRat (59307) 100000), (mkRat (872973) 1000000)), ((mkRat (99059) 125000), 1), ((mkRat (532577) 1000000), (mkRat (391007) 500000)), ((mkRat (304867) 500000), (mkRat (407973) 500000))]
theorem bittt_node_rmppppmppStage0Cut7_checked : fastRefineBox (bittt_node_rmppppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmppStage0CutBox6 bittt_node_rmppppmppStage0CutData7 = some bittt_node_rmppppmppStage0CutBox7 := by
  decide +kernel

def bittt_node_rmppppmppStage0CutData8 : List Cut := (bittt_node_rmppppmppStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmppppmppStage0CutBox8 : Box := [((mkRat (71563) 100000), (mkRat (121871) 125000)), ((mkRat (74921) 200000), (mkRat (166571) 200000)), ((mkRat (6979) 62500), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (194933) 500000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (6221) 20000), (mkRat (325091) 500000)), ((mkRat (276771) 1000000), (mkRat (133507) 250000)), ((mkRat (862449) 1000000), 1), ((mkRat (590811) 1000000), (mkRat (843411) 1000000)), ((mkRat (59307) 100000), (mkRat (87291) 100000)), ((mkRat (99059) 125000), 1), ((mkRat (532577) 1000000), (mkRat (391007) 500000)), ((mkRat (304867) 500000), (mkRat (407973) 500000))]
theorem bittt_node_rmppppmppStage0Cut8_checked : fastRefineBox (bittt_node_rmppppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmppStage0CutBox7 bittt_node_rmppppmppStage0CutData8 = some bittt_node_rmppppmppStage0CutBox8 := by
  decide +kernel

def bittt_node_rmppppmppStage0CutData9 : List Cut := (bittt_node_rmppppmppStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmppppmppStage0CutBox9 : Box := [((mkRat (71563) 100000), (mkRat (121871) 125000)), ((mkRat (74921) 200000), (mkRat (166571) 200000)), ((mkRat (6979) 62500), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (194933) 500000)), ((mkRat (95387) 1000000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (374929) 500000)), ((mkRat (79759) 250000), (mkRat (325091) 500000)), ((mkRat (276771) 1000000), (mkRat (133507) 250000)), ((mkRat (862449) 1000000), 1), ((mkRat (590811) 1000000), (mkRat (843411) 1000000)), ((mkRat (59307) 100000), (mkRat (87291) 100000)), ((mkRat (794919) 1000000), 1), ((mkRat (532577) 1000000), (mkRat (391007) 500000)), ((mkRat (304867) 500000), (mkRat (407973) 500000))]
theorem bittt_node_rmppppmppStage0Cut9_checked : fastRefineBox (bittt_node_rmppppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmppStage0CutBox8 bittt_node_rmppppmppStage0CutData9 = some bittt_node_rmppppmppStage0CutBox9 := by
  decide +kernel

def bittt_node_rmppppmppStage0CutData10 : List Cut := (bittt_node_rmppppmppStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmppppmppStage0CutBox10 : Box := [((mkRat (71563) 100000), (mkRat (121871) 125000)), ((mkRat (74921) 200000), (mkRat (166571) 200000)), ((mkRat (6979) 62500), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (194933) 500000)), ((mkRat (95387) 1000000), (mkRat (39869) 200000)), ((mkRat (483209) 1000000), (mkRat (374929) 500000)), ((mkRat (79759) 250000), (mkRat (325091) 500000)), ((mkRat (281489) 1000000), (mkRat (133507) 250000)), ((mkRat (862449) 1000000), 1), ((mkRat (590811) 1000000), (mkRat (843411) 1000000)), ((mkRat (59307) 100000), (mkRat (87291) 100000)), ((mkRat (794919) 1000000), 1), ((mkRat (533073) 1000000), (mkRat (391007) 500000)), ((mkRat (304867) 500000), (mkRat (815833) 1000000))]
theorem bittt_node_rmppppmppStage0Cut10_checked : fastRefineBox (bittt_node_rmppppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmppStage0CutBox9 bittt_node_rmppppmppStage0CutData10 = some bittt_node_rmppppmppStage0CutBox10 := by
  decide +kernel

def bittt_node_rmppppmppStage0CutData11 : List Cut := (bittt_node_rmppppmppStage0.coordinate.updates.drop 50).take 4
def bittt_node_rmppppmppStage0CutBox11 : Box := [((mkRat (71563) 100000), (mkRat (121871) 125000)), ((mkRat (74921) 200000), (mkRat (166571) 200000)), ((mkRat (6979) 62500), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (194933) 500000)), ((mkRat (95387) 1000000), (mkRat (39869) 200000)), ((mkRat (483209) 1000000), (mkRat (374929) 500000)), ((mkRat (79759) 250000), (mkRat (161831) 250000)), ((mkRat (281489) 1000000), (mkRat (532293) 1000000)), ((mkRat (54513) 62500), 1), ((mkRat (590811) 1000000), (mkRat (843411) 1000000)), ((mkRat (59307) 100000), (mkRat (87291) 100000)), ((mkRat (794919) 1000000), 1), ((mkRat (533073) 1000000), (mkRat (391007) 500000)), ((mkRat (610027) 1000000), (mkRat (815833) 1000000))]
theorem bittt_node_rmppppmppStage0Cut11_checked : fastRefineBox (bittt_node_rmppppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmppStage0CutBox10 bittt_node_rmppppmppStage0CutData11 = some bittt_node_rmppppmppStage0CutBox11 := by
  decide +kernel

theorem bittt_node_rmppppmppStage0Cuts_checked :
    fastRefineBox (bittt_node_rmppppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0.coordinate.updates = some bittt_node_rmppppmppStage0.coordinate.final := by
  let chunks := bittt_node_rmppppmppStage0CutData1 ++ (bittt_node_rmppppmppStage0CutData2 ++ (bittt_node_rmppppmppStage0CutData3 ++ (bittt_node_rmppppmppStage0CutData4 ++ (bittt_node_rmppppmppStage0CutData5 ++ (bittt_node_rmppppmppStage0CutData6 ++ (bittt_node_rmppppmppStage0CutData7 ++ (bittt_node_rmppppmppStage0CutData8 ++ (bittt_node_rmppppmppStage0CutData9 ++ (bittt_node_rmppppmppStage0CutData10 ++ (bittt_node_rmppppmppStage0CutData11))))))))))
  have hUpdates : chunks = bittt_node_rmppppmppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmppppmppStage0CutBox11 = bittt_node_rmppppmppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmppppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmppStage0Input updates = some bittt_node_rmppppmppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmppppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmppppmppStage0Cut1_checked (fastRefineBox_compose bittt_node_rmppppmppStage0Cut2_checked (fastRefineBox_compose bittt_node_rmppppmppStage0Cut3_checked (fastRefineBox_compose bittt_node_rmppppmppStage0Cut4_checked (fastRefineBox_compose bittt_node_rmppppmppStage0Cut5_checked (fastRefineBox_compose bittt_node_rmppppmppStage0Cut6_checked (fastRefineBox_compose bittt_node_rmppppmppStage0Cut7_checked (fastRefineBox_compose bittt_node_rmppppmppStage0Cut8_checked (fastRefineBox_compose bittt_node_rmppppmppStage0Cut9_checked (fastRefineBox_compose bittt_node_rmppppmppStage0Cut10_checked (bittt_node_rmppppmppStage0Cut11_checked))))))))))))

theorem bittt_node_rmppppmppStage0Coordinate_checked :
    bittt_node_rmppppmppStage0.coordinate.check .bittt bittt_node_rmppppmppStage0Input bittt_node_rmppppmppStage0Facts6 bittt_node_rmppppmppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmppppmppStage0Factors_checked bittt_node_rmppppmppStage0Cuts_checked

theorem bittt_node_rmppppmppStage0_checked : bittt_node_rmppppmppStage0.check .bittt bittt_node_rmppppmppStage0Input (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmppppmppStage0Signs_checked bittt_node_rmppppmppStage0Area_checked (bittt_node_rmppppmppStage0Records_eq ▸ bittt_node_rmppppmppStage0Coordinate_checked)

def bittt_node_rmppppmppStage1Input : Box := [((mkRat (71563) 100000), (mkRat (121871) 125000)), ((mkRat (74921) 200000), (mkRat (166571) 200000)), ((mkRat (6979) 62500), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (194933) 500000)), ((mkRat (95387) 1000000), (mkRat (39869) 200000)), ((mkRat (483209) 1000000), (mkRat (374929) 500000)), ((mkRat (79759) 250000), (mkRat (161831) 250000)), ((mkRat (281489) 1000000), (mkRat (532293) 1000000)), ((mkRat (54513) 62500), 1), ((mkRat (590811) 1000000), (mkRat (843411) 1000000)), ((mkRat (59307) 100000), (mkRat (87291) 100000)), ((mkRat (794919) 1000000), 1), ((mkRat (533073) 1000000), (mkRat (391007) 500000)), ((mkRat (610027) 1000000), (mkRat (815833) 1000000))]

def bittt_node_rmppppmppStage1Facts0 : List SFact := (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmppppmppStage1SignData1 : List SignStep := (bittt_node_rmppppmppStage1.signs.drop 0).take 8
def bittt_node_rmppppmppStage1Facts1 : List SFact := bittt_node_rmppppmppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmppStage1Facts0
theorem bittt_node_rmppppmppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts0 bittt_node_rmppppmppStage1SignData1 = some bittt_node_rmppppmppStage1Facts1 := by
  decide +kernel

def bittt_node_rmppppmppStage1SignData2 : List SignStep := (bittt_node_rmppppmppStage1.signs.drop 8).take 8
def bittt_node_rmppppmppStage1Facts2 : List SFact := bittt_node_rmppppmppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmppStage1Facts1
theorem bittt_node_rmppppmppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts1 bittt_node_rmppppmppStage1SignData2 = some bittt_node_rmppppmppStage1Facts2 := by
  decide +kernel

def bittt_node_rmppppmppStage1SignData3 : List SignStep := (bittt_node_rmppppmppStage1.signs.drop 16).take 8
def bittt_node_rmppppmppStage1Facts3 : List SFact := bittt_node_rmppppmppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmppStage1Facts2
theorem bittt_node_rmppppmppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts2 bittt_node_rmppppmppStage1SignData3 = some bittt_node_rmppppmppStage1Facts3 := by
  decide +kernel

def bittt_node_rmppppmppStage1SignData4 : List SignStep := (bittt_node_rmppppmppStage1.signs.drop 24).take 8
def bittt_node_rmppppmppStage1Facts4 : List SFact := bittt_node_rmppppmppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmppStage1Facts3
theorem bittt_node_rmppppmppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts3 bittt_node_rmppppmppStage1SignData4 = some bittt_node_rmppppmppStage1Facts4 := by
  decide +kernel

def bittt_node_rmppppmppStage1SignData5 : List SignStep := (bittt_node_rmppppmppStage1.signs.drop 32).take 8
def bittt_node_rmppppmppStage1Facts5 : List SFact := bittt_node_rmppppmppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmppStage1Facts4
theorem bittt_node_rmppppmppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts4 bittt_node_rmppppmppStage1SignData5 = some bittt_node_rmppppmppStage1Facts5 := by
  decide +kernel

def bittt_node_rmppppmppStage1SignData6 : List SignStep := (bittt_node_rmppppmppStage1.signs.drop 40).take 5
def bittt_node_rmppppmppStage1Facts6 : List SFact := bittt_node_rmppppmppStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmppStage1Facts5
theorem bittt_node_rmppppmppStage1Signs6_checked :
    replaySigns .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts5 bittt_node_rmppppmppStage1SignData6 = some bittt_node_rmppppmppStage1Facts6 := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Signs_checked :
    replaySigns .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts0 bittt_node_rmppppmppStage1.signs = some bittt_node_rmppppmppStage1Facts6 := by
  let chunks := bittt_node_rmppppmppStage1SignData1 ++ (bittt_node_rmppppmppStage1SignData2 ++ (bittt_node_rmppppmppStage1SignData3 ++ (bittt_node_rmppppmppStage1SignData4 ++ (bittt_node_rmppppmppStage1SignData5 ++ (bittt_node_rmppppmppStage1SignData6)))))
  have hSteps : chunks = bittt_node_rmppppmppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts0 steps = some bittt_node_rmppppmppStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rmppppmppStage1Signs1_checked (replaySigns_compose bittt_node_rmppppmppStage1Signs2_checked (replaySigns_compose bittt_node_rmppppmppStage1Signs3_checked (replaySigns_compose bittt_node_rmppppmppStage1Signs4_checked (replaySigns_compose bittt_node_rmppppmppStage1Signs5_checked (bittt_node_rmppppmppStage1Signs6_checked))))))

theorem bittt_node_rmppppmppStage1Seeds0_checked :
    (listSlice bittt_node_rmppppmppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Seeds1_checked :
    (listSlice bittt_node_rmppppmppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Seeds2_checked :
    (listSlice bittt_node_rmppppmppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Seeds3_checked :
    (listSlice bittt_node_rmppppmppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Seeds4_checked :
    (listSlice bittt_node_rmppppmppStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Seeds5_checked :
    (listSlice bittt_node_rmppppmppStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Seeds6_checked :
    (listSlice bittt_node_rmppppmppStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Seeds7_checked :
    (listSlice bittt_node_rmppppmppStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Seeds8_checked :
    (listSlice bittt_node_rmppppmppStage1.area.seeds (64,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Seeds_checked : bittt_node_rmppppmppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppmppStage1Seeds0_checked, bittt_node_rmppppmppStage1Seeds1_checked, bittt_node_rmppppmppStage1Seeds2_checked, bittt_node_rmppppmppStage1Seeds3_checked, bittt_node_rmppppmppStage1Seeds4_checked, bittt_node_rmppppmppStage1Seeds5_checked, bittt_node_rmppppmppStage1Seeds6_checked, bittt_node_rmppppmppStage1Seeds7_checked, bittt_node_rmppppmppStage1Seeds8_checked]

def bittt_node_rmppppmppStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (71563) 100000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨18, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (74921) 200000))⟩,
    ⟨25, true, ((mkRat (36202501489) 200000000000))⟩,
    ⟨27, true, ((mkRat (44264150931) 200000000000))⟩,
    ⟨34, true, ((mkRat (451605738487) 500000000000))⟩,
    ⟨35, true, ((mkRat (86743882191) 200000000000))⟩,
    ⟨37, true, ((mkRat (6851) 20000))⟩,
    ⟨38, true, ((mkRat (57820949049) 100000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (107503725811) 500000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (121871) 125000))⟩,
    ⟨14, false, ((mkRat (23756679643) 62500000000))⟩,
    ⟨16, false, ((mkRat (19722505801) 31250000000))⟩,
    ⟨17, false, ((mkRat (121871) 125000))⟩,
    ⟨18, false, ((mkRat (10638241461) 12500000000))⟩,
    ⟨23, false, ((mkRat (41353083031) 200000000000))⟩,
    ⟨34, false, ((mkRat (60552859) 62500000))⟩,
    ⟨38, false, ((mkRat (5836096447) 6250000000))⟩,
    ⟨47, false, ((mkRat (835163731) 1000000000))⟩,
    ⟨48, false, ((mkRat (651127599) 1000000000))⟩,
    ⟨57, false, ((mkRat (693502311143) 1000000000000))⟩,
    ⟨79, false, ((mkRat (500887607797) 1000000000000))⟩,
    ⟨123, false, ((mkRat (140547984853) 200000000000))⟩,
    ⟨135, false, ((mkRat (422440599391) 1000000000000))⟩,
    ⟨235, false, ((mkRat (8410568497) 15625000000))⟩,
    ⟨236, false, ((mkRat (86672249061) 250000000000))⟩,
    ⟨347, false, ((mkRat (527589587) 1000000000))⟩,
    ⟨348, false, ((mkRat (3297447711) 6250000000))⟩,
    ⟨468, false, ((mkRat (42673086801) 100000000000))⟩,
    ⟨12, true, ((mkRat (91753) 250000))⟩,
    ⟨46, false, ((mkRat (115791) 250000))⟩,
    ⟨49, false, ((mkRat (115791) 250000))⟩,
    ⟨48, true, ((mkRat (401007) 1000000))⟩,
    ⟨25, true, ((mkRat (181449) 1000000))⟩,
    ⟨46, true, ((mkRat (40487) 250000))⟩,
    ⟨36, true, ((mkRat (167001) 1000000))⟩,
    ⟨46, true, ((mkRat (6751) 40000))⟩,
    ⟨135, true, ((mkRat (119157) 1000000))⟩,
    ⟨134, true, ((mkRat (31069) 125000))⟩,
    ⟨146, true, ((mkRat (143653) 1000000))⟩,
    ⟨345, true, ((mkRat (208) 625))⟩,
    ⟨347, true, ((mkRat (80177) 250000))⟩,
    ⟨49, true, ((mkRat (56309) 200000))⟩,
    ⟨459, true, ((mkRat (26961) 250000))⟩,
    ⟨456, true, ((mkRat (93739) 1000000))⟩,
    ⟨678, true, ((mkRat (56021) 500000))⟩,
    ⟨136, true, ((mkRat (77491) 500000))⟩,
    ⟨236, true, ((mkRat (11303) 100000))⟩,
    ⟨346, true, ((mkRat (183997) 1000000))⟩,
    ⟨379, true, ((mkRat (2103) 12500))⟩,
    ⟨56, true, ((mkRat (32017) 250000))⟩,
    ⟨167, true, ((mkRat (254161) 1000000))⟩,
    ⟨679, true, ((mkRat (21743) 200000))⟩,
    ⟨456, true, ((mkRat (145417) 1000000))⟩,
    ⟨567, true, ((mkRat (20053) 125000))⟩,
    ⟨389, true, ((mkRat (87217) 500000))⟩,
    ⟨12, true, ((mkRat (367449) 1000000))⟩,
    ⟨16, true, ((mkRat (78517) 250000))⟩,
    ⟨16, false, ((mkRat (627807) 1000000))⟩,
    ⟨37, true, ((mkRat (77751) 200000))⟩,
    ⟨79, false, ((mkRat (460619) 1000000))⟩,
    ⟨79, true, ((mkRat (58943) 200000))⟩,
    ⟨235, true, ((mkRat (29903) 100000))⟩,
    ⟨347, true, ((mkRat (1107) 3125))⟩,
    ⟨348, true, ((mkRat (180217) 500000))⟩,
    ⟨457, true, ((mkRat (73461) 250000))⟩,
    ⟨46, true, ((mkRat (49343) 250000))⟩,
    ⟨469, true, ((mkRat (122971) 1000000))⟩,
    ⟨25, true, ((mkRat (45389) 250000))⟩,
    ⟨35, false, ((mkRat (734927) 1000000))⟩,
    ⟨459, true, ((mkRat (125369) 1000000))⟩,
    ⟨36, true, ((mkRat (48373) 250000))⟩,
    ⟨467, true, ((mkRat (71001) 200000))⟩,
    ⟨469, true, ((mkRat (125381) 1000000))⟩,
    ⟨679, true, ((mkRat (32909) 250000))⟩,
    ⟨16, false, ((mkRat (61787) 125000))⟩,
    ⟨367, true, ((mkRat (40939) 200000))⟩,
    ⟨236, true, ((mkRat (120629) 1000000))⟩,
    ⟨67, false, ((mkRat (235983) 1000000))⟩,
    ⟨36, false, ((mkRat (464907) 1000000))⟩,
    ⟨379, true, ((mkRat (6971) 40000))⟩,
    ⟨46, true, ((mkRat (221561) 1000000))⟩,
    ⟨146, true, ((mkRat (34427) 200000))⟩,
    ⟨12, true, ((mkRat (91889) 250000))⟩,
    ⟨79, true, ((mkRat (79409) 250000))⟩,
    ⟨235, true, ((mkRat (306629) 1000000))⟩,
    ⟨347, true, ((mkRat (14411) 40000))⟩,
    ⟨457, true, ((mkRat (311369) 1000000))⟩,
    ⟨25, true, ((mkRat (181583) 1000000))⟩,
    ⟨36, true, ((mkRat (20371) 100000))⟩,
    ⟨135, true, ((mkRat (81901) 500000))⟩,
    ⟨134, true, ((mkRat (141723) 500000))⟩,
    ⟨379, true, ((mkRat (22539) 125000))⟩,
    ⟨136, true, ((mkRat (33433) 200000))⟩,
    ⟨236, true, ((mkRat (122931) 1000000))⟩,
    ⟨56, true, ((mkRat (66499) 500000))⟩,
    ⟨167, true, ((mkRat (152801) 500000))⟩,
    ⟨456, true, ((mkRat (75717) 500000))⟩,
    ⟨567, true, ((mkRat (176837) 1000000))⟩,
    ⟨389, true, ((mkRat (91993) 500000))⟩,
    ⟨12, true, ((mkRat (367583) 1000000))⟩,
    ⟨16, true, ((mkRat (159499) 500000))⟩,
    ⟨17, true, ((mkRat (897) 1250))⟩,
    ⟨37, true, ((mkRat (214161) 500000))⟩,
    ⟨49, false, ((mkRat (26533) 62500))⟩,
    ⟨235, true, ((mkRat (308931) 1000000))⟩,
    ⟨347, true, ((mkRat (45789) 125000))⟩,
    ⟨348, true, ((mkRat (184993) 500000))⟩,
    ⟨25, true, ((mkRat (181589) 1000000))⟩,
    ⟨35, false, ((mkRat (347783) 500000))⟩,
    ⟨57, false, ((mkRat (326247) 500000))⟩,
    ⟨459, true, ((mkRat (67283) 500000))⟩,
    ⟨36, true, ((mkRat (52101) 250000))⟩,
    ⟨467, true, ((mkRat (373033) 1000000))⟩,
    ⟨469, true, ((mkRat (130663) 1000000))⟩,
    ⟨679, true, ((mkRat (139729) 1000000))⟩,
    ⟨16, false, ((mkRat (1893) 4000))⟩,
    ⟨36, true, ((mkRat (214207) 1000000))⟩,
    ⟨46, false, ((mkRat (369131) 1000000))⟩,
    ⟨379, true, ((mkRat (93507) 500000))⟩,
    ⟨236, true, ((mkRat (1934) 15625))⟩,
    ⟨36, false, ((mkRat (109787) 250000))⟩,
    ⟨46, true, ((mkRat (225039) 1000000))⟩,
    ⟨146, true, ((mkRat (35337) 200000))⟩,
    ⟨12, true, ((mkRat (367589) 1000000))⟩,
    ⟨35, true, ((mkRat (88041) 200000))⟩,
    ⟨79, true, ((mkRat (325729) 1000000))⟩,
    ⟨235, true, ((mkRat (19361) 62500))⟩,
    ⟨347, true, ((mkRat (186507) 500000))⟩,
    ⟨457, true, ((mkRat (160283) 500000))⟩,
    ⟨468, true, ((mkRat (316663) 1000000))⟩,
    ⟨25, true, ((mkRat (181591) 1000000))⟩,
    ⟨27, true, ((mkRat (58057) 250000))⟩,
    ⟨36, true, ((mkRat (21599) 100000))⟩,
    ⟨135, true, ((mkRat (173481) 1000000))⟩,
    ⟨134, true, ((mkRat (287539) 1000000))⟩,
    ⟨345, true, ((mkRat (194111) 500000))⟩,
    ⟨678, true, ((mkRat (43441) 250000))⟩,
    ⟨379, true, ((mkRat (96589) 500000))⟩,
    ⟨136, true, ((mkRat (94027) 500000))⟩,
    ⟨236, true, ((mkRat (1383) 10000))⟩,
    ⟨346, true, ((mkRat (31707) 125000))⟩,
    ⟨56, true, ((mkRat (67743) 500000))⟩,
    ⟨167, true, ((mkRat (167817) 500000))⟩,
    ⟨679, true, ((mkRat (70547) 500000))⟩,
    ⟨456, true, ((mkRat (76363) 500000))⟩,
    ⟨389, true, ((mkRat (18981) 100000))⟩,
    ⟨12, true, ((mkRat (367591) 1000000))⟩,
    ⟨16, true, ((mkRat (160743) 500000))⟩,
    ⟨17, true, ((mkRat (18753) 25000))⟩,
    ⟨37, true, ((mkRat (441061) 1000000))⟩,
    ⟨39, true, ((mkRat (571683) 1000000))⟩,
    ⟨47, true, ((mkRat (350137) 500000))⟩,
    ⟨67, false, ((mkRat (9061) 40000))⟩,
    ⟨79, true, ((mkRat (163547) 500000))⟩,
    ⟨235, true, ((mkRat (3243) 10000))⟩,
    ⟨347, true, ((mkRat (189589) 500000))⟩,
    ⟨348, true, ((mkRat (37581) 100000))⟩,
    ⟨35, false, ((mkRat (339039) 500000))⟩,
    ⟨57, false, ((mkRat (127259) 200000))⟩,
    ⟨235, false, ((mkRat (267653) 500000))⟩,
    ⟨459, true, ((mkRat (34363) 250000))⟩,
    ⟨467, true, ((mkRat (76871) 200000))⟩,
    ⟨469, true, ((mkRat (66509) 500000))⟩,
    ⟨679, true, ((mkRat (72561) 500000))⟩,
    ⟨16, false, ((mkRat (7188) 15625))⟩,
    ⟨36, true, ((mkRat (219423) 1000000))⟩,
    ⟨46, false, ((mkRat (357809) 1000000))⟩,
    ⟨49, false, ((mkRat (41507) 100000))⟩,
    ⟨379, true, ((mkRat (9881) 50000))⟩,
    ⟨36, false, ((mkRat (426313) 1000000))⟩,
    ⟨46, true, ((mkRat (113397) 500000))⟩,
    ⟨146, true, ((mkRat (89771) 500000))⟩,
    ⟨13, true, ((mkRat (728963) 1000000))⟩,
    ⟨35, true, ((mkRat (447909) 1000000))⟩,
    ⟨47, true, ((mkRat (704149) 1000000))⟩,
    ⟨79, true, ((mkRat (165561) 500000))⟩,
    ⟨347, true, ((mkRat (19181) 50000))⟩,
    ⟨457, true, ((mkRat (80863) 250000))⟩,
    ⟨468, true, ((mkRat (159509) 500000))⟩,
    ⟨27, true, ((mkRat (14883) 62500))⟩,
    ⟨36, true, ((mkRat (4407) 20000))⟩,
    ⟨135, true, ((mkRat (23173) 125000))⟩,
    ⟨134, true, ((mkRat (145017) 500000))⟩,
    ⟨345, true, ((mkRat (98131) 250000))⟩,
    ⟨49, true, ((mkRat (141667) 500000))⟩,
    ⟨678, true, ((mkRat (182817) 1000000))⟩,
    ⟨379, true, ((mkRat (202281) 1000000))⟩,
    ⟨136, true, ((mkRat (50299) 250000))⟩,
    ⟨236, true, ((mkRat (36667) 250000))⟩,
    ⟨346, true, ((mkRat (266153) 1000000))⟩,
    ⟨56, true, ((mkRat (137083) 1000000))⟩,
    ⟨167, true, ((mkRat (355257) 1000000))⟩,
    ⟨679, true, ((mkRat (73381) 500000))⟩,
    ⟨456, true, ((mkRat (38387) 250000))⟩,
    ⟨567, true, ((mkRat (47943) 250000))⟩,
    ⟨389, true, ((mkRat (19241) 100000))⟩,
    ⟨13, true, ((mkRat (92879) 125000))⟩,
    ⟨16, true, ((mkRat (323083) 1000000))⟩,
    ⟨17, true, ((mkRat (38567) 50000))⟩,
    ⟨37, true, ((mkRat (451667) 1000000))⟩,
    ⟨39, true, ((mkRat (581141) 1000000))⟩,
    ⟨47, true, ((mkRat (11054) 15625))⟩,
    ⟨79, false, ((mkRat (45883) 100000))⟩,
    ⟨57, true, ((mkRat (84371) 200000))⟩,
    ⟨78, true, ((mkRat (368817) 1000000))⟩,
    ⟨67, false, ((mkRat (54767) 250000))⟩,
    ⟨79, true, ((mkRat (166381) 500000))⟩,
    ⟨235, true, ((mkRat (83167) 250000))⟩,
    ⟨347, true, ((mkRat (388281) 1000000))⟩,
    ⟨348, true, ((mkRat (37841) 100000))⟩,
    ⟨35, false, ((mkRat (666953) 1000000))⟩,
    ⟨57, false, ((mkRat (19533) 31250))⟩,
    ⟨157, true, ((mkRat (28469) 125000))⟩,
    ⟨235, false, ((mkRat (106099) 200000))⟩,
    ⟨345, true, ((mkRat (50257) 125000))⟩,
    ⟨459, true, ((mkRat (139567) 1000000))⟩,
    ⟨25, true, ((mkRat (36353) 200000))⟩,
    ⟨36, true, ((mkRat (55137) 250000))⟩,
    ⟨467, true, ((mkRat (195161) 500000))⟩,
    ⟨469, true, ((mkRat (67469) 500000))⟩,
    ⟨679, true, ((mkRat (148893) 1000000))⟩,
    ⟨16, false, ((mkRat (453067) 1000000))⟩,
    ⟨36, true, ((mkRat (22323) 100000))⟩,
    ⟨46, false, ((mkRat (175921) 500000))⟩,
    ⟨49, false, ((mkRat (204701) 500000))⟩,
    ⟨379, true, ((mkRat (205001) 1000000))⟩,
    ⟨36, false, ((mkRat (208403) 500000))⟩,
    ⟨236, false, ((mkRat (68899) 200000))⟩,
    ⟨46, true, ((mkRat (227921) 1000000))⟩,
    ⟨146, true, ((mkRat (22631) 125000))⟩,
    ⟨12, true, ((mkRat (73553) 200000))⟩,
    ⟨13, true, ((mkRat (747509) 1000000))⟩,
    ⟨35, true, ((mkRat (453313) 1000000))⟩,
    ⟨47, true, ((mkRat (711243) 1000000))⟩,
    ⟨79, true, ((mkRat (334893) 1000000))⟩,
    ⟨347, true, ((mkRat (391001) 1000000))⟩,
    ⟨457, true, ((mkRat (325567) 1000000))⟩,
    ⟨468, true, ((mkRat (160469) 500000))⟩,
    ⟨27, true, ((mkRat (60987) 250000))⟩,
    ⟨25, true, ((mkRat (45599) 250000))⟩,
    ⟨36, true, ((mkRat (1399) 6250))⟩,
    ⟨135, true, ((mkRat (97369) 500000))⟩,
    ⟨145, true, ((mkRat (2951) 31250))⟩,
    ⟨134, true, ((mkRat (72787) 250000))⟩,
    ⟨49, true, ((mkRat (56917) 200000))⟩,
    ⟨678, true, ((mkRat (94001) 500000))⟩,
    ⟨379, true, ((mkRat (104043) 500000))⟩,
    ⟨136, true, ((mkRat (210941) 1000000))⟩,
    ⟨236, true, ((mkRat (76497) 500000))⟩,
    ⟨346, true, ((mkRat (138299) 500000))⟩,
    ⟨368, true, ((mkRat (337853) 1000000))⟩,
    ⟨56, true, ((mkRat (138283) 1000000))⟩,
    ⟨167, true, ((mkRat (73929) 200000))⟩,
    ⟨679, true, ((mkRat (150819) 1000000))⟩,
    ⟨456, true, ((mkRat (77031) 500000))⟩,
    ⟨567, true, ((mkRat (97951) 500000))⟩,
    ⟨389, true, ((mkRat (194413) 1000000))⟩,
    ⟨12, true, ((mkRat (92099) 250000))⟩,
    ⟨13, true, ((mkRat (94733) 125000))⟩,
    ⟨14, true, ((mkRat (17527) 62500))⟩,
    ⟨16, true, ((mkRat (324283) 1000000))⟩,
    ⟨17, true, ((mkRat (49183) 62500))⟩,
    ⟨37, true, ((mkRat (57381) 125000))⟩,
    ⟨39, true, ((mkRat (586809) 1000000))⟩,
    ⟨47, true, ((mkRat (356239) 500000))⟩,
    ⟨79, false, ((mkRat (457579) 1000000))⟩,
    ⟨48, true, ((mkRat (94117) 200000))⟩,
    ⟨57, true, ((mkRat (85437) 200000))⟩,
    ⟨78, true, ((mkRat (187001) 500000))⟩,
    ⟨67, false, ((mkRat (668) 3125))⟩,
    ⟨79, true, ((mkRat (336819) 1000000))⟩,
    ⟨235, true, ((mkRat (169497) 500000))⟩,
    ⟨347, true, ((mkRat (197043) 500000))⟩,
    ⟨348, true, ((mkRat (380413) 1000000))⟩,
    ⟨35, false, ((mkRat (660267) 1000000))⟩,
    ⟨57, false, ((mkRat (154647) 250000))⟩,
    ⟨145, true, ((mkRat (47363) 500000))⟩,
    ⟨157, true, ((mkRat (237407) 1000000))⟩,
    ⟨235, false, ((mkRat (527397) 1000000))⟩,
    ⟨345, true, ((mkRat (204831) 500000))⟩,
    ⟨458, true, ((mkRat (108647) 500000))⟩,
    ⟨459, true, ((mkRat (70467) 500000))⟩,
    ⟨25, true, ((mkRat (184683) 1000000))⟩,
    ⟨36, true, ((mkRat (112487) 500000))⟩,
    ⟨467, true, ((mkRat (197207) 500000))⟩,
    ⟨469, true, ((mkRat (136317) 1000000))⟩,
    ⟨679, true, ((mkRat (30289) 200000))⟩,
    ⟨456, true, ((mkRat (38621) 250000))⟩,
    ⟨16, false, ((mkRat (44829) 100000))⟩,
    ⟨36, true, ((mkRat (112927) 500000))⟩,
    ⟨46, false, ((mkRat (1391) 4000))⟩,
    ⟨49, false, ((mkRat (81069) 200000))⟩,
    ⟨379, true, ((mkRat (210051) 1000000))⟩,
    ⟨36, false, ((mkRat (6422) 15625))⟩,
    ⟨236, false, ((mkRat (341397) 1000000))⟩,
    ⟨46, true, ((mkRat (228767) 1000000))⟩,
    ⟨146, true, ((mkRat (22877) 125000))⟩,
    ⟨12, true, ((mkRat (370683) 1000000))⟩,
    ⟨13, true, ((mkRat (380539) 500000))⟩,
    ⟨14, true, ((mkRat (140363) 500000))⟩,
    ⟨35, true, ((mkRat (457137) 1000000))⟩,
    ⟨47, true, ((mkRat (716181) 1000000))⟩,
    ⟨79, true, ((mkRat (67489) 200000))⟩,
    ⟨347, true, ((mkRat (396051) 1000000))⟩,
    ⟨457, true, ((mkRat (163467) 500000))⟩,
    ⟨468, true, ((mkRat (322317) 1000000))⟩,
    ⟨27, true, ((mkRat (249593) 1000000))⟩,
    ⟨25, true, ((mkRat (186223) 1000000))⟩,
    ⟨36, true, ((mkRat (226319) 1000000))⟩,
    ⟨135, true, ((mkRat (4033) 20000))⟩,
    ⟨145, true, ((mkRat (19241) 200000))⟩,
    ⟨134, true, ((mkRat (58603) 200000))⟩,
    ⟨49, true, ((mkRat (57091) 200000))⟩,
    ⟨678, true, ((mkRat (191677) 1000000))⟩,
    ⟨379, true, ((mkRat (42411) 200000))⟩,
    ⟨136, true, ((mkRat (217639) 1000000))⟩,
    ⟨236, true, ((mkRat (157503) 1000000))⟩,
    ⟨346, true, ((mkRat (141951) 500000))⟩,
    ⟨368, true, ((mkRat (346659) 1000000))⟩,
    ⟨56, true, ((mkRat (139503) 1000000))⟩,
    ⟨167, true, ((mkRat (190079) 500000))⟩,
    ⟨679, true, ((mkRat (38411) 250000))⟩,
    ⟨456, true, ((mkRat (154859) 1000000))⟩,
    ⟨567, true, ((mkRat (199147) 1000000))⟩,
    ⟨389, true, ((mkRat (195797) 1000000))⟩,
    ⟨12, true, ((mkRat (372223) 1000000))⟩,
    ⟨13, true, ((mkRat (768241) 1000000))⟩,
    ⟨14, true, ((mkRat (56441) 200000))⟩,
    ⟨16, true, ((mkRat (325503) 1000000))⟩,
    ⟨17, true, ((mkRat (798661) 1000000))⟩,
    ⟨37, true, ((mkRat (232049) 500000))⟩,
    ⟨39, true, ((mkRat (295433) 500000))⟩,
    ⟨79, false, ((mkRat (456709) 1000000))⟩,
    ⟨48, true, ((mkRat (94291) 200000))⟩,
    ⟨57, true, ((mkRat (8633) 20000))⟩,
    ⟨78, true, ((mkRat (377677) 1000000))⟩,
    ⟨67, false, ((mkRat (42013) 200000))⟩,
    ⟨79, true, ((mkRat (84911) 250000))⟩,
    ⟨235, true, ((mkRat (343503) 1000000))⟩,
    ⟨347, true, ((mkRat (79611) 200000))⟩,
    ⟨348, true, ((mkRat (381797) 1000000))⟩,
    ⟨35, false, ((mkRat (65571) 100000))⟩,
    ⟨57, false, ((mkRat (76753) 125000))⟩,
    ⟨145, true, ((mkRat (1508) 15625))⟩,
    ⟨157, true, ((mkRat (244551) 1000000))⟩,
    ⟨235, false, ((mkRat (262443) 500000))⟩,
    ⟨345, true, ((mkRat (25951) 62500))⟩,
    ⟨458, true, ((mkRat (43817) 200000))⟩,
    ⟨459, true, ((mkRat (17739) 125000))⟩,
    ⟨25, true, ((mkRat (188603) 1000000))⟩,
    ⟨36, true, ((mkRat (3566) 15625))⟩,
    ⟨467, true, ((mkRat (49659) 125000))⟩,
    ⟨469, true, ((mkRat (3433) 25000))⟩,
    ⟨456, true, ((mkRat (155907) 1000000))⟩,
    ⟨16, false, ((mkRat (444953) 1000000))⟩,
    ⟨46, false, ((mkRat (86223) 250000))⟩,
    ⟨49, false, ((mkRat (10063) 25000))⟩,
    ⟨379, true, ((mkRat (5339) 25000))⟩,
    ⟨36, false, ((mkRat (406873) 1000000))⟩,
    ⟨236, false, ((mkRat (169443) 500000))⟩,
    ⟨46, true, ((mkRat (57407) 250000))⟩,
    ⟨146, true, ((mkRat (92451) 500000))⟩,
    ⟨12, true, ((mkRat (374603) 1000000))⟩,
    ⟨13, true, ((mkRat (385683) 500000))⟩,
    ⟨14, true, ((mkRat (17657) 62500))⟩,
    ⟨35, true, ((mkRat (460727) 1000000))⟩,
    ⟨47, true, ((mkRat (7199) 10000))⟩,
    ⟨347, true, ((mkRat (9989) 25000))⟩,
    ⟨457, true, ((mkRat (40989) 125000))⟩,
    ⟨468, true, ((mkRat (8083) 25000))⟩,
    ⟨27, true, ((mkRat (127249) 500000))⟩,
    ⟨25, true, ((mkRat (47531) 250000))⟩,
    ⟨36, true, ((mkRat (114261) 500000))⟩,
    ⟨135, true, ((mkRat (25839) 125000))⟩,
    ⟨145, true, ((mkRat (48847) 500000))⟩,
    ⟨134, true, ((mkRat (294659) 1000000))⟩,
    ⟨49, true, ((mkRat (286111) 1000000))⟩,
    ⟨678, true, ((mkRat (194307) 1000000))⟩,
    ⟨379, true, ((mkRat (214989) 1000000))⟩,
    ⟨136, true, ((mkRat (44513) 200000))⟩,
    ⟨236, true, ((mkRat (32173) 200000))⟩,
    ⟨346, true, ((mkRat (289763) 1000000))⟩,
    ⟨368, true, ((mkRat (353219) 1000000))⟩,
    ⟨56, true, ((mkRat (140789) 1000000))⟩,
    ⟨167, true, ((mkRat (97047) 250000))⟩,
    ⟨679, true, ((mkRat (155759) 1000000))⟩,
    ⟨567, true, ((mkRat (25231) 125000))⟩,
    ⟨389, true, ((mkRat (787) 4000))⟩,
    ⟨12, true, ((mkRat (94031) 250000))⟩,
    ⟨13, true, ((mkRat (77659) 100000))⟩,
    ⟨14, true, ((mkRat (141847) 500000))⟩,
    ⟨16, true, ((mkRat (326789) 1000000))⟩,
    ⟨17, true, ((mkRat (807977) 1000000))⟩,
    ⟨37, true, ((mkRat (467607) 1000000))⟩,
    ⟨39, true, ((mkRat (593691) 1000000))⟩,
    ⟨79, false, ((mkRat (456053) 1000000))⟩,
    ⟨48, true, ((mkRat (472111) 1000000))⟩,
    ⟨57, true, ((mkRat (435637) 1000000))⟩,
    ⟨78, true, ((mkRat (380307) 1000000))⟩,
    ⟨67, false, ((mkRat (103647) 500000))⟩,
    ⟨79, true, ((mkRat (341759) 1000000))⟩,
    ⟨235, true, ((mkRat (69373) 200000))⟩,
    ⟨347, true, ((mkRat (400989) 1000000))⟩,
    ⟨348, true, ((mkRat (1531) 4000))⟩,
    ⟨35, false, ((mkRat (163113) 250000))⟩,
    ⟨57, false, ((mkRat (610737) 1000000))⟩,
    ⟨145, true, ((mkRat (97941) 1000000))⟩,
    ⟨157, true, ((mkRat (250011) 1000000))⟩,
    ⟨235, false, ((mkRat (523027) 1000000))⟩,
    ⟨345, true, ((mkRat (419529) 1000000))⟩,
    ⟨458, true, ((mkRat (220377) 1000000))⟩,
    ⟨459, true, ((mkRat (1141) 8000))⟩,
    ⟨25, true, ((mkRat (12021) 62500))⟩,
    ⟨36, true, ((mkRat (230809) 1000000))⟩,
    ⟨467, true, ((mkRat (199777) 500000))⟩,
    ⟨469, true, ((mkRat (138081) 1000000))⟩,
    ⟨456, true, ((mkRat (31401) 200000))⟩,
    ⟨16, false, ((mkRat (442289) 1000000))⟩,
    ⟨46, false, ((mkRat (34261) 100000))⟩,
    ⟨49, false, ((mkRat (80081) 200000))⟩,
    ⟨379, true, ((mkRat (1351) 6250))⟩,
    ⟨36, false, ((mkRat (40389) 100000))⟩,
    ⟨236, false, ((mkRat (337027) 1000000))⟩,
    ⟨46, true, ((mkRat (46107) 200000))⟩,
    ⟨146, true, ((mkRat (5827) 31250))⟩,
    ⟨12, true, ((mkRat (11823) 31250))⟩,
    ⟨13, true, ((mkRat (780163) 1000000))⟩,
    ⟨14, true, ((mkRat (283941) 1000000))⟩,
    ⟨35, true, ((mkRat (232299) 500000))⟩,
    ⟨47, true, ((mkRat (723089) 1000000))⟩,
    ⟨67, false, ((mkRat (8203) 40000))⟩,
    ⟨347, true, ((mkRat (5027) 12500))⟩,
    ⟨457, true, ((mkRat (2629) 8000))⟩,
    ⟨468, true, ((mkRat (324081) 1000000))⟩,
    ⟨27, true, ((mkRat (10341) 40000))⟩,
    ⟨25, true, ((mkRat (48427) 250000))⟩,
    ⟨36, true, ((mkRat (4623) 20000))⟩,
    ⟨135, true, ((mkRat (210843) 1000000))⟩,
    ⟨145, true, ((mkRat (98911) 1000000))⟩,
    ⟨134, true, ((mkRat (36989) 125000))⟩,
    ⟨49, true, ((mkRat (286673) 1000000))⟩,
    ⟨678, true, ((mkRat (196427) 1000000))⟩,
    ⟨379, true, ((mkRat (27159) 125000))⟩,
    ⟨136, true, ((mkRat (45269) 200000))⟩,
    ⟨236, true, ((mkRat (16339) 100000))⟩,
    ⟨346, true, ((mkRat (147101) 500000))⟩,
    ⟨368, true, ((mkRat (89511) 250000))⟩,
    ⟨56, true, ((mkRat (142143) 1000000))⟩,
    ⟨167, true, ((mkRat (394573) 1000000))⟩,
    ⟨679, true, ((mkRat (78687) 500000))⟩,
    ⟨137, true, ((mkRat (477477) 1000000))⟩,
    ⟨567, true, ((mkRat (204189) 1000000))⟩,
    ⟨389, true, ((mkRat (19743) 100000))⟩,
    ⟨12, true, ((mkRat (94927) 250000))⟩,
    ⟨13, true, ((mkRat (196071) 250000))⟩,
    ⟨14, true, ((mkRat (284911) 1000000))⟩,
    ⟨16, true, ((mkRat (328143) 1000000))⟩,
    ⟨17, true, ((mkRat (203929) 250000))⟩,
    ⟨167, false, ((mkRat (22153) 40000))⟩,
    ⟨37, true, ((mkRat (470207) 1000000))⟩,
    ⟨39, true, ((mkRat (297903) 500000))⟩,
    ⟨48, true, ((mkRat (472673) 1000000))⟩,
    ⟨57, true, ((mkRat (109833) 250000))⟩,
    ⟨78, true, ((mkRat (382427) 1000000))⟩,
    ⟨79, true, ((mkRat (171687) 500000))⟩,
    ⟨235, true, ((mkRat (34939) 100000))⟩,
    ⟨347, true, ((mkRat (50409) 125000))⟩,
    ⟨348, true, ((mkRat (38343) 100000))⟩,
    ⟨357, true, ((mkRat (87769) 200000))⟩,
    ⟨35, false, ((mkRat (324941) 500000))⟩,
    ⟨57, false, ((mkRat (608077) 1000000))⟩,
    ⟨145, true, ((mkRat (19823) 200000))⟩,
    ⟨157, true, ((mkRat (254487) 1000000))⟩,
    ⟨235, false, ((mkRat (260777) 500000))⟩,
    ⟨345, true, ((mkRat (422807) 1000000))⟩,
    ⟨458, true, ((mkRat (221423) 1000000))⟩,
    ⟨459, true, ((mkRat (71601) 500000))⟩,
    ⟨567, false, ((mkRat (60273) 200000))⟩,
    ⟨25, true, ((mkRat (2447) 12500))⟩,
    ⟨36, true, ((mkRat (233067) 1000000))⟩,
    ⟨467, true, ((mkRat (2007) 5000))⟩,
    ⟨469, true, ((mkRat (138719) 1000000))⟩,
    ⟨456, true, ((mkRat (157901) 1000000))⟩,
    ⟨16, false, ((mkRat (220067) 500000))⟩,
    ⟨46, false, ((mkRat (85191) 250000))⟩,
    ⟨49, false, ((mkRat (39879) 100000))⟩,
    ⟨379, true, ((mkRat (218163) 1000000))⟩,
    ⟨36, false, ((mkRat (200767) 500000))⟩,
    ⟨236, false, ((mkRat (167777) 500000))⟩,
    ⟨46, true, ((mkRat (23149) 100000))⟩,
    ⟨146, true, ((mkRat (187739) 1000000))⟩,
    ⟨12, true, ((mkRat (1193) 3125))⟩,
    ⟨13, true, ((mkRat (157511) 200000))⟩,
    ⟨14, true, ((mkRat (57023) 200000))⟩,
    ⟨35, true, ((mkRat (46821) 100000))⟩,
    ⟨47, true, ((mkRat (72589) 100000))⟩,
    ⟨67, false, ((mkRat (101137) 500000))⟩,
    ⟨347, true, ((mkRat (404163) 1000000))⟩,
    ⟨457, true, ((mkRat (164601) 500000))⟩,
    ⟨468, true, ((mkRat (324719) 1000000))⟩,
    ⟨27, true, ((mkRat (65481) 250000))⟩,
    ⟨25, true, ((mkRat (197009) 1000000))⟩,
    ⟨36, true, ((mkRat (233379) 1000000))⟩,
    ⟨145, true, ((mkRat (99913) 1000000))⟩,
    ⟨157, true, ((mkRat (255733) 1000000))⟩,
    ⟨134, true, ((mkRat (2969) 10000))⟩,
    ⟨49, true, ((mkRat (287167) 1000000))⟩,
    ⟨135, true, ((mkRat (214343) 1000000))⟩,
    ⟨678, true, ((mkRat (198169) 1000000))⟩,
    ⟨379, true, ((mkRat (219021) 1000000))⟩,
    ⟨136, true, ((mkRat (57363) 250000))⟩,
    ⟨236, true, ((mkRat (165409) 1000000))⟩,
    ⟨346, true, ((mkRat (148891) 500000))⟩,
    ⟨368, true, ((mkRat (361873) 1000000))⟩,
    ⟨56, true, ((mkRat (143369) 1000000))⟩,
    ⟨167, true, ((mkRat (79983) 200000))⟩,
    ⟨679, true, ((mkRat (31733) 200000))⟩,
    ⟨137, true, ((mkRat (241773) 500000))⟩,
    ⟨567, true, ((mkRat (206119) 1000000))⟩,
    ⟨12, true, ((mkRat (383009) 1000000))⟩,
    ⟨13, true, ((mkRat (395487) 500000))⟩,
    ⟨14, true, ((mkRat (285913) 1000000))⟩,
    ⟨16, true, ((mkRat (329369) 1000000))⟩,
    ⟨17, true, ((mkRat (205571) 250000))⟩,
    ⟨167, false, ((mkRat (552599) 1000000))⟩,
    ⟨37, true, ((mkRat (47221) 100000))⟩,
    ⟨39, true, ((mkRat (597421) 1000000))⟩,
    ⟨48, true, ((mkRat (473167) 1000000))⟩,
    ⟨57, true, ((mkRat (55311) 125000))⟩,
    ⟨78, true, ((mkRat (384169) 1000000))⟩,
    ⟨79, true, ((mkRat (68933) 200000))⟩,
    ⟨123, true, ((mkRat (487861) 1000000))⟩,
    ⟨235, true, ((mkRat (351409) 1000000))⟩,
    ⟨347, true, ((mkRat (405021) 1000000))⟩,
    ⟨134, false, ((mkRat (512139) 1000000))⟩,
    ⟨357, true, ((mkRat (220947) 500000))⟩,
    ⟨35, false, ((mkRat (40487) 62500))⟩,
    ⟨57, false, ((mkRat (605689) 1000000))⟩,
    ⟨145, true, ((mkRat (50041) 500000))⟩,
    ⟨157, true, ((mkRat (258249) 1000000))⟩,
    ⟨235, false, ((mkRat (104071) 200000))⟩,
    ⟨345, true, ((mkRat (425199) 1000000))⟩,
    ⟨458, true, ((mkRat (222291) 1000000))⟩,
    ⟨459, true, ((mkRat (143687) 1000000))⟩,
    ⟨567, false, ((mkRat (299421) 1000000))⟩,
    ⟨25, true, ((mkRat (49703) 250000))⟩,
    ⟨36, true, ((mkRat (234973) 1000000))⟩,
    ⟨467, true, ((mkRat (100733) 250000))⟩,
    ⟨469, true, ((mkRat (139261) 1000000))⟩,
    ⟨456, true, ((mkRat (7931) 50000))⟩,
    ⟨16, false, ((mkRat (219173) 500000))⟩,
    ⟨46, false, ((mkRat (10601) 31250))⟩,
    ⟨49, false, ((mkRat (397499) 1000000))⟩,
    ⟨379, true, ((mkRat (219731) 1000000))⟩,
    ⟨36, false, ((mkRat (399619) 1000000))⟩,
    ⟨46, true, ((mkRat (46471) 200000))⟩,
    ⟨146, true, ((mkRat (47199) 250000))⟩,
    ⟨12, true, ((mkRat (96203) 250000))⟩,
    ⟨13, true, ((mkRat (396897) 500000))⟩,
    ⟨14, true, ((mkRat (143041) 500000))⟩,
    ⟨35, true, ((mkRat (235671) 500000))⟩,
    ⟨47, true, ((mkRat (728287) 1000000))⟩,
    ⟨347, true, ((mkRat (405731) 1000000))⟩,
    ⟨457, true, ((mkRat (329687) 1000000))⟩,
    ⟨468, true, ((mkRat (325261) 1000000))⟩,
    ⟨24, true, ((mkRat (191889) 500000))⟩,
    ⟨27, true, ((mkRat (264813) 1000000))⟩,
    ⟨25, true, ((mkRat (99953) 500000))⟩,
    ⟨36, true, ((mkRat (117621) 500000))⟩,
    ⟨145, true, ((mkRat (403) 4000))⟩,
    ⟨157, true, ((mkRat (259303) 1000000))⟩,
    ⟨234, true, ((mkRat (343343) 1000000))⟩,
    ⟨147, true, ((mkRat (144881) 1000000))⟩,
    ⟨49, true, ((mkRat (287589) 1000000))⟩,
    ⟨135, true, ((mkRat (217791) 1000000))⟩,
    ⟨678, true, ((mkRat (199633) 1000000))⟩,
    ⟨178, true, ((mkRat (158209) 1000000))⟩,
    ⟨379, true, ((mkRat (220413) 1000000))⟩,
    ⟨136, true, ((mkRat (116101) 500000))⟩,
    ⟨236, true, ((mkRat (83561) 500000))⟩,
    ⟨346, true, ((mkRat (12031) 40000))⟩,
    ⟨56, true, ((mkRat (72217) 500000))⟩,
    ⟨167, true, ((mkRat (202249) 500000))⟩,
    ⟨679, true, ((mkRat (159727) 1000000))⟩,
    ⟨567, true, ((mkRat (25963) 125000))⟩,
    ⟨389, true, ((mkRat (9917) 50000))⟩,
    ⟨12, true, ((mkRat (192953) 500000))⟩,
    ⟨13, true, ((mkRat (796813) 1000000))⟩,
    ⟨14, true, ((mkRat (1147) 4000))⟩,
    ⟨16, true, ((mkRat (165217) 500000))⟩,
    ⟨17, true, ((mkRat (206983) 250000))⟩,
    ⟨24, false, ((mkRat (832269) 1000000))⟩,
    ⟨37, true, ((mkRat (236889) 500000))⟩,
    ⟨39, true, ((mkRat (74839) 125000))⟩,
    ⟨35, true, ((mkRat (118169) 250000))⟩,
    ⟨48, true, ((mkRat (473589) 1000000))⟩,
    ⟨57, true, ((mkRat (222569) 500000))⟩,
    ⟨78, true, ((mkRat (385633) 1000000))⟩,
    ⟨79, true, ((mkRat (345727) 1000000))⟩,
    ⟨123, true, ((mkRat (123081) 250000))⟩,
    ⟨235, true, ((mkRat (176561) 500000))⟩,
    ⟨347, true, ((mkRat (406413) 1000000))⟩,
    ⟨348, true, ((mkRat (19217) 50000))⟩,
    ⟨35, false, ((mkRat (646051) 1000000))⟩,
    ⟨578, true, ((mkRat (13453) 62500))⟩,
    ⟨36, true, ((mkRat (236577) 1000000))⟩,
    ⟨467, true, ((mkRat (404219) 1000000))⟩,
    ⟨16, false, ((mkRat (436843) 1000000))⟩,
    ⟨379, true, ((mkRat (220997) 1000000))⟩]
theorem bittt_node_rmppppmppStage1Records_eq : bittt_node_rmppppmppStage1Records = bittt_node_rmppppmppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmppppmppStage1Area0_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area1_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area2_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area3_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area4_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area5_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area6_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area7_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area8_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area9_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area10_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area11_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area12_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area13_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area14_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area15_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area16_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area17_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area18_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area19_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area20_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area21_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area22_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area23_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area24_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area25_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area26_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area27_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area28_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area29_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area30_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area31_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area32_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area33_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area34_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area35_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area36_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area37_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area38_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area39_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area40_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area41_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area42_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (504,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area43_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (516,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area44_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (528,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area45_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (540,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area46_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (552,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area47_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (564,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area48_checked :
    bittt_node_rmppppmppStage1.area.checkSlice .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records (576,5) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Area_checked :
    bittt_node_rmppppmppStage1.area.check .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmppppmppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12), (564, 12), (576, 5)] bittt_node_rmppppmppStage1Records_eq (by decide +kernel) bittt_node_rmppppmppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppmppStage1Area0_checked, bittt_node_rmppppmppStage1Area1_checked, bittt_node_rmppppmppStage1Area2_checked, bittt_node_rmppppmppStage1Area3_checked, bittt_node_rmppppmppStage1Area4_checked, bittt_node_rmppppmppStage1Area5_checked, bittt_node_rmppppmppStage1Area6_checked, bittt_node_rmppppmppStage1Area7_checked, bittt_node_rmppppmppStage1Area8_checked, bittt_node_rmppppmppStage1Area9_checked, bittt_node_rmppppmppStage1Area10_checked, bittt_node_rmppppmppStage1Area11_checked, bittt_node_rmppppmppStage1Area12_checked, bittt_node_rmppppmppStage1Area13_checked, bittt_node_rmppppmppStage1Area14_checked, bittt_node_rmppppmppStage1Area15_checked, bittt_node_rmppppmppStage1Area16_checked, bittt_node_rmppppmppStage1Area17_checked, bittt_node_rmppppmppStage1Area18_checked, bittt_node_rmppppmppStage1Area19_checked, bittt_node_rmppppmppStage1Area20_checked, bittt_node_rmppppmppStage1Area21_checked, bittt_node_rmppppmppStage1Area22_checked, bittt_node_rmppppmppStage1Area23_checked, bittt_node_rmppppmppStage1Area24_checked, bittt_node_rmppppmppStage1Area25_checked, bittt_node_rmppppmppStage1Area26_checked, bittt_node_rmppppmppStage1Area27_checked, bittt_node_rmppppmppStage1Area28_checked, bittt_node_rmppppmppStage1Area29_checked, bittt_node_rmppppmppStage1Area30_checked, bittt_node_rmppppmppStage1Area31_checked, bittt_node_rmppppmppStage1Area32_checked, bittt_node_rmppppmppStage1Area33_checked, bittt_node_rmppppmppStage1Area34_checked, bittt_node_rmppppmppStage1Area35_checked, bittt_node_rmppppmppStage1Area36_checked, bittt_node_rmppppmppStage1Area37_checked, bittt_node_rmppppmppStage1Area38_checked, bittt_node_rmppppmppStage1Area39_checked, bittt_node_rmppppmppStage1Area40_checked, bittt_node_rmppppmppStage1Area41_checked, bittt_node_rmppppmppStage1Area42_checked, bittt_node_rmppppmppStage1Area43_checked, bittt_node_rmppppmppStage1Area44_checked, bittt_node_rmppppmppStage1Area45_checked, bittt_node_rmppppmppStage1Area46_checked, bittt_node_rmppppmppStage1Area47_checked, bittt_node_rmppppmppStage1Area48_checked]

theorem bittt_node_rmppppmppStage1Factors0_checked :
    (listSlice bittt_node_rmppppmppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Factors1_checked :
    (listSlice bittt_node_rmppppmppStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Factors2_checked :
    (listSlice bittt_node_rmppppmppStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Factors3_checked :
    (listSlice bittt_node_rmppppmppStage1.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Factors4_checked :
    (listSlice bittt_node_rmppppmppStage1.coordinate.factors (32,8)).all (CoordinateFactor.check .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Factors5_checked :
    (listSlice bittt_node_rmppppmppStage1.coordinate.factors (40,7)).all (CoordinateFactor.check .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Factors_checked : bittt_node_rmppppmppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppmppStage1Factors0_checked, bittt_node_rmppppmppStage1Factors1_checked, bittt_node_rmppppmppStage1Factors2_checked, bittt_node_rmppppmppStage1Factors3_checked, bittt_node_rmppppmppStage1Factors4_checked, bittt_node_rmppppmppStage1Factors5_checked]

def bittt_node_rmppppmppStage1CutData1 : List Cut := (bittt_node_rmppppmppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmppppmppStage1CutBox1 : Box := [((mkRat (796813) 1000000), (mkRat (121871) 125000)), ((mkRat (197907) 500000), (mkRat (832269) 1000000)), ((mkRat (6979) 62500), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (194933) 500000)), ((mkRat (95387) 1000000), (mkRat (39869) 200000)), ((mkRat (483209) 1000000), (mkRat (374929) 500000)), ((mkRat (79759) 250000), (mkRat (161831) 250000)), ((mkRat (281489) 1000000), (mkRat (532293) 1000000)), ((mkRat (893123) 1000000), 1), ((mkRat (590811) 1000000), (mkRat (843411) 1000000)), ((mkRat (59307) 100000), (mkRat (87291) 100000)), ((mkRat (794919) 1000000), 1), ((mkRat (533073) 1000000), (mkRat (391007) 500000)), ((mkRat (610027) 1000000), (mkRat (815833) 1000000))]
theorem bittt_node_rmppppmppStage1Cut1_checked : fastRefineBox (bittt_node_rmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1CutData1 = some bittt_node_rmppppmppStage1CutBox1 := by
  decide +kernel

def bittt_node_rmppppmppStage1CutData2 : List Cut := (bittt_node_rmppppmppStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmppppmppStage1CutBox2 : Box := [((mkRat (206983) 250000), (mkRat (121871) 125000)), ((mkRat (197907) 500000), (mkRat (194097) 250000)), ((mkRat (6979) 62500), (mkRat (248261) 1000000)), ((mkRat (9191) 31250), (mkRat (194933) 500000)), ((mkRat (95387) 1000000), (mkRat (39869) 200000)), ((mkRat (483209) 1000000), (mkRat (374929) 500000)), ((mkRat (79759) 250000), (mkRat (161831) 250000)), ((mkRat (281489) 1000000), (mkRat (532293) 1000000)), ((mkRat (893123) 1000000), 1), ((mkRat (590811) 1000000), (mkRat (843411) 1000000)), ((mkRat (355909) 500000), (mkRat (87291) 100000)), ((mkRat (794919) 1000000), 1), ((mkRat (533073) 1000000), (mkRat (391007) 500000)), ((mkRat (610027) 1000000), (mkRat (815833) 1000000))]
theorem bittt_node_rmppppmppStage1Cut2_checked : fastRefineBox (bittt_node_rmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmppStage1CutBox1 bittt_node_rmppppmppStage1CutData2 = some bittt_node_rmppppmppStage1CutBox2 := by
  decide +kernel

def bittt_node_rmppppmppStage1CutData3 : List Cut := (bittt_node_rmppppmppStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmppppmppStage1CutBox3 : Box := [((mkRat (206983) 250000), (mkRat (121871) 125000)), ((mkRat (197907) 500000), (mkRat (664153) 1000000)), ((mkRat (6979) 62500), (mkRat (248261) 1000000)), ((mkRat (9191) 31250), (mkRat (194933) 500000)), ((mkRat (95387) 1000000), (mkRat (39869) 200000)), ((mkRat (483209) 1000000), (mkRat (374929) 500000)), ((mkRat (79759) 250000), (mkRat (161831) 250000)), ((mkRat (281489) 1000000), (mkRat (532293) 1000000)), ((mkRat (893123) 1000000), 1), ((mkRat (687411) 1000000), (mkRat (839323) 1000000)), ((mkRat (726763) 1000000), (mkRat (87291) 100000)), ((mkRat (816079) 1000000), 1), ((mkRat (533073) 1000000), (mkRat (391007) 500000)), ((mkRat (610027) 1000000), (mkRat (815833) 1000000))]
theorem bittt_node_rmppppmppStage1Cut3_checked : fastRefineBox (bittt_node_rmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmppStage1CutBox2 bittt_node_rmppppmppStage1CutData3 = some bittt_node_rmppppmppStage1CutBox3 := by
  decide +kernel

def bittt_node_rmppppmppStage1CutData4 : List Cut := (bittt_node_rmppppmppStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmppppmppStage1CutBox4 : Box := [((mkRat (206983) 250000), (mkRat (917659) 1000000)), ((mkRat (197907) 500000), (mkRat (664153) 1000000)), ((mkRat (6979) 62500), (mkRat (248261) 1000000)), ((mkRat (9191) 31250), (mkRat (194933) 500000)), ((mkRat (3167) 31250), (mkRat (39869) 200000)), ((mkRat (483209) 1000000), (mkRat (374929) 500000)), ((mkRat (79759) 250000), (mkRat (161831) 250000)), ((mkRat (281489) 1000000), (mkRat (532293) 1000000)), ((mkRat (893123) 1000000), 1), ((mkRat (687411) 1000000), (mkRat (839323) 1000000)), ((mkRat (726763) 1000000), (mkRat (87291) 100000)), ((mkRat (431739) 500000), 1), ((mkRat (533073) 1000000), (mkRat (391007) 500000)), ((mkRat (610027) 1000000), (mkRat (815833) 1000000))]
theorem bittt_node_rmppppmppStage1Cut4_checked : fastRefineBox (bittt_node_rmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmppStage1CutBox3 bittt_node_rmppppmppStage1CutData4 = some bittt_node_rmppppmppStage1CutBox4 := by
  decide +kernel

def bittt_node_rmppppmppStage1CutData5 : List Cut := (bittt_node_rmppppmppStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmppppmppStage1CutBox5 : Box := [((mkRat (206983) 250000), (mkRat (917659) 1000000)), ((mkRat (137) 320), (mkRat (664153) 1000000)), ((mkRat (6979) 62500), (mkRat (248261) 1000000)), ((mkRat (9191) 31250), (mkRat (194933) 500000)), ((mkRat (3167) 31250), (mkRat (39869) 200000)), ((mkRat (483209) 1000000), (mkRat (127521) 200000)), ((mkRat (79759) 250000), (mkRat (286463) 500000)), ((mkRat (281489) 1000000), (mkRat (438041) 1000000)), ((mkRat (893123) 1000000), 1), ((mkRat (687411) 1000000), (mkRat (839323) 1000000)), ((mkRat (726763) 1000000), (mkRat (87291) 100000)), ((mkRat (172969) 200000), 1), ((mkRat (533073) 1000000), (mkRat (391007) 500000)), ((mkRat (610027) 1000000), (mkRat (815833) 1000000))]
theorem bittt_node_rmppppmppStage1Cut5_checked : fastRefineBox (bittt_node_rmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmppStage1CutBox4 bittt_node_rmppppmppStage1CutData5 = some bittt_node_rmppppmppStage1CutBox5 := by
  decide +kernel

def bittt_node_rmppppmppStage1CutData6 : List Cut := (bittt_node_rmppppmppStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmppppmppStage1CutBox6 : Box := [((mkRat (206983) 250000), (mkRat (917659) 1000000)), ((mkRat (137) 320), (mkRat (664153) 1000000)), ((mkRat (6979) 62500), (mkRat (248261) 1000000)), ((mkRat (9191) 31250), (mkRat (194933) 500000)), ((mkRat (3167) 31250), (mkRat (39869) 200000)), ((mkRat (483209) 1000000), (mkRat (127521) 200000)), ((mkRat (360083) 1000000), (mkRat (32977) 62500)), ((mkRat (281489) 1000000), (mkRat (438041) 1000000)), ((mkRat (893123) 1000000), 1), ((mkRat (687411) 1000000), (mkRat (839323) 1000000)), ((mkRat (746799) 1000000), (mkRat (87291) 100000)), ((mkRat (172969) 200000), 1), ((mkRat (68143) 125000), (mkRat (696291) 1000000)), ((mkRat (610027) 1000000), (mkRat (815833) 1000000))]
theorem bittt_node_rmppppmppStage1Cut6_checked : fastRefineBox (bittt_node_rmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmppStage1CutBox5 bittt_node_rmppppmppStage1CutData6 = some bittt_node_rmppppmppStage1CutBox6 := by
  decide +kernel

def bittt_node_rmppppmppStage1CutData7 : List Cut := (bittt_node_rmppppmppStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmppppmppStage1CutBox7 : Box := [((mkRat (206983) 250000), (mkRat (917659) 1000000)), ((mkRat (137) 320), (mkRat (664153) 1000000)), ((mkRat (6979) 62500), (mkRat (248261) 1000000)), ((mkRat (304803) 1000000), (mkRat (194933) 500000)), ((mkRat (3167) 31250), (mkRat (155581) 1000000)), ((mkRat (60499) 125000), (mkRat (127521) 200000)), ((mkRat (360083) 1000000), (mkRat (32977) 62500)), ((mkRat (281489) 1000000), (mkRat (438041) 1000000)), ((mkRat (893123) 1000000), 1), ((mkRat (687411) 1000000), (mkRat (839323) 1000000)), ((mkRat (746799) 1000000), (mkRat (87291) 100000)), ((mkRat (172969) 200000), 1), ((mkRat (68143) 125000), (mkRat (696291) 1000000)), ((mkRat (31281) 50000), (mkRat (811111) 1000000))]
theorem bittt_node_rmppppmppStage1Cut7_checked : fastRefineBox (bittt_node_rmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmppStage1CutBox6 bittt_node_rmppppmppStage1CutData7 = some bittt_node_rmppppmppStage1CutBox7 := by
  decide +kernel

def bittt_node_rmppppmppStage1CutData8 : List Cut := (bittt_node_rmppppmppStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmppppmppStage1CutBox8 : Box := [((mkRat (206983) 250000), (mkRat (917659) 1000000)), ((mkRat (137) 320), (mkRat (664153) 1000000)), ((mkRat (6979) 62500), (mkRat (248261) 1000000)), ((mkRat (304803) 1000000), (mkRat (194933) 500000)), ((mkRat (3167) 31250), (mkRat (155581) 1000000)), ((mkRat (257401) 500000), (mkRat (127521) 200000)), ((mkRat (360083) 1000000), (mkRat (501943) 1000000)), ((mkRat (13621) 40000), (mkRat (438041) 1000000)), ((mkRat (893123) 1000000), 1), ((mkRat (687411) 1000000), (mkRat (839323) 1000000)), ((mkRat (746799) 1000000), (mkRat (87291) 100000)), ((mkRat (172969) 200000), 1), ((mkRat (68143) 125000), (mkRat (696291) 1000000)), ((mkRat (10306) 15625), (mkRat (811111) 1000000))]
theorem bittt_node_rmppppmppStage1Cut8_checked : fastRefineBox (bittt_node_rmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmppStage1CutBox7 bittt_node_rmppppmppStage1CutData8 = some bittt_node_rmppppmppStage1CutBox8 := by
  decide +kernel

def bittt_node_rmppppmppStage1CutData9 : List Cut := (bittt_node_rmppppmppStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmppppmppStage1CutBox9 : Box := [((mkRat (206983) 250000), (mkRat (917659) 1000000)), ((mkRat (137) 320), (mkRat (664153) 1000000)), ((mkRat (6979) 62500), (mkRat (248261) 1000000)), ((mkRat (304803) 1000000), (mkRat (194933) 500000)), ((mkRat (3167) 31250), (mkRat (155581) 1000000)), ((mkRat (257401) 500000), (mkRat (617249) 1000000)), ((mkRat (360083) 1000000), (mkRat (501943) 1000000)), ((mkRat (13621) 40000), (mkRat (405779) 1000000)), ((mkRat (232803) 250000), 1), ((mkRat (687411) 1000000), (mkRat (839323) 1000000)), ((mkRat (746799) 1000000), (mkRat (87291) 100000)), ((mkRat (172969) 200000), 1), ((mkRat (68143) 125000), (mkRat (67701) 100000)), ((mkRat (45029) 62500), (mkRat (811111) 1000000))]
theorem bittt_node_rmppppmppStage1Cut9_checked : fastRefineBox (bittt_node_rmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmppStage1CutBox8 bittt_node_rmppppmppStage1CutData9 = some bittt_node_rmppppmppStage1CutBox9 := by
  decide +kernel

def bittt_node_rmppppmppStage1CutData10 : List Cut := (bittt_node_rmppppmppStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmppppmppStage1CutBox10 : Box := [((mkRat (206983) 250000), (mkRat (917659) 1000000)), ((mkRat (137) 320), (mkRat (664153) 1000000)), ((mkRat (6979) 62500), (mkRat (5509) 25000)), ((mkRat (304803) 1000000), (mkRat (194933) 500000)), ((mkRat (3167) 31250), (mkRat (155581) 1000000)), ((mkRat (257401) 500000), (mkRat (617249) 1000000)), ((mkRat (360083) 1000000), (mkRat (501943) 1000000)), ((mkRat (13621) 40000), (mkRat (405779) 1000000)), ((mkRat (233053) 250000), 1), ((mkRat (687411) 1000000), (mkRat (818943) 1000000)), ((mkRat (373851) 500000), (mkRat (87291) 100000)), ((mkRat (172969) 200000), 1), ((mkRat (68143) 125000), (mkRat (8219) 12500)), ((mkRat (45029) 62500), (mkRat (811111) 1000000))]
theorem bittt_node_rmppppmppStage1Cut10_checked : fastRefineBox (bittt_node_rmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmppStage1CutBox9 bittt_node_rmppppmppStage1CutData10 = some bittt_node_rmppppmppStage1CutBox10 := by
  decide +kernel

def bittt_node_rmppppmppStage1CutData11 : List Cut := (bittt_node_rmppppmppStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmppppmppStage1CutBox11 : Box := [((mkRat (206983) 250000), (mkRat (917659) 1000000)), ((mkRat (137) 320), (mkRat (664153) 1000000)), ((mkRat (140027) 1000000), (mkRat (5509) 25000)), ((mkRat (304803) 1000000), (mkRat (194933) 500000)), ((mkRat (3167) 31250), (mkRat (155581) 1000000)), ((mkRat (257401) 500000), (mkRat (617249) 1000000)), ((mkRat (360083) 1000000), (mkRat (501943) 1000000)), ((mkRat (13621) 40000), (mkRat (405779) 1000000)), ((mkRat (937811) 1000000), 1), ((mkRat (687411) 1000000), (mkRat (818943) 1000000)), ((mkRat (47267) 62500), (mkRat (87291) 100000)), ((mkRat (899611) 1000000), 1), ((mkRat (68143) 125000), (mkRat (8219) 12500)), ((mkRat (45029) 62500), (mkRat (811111) 1000000))]
theorem bittt_node_rmppppmppStage1Cut11_checked : fastRefineBox (bittt_node_rmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmppStage1CutBox10 bittt_node_rmppppmppStage1CutData11 = some bittt_node_rmppppmppStage1CutBox11 := by
  decide +kernel

def bittt_node_rmppppmppStage1CutData12 : List Cut := (bittt_node_rmppppmppStage1.coordinate.updates.drop 55).take 5
def bittt_node_rmppppmppStage1CutBox12 : Box := [((mkRat (206983) 250000), (mkRat (917659) 1000000)), ((mkRat (137) 320), (mkRat (76247) 125000)), ((mkRat (140027) 1000000), (mkRat (5509) 25000)), ((mkRat (312479) 1000000), (mkRat (194933) 500000)), ((mkRat (3167) 31250), (mkRat (155581) 1000000)), ((mkRat (257401) 500000), (mkRat (617249) 1000000)), ((mkRat (360083) 1000000), (mkRat (501943) 1000000)), ((mkRat (13621) 40000), (mkRat (405779) 1000000)), ((mkRat (937811) 1000000), 1), ((mkRat (146231) 200000), (mkRat (818943) 1000000)), ((mkRat (3797) 5000), (mkRat (863017) 1000000)), ((mkRat (899611) 1000000), 1), ((mkRat (68143) 125000), (mkRat (8219) 12500)), ((mkRat (45029) 62500), (mkRat (811111) 1000000))]
theorem bittt_node_rmppppmppStage1Cut12_checked : fastRefineBox (bittt_node_rmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmppStage1CutBox11 bittt_node_rmppppmppStage1CutData12 = some bittt_node_rmppppmppStage1CutBox12 := by
  decide +kernel

def bittt_node_rmppppmppStage1CutData13 : List Cut := (bittt_node_rmppppmppStage1.coordinate.updates.drop 60).take 5
def bittt_node_rmppppmppStage1CutBox13 : Box := [((mkRat (206983) 250000), (mkRat (176201) 200000)), ((mkRat (253957) 500000), (mkRat (76247) 125000)), ((mkRat (140027) 1000000), (mkRat (5509) 25000)), ((mkRat (312479) 1000000), (mkRat (194933) 500000)), ((mkRat (105561) 1000000), (mkRat (29597) 200000)), ((mkRat (257401) 500000), (mkRat (617249) 1000000)), ((mkRat (360083) 1000000), (mkRat (501943) 1000000)), ((mkRat (13621) 40000), (mkRat (405779) 1000000)), ((mkRat (937811) 1000000), 1), ((mkRat (146231) 200000), (mkRat (818943) 1000000)), ((mkRat (3797) 5000), (mkRat (863017) 1000000)), ((mkRat (912031) 1000000), 1), ((mkRat (68143) 125000), (mkRat (8219) 12500)), ((mkRat (45029) 62500), (mkRat (811111) 1000000))]
theorem bittt_node_rmppppmppStage1Cut13_checked : fastRefineBox (bittt_node_rmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmppStage1CutBox12 bittt_node_rmppppmppStage1CutData13 = some bittt_node_rmppppmppStage1CutBox13 := by
  decide +kernel

def bittt_node_rmppppmppStage1CutData14 : List Cut := (bittt_node_rmppppmppStage1.coordinate.updates.drop 65).take 5
def bittt_node_rmppppmppStage1CutBox14 : Box := [((mkRat (206983) 250000), (mkRat (176201) 200000)), ((mkRat (253957) 500000), (mkRat (561383) 1000000)), ((mkRat (173089) 1000000), (mkRat (5509) 25000)), ((mkRat (312479) 1000000), (mkRat (194933) 500000)), ((mkRat (105561) 1000000), (mkRat (29597) 200000)), ((mkRat (21497) 40000), (mkRat (144019) 250000)), ((mkRat (360083) 1000000), (mkRat (501943) 1000000)), ((mkRat (13621) 40000), (mkRat (405779) 1000000)), ((mkRat (937811) 1000000), 1), ((mkRat (146231) 200000), (mkRat (818943) 1000000)), ((mkRat (3797) 5000), (mkRat (863017) 1000000)), ((mkRat (919693) 1000000), 1), ((mkRat (68143) 125000), (mkRat (8219) 12500)), ((mkRat (45029) 62500), (mkRat (811111) 1000000))]
theorem bittt_node_rmppppmppStage1Cut14_checked : fastRefineBox (bittt_node_rmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmppStage1CutBox13 bittt_node_rmppppmppStage1CutData14 = some bittt_node_rmppppmppStage1CutBox14 := by
  decide +kernel

def bittt_node_rmppppmppStage1CutData15 : List Cut := (bittt_node_rmppppmppStage1.coordinate.updates.drop 70).take 5
def bittt_node_rmppppmppStage1CutBox15 : Box := [((mkRat (206983) 250000), (mkRat (176201) 200000)), ((mkRat (253957) 500000), (mkRat (561383) 1000000)), ((mkRat (173089) 1000000), (mkRat (5509) 25000)), ((mkRat (312479) 1000000), (mkRat (73961) 200000)), ((mkRat (105561) 1000000), (mkRat (29597) 200000)), ((mkRat (21497) 40000), (mkRat (144019) 250000)), ((mkRat (46883) 125000), (mkRat (501943) 1000000)), ((mkRat (13621) 40000), (mkRat (405779) 1000000)), ((mkRat (937811) 1000000), 1), ((mkRat (146231) 200000), (mkRat (818943) 1000000)), ((mkRat (805691) 1000000), (mkRat (863017) 1000000)), ((mkRat (116381) 125000), 1), ((mkRat (68143) 125000), (mkRat (8219) 12500)), ((mkRat (45029) 62500), (mkRat (811111) 1000000))]
theorem bittt_node_rmppppmppStage1Cut15_checked : fastRefineBox (bittt_node_rmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmppStage1CutBox14 bittt_node_rmppppmppStage1CutData15 = some bittt_node_rmppppmppStage1CutBox15 := by
  decide +kernel

def bittt_node_rmppppmppStage1CutData16 : List Cut := (bittt_node_rmppppmppStage1.coordinate.updates.drop 75).take 5
def bittt_node_rmppppmppStage1CutBox16 : Box := [((mkRat (206983) 250000), (mkRat (176201) 200000)), ((mkRat (253957) 500000), (mkRat (561383) 1000000)), ((mkRat (173089) 1000000), (mkRat (5509) 25000)), ((mkRat (172339) 500000), (mkRat (73961) 200000)), ((mkRat (105561) 1000000), (mkRat (29597) 200000)), ((mkRat (21497) 40000), (mkRat (144019) 250000)), ((mkRat (46883) 125000), (mkRat (90147) 200000)), ((mkRat (13621) 40000), (mkRat (186059) 500000)), ((mkRat (937811) 1000000), 1), ((mkRat (146231) 200000), (mkRat (818943) 1000000)), ((mkRat (805691) 1000000), (mkRat (863017) 1000000)), ((mkRat (116381) 125000), 1), ((mkRat (290997) 500000), (mkRat (8219) 12500)), ((mkRat (45029) 62500), (mkRat (198439) 250000))]
theorem bittt_node_rmppppmppStage1Cut16_checked : fastRefineBox (bittt_node_rmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmppStage1CutBox15 bittt_node_rmppppmppStage1CutData16 = some bittt_node_rmppppmppStage1CutBox16 := by
  decide +kernel

def bittt_node_rmppppmppStage1CutData17 : List Cut := (bittt_node_rmppppmppStage1.coordinate.updates.drop 80).take 5
def bittt_node_rmppppmppStage1CutBox17 : Box := [((mkRat (206983) 250000), (mkRat (176201) 200000)), ((mkRat (253957) 500000), (mkRat (561383) 1000000)), ((mkRat (173089) 1000000), (mkRat (5509) 25000)), ((mkRat (172339) 500000), (mkRat (73961) 200000)), ((mkRat (105561) 1000000), (mkRat (30009) 250000)), ((mkRat (21497) 40000), (mkRat (144019) 250000)), ((mkRat (46883) 125000), (mkRat (1527) 4000)), ((mkRat (367229) 1000000), (mkRat (186059) 500000)), ((mkRat (61679) 62500), 1), ((mkRat (146231) 200000), (mkRat (186047) 250000)), ((mkRat (805691) 1000000), (mkRat (863017) 1000000)), ((mkRat (116381) 125000), 1), ((mkRat (290997) 500000), (mkRat (8219) 12500)), ((mkRat (45029) 62500), (mkRat (198439) 250000))]
theorem bittt_node_rmppppmppStage1Cut17_checked : fastRefineBox (bittt_node_rmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmppStage1CutBox16 bittt_node_rmppppmppStage1CutData17 = some bittt_node_rmppppmppStage1CutBox17 := by
  decide +kernel

theorem bittt_node_rmppppmppStage1Cuts_checked :
    fastRefineBox (bittt_node_rmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1.coordinate.updates = some bittt_node_rmppppmppStage1.coordinate.final := by
  let chunks := bittt_node_rmppppmppStage1CutData1 ++ (bittt_node_rmppppmppStage1CutData2 ++ (bittt_node_rmppppmppStage1CutData3 ++ (bittt_node_rmppppmppStage1CutData4 ++ (bittt_node_rmppppmppStage1CutData5 ++ (bittt_node_rmppppmppStage1CutData6 ++ (bittt_node_rmppppmppStage1CutData7 ++ (bittt_node_rmppppmppStage1CutData8 ++ (bittt_node_rmppppmppStage1CutData9 ++ (bittt_node_rmppppmppStage1CutData10 ++ (bittt_node_rmppppmppStage1CutData11 ++ (bittt_node_rmppppmppStage1CutData12 ++ (bittt_node_rmppppmppStage1CutData13 ++ (bittt_node_rmppppmppStage1CutData14 ++ (bittt_node_rmppppmppStage1CutData15 ++ (bittt_node_rmppppmppStage1CutData16 ++ (bittt_node_rmppppmppStage1CutData17))))))))))))))))
  have hUpdates : chunks = bittt_node_rmppppmppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmppppmppStage1CutBox17 = bittt_node_rmppppmppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmppStage1Input updates = some bittt_node_rmppppmppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmppppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmppppmppStage1Cut1_checked (fastRefineBox_compose bittt_node_rmppppmppStage1Cut2_checked (fastRefineBox_compose bittt_node_rmppppmppStage1Cut3_checked (fastRefineBox_compose bittt_node_rmppppmppStage1Cut4_checked (fastRefineBox_compose bittt_node_rmppppmppStage1Cut5_checked (fastRefineBox_compose bittt_node_rmppppmppStage1Cut6_checked (fastRefineBox_compose bittt_node_rmppppmppStage1Cut7_checked (fastRefineBox_compose bittt_node_rmppppmppStage1Cut8_checked (fastRefineBox_compose bittt_node_rmppppmppStage1Cut9_checked (fastRefineBox_compose bittt_node_rmppppmppStage1Cut10_checked (fastRefineBox_compose bittt_node_rmppppmppStage1Cut11_checked (fastRefineBox_compose bittt_node_rmppppmppStage1Cut12_checked (fastRefineBox_compose bittt_node_rmppppmppStage1Cut13_checked (fastRefineBox_compose bittt_node_rmppppmppStage1Cut14_checked (fastRefineBox_compose bittt_node_rmppppmppStage1Cut15_checked (fastRefineBox_compose bittt_node_rmppppmppStage1Cut16_checked (bittt_node_rmppppmppStage1Cut17_checked))))))))))))))))))

theorem bittt_node_rmppppmppStage1Coordinate_checked :
    bittt_node_rmppppmppStage1.coordinate.check .bittt bittt_node_rmppppmppStage1Input bittt_node_rmppppmppStage1Facts6 bittt_node_rmppppmppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmppppmppStage1Factors_checked bittt_node_rmppppmppStage1Cuts_checked

theorem bittt_node_rmppppmppStage1_checked : bittt_node_rmppppmppStage1.check .bittt bittt_node_rmppppmppStage1Input (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmppppmppStage1Signs_checked bittt_node_rmppppmppStage1Area_checked (bittt_node_rmppppmppStage1Records_eq ▸ bittt_node_rmppppmppStage1Coordinate_checked)

theorem bittt_node_rmppppmppEnd_checked : bittt_node_rmppppmppEnd.check .bittt [((mkRat (71563) 100000), (mkRat (121871) 125000)), ((mkRat (74921) 200000), (mkRat (166571) 200000)), ((mkRat (6979) 62500), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (194933) 500000)), ((mkRat (95387) 1000000), (mkRat (39869) 200000)), ((mkRat (483209) 1000000), (mkRat (374929) 500000)), ((mkRat (79759) 250000), (mkRat (161831) 250000)), ((mkRat (281489) 1000000), (mkRat (532293) 1000000)), ((mkRat (54513) 62500), 1), ((mkRat (590811) 1000000), (mkRat (843411) 1000000)), ((mkRat (59307) 100000), (mkRat (87291) 100000)), ((mkRat (794919) 1000000), 1), ((mkRat (533073) 1000000), (mkRat (391007) 500000)), ((mkRat (610027) 1000000), (mkRat (815833) 1000000))] (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  apply CoordinateLeaf.check_of_parts bittt_node_rmppppmppStage1_checked
  decide +kernel

def bittt_node_rmppppmpp : Branch :=
  .refine bittt_node_rmppppmppStage0 (.coordinateEnd bittt_node_rmppppmppEnd)

theorem bittt_node_rmppppmpp_checked : bittt_node_rmppppmpp.check .bittt [((mkRat (705843) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (209273) 1000000)), ((mkRat (235281) 500000), (mkRat (764719) 1000000)), ((mkRat (297411) 1000000), (mkRat (88523) 100000)), ((mkRat (123877) 1000000), (mkRat (589539) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (590321) 1000000), (mkRat (874319) 1000000)), ((mkRat (188449) 250000), 1), ((mkRat (265171) 500000), (mkRat (426209) 500000)), ((mkRat (2081) 5000), (mkRat (816557) 1000000))] (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  change bittt_node_rmppppmppStage0.check .bittt bittt_node_rmppppmppStage0Input (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) && (bittt_node_rmppppmppEnd.check .bittt [((mkRat (71563) 100000), (mkRat (121871) 125000)), ((mkRat (74921) 200000), (mkRat (166571) 200000)), ((mkRat (6979) 62500), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (194933) 500000)), ((mkRat (95387) 1000000), (mkRat (39869) 200000)), ((mkRat (483209) 1000000), (mkRat (374929) 500000)), ((mkRat (79759) 250000), (mkRat (161831) 250000)), ((mkRat (281489) 1000000), (mkRat (532293) 1000000)), ((mkRat (54513) 62500), 1), ((mkRat (590811) 1000000), (mkRat (843411) 1000000)), ((mkRat (59307) 100000), (mkRat (87291) 100000)), ((mkRat (794919) 1000000), 1), ((mkRat (533073) 1000000), (mkRat (391007) 500000)), ((mkRat (610027) 1000000), (mkRat (815833) 1000000))] (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true
  rw [bittt_node_rmppppmppStage0_checked, bittt_node_rmppppmppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
