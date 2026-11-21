module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppmmpmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmpmpStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-7077024101) 250000000000)),
    .box (0, 4, 6) false ((mkRat (-32726200543) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-12494515603) 100000000000)),
    .box (0, 6, 8) true ((mkRat (-16197534353) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (3528144969) 50000000000)),
    .box (1, 5, 7) true ((mkRat (8203621839) 200000000000)),
    .box (1, 5, 8) true ((mkRat (-18768589103) 200000000000)),
    .box (1, 5, 9) true ((mkRat (15236067913) 200000000000)),
    .box (1, 6, 8) true ((mkRat (-90611453957) 500000000000)),
    .box (1, 8, 9) false ((mkRat (1246234741) 25000000000)),
    .box (2, 5, 7) false ((mkRat (-3995298057) 100000000000)),
    .box (2, 5, 8) false ((mkRat (-49730318851) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (35914947769) 500000000000)),
    .box (3, 4, 5) true ((mkRat (-104862487583) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-35578257841) 200000000000)),
    .box (3, 6, 8) false ((mkRat (18002752341) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-496547821) 12500000000)),
    .box (4, 5, 9) true ((mkRat (5117070539) 125000000000)),
    .box (5, 6, 7) true ((mkRat (1527136253) 31250000000)),
    .box (5, 6, 8) true ((mkRat (15236827181) 500000000000)),
    .box (5, 6, 9) true ((mkRat (44748660679) 500000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(5, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 4, 5), [], 6, ((4, 5, 6), true)⟩ false ((mkRat (1357605359) 5000000000)),
    .plucker ⟨0, 1, 5, 8, 9⟩ ((0, 8, 9), false),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 1, 8, 9⟩ ((5, 8, 9), false)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (16405119) 100000000))),
    (.floor (0, 1, 8) false, ((mkRat (15229483) 50000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (65877) 125000))),
    (.floor (0, 2, 5) true, ((mkRat (215220159) 1250000000))),
    (.floor (0, 3, 4) true, ((mkRat (210703677711) 250000000000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [5, 6, 9], ((mkRat (823) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [5], ((mkRat (279) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (28129622737) 200000000000))),
    (.cost (1, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (831563433801) 1000000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (911901) 1000000))),
    (.cap (0, 1, 5) false .box, ((mkRat (75037597587) 200000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (911901) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989605993599) 1000000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (109929862573) 200000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (95525472561) 100000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (16006462701) 25000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (813070430883) 1000000000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (193299703531) 500000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (126980740679) 250000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (169398084821) 250000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [15, 6, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (429227) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [37, 29, 13], ⟨areaIndex (0, 3, 9), false, ((mkRat (116651) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [14, 2, 15, 0, 31], ⟨areaIndex (1, 3, 5), true, ((mkRat (8291) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [17, 8, 45, 7, 32], ⟨areaIndex (3, 4, 5), true, ((mkRat (165637) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [26, 0, 17, 10, 35], ⟨areaIndex (1, 3, 8), true, ((mkRat (78157) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [28, 0, 45, 9, 36], ⟨areaIndex (1, 3, 6), true, ((mkRat (139869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [46, 9, 28, 7, 36], ⟨areaIndex (3, 4, 6), true, ((mkRat (42657) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [27, 10, 29, 7, 42], ⟨areaIndex (0, 3, 9), true, ((mkRat (114317) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [26, 3, 19, 10, 39], ⟨areaIndex (0, 4, 8), true, ((mkRat (198653) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [26, 13, 29, 51, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (100827) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [14, 11, 22, 3, 15, 10, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (205577) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [8, 16, 28, 43, 9, 15, 38], ⟨areaIndex (0, 5, 6), true, ((mkRat (116381) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 8 9), [11, 18, 13, 53, 12, 47, 32], ⟨areaIndex (5, 8, 9), true, ((mkRat (20853) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [53, 32, 2], ⟨areaIndex (0, 3, 5), false, ((mkRat (542273) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [48, 9, 32], ⟨areaIndex (0, 1, 6), false, ((mkRat (84879) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [27, 7, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (352559) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [28, 9, 54], ⟨areaIndex (0, 3, 5), true, ((mkRat (302381) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [37, 59, 11], ⟨areaIndex (3, 5, 8), false, ((mkRat (279937) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [11, 12, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (58053) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 29, 52], ⟨areaIndex (3, 4, 8), true, ((mkRat (286827) 1000000))⟩⟩,
    ⟨.relation (.quad (0, 2, 3, 8) [5, 6, 9] true), [41], ⟨areaIndex (0, 2, 8), true, ((mkRat (102811) 200000))⟩⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6, 9] true), [40], ⟨areaIndex (3, 5, 8), true, ((mkRat (1787) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 53, 59, 2, 58, 20, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (75757) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [57, 21, 54, 2, 7, 17, 49], ⟨areaIndex (3, 4, 5), true, ((mkRat (244059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [56, 28, 54, 9, 0, 53], ⟨areaIndex (1, 3, 6), true, ((mkRat (154277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 3, true⟩, [37, 64, 11, 59, 37], ⟨areaIndex (0, 3, 5), false, ((mkRat (100971) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [37, 64, 11, 59, 7, 51], ⟨areaIndex (0, 4, 5), true, ((mkRat (28987) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 29, 61, 50, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (57199) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 29, 61, 50, 1, 17, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (53739) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [37, 29, 61, 50, 51, 62], ⟨areaIndex (4, 8, 9), true, ((mkRat (21299) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [40, 28, 24, 23, 41, 60], ⟨areaIndex (3, 6, 8), false, ((mkRat (206347) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [65, 69, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (389449) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [23, 16, 67], ⟨areaIndex (1, 2, 3), true, ((mkRat (340277) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [27, 29, 72], ⟨areaIndex (3, 4, 8), true, ((mkRat (58499) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [4, 69, 5, 59, 35], ⟨areaIndex (0, 2, 5), true, ((mkRat (174653) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [76, 0, 17, 10, 35], ⟨areaIndex (1, 3, 8), true, ((mkRat (80523) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [27, 0, 17, 50, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (48857) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [28, 0, 53, 9, 68], ⟨areaIndex (1, 3, 6), true, ((mkRat (10357) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [66, 9, 28, 7, 68], ⟨areaIndex (3, 4, 6), true, ((mkRat (100107) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [76, 3, 19, 10, 39], ⟨areaIndex (0, 4, 8), true, ((mkRat (203709) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [27, 61, 29, 74, 70], ⟨areaIndex (4, 8, 9), true, ((mkRat (55257) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [75, 11, 22, 3, 15, 10, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (211827) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [59, 16, 28, 43, 9, 15, 38], ⟨areaIndex (0, 5, 6), true, ((mkRat (119777) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 8 9), [11, 79, 61, 84, 12, 78, 32], ⟨areaIndex (5, 8, 9), true, ((mkRat (110239) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [78, 77, 10, 15, 3, 22, 32], ⟨areaIndex (2, 5, 8), true, ((mkRat (238813) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [87, 9, 11, 23, 63, 28, 73], ⟨areaIndex (0, 2, 5), true, ((mkRat (38123) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [80, 9, 32], ⟨areaIndex (0, 1, 6), false, ((mkRat (653189) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [87, 88, 11], ⟨areaIndex (0, 2, 8), true, ((mkRat (130607) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [28, 9, 85], ⟨areaIndex (0, 3, 5), true, ((mkRat (305777) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [37, 91, 11], ⟨areaIndex (3, 5, 8), false, ((mkRat (278239) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [11, 12, 86], ⟨areaIndex (0, 8, 9), true, ((mkRat (296239) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 29, 83], ⟨areaIndex (3, 4, 8), true, ((mkRat (148257) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 84, 91, 2, 74, 71, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (166717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [89, 21, 85, 2, 7, 17, 81], ⟨areaIndex (3, 4, 5), true, ((mkRat (255581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [68, 28, 85, 9, 32, 33], ⟨areaIndex (0, 1, 6), false, ((mkRat (12901) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [68, 28, 85, 9, 0, 84], ⟨areaIndex (1, 3, 6), true, ((mkRat (166863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [68, 28, 85, 9, 7, 96], ⟨areaIndex (3, 4, 6), true, ((mkRat (6323) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [37, 64, 11, 91, 0, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (20633) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [37, 64, 11, 91, 7, 82], ⟨areaIndex (0, 4, 5), true, ((mkRat (7363) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 29, 93, 50, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (8844) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 29, 93, 50, 1, 17, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (1684) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [37, 29, 93, 50, 82, 94], ⟨areaIndex (4, 8, 9), true, ((mkRat (22357) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [40, 28, 24, 23, 41, 92], ⟨areaIndex (3, 6, 8), false, ((mkRat (102733) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [15, 88, 100], ⟨areaIndex (0, 1, 2), true, ((mkRat (448679) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [95, 101, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (406977) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [23, 16, 98], ⟨areaIndex (1, 2, 3), true, ((mkRat (352863) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [27, 29, 104], ⟨areaIndex (3, 4, 8), true, ((mkRat (59557) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [109, 0, 17, 10, 35], ⟨areaIndex (1, 3, 8), true, ((mkRat (162901) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [109, 3, 19, 10, 39], ⟨areaIndex (0, 4, 8), true, ((mkRat (20569) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [27, 93, 29, 107, 102], ⟨areaIndex (4, 8, 9), true, ((mkRat (57771) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [108, 11, 22, 3, 15, 10, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (21311) 100000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [91, 16, 28, 106, 9, 15, 38], ⟨areaIndex (0, 5, 6), true, ((mkRat (15387) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [110, 88, 10, 15, 3, 22, 32], ⟨areaIndex (2, 5, 8), true, ((mkRat (122613) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [11, 27, 93, 96, 12, 109, 35], ⟨areaIndex (5, 8, 9), true, ((mkRat (113233) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [115, 9, 11, 23, 90, 28, 105], ⟨areaIndex (0, 2, 5), true, ((mkRat (97389) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [115, 117, 11], ⟨areaIndex (0, 2, 8), true, ((mkRat (133251) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [28, 9, 114], ⟨areaIndex (0, 3, 5), true, ((mkRat (38637) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [37, 119, 11], ⟨areaIndex (3, 5, 8), false, ((mkRat (553159) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [11, 12, 116], ⟨areaIndex (0, 8, 9), true, ((mkRat (299233) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 29, 112], ⟨areaIndex (3, 4, 8), true, ((mkRat (150771) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 113, 119, 100, 107, 103, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (21423) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [97, 21, 114, 100, 7, 17, 99], ⟨areaIndex (3, 4, 5), true, ((mkRat (64417) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [68, 28, 114, 9, 0, 113], ⟨areaIndex (1, 3, 6), true, ((mkRat (167099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [68, 28, 114, 9, 7, 124], ⟨areaIndex (3, 4, 6), true, ((mkRat (202721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [37, 64, 11, 119, 0, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (83061) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [37, 64, 11, 119, 7, 111], ⟨areaIndex (0, 4, 5), true, ((mkRat (148609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 29, 121, 50, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (281511) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 29, 121, 50, 1, 17, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (4317) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [40, 28, 24, 23, 41, 120], ⟨areaIndex (3, 6, 8), false, ((mkRat (40921) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [15, 117, 127], ⟨areaIndex (0, 1, 2), true, ((mkRat (4539) 10000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [123, 128, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (412993) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [23, 16, 125], ⟨areaIndex (1, 2, 3), true, ((mkRat (353099) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [122, 0, 17, 10, 35], ⟨areaIndex (1, 3, 8), true, ((mkRat (328437) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [122, 3, 19, 10, 39], ⟨areaIndex (0, 4, 8), true, ((mkRat (103549) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [27, 121, 29, 133, 129], ⟨areaIndex (4, 8, 9), true, ((mkRat (23529) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [134, 11, 22, 3, 15, 10, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (106567) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [119, 16, 28, 132, 9, 15, 38], ⟨areaIndex (0, 5, 6), true, ((mkRat (7771) 62500))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [135, 117, 10, 15, 3, 22, 32], ⟨areaIndex (2, 5, 8), true, ((mkRat (61819) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [11, 27, 121, 124, 12, 122, 35], ⟨areaIndex (5, 8, 9), true, ((mkRat (11499) 100000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [140, 9, 11, 23, 118, 28, 131], ⟨areaIndex (0, 2, 5), true, ((mkRat (198467) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [140, 142, 11], ⟨areaIndex (0, 2, 8), true, ((mkRat (538743) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [28, 9, 139], ⟨areaIndex (0, 3, 5), true, ((mkRat (4849) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [37, 144, 11], ⟨areaIndex (3, 5, 8), false, ((mkRat (551919) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [11, 12, 141], ⟨areaIndex (0, 8, 9), true, ((mkRat (30099) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 29, 137], ⟨areaIndex (3, 4, 8), true, ((mkRat (60729) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 138, 144, 127, 133, 130, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (172869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [97, 21, 139, 127, 7, 17, 126], ⟨areaIndex (3, 4, 5), true, ((mkRat (64467) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [68, 28, 139, 9, 0, 138], ⟨areaIndex (1, 3, 6), true, ((mkRat (2611) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [68, 28, 139, 9, 7, 149], ⟨areaIndex (3, 4, 6), true, ((mkRat (101379) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [37, 64, 11, 144, 0, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (83259) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [37, 64, 11, 144, 7, 136], ⟨areaIndex (0, 4, 5), true, ((mkRat (149333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 29, 146, 50, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (112253) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 29, 146, 50, 1, 17, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (108013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [40, 28, 24, 23, 41, 145], ⟨areaIndex (3, 6, 8), false, ((mkRat (408567) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [15, 142, 152], ⟨areaIndex (0, 1, 2), true, ((mkRat (91597) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [148, 153, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (207601) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [23, 16, 150], ⟨areaIndex (1, 2, 3), true, ((mkRat (22069) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [147, 0, 17, 10, 35], ⟨areaIndex (1, 3, 8), true, ((mkRat (41239) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [147, 3, 19, 10, 39], ⟨areaIndex (0, 4, 8), true, ((mkRat (103943) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [27, 146, 29, 158, 154], ⟨areaIndex (4, 8, 9), true, ((mkRat (11867) 100000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [159, 11, 22, 3, 15, 10, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (42627) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [144, 16, 28, 157, 9, 15, 38], ⟨areaIndex (0, 5, 6), true, ((mkRat (12511) 100000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [160, 142, 10, 15, 3, 22, 32], ⟨areaIndex (2, 5, 8), true, ((mkRat (124463) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [11, 27, 146, 149, 12, 147, 35], ⟨areaIndex (5, 8, 9), true, ((mkRat (57853) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [165, 9, 11, 23, 143, 28, 156], ⟨areaIndex (0, 2, 5), true, ((mkRat (100231) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [165, 167, 11], ⟨areaIndex (0, 2, 8), true, ((mkRat (135597) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [28, 9, 164], ⟨areaIndex (0, 3, 5), true, ((mkRat (31111) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [37, 169, 11], ⟨areaIndex (3, 5, 8), false, ((mkRat (110229) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [11, 12, 166], ⟨areaIndex (0, 8, 9), true, ((mkRat (150853) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 29, 162], ⟨areaIndex (3, 4, 8), true, ((mkRat (30467) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 163, 169, 152, 158, 155, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (43357) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [97, 21, 164, 152, 7, 17, 151], ⟨areaIndex (3, 4, 5), true, ((mkRat (64479) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [68, 28, 164, 9, 7, 174], ⟨areaIndex (3, 4, 6), true, ((mkRat (202767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [37, 64, 11, 169, 0, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (41691) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [37, 64, 11, 169, 7, 161], ⟨areaIndex (0, 4, 5), true, ((mkRat (74879) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 29, 171, 50, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (560549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 29, 171, 50, 1, 17, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (108049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [40, 28, 24, 23, 41, 170], ⟨areaIndex (3, 6, 8), false, ((mkRat (81633) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [15, 167, 176], ⟨areaIndex (0, 1, 2), true, ((mkRat (230113) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [173, 177, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (208093) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [172, 0, 17, 10, 35], ⟨areaIndex (1, 3, 8), true, ((mkRat (33063) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [172, 3, 19, 10, 39], ⟨areaIndex (0, 4, 8), true, ((mkRat (20827) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [27, 171, 29, 182, 178], ⟨areaIndex (4, 8, 9), true, ((mkRat (1861) 15625))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [169, 16, 28, 181, 9, 15, 38], ⟨areaIndex (0, 5, 6), true, ((mkRat (31387) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [183, 167, 10, 15, 3, 22, 32], ⟨areaIndex (2, 5, 8), true, ((mkRat (49961) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [11, 27, 171, 174, 12, 172, 35], ⟨areaIndex (5, 8, 9), true, ((mkRat (116003) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [187, 9, 11, 23, 168, 28, 180], ⟨areaIndex (0, 2, 5), true, ((mkRat (20169) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [187, 189, 11], ⟨areaIndex (0, 2, 8), true, ((mkRat (108899) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [28, 9, 186], ⟨areaIndex (0, 3, 5), true, ((mkRat (77887) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [37, 191, 11], ⟨areaIndex (3, 5, 8), false, ((mkRat (550707) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [11, 12, 188], ⟨areaIndex (0, 8, 9), true, ((mkRat (302003) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 29, 185], ⟨areaIndex (3, 4, 8), true, ((mkRat (19069) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 163, 191, 176, 182, 179, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (86839) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [97, 21, 186, 176, 7, 17, 175], ⟨areaIndex (3, 4, 5), true, ((mkRat (128971) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [68, 28, 186, 9, 7, 196], ⟨areaIndex (3, 4, 6), true, ((mkRat (202771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [37, 64, 11, 191, 0, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (20863) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [37, 64, 11, 191, 7, 184], ⟨areaIndex (0, 4, 5), true, ((mkRat (74989) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 29, 193, 50, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (140063) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 29, 193, 50, 1, 17, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (108063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [40, 28, 24, 23, 41, 192], ⟨areaIndex (3, 6, 8), false, ((mkRat (203969) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [15, 189, 198], ⟨areaIndex (0, 1, 2), true, ((mkRat (230797) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [195, 199, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (26041) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [194, 0, 17, 10, 35], ⟨areaIndex (1, 3, 8), true, ((mkRat (66187) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [194, 3, 19, 10, 39], ⟨areaIndex (0, 4, 8), true, ((mkRat (13027) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [27, 193, 29, 204, 200], ⟨areaIndex (4, 8, 9), true, ((mkRat (23859) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [191, 16, 28, 203, 9, 15, 38], ⟨areaIndex (0, 5, 6), true, ((mkRat (12581) 100000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [205, 189, 10, 15, 3, 22, 32], ⟨areaIndex (2, 5, 8), true, ((mkRat (125159) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [11, 27, 193, 196, 12, 194, 35], ⟨areaIndex (5, 8, 9), true, ((mkRat (116129) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [209, 9, 11, 23, 190, 28, 202], ⟨areaIndex (0, 2, 5), true, ((mkRat (202399) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [209, 211, 11], ⟨areaIndex (0, 2, 8), true, ((mkRat (545717) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [28, 9, 208], ⟨areaIndex (0, 3, 5), true, ((mkRat (31181) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [37, 213, 11], ⟨areaIndex (3, 5, 8), false, ((mkRat (110089) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [11, 12, 210], ⟨areaIndex (0, 8, 9), true, ((mkRat (302129) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 29, 207], ⟨areaIndex (3, 4, 8), true, ((mkRat (61059) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 163, 213, 198, 204, 201, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (173797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [97, 21, 208, 198, 7, 17, 197], ⟨areaIndex (3, 4, 5), true, ((mkRat (64489) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [68, 28, 208, 9, 7, 218], ⟨areaIndex (3, 4, 6), true, ((mkRat (101387) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [37, 64, 11, 213, 0, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (41747) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [37, 64, 11, 213, 7, 206], ⟨areaIndex (0, 4, 5), true, ((mkRat (18761) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 29, 215, 50, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (280063) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 29, 215, 50, 1, 17, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (10807) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [40, 28, 24, 23, 41, 214], ⟨areaIndex (3, 6, 8), false, ((mkRat (203901) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [15, 211, 220], ⟨areaIndex (0, 1, 2), true, ((mkRat (462387) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [217, 221, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (83377) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [216, 0, 17, 10, 35], ⟨areaIndex (1, 3, 8), true, ((mkRat (331069) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [216, 3, 19, 10, 39], ⟨areaIndex (0, 4, 8), true, ((mkRat (26063) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [27, 215, 29, 226, 222], ⟨areaIndex (4, 8, 9), true, ((mkRat (5969) 50000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [213, 16, 28, 225, 9, 15, 38], ⟨areaIndex (0, 5, 6), true, ((mkRat (125963) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [227, 211, 10, 15, 3, 22, 32], ⟨areaIndex (2, 5, 8), true, ((mkRat (50121) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [11, 27, 215, 218, 12, 216, 35], ⟨areaIndex (5, 8, 9), true, ((mkRat (23237) 200000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [231, 9, 11, 23, 212, 28, 224], ⟨areaIndex (0, 2, 5), true, ((mkRat (202811) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [231, 233, 11], ⟨areaIndex (0, 2, 8), true, ((mkRat (34151) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [28, 9, 230], ⟨areaIndex (0, 3, 5), true, ((mkRat (311963) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [37, 235, 11], ⟨areaIndex (3, 5, 8), false, ((mkRat (137573) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [11, 12, 232], ⟨areaIndex (0, 8, 9), true, ((mkRat (60437) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 29, 229], ⟨areaIndex (3, 4, 8), true, ((mkRat (15269) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 163, 235, 220, 226, 223, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (34771) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [97, 21, 230, 220, 7, 17, 219], ⟨areaIndex (3, 4, 5), true, ((mkRat (51593) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [68, 28, 230, 9, 7, 240], ⟨areaIndex (3, 4, 6), true, ((mkRat (25347) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [37, 64, 11, 235, 0, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (41759) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [37, 64, 11, 235, 7, 228], ⟨areaIndex (0, 4, 5), true, ((mkRat (30029) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 29, 237, 50, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (56007) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 29, 237, 50, 1, 17, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (13509) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [40, 28, 24, 23, 41, 236], ⟨areaIndex (3, 6, 8), false, ((mkRat (407723) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [15, 233, 242], ⟨areaIndex (0, 1, 2), true, ((mkRat (462847) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [35, 241, 9], ⟨areaIndex (0, 4, 6), false, ((mkRat (69383) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [239, 243, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (417) 1000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [238, 0, 17, 10, 35], ⟨areaIndex (1, 3, 8), true, ((mkRat (41391) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [238, 3, 19, 10, 39], ⟨areaIndex (0, 4, 8), true, ((mkRat (26067) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [27, 237, 29, 249, 244], ⟨areaIndex (4, 8, 9), true, ((mkRat (119421) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [235, 16, 28, 247, 9, 15, 38], ⟨areaIndex (0, 5, 6), true, ((mkRat (31513) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [250, 233, 10, 15, 3, 22, 32], ⟨areaIndex (2, 5, 8), true, ((mkRat (15673) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [11, 27, 237, 240, 12, 238, 35], ⟨areaIndex (5, 8, 9), true, ((mkRat (11621) 100000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [254, 9, 11, 23, 234, 28, 246], ⟨areaIndex (0, 2, 5), true, ((mkRat (203047) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [254, 256, 11], ⟨areaIndex (0, 2, 8), true, ((mkRat (109363) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [28, 9, 253], ⟨areaIndex (0, 3, 5), true, ((mkRat (78013) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [37, 258, 11], ⟨areaIndex (3, 5, 8), false, ((mkRat (550203) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [11, 12, 255], ⟨areaIndex (0, 8, 9), true, ((mkRat (30221) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 29, 252], ⟨areaIndex (3, 4, 8), true, ((mkRat (305421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 163, 258, 242, 249, 245, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (43471) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [97, 21, 253, 242, 7, 17, 241], ⟨areaIndex (3, 4, 5), true, ((mkRat (25797) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [37, 64, 11, 258, 0, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (33413) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [37, 64, 11, 258, 7, 251], ⟨areaIndex (0, 4, 5), true, ((mkRat (6007) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 29, 260, 50, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (112009) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [40, 28, 24, 23, 41, 259], ⟨areaIndex (3, 6, 8), false, ((mkRat (101919) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [15, 256, 264], ⟨areaIndex (0, 1, 2), true, ((mkRat (57889) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [262, 265, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (417059) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [261, 0, 17, 10, 35], ⟨areaIndex (1, 3, 8), true, ((mkRat (331157) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [27, 260, 29, 269, 266], ⟨areaIndex (4, 8, 9), true, ((mkRat (1493) 12500))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [258, 16, 28, 268, 9, 15, 38], ⟨areaIndex (0, 5, 6), true, ((mkRat (15763) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [270, 256, 10, 15, 3, 22, 32], ⟨areaIndex (2, 5, 8), true, ((mkRat (12543) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [11, 27, 260, 263, 12, 261, 35], ⟨areaIndex (5, 8, 9), true, ((mkRat (58111) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [273, 9, 11, 23, 257, 28, 267], ⟨areaIndex (0, 2, 5), true, ((mkRat (101591) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 8), [270, 272, 10, 21, 3, 28, 32], ⟨areaIndex (5, 6, 8), true, ((mkRat (160791) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [273, 275, 11], ⟨areaIndex (0, 2, 8), true, ((mkRat (273521) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [28, 9, 272], ⟨areaIndex (0, 3, 5), true, ((mkRat (39013) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [11, 272, 276], ⟨areaIndex (0, 6, 8), true, ((mkRat (75979) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [11, 12, 274], ⟨areaIndex (0, 8, 9), true, ((mkRat (151111) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 29, 271], ⟨areaIndex (3, 4, 8), true, ((mkRat (1909) 6250))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 277 (0, 2, 8) true, [((mkRat (-273521) 500000), []), (1, [1, 11])]⟩,
    ⟨.endpoint 10 (0, 3, 8) true, [((mkRat (-823) 1000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 25 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 281 (3, 4, 8) false, [((mkRat (-8159) 6250), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 30 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 19 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 15 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 271 (4, 8, 9) false, [((mkRat (-1493) 12500), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 29 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 28 (3, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    ⟨.endpoint 278 (0, 3, 5) true, [((mkRat (-39013) 125000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 9 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 11 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 248 (0, 4, 6) false, [((mkRat (69383) 100000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 279 (0, 6, 8) true, [((mkRat (-75979) 200000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 280 (0, 8, 9) false, [((mkRat (-151111) 500000), []), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (0, 2, 3, 8) [5, 6, 9] false), [((mkRat (-93) 91), []), (1, [1, 2]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6, 9] false), [((mkRat (-93) 125), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 10]), (-1, [4, 11]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.relation (.quad (2, 3, 9, 5) [6] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 12]), (-1, [4, 13]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩],
    [⟨0, 2, true, ((mkRat (3187) 31250))⟩,
    ⟨1, 1, true, ((mkRat (273521) 500000))⟩,
    ⟨2, 11, true, ((mkRat (867759) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (3187) 31250))⟩,
    ⟨4, 9, true, ((mkRat (103167) 250000))⟩,
    ⟨5, 10, true, ((mkRat (442111) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (876737) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (911803) 1000000))⟩,
    ⟨8, 5, false, ((mkRat (573459) 1000000))⟩,
    ⟨9, 13, false, ((mkRat (841693) 1000000))⟩,
    ⟨10, 12, false, ((mkRat (173271) 200000))⟩,
    ⟨11, 7, false, ((mkRat (102839) 250000))⟩,
    ⟨12, 5, true, ((mkRat (336211) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (136347) 1000000))⟩,
    ⟨14, 4, true, ((mkRat (120821) 500000))⟩,
    ⟨15, 6, false, ((mkRat (856919) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (17607) 40000))⟩,
    ⟨17, 12, true, ((mkRat (116931) 250000))⟩,
    ⟨18, 1, false, ((mkRat (911803) 1000000))⟩,
    ⟨19, 2, false, ((mkRat (396443) 1000000))⟩,
    ⟨19, 3, false, ((mkRat (396443) 1000000))⟩,
    ⟨20, 10, false, ((mkRat (171273) 200000))⟩,
    ⟨21, 4, false, ((mkRat (401839) 1000000))⟩,
    ⟨22, 13, true, ((mkRat (7871) 20000))⟩,
    ⟨23, 8, true, ((mkRat (62169) 100000))⟩,
    ⟨0, 2, true, ((mkRat (20399) 200000))⟩,
    ⟨2, 11, true, ((mkRat (868093) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (20399) 200000))⟩,
    ⟨4, 9, true, ((mkRat (412683) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (221063) 500000))⟩,
    ⟨6, 9, false, ((mkRat (876719) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (911493) 1000000))⟩,
    ⟨8, 5, false, ((mkRat (283969) 500000))⟩,
    ⟨9, 13, false, ((mkRat (84167) 100000))⟩,
    ⟨10, 12, false, ((mkRat (212451) 250000))⟩,
    ⟨11, 7, false, ((mkRat (401471) 1000000))⟩,
    ⟨12, 5, true, ((mkRat (1347) 4000))⟩,
    ⟨13, 7, true, ((mkRat (27579) 200000))⟩,
    ⟨14, 4, true, ((mkRat (48377) 200000))⟩,
    ⟨15, 6, false, ((mkRat (852991) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (440861) 1000000))⟩,
    ⟨17, 12, true, ((mkRat (23811) 50000))⟩,
    ⟨18, 1, false, ((mkRat (911493) 1000000))⟩,
    ⟨20, 10, false, ((mkRat (171211) 200000))⟩,
    ⟨21, 4, false, ((mkRat (399983) 1000000))⟩,
    ⟨22, 13, true, ((mkRat (203089) 500000))⟩,
    ⟨23, 8, true, ((mkRat (621753) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (10203) 100000))⟩,
    ⟨2, 11, true, ((mkRat (86811) 100000))⟩,
    ⟨3, 3, true, ((mkRat (10203) 100000))⟩,
    ⟨4, 9, true, ((mkRat (41273) 100000))⟩,
    ⟨5, 10, true, ((mkRat (221087) 500000))⟩,
    ⟨6, 9, false, ((mkRat (438331) 500000))⟩,
    ⟨7, 0, false, ((mkRat (911419) 1000000))⟩,
    ⟨8, 5, false, ((mkRat (141881) 250000))⟩,
    ⟨9, 13, false, ((mkRat (841597) 1000000))⟩,
    ⟨10, 12, false, ((mkRat (847679) 1000000))⟩,
    ⟨11, 7, false, ((mkRat (400873) 1000000))⟩,
    ⟨12, 5, true, ((mkRat (336783) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (137981) 1000000))⟩,
    ⟨14, 4, true, ((mkRat (60479) 250000))⟩,
    ⟨15, 6, false, ((mkRat (426377) 500000))⟩,
    ⟨16, 6, true, ((mkRat (220453) 500000))⟩,
    ⟨17, 12, true, ((mkRat (481823) 1000000))⟩,
    ⟨18, 1, false, ((mkRat (911419) 1000000))⟩,
    ⟨19, 2, false, ((mkRat (99103) 250000))⟩,
    ⟨19, 3, false, ((mkRat (99103) 250000))⟩,
    ⟨20, 10, false, ((mkRat (855977) 1000000))⟩,
    ⟨21, 4, false, ((mkRat (6247) 15625))⟩,
    ⟨22, 13, true, ((mkRat (407679) 1000000))⟩,
    ⟨23, 8, true, ((mkRat (155457) 250000))⟩],
    [((mkRat (347) 500), (mkRat (911419) 1000000)), ((mkRat (273521) 500000), (mkRat (911419) 1000000)), ((mkRat (10203) 100000), (mkRat (99103) 250000)), ((mkRat (10203) 100000), (mkRat (99103) 250000)), ((mkRat (60479) 250000), (mkRat (6247) 15625)), ((mkRat (336783) 1000000), (mkRat (141881) 250000)), ((mkRat (220453) 500000), (mkRat (426377) 500000)), ((mkRat (137981) 1000000), (mkRat (400873) 1000000)), ((mkRat (155457) 250000), 1), ((mkRat (41273) 100000), (mkRat (438331) 500000)), ((mkRat (221087) 500000), (mkRat (855977) 1000000)), ((mkRat (86811) 100000), 1), ((mkRat (481823) 1000000), (mkRat (847679) 1000000)), ((mkRat (407679) 1000000), (mkRat (841597) 1000000))]⟩⟩

def bittt_node_rmpppmmpmpStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-17912218063) 250000000000)),
    .box (0, 4, 6) false ((mkRat (-70498783081) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-37050962509) 250000000000)),
    .box (0, 6, 8) true ((mkRat (-39616839739) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (19975570223) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (2112979877) 62500000000)),
    .box (1, 5, 8) true ((mkRat (-6127774599) 62500000000)),
    .box (1, 5, 9) true ((mkRat (2676719031) 50000000000)),
    .box (1, 6, 8) true ((mkRat (-94409122009) 500000000000)),
    .box (1, 8, 9) false ((mkRat (42449434739) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-23403682673) 500000000000)),
    .box (2, 5, 8) false ((mkRat (-17075050227) 250000000000)),
    .box (2, 5, 9) false ((mkRat (7046595887) 200000000000)),
    .box (3, 4, 5) true ((mkRat (-6047738153) 50000000000)),
    .box (3, 5, 8) false ((mkRat (-11728665219) 62500000000)),
    .box (3, 5, 9) false ((mkRat (2047598489) 25000000000)),
    .box (3, 6, 8) false ((mkRat (26950089819) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-12481018447) 250000000000)),
    .box (4, 5, 9) true ((mkRat (1212880527) 100000000000)),
    .box (5, 6, 7) true ((mkRat (17672517737) 500000000000)),
    .box (5, 6, 8) true ((mkRat (1849848541) 250000000000)),
    .box (5, 6, 9) true ((mkRat (11746654321) 200000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(5, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 4, 5), [], 6, ((4, 5, 6), true)⟩ false ((mkRat (65986588351) 250000000000)),
    .plucker ⟨0, 1, 5, 8, 9⟩ ((0, 8, 9), false),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 1, 8, 9⟩ ((5, 8, 9), false)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (20986213) 125000000))),
    (.floor (0, 1, 8) false, ((mkRat (76717189) 250000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 5) true, ((mkRat (92117222943) 500000000000))),
    (.floor (0, 3, 4) true, ((mkRat (52678595391) 62500000000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [5, 6, 9], ((mkRat (823) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [5], ((mkRat (279) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (14112716421) 100000000000))),
    (.cost (1, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (830684593561) 1000000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (911419) 1000000))),
    (.cap (0, 1, 5) false .box, ((mkRat (5693634493) 15625000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (911419) 1000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (911419) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (9895898791) 10000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (13571032763) 25000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (47744249339) 50000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (36544603051) 100000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (314844270353) 500000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (81271270469) 100000000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (11813129497) 31250000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (30908058351) 62500000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (67702178759) 100000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [14, 5, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (111281) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [38, 29, 12], ⟨areaIndex (0, 3, 9), false, ((mkRat (116577) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [13, 2, 14, 0, 31], ⟨areaIndex (1, 3, 5), true, ((mkRat (67043) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [16, 7, 47, 6, 32], ⟨areaIndex (3, 4, 5), true, ((mkRat (209) 1250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [25, 0, 16, 9, 36], ⟨areaIndex (1, 3, 8), true, ((mkRat (39129) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [27, 0, 47, 8, 37], ⟨areaIndex (1, 3, 6), true, ((mkRat (35467) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [48, 8, 27, 6, 37], ⟨areaIndex (3, 4, 6), true, ((mkRat (173043) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [26, 9, 29, 6, 44], ⟨areaIndex (0, 3, 9), true, ((mkRat (7151) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [25, 3, 18, 9, 41], ⟨areaIndex (0, 4, 8), true, ((mkRat (199523) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [25, 12, 29, 53, 38], ⟨areaIndex (4, 8, 9), true, ((mkRat (100951) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [13, 10, 21, 3, 14, 9, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (12899) 62500))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [7, 15, 27, 45, 8, 14, 40], ⟨areaIndex (0, 5, 6), true, ((mkRat (60341) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 8 9), [10, 17, 12, 55, 11, 49, 32], ⟨areaIndex (5, 8, 9), true, ((mkRat (3269) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [55, 32, 2], ⟨areaIndex (0, 3, 5), false, ((mkRat (268573) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [50, 8, 32], ⟨areaIndex (0, 1, 6), false, ((mkRat (676551) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [26, 6, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (88243) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [27, 8, 56], ⟨areaIndex (0, 3, 5), true, ((mkRat (153341) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [38, 61, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (555203) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [10, 11, 57], ⟨areaIndex (0, 8, 9), true, ((mkRat (18163) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 29, 54], ⟨areaIndex (3, 4, 8), true, ((mkRat (286951) 1000000))⟩⟩,
    ⟨.relation (.quad (0, 2, 3, 8) [5, 6, 9] true), [35], ⟨areaIndex (2, 3, 8), true, ((mkRat (110559) 1000000))⟩⟩,
    ⟨.relation (.quad (0, 2, 3, 8) [5, 6, 9] true), [43], ⟨areaIndex (0, 2, 8), true, ((mkRat (527449) 1000000))⟩⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6, 9] false), [43], ⟨areaIndex (2, 5, 8), true, ((mkRat (249471) 1000000))⟩⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6, 9] true), [42], ⟨areaIndex (3, 5, 8), true, ((mkRat (365979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 55, 61, 2, 60, 19, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (37967) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [59, 20, 56, 2, 6, 16, 51], ⟨areaIndex (3, 4, 5), true, ((mkRat (61377) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [58, 27, 56, 8, 0, 55], ⟨areaIndex (1, 3, 6), true, ((mkRat (15589) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 3, true⟩, [38, 68, 10, 61, 38], ⟨areaIndex (0, 3, 5), false, ((mkRat (247953) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [38, 68, 10, 61, 6, 53], ⟨areaIndex (0, 4, 5), true, ((mkRat (14617) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 2, 8, true⟩, [38, 68, 10, 61, 35, 65], ⟨areaIndex (2, 5, 8), false, ((mkRat (519163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [38, 29, 63, 52, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (571277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [38, 29, 63, 52, 1, 16, 18], ⟨areaIndex (1, 4, 9), true, ((mkRat (53823) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [38, 29, 63, 52, 53, 64], ⟨areaIndex (4, 8, 9), true, ((mkRat (53381) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 5, true⟩, [42, 27, 23, 22, 5, 61], ⟨areaIndex (0, 5, 6), true, ((mkRat (60387) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [42, 27, 23, 22, 43, 62], ⟨areaIndex (3, 6, 8), false, ((mkRat (201843) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [27, 8, 78], ⟨areaIndex (0, 3, 5), true, ((mkRat (153387) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [69, 73, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (195519) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [22, 15, 71], ⟨areaIndex (1, 2, 3), true, ((mkRat (34189) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [26, 29, 77], ⟨areaIndex (3, 4, 8), true, ((mkRat (146381) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [6, 10, 80, 53, 38], ⟨areaIndex (0, 4, 5), true, ((mkRat (146189) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [83, 0, 16, 9, 36], ⟨areaIndex (1, 3, 8), true, ((mkRat (322683) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [26, 0, 16, 52, 36], ⟨areaIndex (1, 3, 9), true, ((mkRat (19571) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [27, 0, 55, 8, 72], ⟨areaIndex (1, 3, 6), true, ((mkRat (84427) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [70, 8, 27, 6, 72], ⟨areaIndex (3, 4, 6), true, ((mkRat (204107) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [83, 3, 18, 9, 41], ⟨areaIndex (0, 4, 8), true, ((mkRat (204719) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [26, 63, 29, 81, 75], ⟨areaIndex (4, 8, 9), true, ((mkRat (110967) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [82, 10, 21, 3, 14, 9, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (212801) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [80, 15, 27, 45, 8, 14, 40], ⟨areaIndex (0, 5, 6), true, ((mkRat (7799) 62500))⟩⟩,
    ⟨.relation (.six 1 3 0 5 8 9), [10, 86, 63, 91, 11, 85, 32], ⟨areaIndex (5, 8, 9), true, ((mkRat (110763) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [67, 8, 10, 22, 66, 27, 79], ⟨areaIndex (0, 2, 5), true, ((mkRat (200409) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [14, 94, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (230649) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [87, 8, 32], ⟨areaIndex (0, 1, 6), false, ((mkRat (129913) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [67, 94, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (3393) 6250))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [27, 8, 92], ⟨areaIndex (0, 3, 5), true, ((mkRat (4856) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [38, 98, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (551101) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [69, 84, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (391057) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [10, 11, 93], ⟨areaIndex (0, 8, 9), true, ((mkRat (296763) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 29, 90], ⟨areaIndex (3, 4, 8), true, ((mkRat (296967) 1000000))⟩⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6, 9] false), [74], ⟨areaIndex (2, 3, 8), true, ((mkRat (224837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 91, 98, 2, 100, 76, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (33517) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [96, 20, 92, 2, 6, 16, 88], ⟨areaIndex (3, 4, 5), true, ((mkRat (257873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [72, 27, 92, 8, 32, 33], ⟨areaIndex (0, 1, 6), false, ((mkRat (637909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 4, false⟩, [72, 27, 92, 8, 36, 39], ⟨areaIndex (0, 4, 6), false, ((mkRat (343479) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [72, 27, 92, 8, 0, 91], ⟨areaIndex (1, 3, 6), true, ((mkRat (170057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [72, 27, 92, 8, 6, 105], ⟨areaIndex (3, 4, 6), true, ((mkRat (103213) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [38, 68, 10, 98, 6, 89], ⟨areaIndex (0, 4, 5), true, ((mkRat (74359) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 2, 8, true⟩, [38, 68, 10, 98, 35, 103], ⟨areaIndex (2, 5, 8), false, ((mkRat (252059) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [38, 29, 101, 52, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (282561) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [38, 29, 101, 52, 1, 16, 18], ⟨areaIndex (1, 4, 9), true, ((mkRat (107957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [38, 29, 101, 52, 89, 102], ⟨areaIndex (4, 8, 9), true, ((mkRat (11223) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 5, true⟩, [42, 27, 23, 22, 94, 98], ⟨areaIndex (0, 5, 6), true, ((mkRat (125763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [42, 27, 23, 22, 43, 99], ⟨areaIndex (3, 6, 8), false, ((mkRat (401603) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [27, 8, 115], ⟨areaIndex (0, 3, 5), true, ((mkRat (311763) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [104, 110, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (409303) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [22, 15, 108], ⟨areaIndex (1, 2, 3), true, ((mkRat (356057) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [26, 29, 114], ⟨areaIndex (3, 4, 8), true, ((mkRat (29823) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [6, 10, 117, 89, 38], ⟨areaIndex (0, 4, 5), true, ((mkRat (2327) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [120, 0, 16, 9, 36], ⟨areaIndex (1, 3, 8), true, ((mkRat (163259) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [120, 3, 18, 9, 41], ⟨areaIndex (0, 4, 8), true, ((mkRat (3231) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [26, 101, 29, 118, 112], ⟨areaIndex (4, 8, 9), true, ((mkRat (58097) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [119, 10, 21, 3, 14, 9, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (107123) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [117, 15, 27, 95, 8, 14, 40], ⟨areaIndex (0, 5, 6), true, ((mkRat (12791) 100000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [122, 94, 9, 14, 3, 21, 32], ⟨areaIndex (2, 5, 8), true, ((mkRat (15607) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [10, 26, 101, 105, 11, 120, 36], ⟨areaIndex (5, 8, 9), true, ((mkRat (114099) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [127, 8, 10, 22, 97, 27, 116], ⟨areaIndex (0, 2, 5), true, ((mkRat (102539) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [127, 129, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (54779) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [27, 8, 126], ⟨areaIndex (0, 3, 5), true, ((mkRat (31391) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [38, 131, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (21919) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [104, 121, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (409513) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [10, 11, 128], ⟨areaIndex (0, 8, 9), true, ((mkRat (300099) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 29, 124], ⟨areaIndex (3, 4, 8), true, ((mkRat (151097) 500000))⟩⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6, 9] false), [111], ⟨areaIndex (2, 3, 8), true, ((mkRat (119941) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 125, 131, 2, 133, 113, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (172553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [106, 20, 126, 2, 6, 16, 109], ⟨areaIndex (3, 4, 5), true, ((mkRat (260617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [72, 27, 126, 8, 0, 125], ⟨areaIndex (1, 3, 6), true, ((mkRat (21291) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [72, 27, 126, 8, 6, 138], ⟨areaIndex (3, 4, 6), true, ((mkRat (10347) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [38, 68, 10, 131, 0, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (168471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [38, 68, 10, 131, 6, 123], ⟨areaIndex (0, 4, 5), true, ((mkRat (150067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 2, 8, true⟩, [38, 68, 10, 131, 35, 136], ⟨areaIndex (2, 5, 8), false, ((mkRat (499669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [38, 29, 134, 52, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (280893) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [38, 29, 134, 52, 1, 16, 18], ⟨areaIndex (1, 4, 9), true, ((mkRat (173) 1600))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [42, 27, 23, 22, 43, 132], ⟨areaIndex (3, 6, 8), false, ((mkRat (80003) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 129, 141], ⟨areaIndex (0, 1, 2), true, ((mkRat (466549) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [125, 131, 141], ⟨areaIndex (0, 1, 3), true, ((mkRat (696627) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [137, 142, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (20781) 50000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [22, 15, 139], ⟨areaIndex (1, 2, 3), true, ((mkRat (44541) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [131, 3, 148, 10, 38], ⟨areaIndex (0, 1, 5), true, ((mkRat (168727) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [135, 148, 16, 9, 36], ⟨areaIndex (1, 3, 8), true, ((mkRat (3301) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [135, 3, 18, 9, 41], ⟨areaIndex (0, 4, 8), true, ((mkRat (208281) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [26, 134, 29, 149, 144], ⟨areaIndex (4, 8, 9), true, ((mkRat (59241) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [150, 10, 21, 3, 14, 9, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (107137) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [131, 15, 27, 147, 8, 14, 40], ⟨areaIndex (0, 5, 6), true, ((mkRat (64501) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [152, 129, 9, 14, 3, 21, 32], ⟨areaIndex (2, 5, 8), true, ((mkRat (25219) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [10, 26, 134, 138, 11, 135, 36], ⟨areaIndex (5, 8, 9), true, ((mkRat (116173) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [157, 8, 10, 22, 130, 27, 146], ⟨areaIndex (0, 2, 5), true, ((mkRat (20761) 100000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [16, 156, 6, 20, 1, 27, 32], ⟨areaIndex (4, 5, 6), true, ((mkRat (28867) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [155, 131, 151], ⟨areaIndex (0, 1, 3), true, ((mkRat (696911) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [157, 159, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (691) 1250))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [27, 8, 156], ⟨areaIndex (0, 3, 5), true, ((mkRat (157501) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [38, 163, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (546883) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [10, 11, 158], ⟨areaIndex (0, 8, 9), true, ((mkRat (302173) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 29, 154], ⟨areaIndex (3, 4, 8), true, ((mkRat (152241) 500000))⟩⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6, 9] false), [143], ⟨areaIndex (2, 3, 8), true, ((mkRat (244331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 155, 163, 151, 149, 145, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (6963) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [106, 20, 156, 151, 6, 16, 140], ⟨areaIndex (3, 4, 5), true, ((mkRat (260839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [72, 27, 156, 8, 161, 155], ⟨areaIndex (1, 3, 6), true, ((mkRat (170879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [72, 27, 156, 8, 6, 169], ⟨areaIndex (3, 4, 6), true, ((mkRat (103491) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [38, 68, 10, 163, 161, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (84553) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [38, 68, 10, 163, 6, 153], ⟨areaIndex (0, 4, 5), true, ((mkRat (150797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 2, 8, true⟩, [38, 68, 10, 163, 35, 167], ⟨areaIndex (2, 5, 8), false, ((mkRat (498193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [38, 29, 165, 52, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (17491) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [38, 29, 165, 52, 1, 16, 18], ⟨areaIndex (1, 4, 9), true, ((mkRat (108229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [107, 160, 156, 173, 52, 26, 28], ⟨areaIndex (3, 5, 9), true, ((mkRat (115831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [42, 27, 23, 22, 43, 164], ⟨areaIndex (3, 6, 8), false, ((mkRat (19973) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 2, 3, false⟩, [164, 158, 29, 177, 21, 167], ⟨areaIndex (2, 3, 9), true, ((mkRat (19839) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 159, 172], ⟨areaIndex (0, 1, 2), true, ((mkRat (117429) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [155, 163, 172], ⟨areaIndex (0, 1, 3), true, ((mkRat (349191) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [168, 173, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (26117) 62500))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [22, 15, 170], ⟨areaIndex (1, 2, 3), true, ((mkRat (356879) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [163, 3, 181, 10, 38], ⟨areaIndex (0, 1, 5), true, ((mkRat (169249) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [166, 181, 16, 9, 36], ⟨areaIndex (1, 3, 8), true, ((mkRat (332251) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [166, 3, 18, 9, 41], ⟨areaIndex (0, 4, 8), true, ((mkRat (41829) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [26, 165, 29, 182, 175], ⟨areaIndex (4, 8, 9), true, ((mkRat (2991) 25000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [183, 10, 21, 3, 14, 9, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (21433) 100000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [163, 15, 27, 180, 8, 14, 40], ⟨areaIndex (0, 5, 6), true, ((mkRat (129631) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [16, 159, 6, 14, 1, 21, 32], ⟨areaIndex (2, 4, 5), true, ((mkRat (146619) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [185, 159, 9, 14, 3, 21, 32], ⟨areaIndex (2, 5, 8), true, ((mkRat (253597) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [10, 26, 165, 169, 11, 166, 36], ⟨areaIndex (5, 8, 9), true, ((mkRat (58501) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [191, 8, 10, 22, 162, 27, 178], ⟨areaIndex (0, 2, 5), true, ((mkRat (13087) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [188, 163, 184], ⟨areaIndex (0, 1, 3), true, ((mkRat (698581) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [191, 193, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (555989) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [27, 8, 189], ⟨areaIndex (0, 3, 5), true, ((mkRat (315631) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [38, 196, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (273127) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [10, 11, 192], ⟨areaIndex (0, 8, 9), true, ((mkRat (151501) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 29, 187], ⟨areaIndex (3, 4, 8), true, ((mkRat (7641) 25000))⟩⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6, 9] false), [174], ⟨areaIndex (2, 3, 8), true, ((mkRat (245807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 188, 196, 184, 182, 176, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (174671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [106, 20, 189, 184, 6, 16, 171], ⟨areaIndex (3, 4, 5), true, ((mkRat (32613) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [34, 190, 173, 193, 52, 179, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (28969) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [72, 27, 189, 8, 194, 188], ⟨areaIndex (1, 3, 6), true, ((mkRat (171203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [72, 27, 189, 8, 6, 202], ⟨areaIndex (3, 4, 6), true, ((mkRat (103497) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [38, 68, 10, 196, 194, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (169471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [38, 68, 10, 196, 6, 186], ⟨areaIndex (0, 4, 5), true, ((mkRat (7561) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 2, 8, true⟩, [38, 68, 10, 196, 35, 200], ⟨areaIndex (2, 5, 8), false, ((mkRat (497449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [38, 29, 198, 52, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (558883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [38, 29, 198, 52, 1, 16, 18], ⟨areaIndex (1, 4, 9), true, ((mkRat (108271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [42, 27, 23, 22, 43, 197], ⟨areaIndex (3, 6, 8), false, ((mkRat (399141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 2, 3, false⟩, [197, 192, 29, 203, 21, 200], ⟨areaIndex (2, 3, 9), true, ((mkRat (49821) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 193, 206], ⟨areaIndex (0, 1, 2), true, ((mkRat (471863) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [188, 196, 206], ⟨areaIndex (0, 1, 3), true, ((mkRat (87429) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [201, 207, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (418891) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [22, 15, 204], ⟨areaIndex (1, 2, 3), true, ((mkRat (357203) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [196, 3, 214, 10, 38], ⟨areaIndex (0, 1, 5), true, ((mkRat (169553) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [199, 214, 16, 9, 36], ⟨areaIndex (1, 3, 8), true, ((mkRat (20837) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [199, 3, 18, 9, 41], ⟨areaIndex (0, 4, 8), true, ((mkRat (104791) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [26, 198, 29, 215, 209], ⟨areaIndex (4, 8, 9), true, ((mkRat (961) 8000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [216, 10, 21, 3, 14, 9, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (214363) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [196, 15, 27, 213, 8, 14, 40], ⟨areaIndex (0, 5, 6), true, ((mkRat (130041) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [16, 193, 6, 14, 1, 21, 32], ⟨areaIndex (2, 4, 5), true, ((mkRat (29379) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [218, 193, 9, 14, 3, 21, 32], ⟨areaIndex (2, 5, 8), true, ((mkRat (254509) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [10, 26, 198, 202, 11, 199, 36], ⟨areaIndex (5, 8, 9), true, ((mkRat (117349) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [224, 8, 10, 22, 195, 27, 211], ⟨areaIndex (0, 2, 5), true, ((mkRat (42103) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [221, 196, 217], ⟨areaIndex (0, 1, 3), true, ((mkRat (699547) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [224, 226, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (69753) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [27, 8, 222], ⟨areaIndex (0, 3, 5), true, ((mkRat (316041) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [38, 229, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (136461) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [10, 11, 225], ⟨areaIndex (0, 8, 9), true, ((mkRat (303349) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 29, 220], ⟨areaIndex (3, 4, 8), true, ((mkRat (2449) 8000))⟩⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6, 9] false), [208], ⟨areaIndex (2, 3, 8), true, ((mkRat (246551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 221, 229, 217, 215, 210, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (174943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [106, 20, 222, 217, 6, 16, 205], ⟨areaIndex (3, 4, 5), true, ((mkRat (130469) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [34, 223, 207, 226, 52, 212, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (57997) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [72, 27, 222, 8, 227, 221], ⟨areaIndex (1, 3, 6), true, ((mkRat (17139) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [72, 27, 222, 8, 6, 235], ⟨areaIndex (3, 4, 6), true, ((mkRat (207) 1000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [38, 68, 10, 229, 227, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (5303) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [38, 68, 10, 229, 6, 219], ⟨areaIndex (0, 4, 5), true, ((mkRat (30291) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 2, 8, true⟩, [38, 68, 10, 229, 35, 233], ⟨areaIndex (2, 5, 8), false, ((mkRat (99397) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [38, 29, 231, 52, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (69817) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [38, 29, 231, 52, 1, 16, 18], ⟨areaIndex (1, 4, 9), true, ((mkRat (108289) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [42, 27, 23, 22, 43, 230], ⟨areaIndex (3, 6, 8), false, ((mkRat (99733) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 2, 3, false⟩, [230, 225, 29, 236, 21, 233], ⟨areaIndex (2, 3, 9), true, ((mkRat (12491) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 226, 239], ⟨areaIndex (0, 1, 2), true, ((mkRat (473211) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [221, 229, 239], ⟨areaIndex (0, 1, 3), true, ((mkRat (7001) 10000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [234, 240, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (209699) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [22, 15, 237], ⟨areaIndex (1, 2, 3), true, ((mkRat (35739) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [229, 3, 247, 10, 38], ⟨areaIndex (0, 1, 5), true, ((mkRat (679) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [232, 247, 16, 9, 36], ⟨areaIndex (1, 3, 8), true, ((mkRat (166971) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [232, 3, 18, 9, 41], ⟨areaIndex (0, 4, 8), true, ((mkRat (41953) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [26, 231, 29, 248, 242], ⟨areaIndex (4, 8, 9), true, ((mkRat (60171) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [249, 10, 21, 3, 14, 9, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (107191) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [229, 15, 27, 246, 8, 14, 40], ⟨areaIndex (0, 5, 6), true, ((mkRat (130301) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [16, 226, 6, 14, 1, 21, 32], ⟨areaIndex (2, 4, 5), true, ((mkRat (147069) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [251, 226, 9, 14, 3, 21, 32], ⟨areaIndex (2, 5, 8), true, ((mkRat (255047) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [10, 26, 231, 235, 11, 232, 36], ⟨areaIndex (5, 8, 9), true, ((mkRat (117497) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [257, 8, 10, 22, 228, 27, 244], ⟨areaIndex (0, 2, 5), true, ((mkRat (8449) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [254, 229, 250], ⟨areaIndex (0, 1, 3), true, ((mkRat (700173) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [257, 259, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (69909) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [27, 8, 255], ⟨areaIndex (0, 3, 5), true, ((mkRat (316301) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [38, 262, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (34099) 62500))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [10, 11, 258], ⟨areaIndex (0, 8, 9), true, ((mkRat (303497) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 29, 253], ⟨areaIndex (3, 4, 8), true, ((mkRat (153171) 500000))⟩⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6, 9] false), [241], ⟨areaIndex (2, 3, 8), true, ((mkRat (49403) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 254, 262, 250, 248, 243, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (4377) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [106, 20, 255, 250, 6, 16, 238], ⟨areaIndex (3, 4, 5), true, ((mkRat (1631) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [34, 256, 240, 259, 52, 245, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (116069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [72, 27, 255, 8, 260, 254], ⟨areaIndex (1, 3, 6), true, ((mkRat (171511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [72, 27, 255, 8, 6, 268], ⟨areaIndex (3, 4, 6), true, ((mkRat (41401) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [38, 68, 10, 262, 260, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (169841) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [38, 68, 10, 262, 6, 252], ⟨areaIndex (0, 4, 5), true, ((mkRat (37893) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [38, 29, 264, 52, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (139597) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [38, 29, 264, 52, 1, 16, 18], ⟨areaIndex (1, 4, 9), true, ((mkRat (13537) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [42, 27, 23, 22, 43, 263], ⟨areaIndex (3, 6, 8), false, ((mkRat (997) 2500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 3, false⟩, [263, 258, 29, 269, 262, 9], ⟨areaIndex (0, 3, 9), true, ((mkRat (229003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 2, 3, false⟩, [263, 258, 29, 269, 21, 266], ⟨areaIndex (2, 3, 9), true, ((mkRat (25027) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 259, 272], ⟨areaIndex (0, 1, 2), true, ((mkRat (237033) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [254, 262, 272], ⟨areaIndex (0, 1, 3), true, ((mkRat (175131) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [267, 273, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (104913) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [22, 15, 270], ⟨areaIndex (1, 2, 3), true, ((mkRat (357511) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [262, 3, 280, 10, 38], ⟨areaIndex (0, 1, 5), true, ((mkRat (1359) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [265, 280, 16, 9, 36], ⟨areaIndex (1, 3, 8), true, ((mkRat (167113) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [265, 3, 18, 9, 41], ⟨areaIndex (0, 4, 8), true, ((mkRat (209847) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [26, 264, 29, 281, 274], ⟨areaIndex (4, 8, 9), true, ((mkRat (120441) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [282, 10, 21, 3, 14, 9, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (42879) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [262, 15, 27, 279, 8, 14, 40], ⟨areaIndex (0, 5, 6), true, ((mkRat (65233) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [16, 259, 6, 14, 1, 21, 32], ⟨areaIndex (2, 4, 5), true, ((mkRat (147179) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [284, 259, 9, 14, 3, 21, 32], ⟨areaIndex (2, 5, 8), true, ((mkRat (255373) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [10, 26, 264, 268, 11, 265, 36], ⟨areaIndex (5, 8, 9), true, ((mkRat (117563) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [290, 8, 10, 22, 261, 27, 276], ⟨areaIndex (0, 2, 5), true, ((mkRat (105831) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [287, 262, 283], ⟨areaIndex (0, 1, 3), true, ((mkRat (700571) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [290, 292, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (112007) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [27, 8, 288], ⟨areaIndex (0, 3, 5), true, ((mkRat (158233) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [38, 295, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (545419) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [10, 11, 291], ⟨areaIndex (0, 8, 9), true, ((mkRat (303563) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 29, 286], ⟨areaIndex (3, 4, 8), true, ((mkRat (306441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 287, 295, 283, 281, 275, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (3503) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [106, 20, 288, 283, 6, 16, 271], ⟨areaIndex (3, 4, 5), true, ((mkRat (130487) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [34, 289, 273, 292, 277, 278, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (7259) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [72, 27, 288, 8, 293, 287], ⟨areaIndex (1, 3, 6), true, ((mkRat (42897) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [72, 27, 288, 8, 6, 300], ⟨areaIndex (3, 4, 6), true, ((mkRat (207007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [38, 68, 10, 295, 293, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (169933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [38, 68, 10, 295, 6, 285], ⟨areaIndex (0, 4, 5), true, ((mkRat (37909) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [38, 29, 297, 277, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (279161) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [38, 29, 297, 277, 1, 16, 18], ⟨areaIndex (1, 4, 9), true, ((mkRat (108299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [42, 27, 23, 22, 43, 296], ⟨areaIndex (3, 6, 8), false, ((mkRat (99679) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 3, false⟩, [296, 291, 29, 301, 295, 9], ⟨areaIndex (0, 3, 9), true, ((mkRat (114607) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 292, 304], ⟨areaIndex (0, 1, 2), true, ((mkRat (94919) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [287, 295, 304], ⟨areaIndex (0, 1, 3), true, ((mkRat (350397) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [299, 305, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (209893) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [22, 15, 302], ⟨areaIndex (1, 2, 3), true, ((mkRat (89397) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [295, 3, 311, 10, 38], ⟨areaIndex (0, 1, 5), true, ((mkRat (84977) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [298, 311, 16, 9, 36], ⟨areaIndex (1, 3, 8), true, ((mkRat (16719) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [298, 3, 18, 9, 41], ⟨areaIndex (0, 4, 8), true, ((mkRat (52471) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [26, 297, 29, 312, 306], ⟨areaIndex (4, 8, 9), true, ((mkRat (15061) 125000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [313, 10, 21, 3, 14, 9, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (214403) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [295, 15, 27, 310, 8, 14, 40], ⟨areaIndex (0, 5, 6), true, ((mkRat (16321) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [315, 292, 9, 14, 3, 21, 32], ⟨areaIndex (2, 5, 8), true, ((mkRat (255569) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [10, 26, 297, 300, 11, 298, 36], ⟨areaIndex (5, 8, 9), true, ((mkRat (58797) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [320, 8, 10, 22, 294, 27, 308], ⟨areaIndex (0, 2, 5), true, ((mkRat (21193) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [318, 295, 314], ⟨areaIndex (0, 1, 3), true, ((mkRat (700823) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [320, 322, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (560499) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [27, 8, 319], ⟨areaIndex (0, 3, 5), true, ((mkRat (39571) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [38, 325, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (545317) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [10, 11, 321], ⟨areaIndex (0, 8, 9), true, ((mkRat (151797) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 29, 317], ⟨areaIndex (3, 4, 8), true, ((mkRat (38311) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 318, 325, 314, 312, 307, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (175187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [106, 20, 319, 314, 6, 16, 303], ⟨areaIndex (3, 4, 5), true, ((mkRat (260983) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [72, 27, 319, 8, 323, 318], ⟨areaIndex (1, 3, 6), true, ((mkRat (171637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [38, 68, 10, 325, 323, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (16999) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [38, 68, 10, 325, 6, 316], ⟨areaIndex (0, 4, 5), true, ((mkRat (15167) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [38, 29, 327, 309, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (558291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [42, 27, 23, 22, 43, 326], ⟨areaIndex (3, 6, 8), false, ((mkRat (79733) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 322, 332], ⟨areaIndex (0, 1, 2), true, ((mkRat (11873) 25000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [318, 325, 332], ⟨areaIndex (0, 1, 3), true, ((mkRat (700961) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [329, 333, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (419857) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [22, 15, 331], ⟨areaIndex (1, 2, 3), true, ((mkRat (357637) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [325, 3, 337, 10, 38], ⟨areaIndex (0, 1, 5), true, ((mkRat (170003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [328, 337, 16, 9, 36], ⟨areaIndex (1, 3, 8), true, ((mkRat (66893) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [26, 327, 29, 338, 334], ⟨areaIndex (4, 8, 9), true, ((mkRat (1883) 15625))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [339, 10, 21, 3, 14, 9, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (26801) 125000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [325, 15, 27, 336, 8, 14, 40], ⟨areaIndex (0, 5, 6), true, ((mkRat (130631) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [341, 322, 9, 14, 3, 21, 32], ⟨areaIndex (2, 5, 8), true, ((mkRat (255687) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [10, 26, 327, 330, 11, 328, 36], ⟨areaIndex (5, 8, 9), true, ((mkRat (117609) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [345, 8, 10, 22, 324, 27, 335], ⟨areaIndex (0, 2, 5), true, ((mkRat (212093) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [343, 325, 340], ⟨areaIndex (0, 1, 3), true, ((mkRat (700979) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [345, 347, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (28039) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [27, 8, 344], ⟨areaIndex (0, 3, 5), true, ((mkRat (316631) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [10, 11, 346], ⟨areaIndex (0, 8, 9), true, ((mkRat (303609) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 29, 342], ⟨areaIndex (3, 4, 8), true, ((mkRat (19157) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 8, true⟩, [42, 27, 23, 22, 349, 9, 10], ⟨areaIndex (0, 6, 8), true, ((mkRat (96919) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 349 (0, 2, 8) true, [((mkRat (-28039) 50000), []), (1, [1, 11])]⟩,
    ⟨.endpoint 348 (0, 1, 3) false, [((mkRat (-700979) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 352 (3, 4, 8) false, [((mkRat (-81657) 62500), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 30 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 18 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 14 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 342 (4, 8, 9) false, [((mkRat (-1883) 15625), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 29 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 27 (3, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    ⟨.endpoint 350 (0, 3, 5) true, [((mkRat (-316631) 1000000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 10 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 107 (0, 4, 6) false, [((mkRat (343479) 500000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 353 (0, 6, 8) true, [((mkRat (-96919) 250000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 351 (0, 8, 9) false, [((mkRat (-303609) 1000000), []), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (0, 2, 3, 8) [5, 6, 9] false), [((mkRat (-93) 91), []), (1, [1, 2]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6, 9] false), [((mkRat (-93) 125), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 10]), (-1, [4, 11]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.relation (.quad (2, 3, 9, 5) [6] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 12]), (-1, [4, 13]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 9 (0, 3, 8) true, [((mkRat (-823) 1000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 24 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 8 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 1, true, ((mkRat (28039) 50000))⟩,
    ⟨1, 0, true, ((mkRat (700979) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (55421) 125000))⟩,
    ⟨3, 9, false, ((mkRat (17533) 20000))⟩,
    ⟨4, 0, false, ((mkRat (911401) 1000000))⟩,
    ⟨5, 5, false, ((mkRat (141863) 250000))⟩,
    ⟨6, 13, false, ((mkRat (840159) 1000000))⟩,
    ⟨7, 12, false, ((mkRat (847411) 1000000))⟩,
    ⟨8, 7, false, ((mkRat (40079) 100000))⟩,
    ⟨9, 5, true, ((mkRat (341313) 1000000))⟩,
    ⟨10, 4, true, ((mkRat (244327) 1000000))⟩,
    ⟨11, 6, false, ((mkRat (211459) 250000))⟩,
    ⟨12, 6, true, ((mkRat (112213) 250000))⟩,
    ⟨13, 12, true, ((mkRat (12109) 25000))⟩,
    ⟨14, 1, false, ((mkRat (911401) 1000000))⟩,
    ⟨15, 10, false, ((mkRat (855959) 1000000))⟩,
    ⟨16, 4, false, ((mkRat (393383) 1000000))⟩,
    ⟨17, 13, true, ((mkRat (83527) 200000))⟩,
    ⟨18, 2, true, ((mkRat (2551) 25000))⟩,
    ⟨19, 11, true, ((mkRat (868241) 1000000))⟩,
    ⟨20, 3, true, ((mkRat (2551) 25000))⟩,
    ⟨21, 9, true, ((mkRat (51593) 125000))⟩,
    ⟨2, 10, true, ((mkRat (221691) 500000))⟩,
    ⟨4, 0, false, ((mkRat (182257) 200000))⟩,
    ⟨5, 5, false, ((mkRat (564949) 1000000))⟩,
    ⟨7, 12, false, ((mkRat (52863) 62500))⟩,
    ⟨8, 7, false, ((mkRat (79253) 200000))⟩,
    ⟨9, 5, true, ((mkRat (170781) 500000))⟩,
    ⟨22, 7, true, ((mkRat (347) 2500))⟩,
    ⟨10, 4, true, ((mkRat (122221) 500000))⟩,
    ⟨11, 6, false, ((mkRat (844043) 1000000))⟩,
    ⟨12, 6, true, ((mkRat (449217) 1000000))⟩,
    ⟨13, 12, true, ((mkRat (24439) 50000))⟩,
    ⟨14, 1, false, ((mkRat (182257) 200000))⟩,
    ⟨15, 10, false, ((mkRat (855843) 1000000))⟩,
    ⟨16, 4, false, ((mkRat (98147) 250000))⟩,
    ⟨17, 13, true, ((mkRat (209817) 500000))⟩,
    ⟨23, 8, true, ((mkRat (77733) 125000))⟩,
    ⟨18, 2, true, ((mkRat (102053) 1000000))⟩,
    ⟨20, 3, true, ((mkRat (102053) 1000000))⟩,
    ⟨21, 9, true, ((mkRat (412761) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (2217) 5000))⟩,
    ⟨3, 9, false, ((mkRat (54789) 62500))⟩,
    ⟨4, 0, false, ((mkRat (455631) 500000))⟩,
    ⟨5, 5, false, ((mkRat (564773) 1000000))⟩,
    ⟨6, 13, false, ((mkRat (420063) 500000))⟩,
    ⟨7, 12, false, ((mkRat (422723) 500000))⟩,
    ⟨8, 7, false, ((mkRat (49507) 125000))⟩,
    ⟨9, 5, true, ((mkRat (341577) 1000000))⟩,
    ⟨22, 7, true, ((mkRat (138843) 1000000))⟩,
    ⟨10, 4, true, ((mkRat (48891) 200000))⟩,
    ⟨11, 6, false, ((mkRat (21099) 25000))⟩,
    ⟨12, 6, true, ((mkRat (224619) 500000))⟩,
    ⟨13, 12, true, ((mkRat (244837) 500000))⟩,
    ⟨14, 1, false, ((mkRat (455631) 500000))⟩,
    ⟨24, 2, false, ((mkRat (396397) 1000000))⟩,
    ⟨24, 3, false, ((mkRat (396397) 1000000))⟩,
    ⟨15, 10, false, ((mkRat (427909) 500000))⟩,
    ⟨16, 4, false, ((mkRat (9813) 25000))⟩,
    ⟨17, 13, true, ((mkRat (209967) 500000))⟩,
    ⟨23, 8, true, ((mkRat (155473) 250000))⟩],
    [((mkRat (700979) 1000000), (mkRat (455631) 500000)), ((mkRat (28039) 50000), (mkRat (455631) 500000)), ((mkRat (102053) 1000000), (mkRat (396397) 1000000)), ((mkRat (102053) 1000000), (mkRat (396397) 1000000)), ((mkRat (48891) 200000), (mkRat (9813) 25000)), ((mkRat (341577) 1000000), (mkRat (564773) 1000000)), ((mkRat (224619) 500000), (mkRat (21099) 25000)), ((mkRat (138843) 1000000), (mkRat (49507) 125000)), ((mkRat (155473) 250000), 1), ((mkRat (412761) 1000000), (mkRat (54789) 62500)), ((mkRat (2217) 5000), (mkRat (427909) 500000)), ((mkRat (868241) 1000000), 1), ((mkRat (244837) 500000), (mkRat (422723) 500000)), ((mkRat (209967) 500000), (mkRat (420063) 500000))]⟩⟩

def bittt_node_rmpppmmpmpEnd : WeightedLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (-42400870969) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-36530323721) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-78325286989) 500000000000)),
    .box (0, 6, 8) true ((mkRat (-1021899931) 20000000000)),
    .box (1, 2, 9) true ((mkRat (376806837) 250000000000)),
    .box (1, 5, 7) true ((mkRat (3553238451) 125000000000)),
    .box (1, 5, 8) true ((mkRat (-10128177261) 100000000000)),
    .box (1, 5, 9) true ((mkRat (10904811639) 250000000000)),
    .box (1, 6, 8) true ((mkRat (-4803358431) 25000000000)),
    .box (1, 8, 9) false ((mkRat (18590327329) 500000000000)),
    .box (2, 4, 5) true ((mkRat (90816623971) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-12672025913) 250000000000)),
    .box (2, 5, 8) false ((mkRat (-997464699) 12500000000)),
    .box (2, 5, 9) false ((mkRat (1266507281) 62500000000)),
    .box (3, 4, 5) true ((mkRat (-3249670193) 25000000000)),
    .box (3, 5, 8) false ((mkRat (-1205735697) 6250000000)),
    .box (3, 5, 9) false ((mkRat (8953549227) 125000000000)),
    .box (3, 6, 8) false ((mkRat (1102152357) 25000000000)),
    .box (4, 5, 7) true ((mkRat (-695930223) 12500000000)),
    .box (4, 5, 9) true ((mkRat (-42618829) 200000000000)),
    .box (5, 6, 7) true ((mkRat (7481335389) 250000000000)),
    .box (5, 6, 8) true ((mkRat (-463131701) 100000000000)),
    .box (5, 6, 9) true ((mkRat (24497293371) 500000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(5, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 4, 5), [], 6, ((4, 5, 6), true)⟩ false ((mkRat (52130572941) 200000000000)),
    .plucker ⟨0, 1, 5, 8, 9⟩ ((0, 8, 9), false),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 1, 8, 9⟩ ((5, 8, 9), false)], ⟨[(.floor (0, 1, 3) false, ((mkRat (700979) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (34271564289) 200000000000))),
    (.floor (0, 1, 8) false, ((mkRat (1554070443) 5000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 5) true, ((mkRat (9577477503) 50000000000))),
    (.floor (0, 3, 4) true, ((mkRat (842869418391) 1000000000000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [5, 6, 9], ((mkRat (823) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [5], ((mkRat (279) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (28256303569) 200000000000))),
    (.cost (1, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (207599608161) 250000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (455631) 500000))),
    (.cap (0, 1, 4) false .box, ((mkRat (180610761507) 500000000000))),
    (.cap (0, 1, 5) false .box, ((mkRat (4471107003) 12500000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (455631) 500000))),
    (.cap (0, 2, 8) true .box, ((mkRat (455631) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989585185191) 1000000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (107965126777) 200000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (4773748499) 5000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (357661042419) 1000000000000))),
    (.cap (0, 5, 8) true .box, ((mkRat (1205323791) 5000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (6225360053) 10000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (202898162867) 250000000000))),
    (.cap (1, 4, 5) false .box, ((mkRat (52130572941) 200000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (59709491323) 250000000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (74689975617) 200000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (24287453993) 50000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (135368204091) 200000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [14, 5, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (455907) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [34, 5, 10], ⟨areaIndex (2, 5, 8), false, ((mkRat (626713) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [37, 28, 12], ⟨areaIndex (0, 3, 9), false, ((mkRat (2331) 4000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [44, 22, 26], ⟨areaIndex (2, 5, 6), false, ((mkRat (3749) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [13, 2, 14, 0, 29], ⟨areaIndex (1, 3, 5), true, ((mkRat (136079) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [16, 7, 51, 6, 30], ⟨areaIndex (3, 4, 5), true, ((mkRat (169121) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [24, 0, 16, 9, 35], ⟨areaIndex (1, 3, 8), true, ((mkRat (315129) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [26, 0, 51, 8, 36], ⟨areaIndex (1, 3, 6), true, ((mkRat (72103) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [52, 8, 26, 6, 36], ⟨areaIndex (3, 4, 6), true, ((mkRat (174343) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [25, 9, 28, 6, 46], ⟨areaIndex (0, 3, 9), true, ((mkRat (45779) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [24, 3, 18, 9, 41], ⟨areaIndex (0, 4, 8), true, ((mkRat (40231) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [24, 12, 28, 57, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (25281) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [13, 10, 21, 3, 14, 9, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (207627) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [7, 15, 26, 47, 8, 14, 40], ⟨areaIndex (0, 5, 6), true, ((mkRat (773) 6250))⟩⟩,
    ⟨.relation (.six 1 3 0 5 8 9), [10, 17, 12, 59, 11, 53, 30], ⟨areaIndex (5, 8, 9), true, ((mkRat (105221) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [59, 30, 2], ⟨areaIndex (0, 3, 5), false, ((mkRat (266139) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [54, 8, 30], ⟨areaIndex (0, 1, 6), false, ((mkRat (84257) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [25, 6, 49], ⟨areaIndex (0, 4, 9), true, ((mkRat (353119) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [26, 8, 60], ⟨areaIndex (0, 3, 5), true, ((mkRat (3871) 12500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [37, 65, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (55207) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [10, 11, 61], ⟨areaIndex (0, 8, 9), true, ((mkRat (291221) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 28, 58], ⟨areaIndex (3, 4, 8), true, ((mkRat (71781) 250000))⟩⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6, 9] false), [48], ⟨areaIndex (2, 3, 8), true, ((mkRat (117287) 1000000))⟩⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6, 9] false), [45], ⟨areaIndex (2, 5, 8), true, ((mkRat (1033) 4000))⟩⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6, 9] true), [44], ⟨areaIndex (3, 5, 8), true, ((mkRat (7411) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [30, 59, 65, 2, 64, 19, 25], ⟨areaIndex (4, 5, 9), true, ((mkRat (76133) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [63, 20, 60, 2, 6, 16, 55], ⟨areaIndex (3, 4, 5), true, ((mkRat (61621) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [62, 26, 60, 8, 0, 59], ⟨areaIndex (1, 3, 6), true, ((mkRat (4961) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 3, true⟩, [37, 71, 10, 65, 37], ⟨areaIndex (0, 3, 5), false, ((mkRat (307) 625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [37, 71, 10, 65, 6, 57], ⟨areaIndex (0, 4, 5), true, ((mkRat (36837) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 2, 8, true⟩, [37, 71, 10, 65, 34, 69], ⟨areaIndex (2, 5, 8), false, ((mkRat (515499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 28, 67, 56, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (570529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 28, 67, 56, 1, 16, 18], ⟨areaIndex (1, 4, 9), true, ((mkRat (53863) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [37, 28, 67, 56, 57, 68], ⟨areaIndex (4, 8, 9), true, ((mkRat (107173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [44, 26, 23, 22, 4, 75], ⟨areaIndex (0, 3, 6), false, ((mkRat (111697) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 5, true⟩, [44, 26, 23, 22, 5, 65], ⟨areaIndex (0, 5, 6), true, ((mkRat (6241) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [44, 26, 23, 22, 45, 66], ⟨areaIndex (3, 6, 8), false, ((mkRat (398073) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [70, 5, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (542799) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [26, 8, 82], ⟨areaIndex (0, 3, 5), true, ((mkRat (15541) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [72, 76, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (196307) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [22, 15, 74], ⟨areaIndex (1, 2, 3), true, ((mkRat (21547) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 28, 80], ⟨areaIndex (3, 4, 8), true, ((mkRat (293173) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [6, 10, 85, 57, 37], ⟨areaIndex (0, 4, 5), true, ((mkRat (36897) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [88, 0, 16, 9, 35], ⟨areaIndex (1, 3, 8), true, ((mkRat (325169) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [25, 0, 16, 56, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (24639) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [26, 0, 59, 8, 75], ⟨areaIndex (1, 3, 6), true, ((mkRat (43007) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [73, 8, 26, 6, 75], ⟨areaIndex (3, 4, 6), true, ((mkRat (206249) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [88, 3, 18, 9, 41], ⟨areaIndex (0, 4, 8), true, ((mkRat (206583) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [25, 67, 28, 86, 78], ⟨areaIndex (4, 8, 9), true, ((mkRat (111469) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [87, 10, 21, 3, 14, 9, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (214337) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [85, 15, 26, 47, 8, 14, 40], ⟨areaIndex (0, 5, 6), true, ((mkRat (128433) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 8 9), [10, 91, 67, 96, 11, 90, 30], ⟨areaIndex (5, 8, 9), true, ((mkRat (111741) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [70, 8, 10, 22, 84, 26, 83], ⟨areaIndex (0, 2, 5), true, ((mkRat (26109) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [16, 97, 6, 20, 1, 26, 30], ⟨areaIndex (4, 5, 6), true, ((mkRat (115423) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [14, 99, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (473229) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [92, 8, 30], ⟨areaIndex (0, 1, 6), false, ((mkRat (323117) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [70, 99, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (280061) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [26, 8, 97], ⟨areaIndex (0, 3, 5), true, ((mkRat (314433) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [37, 104, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (547317) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [72, 89, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (196427) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [10, 11, 98], ⟨areaIndex (0, 8, 9), true, ((mkRat (297741) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 28, 95], ⟨areaIndex (3, 4, 8), true, ((mkRat (297469) 1000000))⟩⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6, 9] false), [77], ⟨areaIndex (2, 3, 8), true, ((mkRat (228501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [30, 96, 104, 2, 106, 79, 25], ⟨areaIndex (4, 5, 9), true, ((mkRat (168609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [102, 20, 97, 2, 6, 16, 93], ⟨areaIndex (3, 4, 5), true, ((mkRat (129737) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [75, 26, 97, 8, 30, 32], ⟨areaIndex (0, 1, 6), false, ((mkRat (316961) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 4, false⟩, [75, 26, 97, 8, 35, 38], ⟨areaIndex (0, 4, 6), false, ((mkRat (341291) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [75, 26, 97, 8, 0, 96], ⟨areaIndex (1, 3, 6), true, ((mkRat (86649) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [75, 26, 97, 8, 6, 111], ⟨areaIndex (3, 4, 6), true, ((mkRat (208709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [37, 71, 10, 104, 6, 94], ⟨areaIndex (0, 4, 5), true, ((mkRat (150137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 2, 8, true⟩, [37, 71, 10, 104, 34, 109], ⟨areaIndex (2, 5, 8), false, ((mkRat (50013) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 28, 107, 56, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (564009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 28, 107, 56, 1, 16, 18], ⟨areaIndex (1, 4, 9), true, ((mkRat (13507) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [37, 28, 107, 56, 94, 108], ⟨areaIndex (4, 8, 9), true, ((mkRat (112889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [113, 100, 97, 116, 56, 25, 27], ⟨areaIndex (3, 5, 9), true, ((mkRat (115979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 5, true⟩, [44, 26, 23, 22, 99, 104], ⟨areaIndex (0, 5, 6), true, ((mkRat (65159) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [44, 26, 23, 22, 45, 105], ⟨areaIndex (3, 6, 8), false, ((mkRat (395687) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [26, 8, 122], ⟨areaIndex (0, 3, 5), true, ((mkRat (158159) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [37, 124, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (68179) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [110, 116, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (205873) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [22, 15, 114], ⟨areaIndex (1, 2, 3), true, ((mkRat (179649) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 28, 120], ⟨areaIndex (3, 4, 8), true, ((mkRat (298889) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [6, 10, 124, 94, 37], ⟨areaIndex (0, 4, 5), true, ((mkRat (9409) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 8, 9⟩), [28, 124, 121, 9, 125], ⟨areaIndex (0, 3, 9), true, ((mkRat (114467) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [128, 3, 18, 9, 41], ⟨areaIndex (0, 4, 8), true, ((mkRat (52193) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [25, 107, 28, 126, 118], ⟨areaIndex (4, 8, 9), true, ((mkRat (29247) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [127, 10, 21, 3, 14, 9, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (107911) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [124, 15, 26, 101, 8, 14, 40], ⟨areaIndex (0, 5, 6), true, ((mkRat (65921) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [10, 25, 107, 111, 11, 128, 35], ⟨areaIndex (5, 8, 9), true, ((mkRat (57449) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [70, 8, 10, 22, 103, 26, 123], ⟨areaIndex (0, 2, 5), true, ((mkRat (214203) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [16, 134, 6, 20, 1, 26, 30], ⟨areaIndex (4, 5, 6), true, ((mkRat (7247) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [133, 124, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (703497) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [70, 136, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (565453) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [26, 8, 134], ⟨areaIndex (0, 3, 5), true, ((mkRat (158921) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [37, 140, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (135977) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [110, 129, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (412153) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [10, 11, 135], ⟨areaIndex (0, 8, 9), true, ((mkRat (150449) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 28, 132], ⟨areaIndex (3, 4, 8), true, ((mkRat (75747) 250000))⟩⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6, 9] false), [117], ⟨areaIndex (2, 3, 8), true, ((mkRat (24387) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [30, 133, 140, 2, 142, 119, 25], ⟨areaIndex (4, 5, 9), true, ((mkRat (173839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [112, 20, 134, 2, 6, 16, 115], ⟨areaIndex (3, 4, 5), true, ((mkRat (52487) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [75, 26, 134, 8, 138, 133], ⟨areaIndex (1, 3, 6), true, ((mkRat (21757) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [75, 26, 134, 8, 6, 147], ⟨areaIndex (3, 4, 6), true, ((mkRat (209269) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [37, 71, 10, 140, 138, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (171997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [37, 71, 10, 140, 6, 131], ⟨areaIndex (0, 4, 5), true, ((mkRat (151603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 2, 8, true⟩, [37, 71, 10, 140, 34, 145], ⟨areaIndex (2, 5, 8), false, ((mkRat (495379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 28, 143, 130, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (140213) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 28, 143, 130, 1, 16, 18], ⟨areaIndex (1, 4, 9), true, ((mkRat (13527) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [113, 137, 134, 151, 130, 25, 27], ⟨areaIndex (3, 5, 9), true, ((mkRat (116091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 5, true⟩, [44, 26, 23, 22, 136, 140], ⟨areaIndex (0, 5, 6), true, ((mkRat (66247) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [44, 26, 23, 22, 45, 141], ⟨areaIndex (3, 6, 8), false, ((mkRat (49247) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 136, 150], ⟨areaIndex (0, 1, 2), true, ((mkRat (599) 1250))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [133, 140, 150], ⟨areaIndex (0, 1, 3), true, ((mkRat (705661) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [26, 8, 156], ⟨areaIndex (0, 3, 5), true, ((mkRat (159247) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [37, 160, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (67907) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [146, 151, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (209221) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [22, 15, 148], ⟨areaIndex (1, 2, 3), true, ((mkRat (45007) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [160, 3, 159, 10, 37], ⟨areaIndex (0, 1, 5), true, ((mkRat (8621) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [6, 10, 160, 131, 37], ⟨areaIndex (0, 4, 5), true, ((mkRat (75873) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 8, 9⟩), [28, 160, 155, 9, 161], ⟨areaIndex (0, 3, 9), true, ((mkRat (230393) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 5, 8, 9⟩), [145, 155, 21, 28, 161], ⟨areaIndex (2, 3, 9), true, ((mkRat (799) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [144, 3, 18, 9, 41], ⟨areaIndex (0, 4, 8), true, ((mkRat (210341) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [25, 143, 28, 162, 153], ⟨areaIndex (4, 8, 9), true, ((mkRat (1491) 12500))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [163, 10, 21, 3, 14, 9, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (215899) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [160, 15, 26, 158, 8, 14, 40], ⟨areaIndex (0, 5, 6), true, ((mkRat (133059) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [16, 136, 6, 14, 1, 21, 30], ⟨areaIndex (2, 4, 5), true, ((mkRat (147703) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [10, 25, 143, 147, 11, 144, 35], ⟨areaIndex (5, 8, 9), true, ((mkRat (117011) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [70, 8, 10, 22, 139, 26, 157], ⟨areaIndex (0, 2, 5), true, ((mkRat (27049) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [170, 160, 164], ⟨areaIndex (0, 1, 3), true, ((mkRat (706813) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [70, 174, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (283821) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [26, 8, 171], ⟨areaIndex (0, 3, 5), true, ((mkRat (319059) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [37, 177, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (542691) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [146, 165, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (83717) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [10, 11, 173], ⟨areaIndex (0, 8, 9), true, ((mkRat (303011) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 28, 169], ⟨areaIndex (3, 4, 8), true, ((mkRat (954) 3125))⟩⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6, 9] false), [152], ⟨areaIndex (2, 3, 8), true, ((mkRat (248621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [30, 170, 177, 164, 179, 154, 25], ⟨areaIndex (4, 5, 9), true, ((mkRat (87733) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [112, 20, 171, 164, 6, 16, 149], ⟨areaIndex (3, 4, 5), true, ((mkRat (2627) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [33, 172, 165, 174, 166, 167, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (58207) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [75, 26, 171, 8, 175, 170], ⟨areaIndex (1, 3, 6), true, ((mkRat (174699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [75, 26, 171, 8, 6, 184], ⟨areaIndex (3, 4, 6), true, ((mkRat (209319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [37, 71, 10, 177, 175, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (172717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [37, 71, 10, 177, 6, 168], ⟨areaIndex (0, 4, 5), true, ((mkRat (152393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 2, 8, true⟩, [37, 71, 10, 177, 34, 182], ⟨areaIndex (2, 5, 8), false, ((mkRat (98751) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 28, 180, 166, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (558739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 28, 180, 166, 1, 16, 18], ⟨areaIndex (1, 4, 9), true, ((mkRat (108323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 5, true⟩, [44, 26, 23, 22, 174, 177], ⟨areaIndex (0, 5, 6), true, ((mkRat (133343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [44, 26, 23, 22, 45, 178], ⟨areaIndex (3, 6, 8), false, ((mkRat (78673) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 174, 188], ⟨areaIndex (0, 1, 2), true, ((mkRat (482109) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [170, 177, 188], ⟨areaIndex (0, 1, 3), true, ((mkRat (28307) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [26, 8, 193], ⟨areaIndex (0, 3, 5), true, ((mkRat (319343) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [37, 197, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (542407) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [183, 189, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (420859) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [22, 15, 186], ⟨areaIndex (1, 2, 3), true, ((mkRat (360699) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [197, 3, 196, 10, 37], ⟨areaIndex (0, 1, 5), true, ((mkRat (172893) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [6, 10, 197, 168, 37], ⟨areaIndex (0, 4, 5), true, ((mkRat (19057) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [181, 196, 16, 9, 35], ⟨areaIndex (1, 3, 8), true, ((mkRat (335811) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 8, 9⟩), [28, 197, 185, 9, 198], ⟨areaIndex (0, 3, 9), true, ((mkRat (23139) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 5, 8, 9⟩), [182, 185, 21, 28, 198], ⟨areaIndex (2, 3, 9), true, ((mkRat (101197) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [181, 3, 18, 9, 41], ⟨areaIndex (0, 4, 8), true, ((mkRat (211219) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [25, 180, 28, 199, 191], ⟨areaIndex (4, 8, 9), true, ((mkRat (24097) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [200, 10, 21, 3, 14, 9, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (43193) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [197, 15, 26, 195, 8, 14, 40], ⟨areaIndex (0, 5, 6), true, ((mkRat (133621) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [16, 174, 6, 14, 1, 21, 30], ⟨areaIndex (2, 4, 5), true, ((mkRat (148043) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [203, 174, 9, 14, 3, 21, 30], ⟨areaIndex (2, 5, 8), true, ((mkRat (16181) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [10, 25, 180, 184, 11, 181, 35], ⟨areaIndex (5, 8, 9), true, ((mkRat (29467) 250000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [211, 8, 10, 22, 176, 26, 194], ⟨areaIndex (0, 2, 5), true, ((mkRat (108699) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [208, 197, 201], ⟨areaIndex (0, 1, 3), true, ((mkRat (708201) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [211, 213, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (284647) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [26, 8, 209], ⟨areaIndex (0, 3, 5), true, ((mkRat (319621) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [37, 216, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (542129) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [183, 202, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (210461) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [10, 11, 212], ⟨areaIndex (0, 8, 9), true, ((mkRat (75967) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 28, 207], ⟨areaIndex (3, 4, 8), true, ((mkRat (61297) 200000))⟩⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6, 9] false), [190], ⟨areaIndex (2, 3, 8), true, ((mkRat (50049) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [30, 208, 216, 201, 218, 192, 25], ⟨areaIndex (4, 5, 9), true, ((mkRat (17609) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [112, 20, 209, 201, 6, 16, 187], ⟨areaIndex (3, 4, 5), true, ((mkRat (65691) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [33, 210, 202, 213, 204, 205, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (58427) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [75, 26, 209, 8, 214, 208], ⟨areaIndex (1, 3, 6), true, ((mkRat (87487) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [75, 26, 209, 8, 6, 223], ⟨areaIndex (3, 4, 6), true, ((mkRat (52333) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [37, 71, 10, 216, 214, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (34607) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [37, 71, 10, 216, 6, 206], ⟨areaIndex (0, 4, 5), true, ((mkRat (152811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 2, 8, true⟩, [37, 71, 10, 216, 34, 221], ⟨areaIndex (2, 5, 8), false, ((mkRat (24653) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [37, 71, 10, 216, 35, 220], ⟨areaIndex (3, 4, 5), false, ((mkRat (114827) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 28, 219, 204, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (278941) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 28, 219, 204, 1, 16, 18], ⟨areaIndex (1, 4, 9), true, ((mkRat (54183) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 5, true⟩, [44, 26, 23, 22, 213, 216], ⟨areaIndex (0, 5, 6), true, ((mkRat (133733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [44, 26, 23, 22, 45, 217], ⟨areaIndex (3, 6, 8), false, ((mkRat (393083) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 213, 227], ⟨areaIndex (0, 1, 2), true, ((mkRat (483433) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [208, 216, 227], ⟨areaIndex (0, 1, 3), true, ((mkRat (708621) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [26, 8, 233], ⟨areaIndex (0, 3, 5), true, ((mkRat (319733) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [37, 237, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (542017) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [222, 228, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (421901) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [22, 15, 225], ⟨areaIndex (1, 2, 3), true, ((mkRat (180487) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [237, 3, 236, 10, 37], ⟨areaIndex (0, 1, 5), true, ((mkRat (21639) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [6, 10, 237, 206, 37], ⟨areaIndex (0, 4, 5), true, ((mkRat (38209) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [220, 236, 16, 9, 35], ⟨areaIndex (1, 3, 8), true, ((mkRat (67393) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 8, 9⟩), [28, 237, 224, 9, 238], ⟨areaIndex (0, 3, 9), true, ((mkRat (232291) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 5, 8, 9⟩), [221, 224, 21, 28, 238], ⟨areaIndex (2, 3, 9), true, ((mkRat (101821) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [220, 3, 18, 9, 41], ⟨areaIndex (0, 4, 8), true, ((mkRat (211681) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [25, 219, 28, 239, 231], ⟨areaIndex (4, 8, 9), true, ((mkRat (120987) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [240, 10, 21, 3, 14, 9, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (215993) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [237, 15, 26, 235, 8, 14, 40], ⟨areaIndex (0, 5, 6), true, ((mkRat (133877) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [16, 213, 6, 14, 1, 21, 30], ⟨areaIndex (2, 4, 5), true, ((mkRat (148199) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [243, 213, 9, 14, 3, 21, 30], ⟨areaIndex (2, 5, 8), true, ((mkRat (129771) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [10, 25, 219, 223, 11, 220, 35], ⟨areaIndex (5, 8, 9), true, ((mkRat (118229) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [251, 8, 10, 22, 215, 26, 234], ⟨areaIndex (0, 2, 5), true, ((mkRat (109049) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [248, 237, 241], ⟨areaIndex (0, 1, 3), true, ((mkRat (354419) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [251, 253, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (7133) 12500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [26, 8, 249], ⟨areaIndex (0, 3, 5), true, ((mkRat (319877) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [37, 256, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (541873) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [222, 242, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (210963) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [10, 11, 252], ⟨areaIndex (0, 8, 9), true, ((mkRat (304229) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 5)), [230, 248, 42], ⟨areaIndex (1, 3, 4), false, ((mkRat (15749) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 28, 247], ⟨areaIndex (3, 4, 8), true, ((mkRat (306987) 1000000))⟩⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6, 9] false), [229], ⟨areaIndex (2, 3, 8), true, ((mkRat (12547) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [30, 248, 256, 241, 258, 232, 25], ⟨areaIndex (4, 5, 9), true, ((mkRat (176357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [112, 20, 249, 241, 6, 16, 226], ⟨areaIndex (3, 4, 5), true, ((mkRat (262791) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [33, 250, 242, 253, 244, 245, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (29283) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [75, 26, 249, 8, 254, 248], ⟨areaIndex (1, 3, 6), true, ((mkRat (1751) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [75, 26, 249, 8, 6, 264], ⟨areaIndex (3, 4, 6), true, ((mkRat (209337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [37, 71, 10, 256, 254, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (8659) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [37, 71, 10, 256, 6, 246], ⟨areaIndex (0, 4, 5), true, ((mkRat (153023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 2, 8, true⟩, [37, 71, 10, 256, 34, 262], ⟨areaIndex (2, 5, 8), false, ((mkRat (123187) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [37, 71, 10, 256, 35, 261], ⟨areaIndex (3, 4, 5), false, ((mkRat (57349) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 28, 259, 244, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (557521) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 28, 259, 244, 1, 16, 18], ⟨areaIndex (1, 4, 9), true, ((mkRat (3387) 31250))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 5, true⟩, [44, 26, 23, 22, 253, 256], ⟨areaIndex (0, 5, 6), true, ((mkRat (133971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [44, 26, 23, 22, 45, 257], ⟨areaIndex (3, 6, 8), false, ((mkRat (78591) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 253, 268], ⟨areaIndex (0, 1, 2), true, ((mkRat (242139) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [248, 256, 268], ⟨areaIndex (0, 1, 3), true, ((mkRat (14181) 20000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [26, 8, 274], ⟨areaIndex (0, 3, 5), true, ((mkRat (319971) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [37, 278, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (541779) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [263, 269, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (21119) 50000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [22, 15, 266], ⟨areaIndex (1, 2, 3), true, ((mkRat (3611) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [278, 3, 277, 10, 37], ⟨areaIndex (0, 1, 5), true, ((mkRat (173231) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [6, 10, 278, 246, 37], ⟨areaIndex (0, 4, 5), true, ((mkRat (153043) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [261, 277, 16, 9, 35], ⟨areaIndex (1, 3, 8), true, ((mkRat (168729) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 8, 9⟩), [28, 278, 265, 9, 279], ⟨areaIndex (0, 3, 9), true, ((mkRat (29107) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 5, 8, 9⟩), [262, 265, 21, 28, 279], ⟨areaIndex (2, 3, 9), true, ((mkRat (20429) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [261, 1, 18, 6, 260], ⟨areaIndex (0, 4, 8), true, ((mkRat (212189) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [25, 259, 28, 280, 272], ⟨areaIndex (4, 8, 9), true, ((mkRat (24241) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [281, 10, 21, 3, 14, 9, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (108003) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [278, 15, 26, 276, 8, 14, 40], ⟨areaIndex (0, 5, 6), true, ((mkRat (134039) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [16, 253, 6, 14, 1, 21, 30], ⟨areaIndex (2, 4, 5), true, ((mkRat (148307) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [284, 253, 9, 14, 3, 21, 30], ⟨areaIndex (2, 5, 8), true, ((mkRat (259919) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [10, 25, 259, 264, 11, 261, 35], ⟨areaIndex (5, 8, 9), true, ((mkRat (5919) 50000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [292, 8, 10, 22, 255, 26, 275], ⟨areaIndex (0, 2, 5), true, ((mkRat (218577) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [289, 278, 282], ⟨areaIndex (0, 1, 3), true, ((mkRat (88651) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [292, 294, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (71437) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [26, 8, 290], ⟨areaIndex (0, 3, 5), true, ((mkRat (320039) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [37, 297, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (541711) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [263, 283, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (264) 625))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [10, 11, 293], ⟨areaIndex (0, 8, 9), true, ((mkRat (15219) 50000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 5)), [271, 289, 42], ⟨areaIndex (1, 3, 4), false, ((mkRat (503439) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 28, 288], ⟨areaIndex (3, 4, 8), true, ((mkRat (61441) 200000))⟩⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6, 9] false), [270], ⟨areaIndex (2, 3, 8), true, ((mkRat (62813) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [30, 289, 297, 282, 299, 273, 25], ⟨areaIndex (4, 5, 9), true, ((mkRat (44121) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [112, 20, 290, 282, 6, 16, 267], ⟨areaIndex (3, 4, 5), true, ((mkRat (52561) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [33, 291, 283, 294, 285, 286, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (117297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [75, 26, 290, 8, 295, 289], ⟨areaIndex (1, 3, 6), true, ((mkRat (43793) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [75, 26, 290, 8, 6, 305], ⟨areaIndex (3, 4, 6), true, ((mkRat (209339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [37, 71, 10, 297, 295, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (173269) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [37, 71, 10, 297, 6, 287], ⟨areaIndex (0, 4, 5), true, ((mkRat (153229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [37, 71, 10, 297, 35, 302], ⟨areaIndex (3, 4, 5), false, ((mkRat (458499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 28, 300, 285, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (55737) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 28, 300, 285, 1, 16, 18], ⟨areaIndex (1, 4, 9), true, ((mkRat (13549) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 5, true⟩, [44, 26, 23, 22, 294, 297], ⟨areaIndex (0, 5, 6), true, ((mkRat (134131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [44, 26, 23, 22, 45, 298], ⟨areaIndex (3, 6, 8), false, ((mkRat (392873) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [289, 297, 309], ⟨areaIndex (0, 1, 3), true, ((mkRat (354657) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [26, 8, 314], ⟨areaIndex (0, 3, 5), true, ((mkRat (320131) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [37, 317, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (541619) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [304, 310, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (422713) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [22, 15, 307], ⟨areaIndex (1, 2, 3), true, ((mkRat (90293) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [317, 3, 316, 10, 37], ⟨areaIndex (0, 1, 5), true, ((mkRat (173309) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [6, 10, 317, 287, 37], ⟨areaIndex (0, 4, 5), true, ((mkRat (153249) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [302, 316, 16, 9, 35], ⟨areaIndex (1, 3, 8), true, ((mkRat (10553) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 8, 9⟩), [28, 317, 306, 9, 318], ⟨areaIndex (0, 3, 9), true, ((mkRat (233203) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 5, 8, 9⟩), [303, 306, 21, 28, 318], ⟨areaIndex (2, 3, 9), true, ((mkRat (102319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [302, 1, 18, 6, 301], ⟨areaIndex (0, 4, 8), true, ((mkRat (53113) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 6⟩), [23, 317, 26, 294, 44], ⟨areaIndex (0, 5, 6), true, ((mkRat (67077) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [25, 300, 28, 319, 312], ⟨areaIndex (4, 8, 9), true, ((mkRat (121319) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [320, 10, 21, 3, 14, 9, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (216013) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [16, 294, 6, 14, 1, 21, 30], ⟨areaIndex (2, 4, 5), true, ((mkRat (148381) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [323, 294, 9, 14, 3, 21, 30], ⟨areaIndex (2, 5, 8), true, ((mkRat (130077) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [10, 25, 300, 305, 11, 302, 35], ⟨areaIndex (5, 8, 9), true, ((mkRat (23689) 200000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [331, 8, 10, 22, 296, 26, 315], ⟨areaIndex (0, 2, 5), true, ((mkRat (218881) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [329, 317, 321], ⟨areaIndex (0, 1, 3), true, ((mkRat (709453) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [331, 333, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (114407) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [26, 8, 327], ⟨areaIndex (0, 3, 5), true, ((mkRat (160077) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [37, 336, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (135399) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [304, 322, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (422733) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [10, 11, 332], ⟨areaIndex (0, 8, 9), true, ((mkRat (60889) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 5)), [311, 329, 42], ⟨areaIndex (1, 3, 4), false, ((mkRat (503139) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 28, 328], ⟨areaIndex (3, 4, 8), true, ((mkRat (307319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [30, 329, 336, 321, 338, 313, 25], ⟨areaIndex (4, 5, 9), true, ((mkRat (17657) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [112, 20, 327, 321, 6, 16, 308], ⟨areaIndex (3, 4, 5), true, ((mkRat (131407) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [33, 330, 322, 333, 324, 325, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (29349) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [75, 26, 327, 8, 334, 329], ⟨areaIndex (1, 3, 6), true, ((mkRat (8761) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [37, 71, 10, 336, 334, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (17333) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 28, 339, 324, 1, 16, 18], ⟨areaIndex (1, 4, 9), true, ((mkRat (21679) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 5, true⟩, [44, 26, 23, 22, 333, 336], ⟨areaIndex (0, 5, 6), true, ((mkRat (26847) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [44, 26, 23, 22, 45, 337], ⟨areaIndex (3, 6, 8), false, ((mkRat (24551) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [329, 336, 346], ⟨areaIndex (0, 1, 3), true, ((mkRat (709497) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [26, 8, 348], ⟨areaIndex (0, 3, 5), true, ((mkRat (64047) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [37, 351, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (108303) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [22, 15, 345], ⟨areaIndex (1, 2, 3), true, ((mkRat (18061) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [351, 3, 350, 10, 37], ⟨areaIndex (0, 1, 5), true, ((mkRat (173361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [6, 10, 351, 326, 37], ⟨areaIndex (0, 4, 5), true, ((mkRat (153361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [341, 350, 16, 9, 35], ⟨areaIndex (1, 3, 8), true, ((mkRat (67567) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 8, 9⟩), [28, 351, 344, 9, 352], ⟨areaIndex (0, 3, 9), true, ((mkRat (29177) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [341, 1, 18, 6, 340], ⟨areaIndex (0, 4, 8), true, ((mkRat (1063) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 6⟩), [23, 351, 26, 333, 44], ⟨areaIndex (0, 5, 6), true, ((mkRat (26851) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [353, 10, 21, 3, 14, 9, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (108009) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [356, 333, 9, 14, 3, 21, 30], ⟨areaIndex (2, 5, 8), true, ((mkRat (2603) 10000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [10, 25, 339, 343, 11, 341, 35], ⟨areaIndex (5, 8, 9), true, ((mkRat (4739) 40000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [361, 8, 10, 22, 335, 26, 349], ⟨areaIndex (0, 2, 5), true, ((mkRat (109537) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [26, 8, 359], ⟨areaIndex (0, 3, 5), true, ((mkRat (64051) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [37, 364, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (108299) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [342, 355, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (422931) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [10, 11, 362], ⟨areaIndex (0, 8, 9), true, ((mkRat (12179) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [30, 360, 364, 354, 366, 347, 25], ⟨areaIndex (4, 5, 9), true, ((mkRat (176621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [37, 71, 10, 364, 6, 358], ⟨areaIndex (0, 4, 5), true, ((mkRat (30683) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 28, 367, 357, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (22291) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 5, true⟩, [44, 26, 23, 22, 363, 364], ⟨areaIndex (0, 5, 6), true, ((mkRat (33577) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [44, 26, 23, 22, 45, 365], ⟨areaIndex (3, 6, 8), false, ((mkRat (78553) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [26, 8, 371], ⟨areaIndex (0, 3, 5), true, ((mkRat (80077) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [368, 369, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (105759) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 6⟩), [23, 373, 26, 363, 44], ⟨areaIndex (0, 5, 6), true, ((mkRat (134321) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [25, 367, 28, 374, 370], ⟨areaIndex (4, 8, 9), true, ((mkRat (121409) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [26, 8, 375], ⟨areaIndex (0, 3, 5), true, ((mkRat (320321) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [37, 377, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (541429) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 28, 376], ⟨areaIndex (3, 4, 8), true, ((mkRat (307409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 6, false⟩, [37, 71, 10, 377, 8, 372], ⟨areaIndex (3, 5, 6), false, ((mkRat (20747) 125000))⟩⟩]⟩, .lift ⟨[.rectangle 1 2 true false,
    .rectangle 1 2 false true,
    .rectangle 2 3 false true,
    .rectangle 2 10 true true,
    .rectangle 1 5 true true,
    .rectangle 2 4 true true,
    .rectangle 1 7 false true,
    .rectangle 2 6 false true,
    .rectangle 3 11 false false,
    .rectangle 4 11 true false,
    .rectangle 5 10 true true,
    .rectangle 4 7 true false,
    .rectangle 5 6 true true,
    .rectangle 0 3 false true,
    .rectangle 0 10 true true,
    .relation (.quad (2, 3, 8, 5) [6, 9] true),
    .identity [(1, [.coordinate 1, .coordinate 2]), (-1, [.coordinate 1, .coordinate 5]), (-1, [.coordinate 2, .coordinate 4]), (1, [.coordinate 5]), (-1, [.area (2, 3, 5) true])],
    .identity [(-1, [.coordinate 1, .coordinate 5]), (1, [.coordinate 1, .coordinate 7]), (-1, [.coordinate 4, .coordinate 7]), (1, [.coordinate 5, .coordinate 6]), (-1, [.area (2, 5, 6) false])],
    .identity [(-1, []), (1, [.coordinate 2, .coordinate 3]), (-1, [.coordinate 2, .coordinate 10]), (-1, [.coordinate 3, .coordinate 11]), (1, [.coordinate 10]), (1, [.coordinate 11]), (-1, [.area (3, 4, 8) false])],
    .identity [(1, [.coordinate 2, .coordinate 4]), (-1, [.coordinate 2, .coordinate 10]), (-1, [.coordinate 4, .coordinate 11]), (-1, [.coordinate 5]), (1, [.coordinate 5, .coordinate 10]), (1, [.coordinate 11]), (-1, [.area (3, 5, 8) false])],
    .identity [(-1, [.coordinate 2, .coordinate 4]), (1, [.coordinate 2, .coordinate 6]), (1, [.coordinate 4, .coordinate 7]), (1, [.coordinate 5]), (-1, [.coordinate 5, .coordinate 6]), (-1, [.coordinate 7]), (-1, [.area (3, 5, 6) true])],
    .identity [(1, [.coordinate 0, .coordinate 3]), (-1, [.coordinate 0, .coordinate 10]), (-1, [.coordinate 3, .coordinate 11]), (1, [.coordinate 10]), (-1, [.area (1, 4, 8) false])],
    .identity [(-1, [.coordinate 2, .coordinate 10]), (1, [.coordinate 11]), (-1, [.area (0, 3, 8) true])],
    .identity [(1, [.coordinate 0, .coordinate 3]), (-1, [.area (0, 1, 4) false])],
    .identity [(1, [.coordinate 4, .coordinate 11]), (-1, [.coordinate 5, .coordinate 10]), (-1, [.area (0, 5, 8) true])],
    .identity [(1, [.coordinate 4, .coordinate 7]), (-1, [.coordinate 5, .coordinate 6]), (1, [.area (0, 5, 6) false])],
    .identity [(1, [.area (0, 3, 5) true]), (-1, [.area (0, 5, 6) false]), (-1, [.area (0, 3, 6) true]), (-1, [.area (3, 5, 6) true])],
    .identity [(-1, [.area (0, 3, 5) true]), (-1, [.area (0, 5, 8) true]), (1, [.area (0, 3, 8) true]), (-1, [.area (3, 5, 8) false])]], [74, 15, 11, 100, 92, 55, 3, 4, 13, 4, 4, 4, 4, 10, 2, 89, 89, 3, 11, 38, 4, 2, 52, 7, 41, 3, 3, 52], [((mkRat (-34189174650177) 500000000000), []), ((mkRat (13373) 100000), [0]), (-1, [0, 3]), ((mkRat (-72191) 500000), [1]), ((mkRat (7529) 25000), [2]), (-1, [2, 10]), ((mkRat (472987) 1000000), [3]), ((mkRat (-28691) 1000000), [4]), (-1, [4, 11]), ((mkRat (-20289) 125000), [5]), (1, [5, 10]), ((mkRat (2741) 12500), [6]), ((mkRat (-144197) 500000), [7]), ((mkRat (13217) 500000), [10]), ((mkRat (96824659) 1000000), [11]), (-7, [28]), (-49, [49]), (-3, [50]), (-93, [72]), (-2, [162]), (-3, [270]), (-11, [362]), (-7, [370]), (-1, [372])], [1, 8, 10, 18, 23, 26, 31, 39, 43, 46, 50, 71, 75, 81, 377, 378, 379, 380]⟩⟩

def bittt_node_rmpppmmpmpStage0Input : Box := [((mkRat (347) 500), (mkRat (911901) 1000000)), ((mkRat (65877) 125000), (mkRat (911901) 1000000)), ((mkRat (101951) 1000000), (mkRat (198233) 500000)), ((mkRat (101951) 1000000), (mkRat (198233) 500000)), ((mkRat (47277) 200000), (mkRat (82287) 200000)), ((mkRat (3267) 10000), (mkRat (573749) 1000000)), ((mkRat (425041) 1000000), (mkRat (867061) 1000000)), ((mkRat (34081) 250000), (mkRat (102929) 250000)), ((mkRat (124323) 200000), 1), ((mkRat (25789) 62500), (mkRat (438397) 500000)), ((mkRat (43889) 100000), (mkRat (856467) 1000000)), ((mkRat (34709) 40000), 1), ((mkRat (18407) 40000), (mkRat (436403) 500000)), ((mkRat (187173) 500000), (mkRat (169109) 200000))]

def bittt_node_rmpppmmpmpStage0Facts0 : List SFact := (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmpppmmpmpStage0SignData1 : List SignStep := (bittt_node_rmpppmmpmpStage0.signs.drop 0).take 8
def bittt_node_rmpppmmpmpStage0Facts1 : List SFact := bittt_node_rmpppmmpmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpmpStage0Facts0
theorem bittt_node_rmpppmmpmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts0 bittt_node_rmpppmmpmpStage0SignData1 = some bittt_node_rmpppmmpmpStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmmpmpStage0SignData2 : List SignStep := (bittt_node_rmpppmmpmpStage0.signs.drop 8).take 8
def bittt_node_rmpppmmpmpStage0Facts2 : List SFact := bittt_node_rmpppmmpmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpmpStage0Facts1
theorem bittt_node_rmpppmmpmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts1 bittt_node_rmpppmmpmpStage0SignData2 = some bittt_node_rmpppmmpmpStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmmpmpStage0SignData3 : List SignStep := (bittt_node_rmpppmmpmpStage0.signs.drop 16).take 8
def bittt_node_rmpppmmpmpStage0Facts3 : List SFact := bittt_node_rmpppmmpmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpmpStage0Facts2
theorem bittt_node_rmpppmmpmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts2 bittt_node_rmpppmmpmpStage0SignData3 = some bittt_node_rmpppmmpmpStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmmpmpStage0SignData4 : List SignStep := (bittt_node_rmpppmmpmpStage0.signs.drop 24).take 8
def bittt_node_rmpppmmpmpStage0Facts4 : List SFact := bittt_node_rmpppmmpmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpmpStage0Facts3
theorem bittt_node_rmpppmmpmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts3 bittt_node_rmpppmmpmpStage0SignData4 = some bittt_node_rmpppmmpmpStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmmpmpStage0SignData5 : List SignStep := (bittt_node_rmpppmmpmpStage0.signs.drop 32).take 5
def bittt_node_rmpppmmpmpStage0Facts5 : List SFact := bittt_node_rmpppmmpmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpmpStage0Facts4
theorem bittt_node_rmpppmmpmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts4 bittt_node_rmpppmmpmpStage0SignData5 = some bittt_node_rmpppmmpmpStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts0 bittt_node_rmpppmmpmpStage0.signs = some bittt_node_rmpppmmpmpStage0Facts5 := by
  let chunks := bittt_node_rmpppmmpmpStage0SignData1 ++ (bittt_node_rmpppmmpmpStage0SignData2 ++ (bittt_node_rmpppmmpmpStage0SignData3 ++ (bittt_node_rmpppmmpmpStage0SignData4 ++ (bittt_node_rmpppmmpmpStage0SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmpmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts0 steps = some bittt_node_rmpppmmpmpStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmpmpStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmmpmpStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmmpmpStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmmpmpStage0Signs4_checked (bittt_node_rmpppmmpmpStage0Signs5_checked)))))

theorem bittt_node_rmpppmmpmpStage0Seeds0_checked :
    (listSlice bittt_node_rmpppmmpmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage0Seeds1_checked :
    (listSlice bittt_node_rmpppmmpmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage0Seeds2_checked :
    (listSlice bittt_node_rmpppmmpmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage0Seeds3_checked :
    (listSlice bittt_node_rmpppmmpmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage0Seeds4_checked :
    (listSlice bittt_node_rmpppmmpmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage0Seeds5_checked :
    (listSlice bittt_node_rmpppmmpmpStage0.area.seeds (40,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage0Seeds_checked : bittt_node_rmpppmmpmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmpmpStage0Seeds0_checked, bittt_node_rmpppmmpmpStage0Seeds1_checked, bittt_node_rmpppmmpmpStage0Seeds2_checked, bittt_node_rmpppmmpmpStage0Seeds3_checked, bittt_node_rmpppmmpmpStage0Seeds4_checked, bittt_node_rmpppmmpmpStage0Seeds5_checked]

def bittt_node_rmpppmmpmpStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (16405119) 100000000))⟩,
    ⟨18, true, ((mkRat (15229483) 50000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (65877) 125000))⟩,
    ⟨25, true, ((mkRat (215220159) 1250000000))⟩,
    ⟨34, true, ((mkRat (210703677711) 250000000000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (823) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (28129622737) 200000000000))⟩,
    ⟨139, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (831563433801) 1000000000000))⟩,
    ⟨13, false, ((mkRat (911901) 1000000))⟩,
    ⟨15, false, ((mkRat (75037597587) 200000000000))⟩,
    ⟨28, false, ((mkRat (911901) 1000000))⟩,
    ⟨34, false, ((mkRat (989605993599) 1000000000000))⟩,
    ⟨35, false, ((mkRat (109929862573) 200000000000))⟩,
    ⟨38, false, ((mkRat (95525472561) 100000000000))⟩,
    ⟨123, false, ((mkRat (16006462701) 25000000000))⟩,
    ⟨138, false, ((mkRat (813070430883) 1000000000000))⟩,
    ⟨235, false, ((mkRat (193299703531) 500000000000))⟩,
    ⟨238, false, ((mkRat (126980740679) 250000000000))⟩,
    ⟨348, false, ((mkRat (169398084821) 250000000000))⟩,
    ⟨12, true, ((mkRat (429227) 1000000))⟩,
    ⟨39, false, ((mkRat (116651) 200000))⟩,
    ⟨135, true, ((mkRat (8291) 62500))⟩,
    ⟨345, true, ((mkRat (165637) 1000000))⟩,
    ⟨138, true, ((mkRat (78157) 250000))⟩,
    ⟨136, true, ((mkRat (139869) 1000000))⟩,
    ⟨346, true, ((mkRat (42657) 250000))⟩,
    ⟨39, true, ((mkRat (114317) 500000))⟩,
    ⟨48, true, ((mkRat (198653) 1000000))⟩,
    ⟨489, true, ((mkRat (100827) 1000000))⟩,
    ⟨135, true, ((mkRat (205577) 1000000))⟩,
    ⟨56, true, ((mkRat (116381) 1000000))⟩,
    ⟨589, true, ((mkRat (20853) 200000))⟩,
    ⟨35, false, ((mkRat (542273) 1000000))⟩,
    ⟨16, false, ((mkRat (84879) 125000))⟩,
    ⟨49, true, ((mkRat (352559) 1000000))⟩,
    ⟨35, true, ((mkRat (302381) 1000000))⟩,
    ⟨358, false, ((mkRat (279937) 500000))⟩,
    ⟨89, true, ((mkRat (58053) 200000))⟩,
    ⟨348, true, ((mkRat (286827) 1000000))⟩,
    ⟨28, true, ((mkRat (102811) 200000))⟩,
    ⟨358, true, ((mkRat (1787) 5000))⟩,
    ⟨459, true, ((mkRat (75757) 500000))⟩,
    ⟨345, true, ((mkRat (244059) 1000000))⟩,
    ⟨136, true, ((mkRat (154277) 1000000))⟩,
    ⟨35, false, ((mkRat (100971) 200000))⟩,
    ⟨45, true, ((mkRat (28987) 200000))⟩,
    ⟨39, false, ((mkRat (57199) 100000))⟩,
    ⟨149, true, ((mkRat (53739) 500000))⟩,
    ⟨489, true, ((mkRat (21299) 200000))⟩,
    ⟨368, false, ((mkRat (206347) 500000))⟩,
    ⟨49, true, ((mkRat (389449) 1000000))⟩,
    ⟨123, true, ((mkRat (340277) 1000000))⟩,
    ⟨348, true, ((mkRat (58499) 200000))⟩,
    ⟨25, true, ((mkRat (174653) 1000000))⟩,
    ⟨138, true, ((mkRat (80523) 250000))⟩,
    ⟨139, true, ((mkRat (48857) 500000))⟩,
    ⟨136, true, ((mkRat (10357) 62500))⟩,
    ⟨346, true, ((mkRat (100107) 500000))⟩,
    ⟨48, true, ((mkRat (203709) 1000000))⟩,
    ⟨489, true, ((mkRat (55257) 500000))⟩,
    ⟨135, true, ((mkRat (211827) 1000000))⟩,
    ⟨56, true, ((mkRat (119777) 1000000))⟩,
    ⟨589, true, ((mkRat (110239) 1000000))⟩,
    ⟨258, true, ((mkRat (238813) 1000000))⟩,
    ⟨25, true, ((mkRat (38123) 200000))⟩,
    ⟨16, false, ((mkRat (653189) 1000000))⟩,
    ⟨28, true, ((mkRat (130607) 250000))⟩,
    ⟨35, true, ((mkRat (305777) 1000000))⟩,
    ⟨358, false, ((mkRat (278239) 500000))⟩,
    ⟨89, true, ((mkRat (296239) 1000000))⟩,
    ⟨348, true, ((mkRat (148257) 500000))⟩,
    ⟨459, true, ((mkRat (166717) 1000000))⟩,
    ⟨345, true, ((mkRat (255581) 1000000))⟩,
    ⟨16, false, ((mkRat (12901) 20000))⟩,
    ⟨136, true, ((mkRat (166863) 1000000))⟩,
    ⟨346, true, ((mkRat (6323) 31250))⟩,
    ⟨15, true, ((mkRat (20633) 125000))⟩,
    ⟨45, true, ((mkRat (7363) 50000))⟩,
    ⟨39, false, ((mkRat (8844) 15625))⟩,
    ⟨149, true, ((mkRat (1684) 15625))⟩,
    ⟨489, true, ((mkRat (22357) 200000))⟩,
    ⟨368, false, ((mkRat (102733) 250000))⟩,
    ⟨12, true, ((mkRat (448679) 1000000))⟩,
    ⟨49, true, ((mkRat (406977) 1000000))⟩,
    ⟨123, true, ((mkRat (352863) 1000000))⟩,
    ⟨348, true, ((mkRat (59557) 200000))⟩,
    ⟨138, true, ((mkRat (162901) 500000))⟩,
    ⟨48, true, ((mkRat (20569) 100000))⟩,
    ⟨489, true, ((mkRat (57771) 500000))⟩,
    ⟨135, true, ((mkRat (21311) 100000))⟩,
    ⟨56, true, ((mkRat (15387) 125000))⟩,
    ⟨258, true, ((mkRat (122613) 500000))⟩,
    ⟨589, true, ((mkRat (113233) 1000000))⟩,
    ⟨25, true, ((mkRat (97389) 500000))⟩,
    ⟨28, true, ((mkRat (133251) 250000))⟩,
    ⟨35, true, ((mkRat (38637) 125000))⟩,
    ⟨358, false, ((mkRat (553159) 1000000))⟩,
    ⟨89, true, ((mkRat (299233) 1000000))⟩,
    ⟨348, true, ((mkRat (150771) 500000))⟩,
    ⟨459, true, ((mkRat (21423) 125000))⟩,
    ⟨345, true, ((mkRat (64417) 250000))⟩,
    ⟨136, true, ((mkRat (167099) 1000000))⟩,
    ⟨346, true, ((mkRat (202721) 1000000))⟩,
    ⟨15, true, ((mkRat (83061) 500000))⟩,
    ⟨45, true, ((mkRat (148609) 1000000))⟩,
    ⟨39, false, ((mkRat (281511) 500000))⟩,
    ⟨149, true, ((mkRat (4317) 40000))⟩,
    ⟨368, false, ((mkRat (40921) 100000))⟩,
    ⟨12, true, ((mkRat (4539) 10000))⟩,
    ⟨49, true, ((mkRat (412993) 1000000))⟩,
    ⟨123, true, ((mkRat (353099) 1000000))⟩,
    ⟨138, true, ((mkRat (328437) 1000000))⟩,
    ⟨48, true, ((mkRat (103549) 500000))⟩,
    ⟨489, true, ((mkRat (23529) 200000))⟩,
    ⟨135, true, ((mkRat (106567) 500000))⟩,
    ⟨56, true, ((mkRat (7771) 62500))⟩,
    ⟨258, true, ((mkRat (61819) 250000))⟩,
    ⟨589, true, ((mkRat (11499) 100000))⟩,
    ⟨25, true, ((mkRat (198467) 1000000))⟩,
    ⟨28, true, ((mkRat (538743) 1000000))⟩,
    ⟨35, true, ((mkRat (4849) 15625))⟩,
    ⟨358, false, ((mkRat (551919) 1000000))⟩,
    ⟨89, true, ((mkRat (30099) 100000))⟩,
    ⟨348, true, ((mkRat (60729) 200000))⟩,
    ⟨459, true, ((mkRat (172869) 1000000))⟩,
    ⟨345, true, ((mkRat (64467) 250000))⟩,
    ⟨136, true, ((mkRat (2611) 15625))⟩,
    ⟨346, true, ((mkRat (101379) 500000))⟩,
    ⟨15, true, ((mkRat (83259) 500000))⟩,
    ⟨45, true, ((mkRat (149333) 1000000))⟩,
    ⟨39, false, ((mkRat (112253) 200000))⟩,
    ⟨149, true, ((mkRat (108013) 1000000))⟩,
    ⟨368, false, ((mkRat (408567) 1000000))⟩,
    ⟨12, true, ((mkRat (91597) 200000))⟩,
    ⟨49, true, ((mkRat (207601) 500000))⟩,
    ⟨123, true, ((mkRat (22069) 62500))⟩,
    ⟨138, true, ((mkRat (41239) 125000))⟩,
    ⟨48, true, ((mkRat (103943) 500000))⟩,
    ⟨489, true, ((mkRat (11867) 100000))⟩,
    ⟨135, true, ((mkRat (42627) 200000))⟩,
    ⟨56, true, ((mkRat (12511) 100000))⟩,
    ⟨258, true, ((mkRat (124463) 500000))⟩,
    ⟨589, true, ((mkRat (57853) 500000))⟩,
    ⟨25, true, ((mkRat (100231) 500000))⟩,
    ⟨28, true, ((mkRat (135597) 250000))⟩,
    ⟨35, true, ((mkRat (31111) 100000))⟩,
    ⟨358, false, ((mkRat (110229) 200000))⟩,
    ⟨89, true, ((mkRat (150853) 500000))⟩,
    ⟨348, true, ((mkRat (30467) 100000))⟩,
    ⟨459, true, ((mkRat (43357) 250000))⟩,
    ⟨345, true, ((mkRat (64479) 250000))⟩,
    ⟨346, true, ((mkRat (202767) 1000000))⟩,
    ⟨15, true, ((mkRat (41691) 250000))⟩,
    ⟨45, true, ((mkRat (74879) 500000))⟩,
    ⟨39, false, ((mkRat (560549) 1000000))⟩,
    ⟨149, true, ((mkRat (108049) 1000000))⟩,
    ⟨368, false, ((mkRat (81633) 200000))⟩,
    ⟨12, true, ((mkRat (230113) 500000))⟩,
    ⟨49, true, ((mkRat (208093) 500000))⟩,
    ⟨138, true, ((mkRat (33063) 100000))⟩,
    ⟨48, true, ((mkRat (20827) 100000))⟩,
    ⟨489, true, ((mkRat (1861) 15625))⟩,
    ⟨56, true, ((mkRat (31387) 250000))⟩,
    ⟨258, true, ((mkRat (49961) 200000))⟩,
    ⟨589, true, ((mkRat (116003) 1000000))⟩,
    ⟨25, true, ((mkRat (20169) 100000))⟩,
    ⟨28, true, ((mkRat (108899) 200000))⟩,
    ⟨35, true, ((mkRat (77887) 250000))⟩,
    ⟨358, false, ((mkRat (550707) 1000000))⟩,
    ⟨89, true, ((mkRat (302003) 1000000))⟩,
    ⟨348, true, ((mkRat (19069) 62500))⟩,
    ⟨459, true, ((mkRat (86839) 500000))⟩,
    ⟨345, true, ((mkRat (128971) 500000))⟩,
    ⟨346, true, ((mkRat (202771) 1000000))⟩,
    ⟨15, true, ((mkRat (20863) 125000))⟩,
    ⟨45, true, ((mkRat (74989) 500000))⟩,
    ⟨39, false, ((mkRat (140063) 250000))⟩,
    ⟨149, true, ((mkRat (108063) 1000000))⟩,
    ⟨368, false, ((mkRat (203969) 500000))⟩,
    ⟨12, true, ((mkRat (230797) 500000))⟩,
    ⟨49, true, ((mkRat (26041) 62500))⟩,
    ⟨138, true, ((mkRat (66187) 200000))⟩,
    ⟨48, true, ((mkRat (13027) 62500))⟩,
    ⟨489, true, ((mkRat (23859) 200000))⟩,
    ⟨56, true, ((mkRat (12581) 100000))⟩,
    ⟨258, true, ((mkRat (125159) 500000))⟩,
    ⟨589, true, ((mkRat (116129) 1000000))⟩,
    ⟨25, true, ((mkRat (202399) 1000000))⟩,
    ⟨28, true, ((mkRat (545717) 1000000))⟩,
    ⟨35, true, ((mkRat (31181) 100000))⟩,
    ⟨358, false, ((mkRat (110089) 200000))⟩,
    ⟨89, true, ((mkRat (302129) 1000000))⟩,
    ⟨348, true, ((mkRat (61059) 200000))⟩,
    ⟨459, true, ((mkRat (173797) 1000000))⟩,
    ⟨345, true, ((mkRat (64489) 250000))⟩,
    ⟨346, true, ((mkRat (101387) 500000))⟩,
    ⟨15, true, ((mkRat (41747) 250000))⟩,
    ⟨45, true, ((mkRat (18761) 125000))⟩,
    ⟨39, false, ((mkRat (280063) 500000))⟩,
    ⟨149, true, ((mkRat (10807) 100000))⟩,
    ⟨368, false, ((mkRat (203901) 500000))⟩,
    ⟨12, true, ((mkRat (462387) 1000000))⟩,
    ⟨49, true, ((mkRat (83377) 200000))⟩,
    ⟨138, true, ((mkRat (331069) 1000000))⟩,
    ⟨48, true, ((mkRat (26063) 125000))⟩,
    ⟨489, true, ((mkRat (5969) 50000))⟩,
    ⟨56, true, ((mkRat (125963) 1000000))⟩,
    ⟨258, true, ((mkRat (50121) 200000))⟩,
    ⟨589, true, ((mkRat (23237) 200000))⟩,
    ⟨25, true, ((mkRat (202811) 1000000))⟩,
    ⟨28, true, ((mkRat (34151) 62500))⟩,
    ⟨35, true, ((mkRat (311963) 1000000))⟩,
    ⟨358, false, ((mkRat (137573) 250000))⟩,
    ⟨89, true, ((mkRat (60437) 200000))⟩,
    ⟨348, true, ((mkRat (15269) 50000))⟩,
    ⟨459, true, ((mkRat (34771) 200000))⟩,
    ⟨345, true, ((mkRat (51593) 200000))⟩,
    ⟨346, true, ((mkRat (25347) 125000))⟩,
    ⟨15, true, ((mkRat (41759) 250000))⟩,
    ⟨45, true, ((mkRat (30029) 200000))⟩,
    ⟨39, false, ((mkRat (56007) 100000))⟩,
    ⟨149, true, ((mkRat (13509) 125000))⟩,
    ⟨368, false, ((mkRat (407723) 1000000))⟩,
    ⟨12, true, ((mkRat (462847) 1000000))⟩,
    ⟨46, false, ((mkRat (69383) 100000))⟩,
    ⟨49, true, ((mkRat (417) 1000))⟩,
    ⟨138, true, ((mkRat (41391) 125000))⟩,
    ⟨48, true, ((mkRat (26067) 125000))⟩,
    ⟨489, true, ((mkRat (119421) 1000000))⟩,
    ⟨56, true, ((mkRat (31513) 250000))⟩,
    ⟨258, true, ((mkRat (15673) 62500))⟩,
    ⟨589, true, ((mkRat (11621) 100000))⟩,
    ⟨25, true, ((mkRat (203047) 1000000))⟩,
    ⟨28, true, ((mkRat (109363) 200000))⟩,
    ⟨35, true, ((mkRat (78013) 250000))⟩,
    ⟨358, false, ((mkRat (550203) 1000000))⟩,
    ⟨89, true, ((mkRat (30221) 100000))⟩,
    ⟨348, true, ((mkRat (305421) 1000000))⟩,
    ⟨459, true, ((mkRat (43471) 250000))⟩,
    ⟨345, true, ((mkRat (25797) 100000))⟩,
    ⟨15, true, ((mkRat (33413) 200000))⟩,
    ⟨45, true, ((mkRat (6007) 40000))⟩,
    ⟨39, false, ((mkRat (112009) 200000))⟩,
    ⟨368, false, ((mkRat (101919) 250000))⟩,
    ⟨12, true, ((mkRat (57889) 125000))⟩,
    ⟨49, true, ((mkRat (417059) 1000000))⟩,
    ⟨138, true, ((mkRat (331157) 1000000))⟩,
    ⟨489, true, ((mkRat (1493) 12500))⟩,
    ⟨56, true, ((mkRat (15763) 125000))⟩,
    ⟨258, true, ((mkRat (12543) 50000))⟩,
    ⟨589, true, ((mkRat (58111) 500000))⟩,
    ⟨25, true, ((mkRat (101591) 500000))⟩,
    ⟨568, true, ((mkRat (160791) 1000000))⟩,
    ⟨28, true, ((mkRat (273521) 500000))⟩,
    ⟨35, true, ((mkRat (39013) 125000))⟩,
    ⟨68, true, ((mkRat (75979) 200000))⟩,
    ⟨89, true, ((mkRat (151111) 500000))⟩,
    ⟨348, true, ((mkRat (1909) 6250))⟩]
theorem bittt_node_rmpppmmpmpStage0Records_eq : bittt_node_rmpppmmpmpStage0Records = bittt_node_rmpppmmpmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmpmpStage0Area0_checked :
    bittt_node_rmpppmmpmpStage0.area.checkSlice .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts5 bittt_node_rmpppmmpmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage0Area1_checked :
    bittt_node_rmpppmmpmpStage0.area.checkSlice .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts5 bittt_node_rmpppmmpmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage0Area2_checked :
    bittt_node_rmpppmmpmpStage0.area.checkSlice .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts5 bittt_node_rmpppmmpmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage0Area3_checked :
    bittt_node_rmpppmmpmpStage0.area.checkSlice .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts5 bittt_node_rmpppmmpmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage0Area4_checked :
    bittt_node_rmpppmmpmpStage0.area.checkSlice .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts5 bittt_node_rmpppmmpmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage0Area5_checked :
    bittt_node_rmpppmmpmpStage0.area.checkSlice .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts5 bittt_node_rmpppmmpmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage0Area6_checked :
    bittt_node_rmpppmmpmpStage0.area.checkSlice .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts5 bittt_node_rmpppmmpmpStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage0Area7_checked :
    bittt_node_rmpppmmpmpStage0.area.checkSlice .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts5 bittt_node_rmpppmmpmpStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage0Area8_checked :
    bittt_node_rmpppmmpmpStage0.area.checkSlice .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts5 bittt_node_rmpppmmpmpStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage0Area9_checked :
    bittt_node_rmpppmmpmpStage0.area.checkSlice .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts5 bittt_node_rmpppmmpmpStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage0Area10_checked :
    bittt_node_rmpppmmpmpStage0.area.checkSlice .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts5 bittt_node_rmpppmmpmpStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage0Area11_checked :
    bittt_node_rmpppmmpmpStage0.area.checkSlice .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts5 bittt_node_rmpppmmpmpStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage0Area12_checked :
    bittt_node_rmpppmmpmpStage0.area.checkSlice .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts5 bittt_node_rmpppmmpmpStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage0Area13_checked :
    bittt_node_rmpppmmpmpStage0.area.checkSlice .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts5 bittt_node_rmpppmmpmpStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage0Area14_checked :
    bittt_node_rmpppmmpmpStage0.area.checkSlice .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts5 bittt_node_rmpppmmpmpStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage0Area15_checked :
    bittt_node_rmpppmmpmpStage0.area.checkSlice .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts5 bittt_node_rmpppmmpmpStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage0Area16_checked :
    bittt_node_rmpppmmpmpStage0.area.checkSlice .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts5 bittt_node_rmpppmmpmpStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage0Area17_checked :
    bittt_node_rmpppmmpmpStage0.area.checkSlice .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts5 bittt_node_rmpppmmpmpStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage0Area18_checked :
    bittt_node_rmpppmmpmpStage0.area.checkSlice .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts5 bittt_node_rmpppmmpmpStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage0Area19_checked :
    bittt_node_rmpppmmpmpStage0.area.checkSlice .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts5 bittt_node_rmpppmmpmpStage0Records (228,11) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage0Area_checked :
    bittt_node_rmpppmmpmpStage0.area.check .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmpmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 11)] bittt_node_rmpppmmpmpStage0Records_eq (by decide +kernel) bittt_node_rmpppmmpmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmpmpStage0Area0_checked, bittt_node_rmpppmmpmpStage0Area1_checked, bittt_node_rmpppmmpmpStage0Area2_checked, bittt_node_rmpppmmpmpStage0Area3_checked, bittt_node_rmpppmmpmpStage0Area4_checked, bittt_node_rmpppmmpmpStage0Area5_checked, bittt_node_rmpppmmpmpStage0Area6_checked, bittt_node_rmpppmmpmpStage0Area7_checked, bittt_node_rmpppmmpmpStage0Area8_checked, bittt_node_rmpppmmpmpStage0Area9_checked, bittt_node_rmpppmmpmpStage0Area10_checked, bittt_node_rmpppmmpmpStage0Area11_checked, bittt_node_rmpppmmpmpStage0Area12_checked, bittt_node_rmpppmmpmpStage0Area13_checked, bittt_node_rmpppmmpmpStage0Area14_checked, bittt_node_rmpppmmpmpStage0Area15_checked, bittt_node_rmpppmmpmpStage0Area16_checked, bittt_node_rmpppmmpmpStage0Area17_checked, bittt_node_rmpppmmpmpStage0Area18_checked, bittt_node_rmpppmmpmpStage0Area19_checked]

theorem bittt_node_rmpppmmpmpStage0Factors0_checked :
    (listSlice bittt_node_rmpppmmpmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts5 bittt_node_rmpppmmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage0Factors1_checked :
    (listSlice bittt_node_rmpppmmpmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts5 bittt_node_rmpppmmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage0Factors2_checked :
    (listSlice bittt_node_rmpppmmpmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts5 bittt_node_rmpppmmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage0Factors_checked : bittt_node_rmpppmmpmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts5 bittt_node_rmpppmmpmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmpmpStage0Factors0_checked, bittt_node_rmpppmmpmpStage0Factors1_checked, bittt_node_rmpppmmpmpStage0Factors2_checked]

def bittt_node_rmpppmmpmpStage0CutData1 : List Cut := (bittt_node_rmpppmmpmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmpmpStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (911901) 1000000)), ((mkRat (273521) 500000), (mkRat (911901) 1000000)), ((mkRat (3187) 31250), (mkRat (198233) 500000)), ((mkRat (3187) 31250), (mkRat (198233) 500000)), ((mkRat (47277) 200000), (mkRat (82287) 200000)), ((mkRat (3267) 10000), (mkRat (573749) 1000000)), ((mkRat (425041) 1000000), (mkRat (867061) 1000000)), ((mkRat (34081) 250000), (mkRat (102929) 250000)), ((mkRat (124323) 200000), 1), ((mkRat (103167) 250000), (mkRat (438397) 500000)), ((mkRat (43889) 100000), (mkRat (856467) 1000000)), ((mkRat (867759) 1000000), 1), ((mkRat (18407) 40000), (mkRat (436403) 500000)), ((mkRat (187173) 500000), (mkRat (169109) 200000))]
theorem bittt_node_rmpppmmpmpStage0Cut1_checked : fastRefineBox (bittt_node_rmpppmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0CutData1 = some bittt_node_rmpppmmpmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmpmpStage0CutData2 : List Cut := (bittt_node_rmpppmmpmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmpmpStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (911803) 1000000)), ((mkRat (273521) 500000), (mkRat (911901) 1000000)), ((mkRat (3187) 31250), (mkRat (198233) 500000)), ((mkRat (3187) 31250), (mkRat (198233) 500000)), ((mkRat (47277) 200000), (mkRat (82287) 200000)), ((mkRat (3267) 10000), (mkRat (573459) 1000000)), ((mkRat (425041) 1000000), (mkRat (867061) 1000000)), ((mkRat (34081) 250000), (mkRat (102929) 250000)), ((mkRat (124323) 200000), 1), ((mkRat (103167) 250000), (mkRat (876737) 1000000)), ((mkRat (442111) 1000000), (mkRat (856467) 1000000)), ((mkRat (867759) 1000000), 1), ((mkRat (18407) 40000), (mkRat (436403) 500000)), ((mkRat (187173) 500000), (mkRat (841693) 1000000))]
theorem bittt_node_rmpppmmpmpStage0Cut2_checked : fastRefineBox (bittt_node_rmpppmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmpStage0CutBox1 bittt_node_rmpppmmpmpStage0CutData2 = some bittt_node_rmpppmmpmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmpmpStage0CutData3 : List Cut := (bittt_node_rmpppmmpmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmpmpStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (911803) 1000000)), ((mkRat (273521) 500000), (mkRat (911901) 1000000)), ((mkRat (3187) 31250), (mkRat (198233) 500000)), ((mkRat (3187) 31250), (mkRat (198233) 500000)), ((mkRat (120821) 500000), (mkRat (82287) 200000)), ((mkRat (336211) 1000000), (mkRat (573459) 1000000)), ((mkRat (425041) 1000000), (mkRat (867061) 1000000)), ((mkRat (136347) 1000000), (mkRat (102839) 250000)), ((mkRat (124323) 200000), 1), ((mkRat (103167) 250000), (mkRat (876737) 1000000)), ((mkRat (442111) 1000000), (mkRat (856467) 1000000)), ((mkRat (867759) 1000000), 1), ((mkRat (18407) 40000), (mkRat (173271) 200000)), ((mkRat (187173) 500000), (mkRat (841693) 1000000))]
theorem bittt_node_rmpppmmpmpStage0Cut3_checked : fastRefineBox (bittt_node_rmpppmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmpStage0CutBox2 bittt_node_rmpppmmpmpStage0CutData3 = some bittt_node_rmpppmmpmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmpmpStage0CutData4 : List Cut := (bittt_node_rmpppmmpmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmpmpStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (911803) 1000000)), ((mkRat (273521) 500000), (mkRat (911803) 1000000)), ((mkRat (3187) 31250), (mkRat (396443) 1000000)), ((mkRat (3187) 31250), (mkRat (198233) 500000)), ((mkRat (120821) 500000), (mkRat (82287) 200000)), ((mkRat (336211) 1000000), (mkRat (573459) 1000000)), ((mkRat (17607) 40000), (mkRat (856919) 1000000)), ((mkRat (136347) 1000000), (mkRat (102839) 250000)), ((mkRat (124323) 200000), 1), ((mkRat (103167) 250000), (mkRat (876737) 1000000)), ((mkRat (442111) 1000000), (mkRat (856467) 1000000)), ((mkRat (867759) 1000000), 1), ((mkRat (116931) 250000), (mkRat (173271) 200000)), ((mkRat (187173) 500000), (mkRat (841693) 1000000))]
theorem bittt_node_rmpppmmpmpStage0Cut4_checked : fastRefineBox (bittt_node_rmpppmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmpStage0CutBox3 bittt_node_rmpppmmpmpStage0CutData4 = some bittt_node_rmpppmmpmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmpmpStage0CutData5 : List Cut := (bittt_node_rmpppmmpmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmpmpStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (911803) 1000000)), ((mkRat (273521) 500000), (mkRat (911803) 1000000)), ((mkRat (3187) 31250), (mkRat (396443) 1000000)), ((mkRat (3187) 31250), (mkRat (396443) 1000000)), ((mkRat (120821) 500000), (mkRat (401839) 1000000)), ((mkRat (336211) 1000000), (mkRat (573459) 1000000)), ((mkRat (17607) 40000), (mkRat (856919) 1000000)), ((mkRat (136347) 1000000), (mkRat (102839) 250000)), ((mkRat (62169) 100000), 1), ((mkRat (103167) 250000), (mkRat (876737) 1000000)), ((mkRat (442111) 1000000), (mkRat (171273) 200000)), ((mkRat (867759) 1000000), 1), ((mkRat (116931) 250000), (mkRat (173271) 200000)), ((mkRat (7871) 20000), (mkRat (841693) 1000000))]
theorem bittt_node_rmpppmmpmpStage0Cut5_checked : fastRefineBox (bittt_node_rmpppmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmpStage0CutBox4 bittt_node_rmpppmmpmpStage0CutData5 = some bittt_node_rmpppmmpmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmpmpStage0CutData6 : List Cut := (bittt_node_rmpppmmpmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmpmpStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (911803) 1000000)), ((mkRat (273521) 500000), (mkRat (911803) 1000000)), ((mkRat (20399) 200000), (mkRat (396443) 1000000)), ((mkRat (20399) 200000), (mkRat (396443) 1000000)), ((mkRat (120821) 500000), (mkRat (401839) 1000000)), ((mkRat (336211) 1000000), (mkRat (573459) 1000000)), ((mkRat (17607) 40000), (mkRat (856919) 1000000)), ((mkRat (136347) 1000000), (mkRat (102839) 250000)), ((mkRat (62169) 100000), 1), ((mkRat (412683) 1000000), (mkRat (876737) 1000000)), ((mkRat (221063) 500000), (mkRat (171273) 200000)), ((mkRat (868093) 1000000), 1), ((mkRat (116931) 250000), (mkRat (173271) 200000)), ((mkRat (7871) 20000), (mkRat (841693) 1000000))]
theorem bittt_node_rmpppmmpmpStage0Cut6_checked : fastRefineBox (bittt_node_rmpppmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmpStage0CutBox5 bittt_node_rmpppmmpmpStage0CutData6 = some bittt_node_rmpppmmpmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmpmpStage0CutData7 : List Cut := (bittt_node_rmpppmmpmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmpmpStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (911493) 1000000)), ((mkRat (273521) 500000), (mkRat (911803) 1000000)), ((mkRat (20399) 200000), (mkRat (396443) 1000000)), ((mkRat (20399) 200000), (mkRat (396443) 1000000)), ((mkRat (120821) 500000), (mkRat (401839) 1000000)), ((mkRat (336211) 1000000), (mkRat (283969) 500000)), ((mkRat (17607) 40000), (mkRat (856919) 1000000)), ((mkRat (136347) 1000000), (mkRat (102839) 250000)), ((mkRat (62169) 100000), 1), ((mkRat (412683) 1000000), (mkRat (876719) 1000000)), ((mkRat (221063) 500000), (mkRat (171273) 200000)), ((mkRat (868093) 1000000), 1), ((mkRat (116931) 250000), (mkRat (212451) 250000)), ((mkRat (7871) 20000), (mkRat (84167) 100000))]
theorem bittt_node_rmpppmmpmpStage0Cut7_checked : fastRefineBox (bittt_node_rmpppmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmpStage0CutBox6 bittt_node_rmpppmmpmpStage0CutData7 = some bittt_node_rmpppmmpmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmpmpStage0CutData8 : List Cut := (bittt_node_rmpppmmpmpStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmpmpStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (911493) 1000000)), ((mkRat (273521) 500000), (mkRat (911803) 1000000)), ((mkRat (20399) 200000), (mkRat (396443) 1000000)), ((mkRat (20399) 200000), (mkRat (396443) 1000000)), ((mkRat (48377) 200000), (mkRat (401839) 1000000)), ((mkRat (1347) 4000), (mkRat (283969) 500000)), ((mkRat (17607) 40000), (mkRat (852991) 1000000)), ((mkRat (27579) 200000), (mkRat (401471) 1000000)), ((mkRat (62169) 100000), 1), ((mkRat (412683) 1000000), (mkRat (876719) 1000000)), ((mkRat (221063) 500000), (mkRat (171273) 200000)), ((mkRat (868093) 1000000), 1), ((mkRat (116931) 250000), (mkRat (212451) 250000)), ((mkRat (7871) 20000), (mkRat (84167) 100000))]
theorem bittt_node_rmpppmmpmpStage0Cut8_checked : fastRefineBox (bittt_node_rmpppmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmpStage0CutBox7 bittt_node_rmpppmmpmpStage0CutData8 = some bittt_node_rmpppmmpmpStage0CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmpmpStage0CutData9 : List Cut := (bittt_node_rmpppmmpmpStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmpmpStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (911493) 1000000)), ((mkRat (273521) 500000), (mkRat (911493) 1000000)), ((mkRat (20399) 200000), (mkRat (396443) 1000000)), ((mkRat (20399) 200000), (mkRat (396443) 1000000)), ((mkRat (48377) 200000), (mkRat (399983) 1000000)), ((mkRat (1347) 4000), (mkRat (283969) 500000)), ((mkRat (440861) 1000000), (mkRat (852991) 1000000)), ((mkRat (27579) 200000), (mkRat (401471) 1000000)), ((mkRat (62169) 100000), 1), ((mkRat (412683) 1000000), (mkRat (876719) 1000000)), ((mkRat (221063) 500000), (mkRat (171211) 200000)), ((mkRat (868093) 1000000), 1), ((mkRat (23811) 50000), (mkRat (212451) 250000)), ((mkRat (7871) 20000), (mkRat (84167) 100000))]
theorem bittt_node_rmpppmmpmpStage0Cut9_checked : fastRefineBox (bittt_node_rmpppmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmpStage0CutBox8 bittt_node_rmpppmmpmpStage0CutData9 = some bittt_node_rmpppmmpmpStage0CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmpmpStage0CutData10 : List Cut := (bittt_node_rmpppmmpmpStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmpppmmpmpStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (911493) 1000000)), ((mkRat (273521) 500000), (mkRat (911493) 1000000)), ((mkRat (10203) 100000), (mkRat (396443) 1000000)), ((mkRat (10203) 100000), (mkRat (396443) 1000000)), ((mkRat (48377) 200000), (mkRat (399983) 1000000)), ((mkRat (1347) 4000), (mkRat (283969) 500000)), ((mkRat (440861) 1000000), (mkRat (852991) 1000000)), ((mkRat (27579) 200000), (mkRat (401471) 1000000)), ((mkRat (621753) 1000000), 1), ((mkRat (412683) 1000000), (mkRat (876719) 1000000)), ((mkRat (221063) 500000), (mkRat (171211) 200000)), ((mkRat (86811) 100000), 1), ((mkRat (23811) 50000), (mkRat (212451) 250000)), ((mkRat (203089) 500000), (mkRat (84167) 100000))]
theorem bittt_node_rmpppmmpmpStage0Cut10_checked : fastRefineBox (bittt_node_rmpppmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmpStage0CutBox9 bittt_node_rmpppmmpmpStage0CutData10 = some bittt_node_rmpppmmpmpStage0CutBox10 := by
  decide +kernel

def bittt_node_rmpppmmpmpStage0CutData11 : List Cut := (bittt_node_rmpppmmpmpStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmpppmmpmpStage0CutBox11 : Box := [((mkRat (347) 500), (mkRat (911419) 1000000)), ((mkRat (273521) 500000), (mkRat (911493) 1000000)), ((mkRat (10203) 100000), (mkRat (396443) 1000000)), ((mkRat (10203) 100000), (mkRat (396443) 1000000)), ((mkRat (48377) 200000), (mkRat (399983) 1000000)), ((mkRat (1347) 4000), (mkRat (141881) 250000)), ((mkRat (440861) 1000000), (mkRat (852991) 1000000)), ((mkRat (27579) 200000), (mkRat (401471) 1000000)), ((mkRat (621753) 1000000), 1), ((mkRat (41273) 100000), (mkRat (438331) 500000)), ((mkRat (221087) 500000), (mkRat (171211) 200000)), ((mkRat (86811) 100000), 1), ((mkRat (23811) 50000), (mkRat (212451) 250000)), ((mkRat (203089) 500000), (mkRat (84167) 100000))]
theorem bittt_node_rmpppmmpmpStage0Cut11_checked : fastRefineBox (bittt_node_rmpppmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmpStage0CutBox10 bittt_node_rmpppmmpmpStage0CutData11 = some bittt_node_rmpppmmpmpStage0CutBox11 := by
  decide +kernel

def bittt_node_rmpppmmpmpStage0CutData12 : List Cut := (bittt_node_rmpppmmpmpStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmpppmmpmpStage0CutBox12 : Box := [((mkRat (347) 500), (mkRat (911419) 1000000)), ((mkRat (273521) 500000), (mkRat (911493) 1000000)), ((mkRat (10203) 100000), (mkRat (396443) 1000000)), ((mkRat (10203) 100000), (mkRat (396443) 1000000)), ((mkRat (48377) 200000), (mkRat (399983) 1000000)), ((mkRat (336783) 1000000), (mkRat (141881) 250000)), ((mkRat (440861) 1000000), (mkRat (852991) 1000000)), ((mkRat (137981) 1000000), (mkRat (400873) 1000000)), ((mkRat (621753) 1000000), 1), ((mkRat (41273) 100000), (mkRat (438331) 500000)), ((mkRat (221087) 500000), (mkRat (171211) 200000)), ((mkRat (86811) 100000), 1), ((mkRat (23811) 50000), (mkRat (847679) 1000000)), ((mkRat (203089) 500000), (mkRat (841597) 1000000))]
theorem bittt_node_rmpppmmpmpStage0Cut12_checked : fastRefineBox (bittt_node_rmpppmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmpStage0CutBox11 bittt_node_rmpppmmpmpStage0CutData12 = some bittt_node_rmpppmmpmpStage0CutBox12 := by
  decide +kernel

def bittt_node_rmpppmmpmpStage0CutData13 : List Cut := (bittt_node_rmpppmmpmpStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmpppmmpmpStage0CutBox13 : Box := [((mkRat (347) 500), (mkRat (911419) 1000000)), ((mkRat (273521) 500000), (mkRat (911419) 1000000)), ((mkRat (10203) 100000), (mkRat (396443) 1000000)), ((mkRat (10203) 100000), (mkRat (396443) 1000000)), ((mkRat (60479) 250000), (mkRat (399983) 1000000)), ((mkRat (336783) 1000000), (mkRat (141881) 250000)), ((mkRat (220453) 500000), (mkRat (426377) 500000)), ((mkRat (137981) 1000000), (mkRat (400873) 1000000)), ((mkRat (621753) 1000000), 1), ((mkRat (41273) 100000), (mkRat (438331) 500000)), ((mkRat (221087) 500000), (mkRat (171211) 200000)), ((mkRat (86811) 100000), 1), ((mkRat (481823) 1000000), (mkRat (847679) 1000000)), ((mkRat (203089) 500000), (mkRat (841597) 1000000))]
theorem bittt_node_rmpppmmpmpStage0Cut13_checked : fastRefineBox (bittt_node_rmpppmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmpStage0CutBox12 bittt_node_rmpppmmpmpStage0CutData13 = some bittt_node_rmpppmmpmpStage0CutBox13 := by
  decide +kernel

def bittt_node_rmpppmmpmpStage0CutData14 : List Cut := (bittt_node_rmpppmmpmpStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmpppmmpmpStage0CutBox14 : Box := [((mkRat (347) 500), (mkRat (911419) 1000000)), ((mkRat (273521) 500000), (mkRat (911419) 1000000)), ((mkRat (10203) 100000), (mkRat (99103) 250000)), ((mkRat (10203) 100000), (mkRat (99103) 250000)), ((mkRat (60479) 250000), (mkRat (6247) 15625)), ((mkRat (336783) 1000000), (mkRat (141881) 250000)), ((mkRat (220453) 500000), (mkRat (426377) 500000)), ((mkRat (137981) 1000000), (mkRat (400873) 1000000)), ((mkRat (621753) 1000000), 1), ((mkRat (41273) 100000), (mkRat (438331) 500000)), ((mkRat (221087) 500000), (mkRat (855977) 1000000)), ((mkRat (86811) 100000), 1), ((mkRat (481823) 1000000), (mkRat (847679) 1000000)), ((mkRat (407679) 1000000), (mkRat (841597) 1000000))]
theorem bittt_node_rmpppmmpmpStage0Cut14_checked : fastRefineBox (bittt_node_rmpppmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmpStage0CutBox13 bittt_node_rmpppmmpmpStage0CutData14 = some bittt_node_rmpppmmpmpStage0CutBox14 := by
  decide +kernel

def bittt_node_rmpppmmpmpStage0CutData15 : List Cut := (bittt_node_rmpppmmpmpStage0.coordinate.updates.drop 70).take 1
def bittt_node_rmpppmmpmpStage0CutBox15 : Box := [((mkRat (347) 500), (mkRat (911419) 1000000)), ((mkRat (273521) 500000), (mkRat (911419) 1000000)), ((mkRat (10203) 100000), (mkRat (99103) 250000)), ((mkRat (10203) 100000), (mkRat (99103) 250000)), ((mkRat (60479) 250000), (mkRat (6247) 15625)), ((mkRat (336783) 1000000), (mkRat (141881) 250000)), ((mkRat (220453) 500000), (mkRat (426377) 500000)), ((mkRat (137981) 1000000), (mkRat (400873) 1000000)), ((mkRat (155457) 250000), 1), ((mkRat (41273) 100000), (mkRat (438331) 500000)), ((mkRat (221087) 500000), (mkRat (855977) 1000000)), ((mkRat (86811) 100000), 1), ((mkRat (481823) 1000000), (mkRat (847679) 1000000)), ((mkRat (407679) 1000000), (mkRat (841597) 1000000))]
theorem bittt_node_rmpppmmpmpStage0Cut15_checked : fastRefineBox (bittt_node_rmpppmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmpStage0CutBox14 bittt_node_rmpppmmpmpStage0CutData15 = some bittt_node_rmpppmmpmpStage0CutBox15 := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0.coordinate.updates = some bittt_node_rmpppmmpmpStage0.coordinate.final := by
  let chunks := bittt_node_rmpppmmpmpStage0CutData1 ++ (bittt_node_rmpppmmpmpStage0CutData2 ++ (bittt_node_rmpppmmpmpStage0CutData3 ++ (bittt_node_rmpppmmpmpStage0CutData4 ++ (bittt_node_rmpppmmpmpStage0CutData5 ++ (bittt_node_rmpppmmpmpStage0CutData6 ++ (bittt_node_rmpppmmpmpStage0CutData7 ++ (bittt_node_rmpppmmpmpStage0CutData8 ++ (bittt_node_rmpppmmpmpStage0CutData9 ++ (bittt_node_rmpppmmpmpStage0CutData10 ++ (bittt_node_rmpppmmpmpStage0CutData11 ++ (bittt_node_rmpppmmpmpStage0CutData12 ++ (bittt_node_rmpppmmpmpStage0CutData13 ++ (bittt_node_rmpppmmpmpStage0CutData14 ++ (bittt_node_rmpppmmpmpStage0CutData15))))))))))))))
  have hUpdates : chunks = bittt_node_rmpppmmpmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmpmpStage0CutBox15 = bittt_node_rmpppmmpmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmpStage0Input updates = some bittt_node_rmpppmmpmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmpmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmpmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmpmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmpmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmpmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmpmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmpmpStage0Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmpmpStage0Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmpmpStage0Cut9_checked (fastRefineBox_compose bittt_node_rmpppmmpmpStage0Cut10_checked (fastRefineBox_compose bittt_node_rmpppmmpmpStage0Cut11_checked (fastRefineBox_compose bittt_node_rmpppmmpmpStage0Cut12_checked (fastRefineBox_compose bittt_node_rmpppmmpmpStage0Cut13_checked (fastRefineBox_compose bittt_node_rmpppmmpmpStage0Cut14_checked (bittt_node_rmpppmmpmpStage0Cut15_checked))))))))))))))))

theorem bittt_node_rmpppmmpmpStage0Coordinate_checked :
    bittt_node_rmpppmmpmpStage0.coordinate.check .bittt bittt_node_rmpppmmpmpStage0Input bittt_node_rmpppmmpmpStage0Facts5 bittt_node_rmpppmmpmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmpmpStage0Factors_checked bittt_node_rmpppmmpmpStage0Cuts_checked

theorem bittt_node_rmpppmmpmpStage0_checked : bittt_node_rmpppmmpmpStage0.check .bittt bittt_node_rmpppmmpmpStage0Input (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmpmpStage0Signs_checked bittt_node_rmpppmmpmpStage0Area_checked (bittt_node_rmpppmmpmpStage0Records_eq ▸ bittt_node_rmpppmmpmpStage0Coordinate_checked)

def bittt_node_rmpppmmpmpStage1Input : Box := [((mkRat (347) 500), (mkRat (911419) 1000000)), ((mkRat (273521) 500000), (mkRat (911419) 1000000)), ((mkRat (10203) 100000), (mkRat (99103) 250000)), ((mkRat (10203) 100000), (mkRat (99103) 250000)), ((mkRat (60479) 250000), (mkRat (6247) 15625)), ((mkRat (336783) 1000000), (mkRat (141881) 250000)), ((mkRat (220453) 500000), (mkRat (426377) 500000)), ((mkRat (137981) 1000000), (mkRat (400873) 1000000)), ((mkRat (155457) 250000), 1), ((mkRat (41273) 100000), (mkRat (438331) 500000)), ((mkRat (221087) 500000), (mkRat (855977) 1000000)), ((mkRat (86811) 100000), 1), ((mkRat (481823) 1000000), (mkRat (847679) 1000000)), ((mkRat (407679) 1000000), (mkRat (841597) 1000000))]

def bittt_node_rmpppmmpmpStage1Facts0 : List SFact := (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmpppmmpmpStage1SignData1 : List SignStep := (bittt_node_rmpppmmpmpStage1.signs.drop 0).take 8
def bittt_node_rmpppmmpmpStage1Facts1 : List SFact := bittt_node_rmpppmmpmpStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpmpStage1Facts0
theorem bittt_node_rmpppmmpmpStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts0 bittt_node_rmpppmmpmpStage1SignData1 = some bittt_node_rmpppmmpmpStage1Facts1 := by
  decide +kernel

def bittt_node_rmpppmmpmpStage1SignData2 : List SignStep := (bittt_node_rmpppmmpmpStage1.signs.drop 8).take 8
def bittt_node_rmpppmmpmpStage1Facts2 : List SFact := bittt_node_rmpppmmpmpStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpmpStage1Facts1
theorem bittt_node_rmpppmmpmpStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts1 bittt_node_rmpppmmpmpStage1SignData2 = some bittt_node_rmpppmmpmpStage1Facts2 := by
  decide +kernel

def bittt_node_rmpppmmpmpStage1SignData3 : List SignStep := (bittt_node_rmpppmmpmpStage1.signs.drop 16).take 8
def bittt_node_rmpppmmpmpStage1Facts3 : List SFact := bittt_node_rmpppmmpmpStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpmpStage1Facts2
theorem bittt_node_rmpppmmpmpStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts2 bittt_node_rmpppmmpmpStage1SignData3 = some bittt_node_rmpppmmpmpStage1Facts3 := by
  decide +kernel

def bittt_node_rmpppmmpmpStage1SignData4 : List SignStep := (bittt_node_rmpppmmpmpStage1.signs.drop 24).take 8
def bittt_node_rmpppmmpmpStage1Facts4 : List SFact := bittt_node_rmpppmmpmpStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpmpStage1Facts3
theorem bittt_node_rmpppmmpmpStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts3 bittt_node_rmpppmmpmpStage1SignData4 = some bittt_node_rmpppmmpmpStage1Facts4 := by
  decide +kernel

def bittt_node_rmpppmmpmpStage1SignData5 : List SignStep := (bittt_node_rmpppmmpmpStage1.signs.drop 32).take 5
def bittt_node_rmpppmmpmpStage1Facts5 : List SFact := bittt_node_rmpppmmpmpStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpmpStage1Facts4
theorem bittt_node_rmpppmmpmpStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts4 bittt_node_rmpppmmpmpStage1SignData5 = some bittt_node_rmpppmmpmpStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts0 bittt_node_rmpppmmpmpStage1.signs = some bittt_node_rmpppmmpmpStage1Facts5 := by
  let chunks := bittt_node_rmpppmmpmpStage1SignData1 ++ (bittt_node_rmpppmmpmpStage1SignData2 ++ (bittt_node_rmpppmmpmpStage1SignData3 ++ (bittt_node_rmpppmmpmpStage1SignData4 ++ (bittt_node_rmpppmmpmpStage1SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmpmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts0 steps = some bittt_node_rmpppmmpmpStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmpmpStage1Signs1_checked (replaySigns_compose bittt_node_rmpppmmpmpStage1Signs2_checked (replaySigns_compose bittt_node_rmpppmmpmpStage1Signs3_checked (replaySigns_compose bittt_node_rmpppmmpmpStage1Signs4_checked (bittt_node_rmpppmmpmpStage1Signs5_checked)))))

theorem bittt_node_rmpppmmpmpStage1Seeds0_checked :
    (listSlice bittt_node_rmpppmmpmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Seeds1_checked :
    (listSlice bittt_node_rmpppmmpmpStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Seeds2_checked :
    (listSlice bittt_node_rmpppmmpmpStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Seeds3_checked :
    (listSlice bittt_node_rmpppmmpmpStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Seeds4_checked :
    (listSlice bittt_node_rmpppmmpmpStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Seeds5_checked :
    (listSlice bittt_node_rmpppmmpmpStage1.area.seeds (40,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Seeds_checked : bittt_node_rmpppmmpmpStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmpmpStage1Seeds0_checked, bittt_node_rmpppmmpmpStage1Seeds1_checked, bittt_node_rmpppmmpmpStage1Seeds2_checked, bittt_node_rmpppmmpmpStage1Seeds3_checked, bittt_node_rmpppmmpmpStage1Seeds4_checked, bittt_node_rmpppmmpmpStage1Seeds5_checked]

def bittt_node_rmpppmmpmpStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (20986213) 125000000))⟩,
    ⟨18, true, ((mkRat (76717189) 250000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (92117222943) 500000000000))⟩,
    ⟨34, true, ((mkRat (52678595391) 62500000000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (823) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (14112716421) 100000000000))⟩,
    ⟨139, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (830684593561) 1000000000000))⟩,
    ⟨13, false, ((mkRat (911419) 1000000))⟩,
    ⟨15, false, ((mkRat (5693634493) 15625000000))⟩,
    ⟨24, false, ((mkRat (911419) 1000000))⟩,
    ⟨28, false, ((mkRat (911419) 1000000))⟩,
    ⟨34, false, ((mkRat (9895898791) 10000000000))⟩,
    ⟨35, false, ((mkRat (13571032763) 25000000000))⟩,
    ⟨38, false, ((mkRat (47744249339) 50000000000))⟩,
    ⟨45, false, ((mkRat (36544603051) 100000000000))⟩,
    ⟨123, false, ((mkRat (314844270353) 500000000000))⟩,
    ⟨138, false, ((mkRat (81271270469) 100000000000))⟩,
    ⟨235, false, ((mkRat (11813129497) 31250000000))⟩,
    ⟨238, false, ((mkRat (30908058351) 62500000000))⟩,
    ⟨348, false, ((mkRat (67702178759) 100000000000))⟩,
    ⟨12, true, ((mkRat (111281) 250000))⟩,
    ⟨39, false, ((mkRat (116577) 200000))⟩,
    ⟨135, true, ((mkRat (67043) 500000))⟩,
    ⟨345, true, ((mkRat (209) 1250))⟩,
    ⟨138, true, ((mkRat (39129) 125000))⟩,
    ⟨136, true, ((mkRat (35467) 250000))⟩,
    ⟨346, true, ((mkRat (173043) 1000000))⟩,
    ⟨39, true, ((mkRat (7151) 31250))⟩,
    ⟨48, true, ((mkRat (199523) 1000000))⟩,
    ⟨489, true, ((mkRat (100951) 1000000))⟩,
    ⟨135, true, ((mkRat (12899) 62500))⟩,
    ⟨56, true, ((mkRat (60341) 500000))⟩,
    ⟨589, true, ((mkRat (3269) 31250))⟩,
    ⟨35, false, ((mkRat (268573) 500000))⟩,
    ⟨16, false, ((mkRat (676551) 1000000))⟩,
    ⟨49, true, ((mkRat (88243) 250000))⟩,
    ⟨35, true, ((mkRat (153341) 500000))⟩,
    ⟨358, false, ((mkRat (555203) 1000000))⟩,
    ⟨89, true, ((mkRat (18163) 62500))⟩,
    ⟨348, true, ((mkRat (286951) 1000000))⟩,
    ⟨238, true, ((mkRat (110559) 1000000))⟩,
    ⟨28, true, ((mkRat (527449) 1000000))⟩,
    ⟨258, true, ((mkRat (249471) 1000000))⟩,
    ⟨358, true, ((mkRat (365979) 1000000))⟩,
    ⟨459, true, ((mkRat (37967) 250000))⟩,
    ⟨345, true, ((mkRat (61377) 250000))⟩,
    ⟨136, true, ((mkRat (15589) 100000))⟩,
    ⟨35, false, ((mkRat (247953) 500000))⟩,
    ⟨45, true, ((mkRat (14617) 100000))⟩,
    ⟨258, false, ((mkRat (519163) 1000000))⟩,
    ⟨39, false, ((mkRat (571277) 1000000))⟩,
    ⟨149, true, ((mkRat (53823) 500000))⟩,
    ⟨489, true, ((mkRat (53381) 500000))⟩,
    ⟨56, true, ((mkRat (60387) 500000))⟩,
    ⟨368, false, ((mkRat (201843) 500000))⟩,
    ⟨35, true, ((mkRat (153387) 500000))⟩,
    ⟨49, true, ((mkRat (195519) 500000))⟩,
    ⟨123, true, ((mkRat (34189) 100000))⟩,
    ⟨348, true, ((mkRat (146381) 500000))⟩,
    ⟨45, true, ((mkRat (146189) 1000000))⟩,
    ⟨138, true, ((mkRat (322683) 1000000))⟩,
    ⟨139, true, ((mkRat (19571) 200000))⟩,
    ⟨136, true, ((mkRat (84427) 500000))⟩,
    ⟨346, true, ((mkRat (204107) 1000000))⟩,
    ⟨48, true, ((mkRat (204719) 1000000))⟩,
    ⟨489, true, ((mkRat (110967) 1000000))⟩,
    ⟨135, true, ((mkRat (212801) 1000000))⟩,
    ⟨56, true, ((mkRat (7799) 62500))⟩,
    ⟨589, true, ((mkRat (110763) 1000000))⟩,
    ⟨25, true, ((mkRat (200409) 1000000))⟩,
    ⟨12, true, ((mkRat (230649) 500000))⟩,
    ⟨16, false, ((mkRat (129913) 200000))⟩,
    ⟨28, true, ((mkRat (3393) 6250))⟩,
    ⟨35, true, ((mkRat (4856) 15625))⟩,
    ⟨358, false, ((mkRat (551101) 1000000))⟩,
    ⟨49, true, ((mkRat (391057) 1000000))⟩,
    ⟨89, true, ((mkRat (296763) 1000000))⟩,
    ⟨348, true, ((mkRat (296967) 1000000))⟩,
    ⟨238, true, ((mkRat (224837) 1000000))⟩,
    ⟨459, true, ((mkRat (33517) 200000))⟩,
    ⟨345, true, ((mkRat (257873) 1000000))⟩,
    ⟨16, false, ((mkRat (637909) 1000000))⟩,
    ⟨46, false, ((mkRat (343479) 500000))⟩,
    ⟨136, true, ((mkRat (170057) 1000000))⟩,
    ⟨346, true, ((mkRat (103213) 500000))⟩,
    ⟨45, true, ((mkRat (74359) 500000))⟩,
    ⟨258, false, ((mkRat (252059) 500000))⟩,
    ⟨39, false, ((mkRat (282561) 500000))⟩,
    ⟨149, true, ((mkRat (107957) 1000000))⟩,
    ⟨489, true, ((mkRat (11223) 100000))⟩,
    ⟨56, true, ((mkRat (125763) 1000000))⟩,
    ⟨368, false, ((mkRat (401603) 1000000))⟩,
    ⟨35, true, ((mkRat (311763) 1000000))⟩,
    ⟨49, true, ((mkRat (409303) 1000000))⟩,
    ⟨123, true, ((mkRat (356057) 1000000))⟩,
    ⟨348, true, ((mkRat (29823) 100000))⟩,
    ⟨45, true, ((mkRat (2327) 15625))⟩,
    ⟨138, true, ((mkRat (163259) 500000))⟩,
    ⟨48, true, ((mkRat (3231) 15625))⟩,
    ⟨489, true, ((mkRat (58097) 500000))⟩,
    ⟨135, true, ((mkRat (107123) 500000))⟩,
    ⟨56, true, ((mkRat (12791) 100000))⟩,
    ⟨258, true, ((mkRat (15607) 62500))⟩,
    ⟨589, true, ((mkRat (114099) 1000000))⟩,
    ⟨25, true, ((mkRat (102539) 500000))⟩,
    ⟨28, true, ((mkRat (54779) 100000))⟩,
    ⟨35, true, ((mkRat (31391) 100000))⟩,
    ⟨358, false, ((mkRat (21919) 40000))⟩,
    ⟨49, true, ((mkRat (409513) 1000000))⟩,
    ⟨89, true, ((mkRat (300099) 1000000))⟩,
    ⟨348, true, ((mkRat (151097) 500000))⟩,
    ⟨238, true, ((mkRat (119941) 500000))⟩,
    ⟨459, true, ((mkRat (172553) 1000000))⟩,
    ⟨345, true, ((mkRat (260617) 1000000))⟩,
    ⟨136, true, ((mkRat (21291) 125000))⟩,
    ⟨346, true, ((mkRat (10347) 50000))⟩,
    ⟨15, true, ((mkRat (168471) 1000000))⟩,
    ⟨45, true, ((mkRat (150067) 1000000))⟩,
    ⟨258, false, ((mkRat (499669) 1000000))⟩,
    ⟨39, false, ((mkRat (280893) 500000))⟩,
    ⟨149, true, ((mkRat (173) 1600))⟩,
    ⟨368, false, ((mkRat (80003) 200000))⟩,
    ⟨12, true, ((mkRat (466549) 1000000))⟩,
    ⟨13, true, ((mkRat (696627) 1000000))⟩,
    ⟨49, true, ((mkRat (20781) 50000))⟩,
    ⟨123, true, ((mkRat (44541) 125000))⟩,
    ⟨15, true, ((mkRat (168727) 1000000))⟩,
    ⟨138, true, ((mkRat (3301) 10000))⟩,
    ⟨48, true, ((mkRat (208281) 1000000))⟩,
    ⟨489, true, ((mkRat (59241) 500000))⟩,
    ⟨135, true, ((mkRat (107137) 500000))⟩,
    ⟨56, true, ((mkRat (64501) 500000))⟩,
    ⟨258, true, ((mkRat (25219) 100000))⟩,
    ⟨589, true, ((mkRat (116173) 1000000))⟩,
    ⟨25, true, ((mkRat (20761) 100000))⟩,
    ⟨456, true, ((mkRat (28867) 250000))⟩,
    ⟨13, true, ((mkRat (696911) 1000000))⟩,
    ⟨28, true, ((mkRat (691) 1250))⟩,
    ⟨35, true, ((mkRat (157501) 500000))⟩,
    ⟨358, false, ((mkRat (546883) 1000000))⟩,
    ⟨89, true, ((mkRat (302173) 1000000))⟩,
    ⟨348, true, ((mkRat (152241) 500000))⟩,
    ⟨238, true, ((mkRat (244331) 1000000))⟩,
    ⟨459, true, ((mkRat (6963) 40000))⟩,
    ⟨345, true, ((mkRat (260839) 1000000))⟩,
    ⟨136, true, ((mkRat (170879) 1000000))⟩,
    ⟨346, true, ((mkRat (103491) 500000))⟩,
    ⟨15, true, ((mkRat (84553) 500000))⟩,
    ⟨45, true, ((mkRat (150797) 1000000))⟩,
    ⟨258, false, ((mkRat (498193) 1000000))⟩,
    ⟨39, false, ((mkRat (17491) 31250))⟩,
    ⟨149, true, ((mkRat (108229) 1000000))⟩,
    ⟨359, true, ((mkRat (115831) 1000000))⟩,
    ⟨368, false, ((mkRat (19973) 50000))⟩,
    ⟨239, true, ((mkRat (19839) 200000))⟩,
    ⟨12, true, ((mkRat (117429) 250000))⟩,
    ⟨13, true, ((mkRat (349191) 500000))⟩,
    ⟨49, true, ((mkRat (26117) 62500))⟩,
    ⟨123, true, ((mkRat (356879) 1000000))⟩,
    ⟨15, true, ((mkRat (169249) 1000000))⟩,
    ⟨138, true, ((mkRat (332251) 1000000))⟩,
    ⟨48, true, ((mkRat (41829) 200000))⟩,
    ⟨489, true, ((mkRat (2991) 25000))⟩,
    ⟨135, true, ((mkRat (21433) 100000))⟩,
    ⟨56, true, ((mkRat (129631) 1000000))⟩,
    ⟨245, true, ((mkRat (146619) 1000000))⟩,
    ⟨258, true, ((mkRat (253597) 1000000))⟩,
    ⟨589, true, ((mkRat (58501) 500000))⟩,
    ⟨25, true, ((mkRat (13087) 62500))⟩,
    ⟨13, true, ((mkRat (698581) 1000000))⟩,
    ⟨28, true, ((mkRat (555989) 1000000))⟩,
    ⟨35, true, ((mkRat (315631) 1000000))⟩,
    ⟨358, false, ((mkRat (273127) 500000))⟩,
    ⟨89, true, ((mkRat (151501) 500000))⟩,
    ⟨348, true, ((mkRat (7641) 25000))⟩,
    ⟨238, true, ((mkRat (245807) 1000000))⟩,
    ⟨459, true, ((mkRat (174671) 1000000))⟩,
    ⟨345, true, ((mkRat (32613) 125000))⟩,
    ⟨359, true, ((mkRat (28969) 250000))⟩,
    ⟨136, true, ((mkRat (171203) 1000000))⟩,
    ⟨346, true, ((mkRat (103497) 500000))⟩,
    ⟨15, true, ((mkRat (169471) 1000000))⟩,
    ⟨45, true, ((mkRat (7561) 50000))⟩,
    ⟨258, false, ((mkRat (497449) 1000000))⟩,
    ⟨39, false, ((mkRat (558883) 1000000))⟩,
    ⟨149, true, ((mkRat (108271) 1000000))⟩,
    ⟨368, false, ((mkRat (399141) 1000000))⟩,
    ⟨239, true, ((mkRat (49821) 500000))⟩,
    ⟨12, true, ((mkRat (471863) 1000000))⟩,
    ⟨13, true, ((mkRat (87429) 125000))⟩,
    ⟨49, true, ((mkRat (418891) 1000000))⟩,
    ⟨123, true, ((mkRat (357203) 1000000))⟩,
    ⟨15, true, ((mkRat (169553) 1000000))⟩,
    ⟨138, true, ((mkRat (20837) 62500))⟩,
    ⟨48, true, ((mkRat (104791) 500000))⟩,
    ⟨489, true, ((mkRat (961) 8000))⟩,
    ⟨135, true, ((mkRat (214363) 1000000))⟩,
    ⟨56, true, ((mkRat (130041) 1000000))⟩,
    ⟨245, true, ((mkRat (29379) 200000))⟩,
    ⟨258, true, ((mkRat (254509) 1000000))⟩,
    ⟨589, true, ((mkRat (117349) 1000000))⟩,
    ⟨25, true, ((mkRat (42103) 200000))⟩,
    ⟨13, true, ((mkRat (699547) 1000000))⟩,
    ⟨28, true, ((mkRat (69753) 125000))⟩,
    ⟨35, true, ((mkRat (316041) 1000000))⟩,
    ⟨358, false, ((mkRat (136461) 250000))⟩,
    ⟨89, true, ((mkRat (303349) 1000000))⟩,
    ⟨348, true, ((mkRat (2449) 8000))⟩,
    ⟨238, true, ((mkRat (246551) 1000000))⟩,
    ⟨459, true, ((mkRat (174943) 1000000))⟩,
    ⟨345, true, ((mkRat (130469) 500000))⟩,
    ⟨359, true, ((mkRat (57997) 500000))⟩,
    ⟨136, true, ((mkRat (17139) 100000))⟩,
    ⟨346, true, ((mkRat (207) 1000))⟩,
    ⟨15, true, ((mkRat (5303) 31250))⟩,
    ⟨45, true, ((mkRat (30291) 200000))⟩,
    ⟨258, false, ((mkRat (99397) 200000))⟩,
    ⟨39, false, ((mkRat (69817) 125000))⟩,
    ⟨149, true, ((mkRat (108289) 1000000))⟩,
    ⟨368, false, ((mkRat (99733) 250000))⟩,
    ⟨239, true, ((mkRat (12491) 125000))⟩,
    ⟨12, true, ((mkRat (473211) 1000000))⟩,
    ⟨13, true, ((mkRat (7001) 10000))⟩,
    ⟨49, true, ((mkRat (209699) 500000))⟩,
    ⟨123, true, ((mkRat (35739) 100000))⟩,
    ⟨15, true, ((mkRat (679) 4000))⟩,
    ⟨138, true, ((mkRat (166971) 500000))⟩,
    ⟨48, true, ((mkRat (41953) 200000))⟩,
    ⟨489, true, ((mkRat (60171) 500000))⟩,
    ⟨135, true, ((mkRat (107191) 500000))⟩,
    ⟨56, true, ((mkRat (130301) 1000000))⟩,
    ⟨245, true, ((mkRat (147069) 1000000))⟩,
    ⟨258, true, ((mkRat (255047) 1000000))⟩,
    ⟨589, true, ((mkRat (117497) 1000000))⟩,
    ⟨25, true, ((mkRat (8449) 40000))⟩,
    ⟨13, true, ((mkRat (700173) 1000000))⟩,
    ⟨28, true, ((mkRat (69909) 125000))⟩,
    ⟨35, true, ((mkRat (316301) 1000000))⟩,
    ⟨358, false, ((mkRat (34099) 62500))⟩,
    ⟨89, true, ((mkRat (303497) 1000000))⟩,
    ⟨348, true, ((mkRat (153171) 500000))⟩,
    ⟨238, true, ((mkRat (49403) 200000))⟩,
    ⟨459, true, ((mkRat (4377) 25000))⟩,
    ⟨345, true, ((mkRat (1631) 6250))⟩,
    ⟨359, true, ((mkRat (116069) 1000000))⟩,
    ⟨136, true, ((mkRat (171511) 1000000))⟩,
    ⟨346, true, ((mkRat (41401) 200000))⟩,
    ⟨15, true, ((mkRat (169841) 1000000))⟩,
    ⟨45, true, ((mkRat (37893) 250000))⟩,
    ⟨39, false, ((mkRat (139597) 250000))⟩,
    ⟨149, true, ((mkRat (13537) 125000))⟩,
    ⟨368, false, ((mkRat (997) 2500))⟩,
    ⟨39, true, ((mkRat (229003) 1000000))⟩,
    ⟨239, true, ((mkRat (25027) 250000))⟩,
    ⟨12, true, ((mkRat (237033) 500000))⟩,
    ⟨13, true, ((mkRat (175131) 250000))⟩,
    ⟨49, true, ((mkRat (104913) 250000))⟩,
    ⟨123, true, ((mkRat (357511) 1000000))⟩,
    ⟨15, true, ((mkRat (1359) 8000))⟩,
    ⟨138, true, ((mkRat (167113) 500000))⟩,
    ⟨48, true, ((mkRat (209847) 1000000))⟩,
    ⟨489, true, ((mkRat (120441) 1000000))⟩,
    ⟨135, true, ((mkRat (42879) 200000))⟩,
    ⟨56, true, ((mkRat (65233) 500000))⟩,
    ⟨245, true, ((mkRat (147179) 1000000))⟩,
    ⟨258, true, ((mkRat (255373) 1000000))⟩,
    ⟨589, true, ((mkRat (117563) 1000000))⟩,
    ⟨25, true, ((mkRat (105831) 500000))⟩,
    ⟨13, true, ((mkRat (700571) 1000000))⟩,
    ⟨28, true, ((mkRat (112007) 200000))⟩,
    ⟨35, true, ((mkRat (158233) 500000))⟩,
    ⟨358, false, ((mkRat (545419) 1000000))⟩,
    ⟨89, true, ((mkRat (303563) 1000000))⟩,
    ⟨348, true, ((mkRat (306441) 1000000))⟩,
    ⟨459, true, ((mkRat (3503) 20000))⟩,
    ⟨345, true, ((mkRat (130487) 500000))⟩,
    ⟨359, true, ((mkRat (7259) 62500))⟩,
    ⟨136, true, ((mkRat (42897) 250000))⟩,
    ⟨346, true, ((mkRat (207007) 1000000))⟩,
    ⟨15, true, ((mkRat (169933) 1000000))⟩,
    ⟨45, true, ((mkRat (37909) 250000))⟩,
    ⟨39, false, ((mkRat (279161) 500000))⟩,
    ⟨149, true, ((mkRat (108299) 1000000))⟩,
    ⟨368, false, ((mkRat (99679) 250000))⟩,
    ⟨39, true, ((mkRat (114607) 500000))⟩,
    ⟨12, true, ((mkRat (94919) 200000))⟩,
    ⟨13, true, ((mkRat (350397) 500000))⟩,
    ⟨49, true, ((mkRat (209893) 500000))⟩,
    ⟨123, true, ((mkRat (89397) 250000))⟩,
    ⟨15, true, ((mkRat (84977) 500000))⟩,
    ⟨138, true, ((mkRat (16719) 50000))⟩,
    ⟨48, true, ((mkRat (52471) 250000))⟩,
    ⟨489, true, ((mkRat (15061) 125000))⟩,
    ⟨135, true, ((mkRat (214403) 1000000))⟩,
    ⟨56, true, ((mkRat (16321) 125000))⟩,
    ⟨258, true, ((mkRat (255569) 1000000))⟩,
    ⟨589, true, ((mkRat (58797) 500000))⟩,
    ⟨25, true, ((mkRat (21193) 100000))⟩,
    ⟨13, true, ((mkRat (700823) 1000000))⟩,
    ⟨28, true, ((mkRat (560499) 1000000))⟩,
    ⟨35, true, ((mkRat (39571) 125000))⟩,
    ⟨358, false, ((mkRat (545317) 1000000))⟩,
    ⟨89, true, ((mkRat (151797) 500000))⟩,
    ⟨348, true, ((mkRat (38311) 125000))⟩,
    ⟨459, true, ((mkRat (175187) 1000000))⟩,
    ⟨345, true, ((mkRat (260983) 1000000))⟩,
    ⟨136, true, ((mkRat (171637) 1000000))⟩,
    ⟨15, true, ((mkRat (16999) 100000))⟩,
    ⟨45, true, ((mkRat (15167) 100000))⟩,
    ⟨39, false, ((mkRat (558291) 1000000))⟩,
    ⟨368, false, ((mkRat (79733) 200000))⟩,
    ⟨12, true, ((mkRat (11873) 25000))⟩,
    ⟨13, true, ((mkRat (700961) 1000000))⟩,
    ⟨49, true, ((mkRat (419857) 1000000))⟩,
    ⟨123, true, ((mkRat (357637) 1000000))⟩,
    ⟨15, true, ((mkRat (170003) 1000000))⟩,
    ⟨138, true, ((mkRat (66893) 200000))⟩,
    ⟨489, true, ((mkRat (1883) 15625))⟩,
    ⟨135, true, ((mkRat (26801) 125000))⟩,
    ⟨56, true, ((mkRat (130631) 1000000))⟩,
    ⟨258, true, ((mkRat (255687) 1000000))⟩,
    ⟨589, true, ((mkRat (117609) 1000000))⟩,
    ⟨25, true, ((mkRat (212093) 1000000))⟩,
    ⟨13, true, ((mkRat (700979) 1000000))⟩,
    ⟨28, true, ((mkRat (28039) 50000))⟩,
    ⟨35, true, ((mkRat (316631) 1000000))⟩,
    ⟨89, true, ((mkRat (303609) 1000000))⟩,
    ⟨348, true, ((mkRat (19157) 62500))⟩,
    ⟨68, true, ((mkRat (96919) 250000))⟩]
theorem bittt_node_rmpppmmpmpStage1Records_eq : bittt_node_rmpppmmpmpStage1Records = bittt_node_rmpppmmpmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmpmpStage1Area0_checked :
    bittt_node_rmpppmmpmpStage1.area.checkSlice .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 bittt_node_rmpppmmpmpStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Area1_checked :
    bittt_node_rmpppmmpmpStage1.area.checkSlice .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 bittt_node_rmpppmmpmpStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Area2_checked :
    bittt_node_rmpppmmpmpStage1.area.checkSlice .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 bittt_node_rmpppmmpmpStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Area3_checked :
    bittt_node_rmpppmmpmpStage1.area.checkSlice .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 bittt_node_rmpppmmpmpStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Area4_checked :
    bittt_node_rmpppmmpmpStage1.area.checkSlice .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 bittt_node_rmpppmmpmpStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Area5_checked :
    bittt_node_rmpppmmpmpStage1.area.checkSlice .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 bittt_node_rmpppmmpmpStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Area6_checked :
    bittt_node_rmpppmmpmpStage1.area.checkSlice .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 bittt_node_rmpppmmpmpStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Area7_checked :
    bittt_node_rmpppmmpmpStage1.area.checkSlice .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 bittt_node_rmpppmmpmpStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Area8_checked :
    bittt_node_rmpppmmpmpStage1.area.checkSlice .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 bittt_node_rmpppmmpmpStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Area9_checked :
    bittt_node_rmpppmmpmpStage1.area.checkSlice .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 bittt_node_rmpppmmpmpStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Area10_checked :
    bittt_node_rmpppmmpmpStage1.area.checkSlice .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 bittt_node_rmpppmmpmpStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Area11_checked :
    bittt_node_rmpppmmpmpStage1.area.checkSlice .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 bittt_node_rmpppmmpmpStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Area12_checked :
    bittt_node_rmpppmmpmpStage1.area.checkSlice .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 bittt_node_rmpppmmpmpStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Area13_checked :
    bittt_node_rmpppmmpmpStage1.area.checkSlice .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 bittt_node_rmpppmmpmpStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Area14_checked :
    bittt_node_rmpppmmpmpStage1.area.checkSlice .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 bittt_node_rmpppmmpmpStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Area15_checked :
    bittt_node_rmpppmmpmpStage1.area.checkSlice .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 bittt_node_rmpppmmpmpStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Area16_checked :
    bittt_node_rmpppmmpmpStage1.area.checkSlice .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 bittt_node_rmpppmmpmpStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Area17_checked :
    bittt_node_rmpppmmpmpStage1.area.checkSlice .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 bittt_node_rmpppmmpmpStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Area18_checked :
    bittt_node_rmpppmmpmpStage1.area.checkSlice .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 bittt_node_rmpppmmpmpStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Area19_checked :
    bittt_node_rmpppmmpmpStage1.area.checkSlice .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 bittt_node_rmpppmmpmpStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Area20_checked :
    bittt_node_rmpppmmpmpStage1.area.checkSlice .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 bittt_node_rmpppmmpmpStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Area21_checked :
    bittt_node_rmpppmmpmpStage1.area.checkSlice .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 bittt_node_rmpppmmpmpStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Area22_checked :
    bittt_node_rmpppmmpmpStage1.area.checkSlice .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 bittt_node_rmpppmmpmpStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Area23_checked :
    bittt_node_rmpppmmpmpStage1.area.checkSlice .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 bittt_node_rmpppmmpmpStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Area24_checked :
    bittt_node_rmpppmmpmpStage1.area.checkSlice .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 bittt_node_rmpppmmpmpStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Area25_checked :
    bittt_node_rmpppmmpmpStage1.area.checkSlice .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 bittt_node_rmpppmmpmpStage1Records (300,9) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Area_checked :
    bittt_node_rmpppmmpmpStage1.area.check .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmpmpStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 9)] bittt_node_rmpppmmpmpStage1Records_eq (by decide +kernel) bittt_node_rmpppmmpmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmpmpStage1Area0_checked, bittt_node_rmpppmmpmpStage1Area1_checked, bittt_node_rmpppmmpmpStage1Area2_checked, bittt_node_rmpppmmpmpStage1Area3_checked, bittt_node_rmpppmmpmpStage1Area4_checked, bittt_node_rmpppmmpmpStage1Area5_checked, bittt_node_rmpppmmpmpStage1Area6_checked, bittt_node_rmpppmmpmpStage1Area7_checked, bittt_node_rmpppmmpmpStage1Area8_checked, bittt_node_rmpppmmpmpStage1Area9_checked, bittt_node_rmpppmmpmpStage1Area10_checked, bittt_node_rmpppmmpmpStage1Area11_checked, bittt_node_rmpppmmpmpStage1Area12_checked, bittt_node_rmpppmmpmpStage1Area13_checked, bittt_node_rmpppmmpmpStage1Area14_checked, bittt_node_rmpppmmpmpStage1Area15_checked, bittt_node_rmpppmmpmpStage1Area16_checked, bittt_node_rmpppmmpmpStage1Area17_checked, bittt_node_rmpppmmpmpStage1Area18_checked, bittt_node_rmpppmmpmpStage1Area19_checked, bittt_node_rmpppmmpmpStage1Area20_checked, bittt_node_rmpppmmpmpStage1Area21_checked, bittt_node_rmpppmmpmpStage1Area22_checked, bittt_node_rmpppmmpmpStage1Area23_checked, bittt_node_rmpppmmpmpStage1Area24_checked, bittt_node_rmpppmmpmpStage1Area25_checked]

theorem bittt_node_rmpppmmpmpStage1Factors0_checked :
    (listSlice bittt_node_rmpppmmpmpStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 bittt_node_rmpppmmpmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Factors1_checked :
    (listSlice bittt_node_rmpppmmpmpStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 bittt_node_rmpppmmpmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Factors2_checked :
    (listSlice bittt_node_rmpppmmpmpStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 bittt_node_rmpppmmpmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Factors3_checked :
    (listSlice bittt_node_rmpppmmpmpStage1.coordinate.factors (24,1)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 bittt_node_rmpppmmpmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Factors_checked : bittt_node_rmpppmmpmpStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 bittt_node_rmpppmmpmpStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmpmpStage1Factors0_checked, bittt_node_rmpppmmpmpStage1Factors1_checked, bittt_node_rmpppmmpmpStage1Factors2_checked, bittt_node_rmpppmmpmpStage1Factors3_checked]

def bittt_node_rmpppmmpmpStage1CutData1 : List Cut := (bittt_node_rmpppmmpmpStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmpmpStage1CutBox1 : Box := [((mkRat (700979) 1000000), (mkRat (911401) 1000000)), ((mkRat (28039) 50000), (mkRat (911419) 1000000)), ((mkRat (10203) 100000), (mkRat (99103) 250000)), ((mkRat (10203) 100000), (mkRat (99103) 250000)), ((mkRat (60479) 250000), (mkRat (6247) 15625)), ((mkRat (336783) 1000000), (mkRat (141881) 250000)), ((mkRat (220453) 500000), (mkRat (426377) 500000)), ((mkRat (137981) 1000000), (mkRat (400873) 1000000)), ((mkRat (155457) 250000), 1), ((mkRat (41273) 100000), (mkRat (17533) 20000)), ((mkRat (55421) 125000), (mkRat (855977) 1000000)), ((mkRat (86811) 100000), 1), ((mkRat (481823) 1000000), (mkRat (847679) 1000000)), ((mkRat (407679) 1000000), (mkRat (841597) 1000000))]
theorem bittt_node_rmpppmmpmpStage1Cut1_checked : fastRefineBox (bittt_node_rmpppmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1CutData1 = some bittt_node_rmpppmmpmpStage1CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmpmpStage1CutData2 : List Cut := (bittt_node_rmpppmmpmpStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmpmpStage1CutBox2 : Box := [((mkRat (700979) 1000000), (mkRat (911401) 1000000)), ((mkRat (28039) 50000), (mkRat (911419) 1000000)), ((mkRat (10203) 100000), (mkRat (99103) 250000)), ((mkRat (10203) 100000), (mkRat (99103) 250000)), ((mkRat (60479) 250000), (mkRat (6247) 15625)), ((mkRat (341313) 1000000), (mkRat (141863) 250000)), ((mkRat (220453) 500000), (mkRat (426377) 500000)), ((mkRat (137981) 1000000), (mkRat (40079) 100000)), ((mkRat (155457) 250000), 1), ((mkRat (41273) 100000), (mkRat (17533) 20000)), ((mkRat (55421) 125000), (mkRat (855977) 1000000)), ((mkRat (86811) 100000), 1), ((mkRat (481823) 1000000), (mkRat (847411) 1000000)), ((mkRat (407679) 1000000), (mkRat (840159) 1000000))]
theorem bittt_node_rmpppmmpmpStage1Cut2_checked : fastRefineBox (bittt_node_rmpppmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmpStage1CutBox1 bittt_node_rmpppmmpmpStage1CutData2 = some bittt_node_rmpppmmpmpStage1CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmpmpStage1CutData3 : List Cut := (bittt_node_rmpppmmpmpStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmpmpStage1CutBox3 : Box := [((mkRat (700979) 1000000), (mkRat (911401) 1000000)), ((mkRat (28039) 50000), (mkRat (911401) 1000000)), ((mkRat (10203) 100000), (mkRat (99103) 250000)), ((mkRat (10203) 100000), (mkRat (99103) 250000)), ((mkRat (244327) 1000000), (mkRat (6247) 15625)), ((mkRat (341313) 1000000), (mkRat (141863) 250000)), ((mkRat (112213) 250000), (mkRat (211459) 250000)), ((mkRat (137981) 1000000), (mkRat (40079) 100000)), ((mkRat (155457) 250000), 1), ((mkRat (41273) 100000), (mkRat (17533) 20000)), ((mkRat (55421) 125000), (mkRat (855977) 1000000)), ((mkRat (86811) 100000), 1), ((mkRat (12109) 25000), (mkRat (847411) 1000000)), ((mkRat (407679) 1000000), (mkRat (840159) 1000000))]
theorem bittt_node_rmpppmmpmpStage1Cut3_checked : fastRefineBox (bittt_node_rmpppmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmpStage1CutBox2 bittt_node_rmpppmmpmpStage1CutData3 = some bittt_node_rmpppmmpmpStage1CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmpmpStage1CutData4 : List Cut := (bittt_node_rmpppmmpmpStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmpmpStage1CutBox4 : Box := [((mkRat (700979) 1000000), (mkRat (911401) 1000000)), ((mkRat (28039) 50000), (mkRat (911401) 1000000)), ((mkRat (2551) 25000), (mkRat (99103) 250000)), ((mkRat (10203) 100000), (mkRat (99103) 250000)), ((mkRat (244327) 1000000), (mkRat (393383) 1000000)), ((mkRat (341313) 1000000), (mkRat (141863) 250000)), ((mkRat (112213) 250000), (mkRat (211459) 250000)), ((mkRat (137981) 1000000), (mkRat (40079) 100000)), ((mkRat (155457) 250000), 1), ((mkRat (41273) 100000), (mkRat (17533) 20000)), ((mkRat (55421) 125000), (mkRat (855959) 1000000)), ((mkRat (868241) 1000000), 1), ((mkRat (12109) 25000), (mkRat (847411) 1000000)), ((mkRat (83527) 200000), (mkRat (840159) 1000000))]
theorem bittt_node_rmpppmmpmpStage1Cut4_checked : fastRefineBox (bittt_node_rmpppmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmpStage1CutBox3 bittt_node_rmpppmmpmpStage1CutData4 = some bittt_node_rmpppmmpmpStage1CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmpmpStage1CutData5 : List Cut := (bittt_node_rmpppmmpmpStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmpmpStage1CutBox5 : Box := [((mkRat (700979) 1000000), (mkRat (182257) 200000)), ((mkRat (28039) 50000), (mkRat (911401) 1000000)), ((mkRat (2551) 25000), (mkRat (99103) 250000)), ((mkRat (2551) 25000), (mkRat (99103) 250000)), ((mkRat (244327) 1000000), (mkRat (393383) 1000000)), ((mkRat (341313) 1000000), (mkRat (564949) 1000000)), ((mkRat (112213) 250000), (mkRat (211459) 250000)), ((mkRat (137981) 1000000), (mkRat (40079) 100000)), ((mkRat (155457) 250000), 1), ((mkRat (51593) 125000), (mkRat (17533) 20000)), ((mkRat (221691) 500000), (mkRat (855959) 1000000)), ((mkRat (868241) 1000000), 1), ((mkRat (12109) 25000), (mkRat (847411) 1000000)), ((mkRat (83527) 200000), (mkRat (840159) 1000000))]
theorem bittt_node_rmpppmmpmpStage1Cut5_checked : fastRefineBox (bittt_node_rmpppmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmpStage1CutBox4 bittt_node_rmpppmmpmpStage1CutData5 = some bittt_node_rmpppmmpmpStage1CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmpmpStage1CutData6 : List Cut := (bittt_node_rmpppmmpmpStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmpmpStage1CutBox6 : Box := [((mkRat (700979) 1000000), (mkRat (182257) 200000)), ((mkRat (28039) 50000), (mkRat (911401) 1000000)), ((mkRat (2551) 25000), (mkRat (99103) 250000)), ((mkRat (2551) 25000), (mkRat (99103) 250000)), ((mkRat (122221) 500000), (mkRat (393383) 1000000)), ((mkRat (170781) 500000), (mkRat (564949) 1000000)), ((mkRat (112213) 250000), (mkRat (211459) 250000)), ((mkRat (347) 2500), (mkRat (79253) 200000)), ((mkRat (155457) 250000), 1), ((mkRat (51593) 125000), (mkRat (17533) 20000)), ((mkRat (221691) 500000), (mkRat (855959) 1000000)), ((mkRat (868241) 1000000), 1), ((mkRat (12109) 25000), (mkRat (52863) 62500)), ((mkRat (83527) 200000), (mkRat (840159) 1000000))]
theorem bittt_node_rmpppmmpmpStage1Cut6_checked : fastRefineBox (bittt_node_rmpppmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmpStage1CutBox5 bittt_node_rmpppmmpmpStage1CutData6 = some bittt_node_rmpppmmpmpStage1CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmpmpStage1CutData7 : List Cut := (bittt_node_rmpppmmpmpStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmpmpStage1CutBox7 : Box := [((mkRat (700979) 1000000), (mkRat (182257) 200000)), ((mkRat (28039) 50000), (mkRat (182257) 200000)), ((mkRat (2551) 25000), (mkRat (99103) 250000)), ((mkRat (2551) 25000), (mkRat (99103) 250000)), ((mkRat (122221) 500000), (mkRat (393383) 1000000)), ((mkRat (170781) 500000), (mkRat (564949) 1000000)), ((mkRat (449217) 1000000), (mkRat (844043) 1000000)), ((mkRat (347) 2500), (mkRat (79253) 200000)), ((mkRat (155457) 250000), 1), ((mkRat (51593) 125000), (mkRat (17533) 20000)), ((mkRat (221691) 500000), (mkRat (855843) 1000000)), ((mkRat (868241) 1000000), 1), ((mkRat (24439) 50000), (mkRat (52863) 62500)), ((mkRat (83527) 200000), (mkRat (840159) 1000000))]
theorem bittt_node_rmpppmmpmpStage1Cut7_checked : fastRefineBox (bittt_node_rmpppmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmpStage1CutBox6 bittt_node_rmpppmmpmpStage1CutData7 = some bittt_node_rmpppmmpmpStage1CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmpmpStage1CutData8 : List Cut := (bittt_node_rmpppmmpmpStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmpmpStage1CutBox8 : Box := [((mkRat (700979) 1000000), (mkRat (182257) 200000)), ((mkRat (28039) 50000), (mkRat (182257) 200000)), ((mkRat (102053) 1000000), (mkRat (99103) 250000)), ((mkRat (102053) 1000000), (mkRat (99103) 250000)), ((mkRat (122221) 500000), (mkRat (98147) 250000)), ((mkRat (170781) 500000), (mkRat (564949) 1000000)), ((mkRat (449217) 1000000), (mkRat (844043) 1000000)), ((mkRat (347) 2500), (mkRat (79253) 200000)), ((mkRat (77733) 125000), 1), ((mkRat (51593) 125000), (mkRat (17533) 20000)), ((mkRat (221691) 500000), (mkRat (855843) 1000000)), ((mkRat (868241) 1000000), 1), ((mkRat (24439) 50000), (mkRat (52863) 62500)), ((mkRat (209817) 500000), (mkRat (840159) 1000000))]
theorem bittt_node_rmpppmmpmpStage1Cut8_checked : fastRefineBox (bittt_node_rmpppmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmpStage1CutBox7 bittt_node_rmpppmmpmpStage1CutData8 = some bittt_node_rmpppmmpmpStage1CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmpmpStage1CutData9 : List Cut := (bittt_node_rmpppmmpmpStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmpmpStage1CutBox9 : Box := [((mkRat (700979) 1000000), (mkRat (455631) 500000)), ((mkRat (28039) 50000), (mkRat (182257) 200000)), ((mkRat (102053) 1000000), (mkRat (99103) 250000)), ((mkRat (102053) 1000000), (mkRat (99103) 250000)), ((mkRat (122221) 500000), (mkRat (98147) 250000)), ((mkRat (170781) 500000), (mkRat (564773) 1000000)), ((mkRat (449217) 1000000), (mkRat (844043) 1000000)), ((mkRat (347) 2500), (mkRat (79253) 200000)), ((mkRat (77733) 125000), 1), ((mkRat (412761) 1000000), (mkRat (54789) 62500)), ((mkRat (2217) 5000), (mkRat (855843) 1000000)), ((mkRat (868241) 1000000), 1), ((mkRat (24439) 50000), (mkRat (52863) 62500)), ((mkRat (209817) 500000), (mkRat (840159) 1000000))]
theorem bittt_node_rmpppmmpmpStage1Cut9_checked : fastRefineBox (bittt_node_rmpppmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmpStage1CutBox8 bittt_node_rmpppmmpmpStage1CutData9 = some bittt_node_rmpppmmpmpStage1CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmpmpStage1CutData10 : List Cut := (bittt_node_rmpppmmpmpStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmpppmmpmpStage1CutBox10 : Box := [((mkRat (700979) 1000000), (mkRat (455631) 500000)), ((mkRat (28039) 50000), (mkRat (182257) 200000)), ((mkRat (102053) 1000000), (mkRat (99103) 250000)), ((mkRat (102053) 1000000), (mkRat (99103) 250000)), ((mkRat (122221) 500000), (mkRat (98147) 250000)), ((mkRat (341577) 1000000), (mkRat (564773) 1000000)), ((mkRat (449217) 1000000), (mkRat (844043) 1000000)), ((mkRat (138843) 1000000), (mkRat (49507) 125000)), ((mkRat (77733) 125000), 1), ((mkRat (412761) 1000000), (mkRat (54789) 62500)), ((mkRat (2217) 5000), (mkRat (855843) 1000000)), ((mkRat (868241) 1000000), 1), ((mkRat (24439) 50000), (mkRat (422723) 500000)), ((mkRat (209817) 500000), (mkRat (420063) 500000))]
theorem bittt_node_rmpppmmpmpStage1Cut10_checked : fastRefineBox (bittt_node_rmpppmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmpStage1CutBox9 bittt_node_rmpppmmpmpStage1CutData10 = some bittt_node_rmpppmmpmpStage1CutBox10 := by
  decide +kernel

def bittt_node_rmpppmmpmpStage1CutData11 : List Cut := (bittt_node_rmpppmmpmpStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmpppmmpmpStage1CutBox11 : Box := [((mkRat (700979) 1000000), (mkRat (455631) 500000)), ((mkRat (28039) 50000), (mkRat (455631) 500000)), ((mkRat (102053) 1000000), (mkRat (99103) 250000)), ((mkRat (102053) 1000000), (mkRat (99103) 250000)), ((mkRat (48891) 200000), (mkRat (98147) 250000)), ((mkRat (341577) 1000000), (mkRat (564773) 1000000)), ((mkRat (224619) 500000), (mkRat (21099) 25000)), ((mkRat (138843) 1000000), (mkRat (49507) 125000)), ((mkRat (77733) 125000), 1), ((mkRat (412761) 1000000), (mkRat (54789) 62500)), ((mkRat (2217) 5000), (mkRat (855843) 1000000)), ((mkRat (868241) 1000000), 1), ((mkRat (244837) 500000), (mkRat (422723) 500000)), ((mkRat (209817) 500000), (mkRat (420063) 500000))]
theorem bittt_node_rmpppmmpmpStage1Cut11_checked : fastRefineBox (bittt_node_rmpppmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmpStage1CutBox10 bittt_node_rmpppmmpmpStage1CutData11 = some bittt_node_rmpppmmpmpStage1CutBox11 := by
  decide +kernel

def bittt_node_rmpppmmpmpStage1CutData12 : List Cut := (bittt_node_rmpppmmpmpStage1.coordinate.updates.drop 55).take 5
def bittt_node_rmpppmmpmpStage1CutBox12 : Box := [((mkRat (700979) 1000000), (mkRat (455631) 500000)), ((mkRat (28039) 50000), (mkRat (455631) 500000)), ((mkRat (102053) 1000000), (mkRat (396397) 1000000)), ((mkRat (102053) 1000000), (mkRat (396397) 1000000)), ((mkRat (48891) 200000), (mkRat (9813) 25000)), ((mkRat (341577) 1000000), (mkRat (564773) 1000000)), ((mkRat (224619) 500000), (mkRat (21099) 25000)), ((mkRat (138843) 1000000), (mkRat (49507) 125000)), ((mkRat (77733) 125000), 1), ((mkRat (412761) 1000000), (mkRat (54789) 62500)), ((mkRat (2217) 5000), (mkRat (427909) 500000)), ((mkRat (868241) 1000000), 1), ((mkRat (244837) 500000), (mkRat (422723) 500000)), ((mkRat (209967) 500000), (mkRat (420063) 500000))]
theorem bittt_node_rmpppmmpmpStage1Cut12_checked : fastRefineBox (bittt_node_rmpppmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmpStage1CutBox11 bittt_node_rmpppmmpmpStage1CutData12 = some bittt_node_rmpppmmpmpStage1CutBox12 := by
  decide +kernel

def bittt_node_rmpppmmpmpStage1CutData13 : List Cut := (bittt_node_rmpppmmpmpStage1.coordinate.updates.drop 60).take 1
def bittt_node_rmpppmmpmpStage1CutBox13 : Box := [((mkRat (700979) 1000000), (mkRat (455631) 500000)), ((mkRat (28039) 50000), (mkRat (455631) 500000)), ((mkRat (102053) 1000000), (mkRat (396397) 1000000)), ((mkRat (102053) 1000000), (mkRat (396397) 1000000)), ((mkRat (48891) 200000), (mkRat (9813) 25000)), ((mkRat (341577) 1000000), (mkRat (564773) 1000000)), ((mkRat (224619) 500000), (mkRat (21099) 25000)), ((mkRat (138843) 1000000), (mkRat (49507) 125000)), ((mkRat (155473) 250000), 1), ((mkRat (412761) 1000000), (mkRat (54789) 62500)), ((mkRat (2217) 5000), (mkRat (427909) 500000)), ((mkRat (868241) 1000000), 1), ((mkRat (244837) 500000), (mkRat (422723) 500000)), ((mkRat (209967) 500000), (mkRat (420063) 500000))]
theorem bittt_node_rmpppmmpmpStage1Cut13_checked : fastRefineBox (bittt_node_rmpppmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmpStage1CutBox12 bittt_node_rmpppmmpmpStage1CutData13 = some bittt_node_rmpppmmpmpStage1CutBox13 := by
  decide +kernel

theorem bittt_node_rmpppmmpmpStage1Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1.coordinate.updates = some bittt_node_rmpppmmpmpStage1.coordinate.final := by
  let chunks := bittt_node_rmpppmmpmpStage1CutData1 ++ (bittt_node_rmpppmmpmpStage1CutData2 ++ (bittt_node_rmpppmmpmpStage1CutData3 ++ (bittt_node_rmpppmmpmpStage1CutData4 ++ (bittt_node_rmpppmmpmpStage1CutData5 ++ (bittt_node_rmpppmmpmpStage1CutData6 ++ (bittt_node_rmpppmmpmpStage1CutData7 ++ (bittt_node_rmpppmmpmpStage1CutData8 ++ (bittt_node_rmpppmmpmpStage1CutData9 ++ (bittt_node_rmpppmmpmpStage1CutData10 ++ (bittt_node_rmpppmmpmpStage1CutData11 ++ (bittt_node_rmpppmmpmpStage1CutData12 ++ (bittt_node_rmpppmmpmpStage1CutData13))))))))))))
  have hUpdates : chunks = bittt_node_rmpppmmpmpStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmpmpStage1CutBox13 = bittt_node_rmpppmmpmpStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmpStage1Input updates = some bittt_node_rmpppmmpmpStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmpStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmpmpStage1Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmpmpStage1Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmpmpStage1Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmpmpStage1Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmpmpStage1Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmpmpStage1Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmpmpStage1Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmpmpStage1Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmpmpStage1Cut9_checked (fastRefineBox_compose bittt_node_rmpppmmpmpStage1Cut10_checked (fastRefineBox_compose bittt_node_rmpppmmpmpStage1Cut11_checked (fastRefineBox_compose bittt_node_rmpppmmpmpStage1Cut12_checked (bittt_node_rmpppmmpmpStage1Cut13_checked))))))))))))))

theorem bittt_node_rmpppmmpmpStage1Coordinate_checked :
    bittt_node_rmpppmmpmpStage1.coordinate.check .bittt bittt_node_rmpppmmpmpStage1Input bittt_node_rmpppmmpmpStage1Facts5 bittt_node_rmpppmmpmpStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmpmpStage1Factors_checked bittt_node_rmpppmmpmpStage1Cuts_checked

theorem bittt_node_rmpppmmpmpStage1_checked : bittt_node_rmpppmmpmpStage1.check .bittt bittt_node_rmpppmmpmpStage1Input (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmpmpStage1Signs_checked bittt_node_rmpppmmpmpStage1Area_checked (bittt_node_rmpppmmpmpStage1Records_eq ▸ bittt_node_rmpppmmpmpStage1Coordinate_checked)

def bittt_node_rmpppmmpmpEndInput : Box := [((mkRat (700979) 1000000), (mkRat (455631) 500000)), ((mkRat (28039) 50000), (mkRat (455631) 500000)), ((mkRat (102053) 1000000), (mkRat (396397) 1000000)), ((mkRat (102053) 1000000), (mkRat (396397) 1000000)), ((mkRat (48891) 200000), (mkRat (9813) 25000)), ((mkRat (341577) 1000000), (mkRat (564773) 1000000)), ((mkRat (224619) 500000), (mkRat (21099) 25000)), ((mkRat (138843) 1000000), (mkRat (49507) 125000)), ((mkRat (155473) 250000), 1), ((mkRat (412761) 1000000), (mkRat (54789) 62500)), ((mkRat (2217) 5000), (mkRat (427909) 500000)), ((mkRat (868241) 1000000), 1), ((mkRat (244837) 500000), (mkRat (422723) 500000)), ((mkRat (209967) 500000), (mkRat (420063) 500000))]

def bittt_node_rmpppmmpmpEndFacts0 : List SFact := (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmpppmmpmpEndSignData1 : List SignStep := (bittt_node_rmpppmmpmpEnd.signs.drop 0).take 8
def bittt_node_rmpppmmpmpEndFacts1 : List SFact := bittt_node_rmpppmmpmpEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpmpEndFacts0
theorem bittt_node_rmpppmmpmpEndSigns1_checked :
    replaySigns .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts0 bittt_node_rmpppmmpmpEndSignData1 = some bittt_node_rmpppmmpmpEndFacts1 := by
  decide +kernel

def bittt_node_rmpppmmpmpEndSignData2 : List SignStep := (bittt_node_rmpppmmpmpEnd.signs.drop 8).take 8
def bittt_node_rmpppmmpmpEndFacts2 : List SFact := bittt_node_rmpppmmpmpEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpmpEndFacts1
theorem bittt_node_rmpppmmpmpEndSigns2_checked :
    replaySigns .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts1 bittt_node_rmpppmmpmpEndSignData2 = some bittt_node_rmpppmmpmpEndFacts2 := by
  decide +kernel

def bittt_node_rmpppmmpmpEndSignData3 : List SignStep := (bittt_node_rmpppmmpmpEnd.signs.drop 16).take 8
def bittt_node_rmpppmmpmpEndFacts3 : List SFact := bittt_node_rmpppmmpmpEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpmpEndFacts2
theorem bittt_node_rmpppmmpmpEndSigns3_checked :
    replaySigns .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts2 bittt_node_rmpppmmpmpEndSignData3 = some bittt_node_rmpppmmpmpEndFacts3 := by
  decide +kernel

def bittt_node_rmpppmmpmpEndSignData4 : List SignStep := (bittt_node_rmpppmmpmpEnd.signs.drop 24).take 8
def bittt_node_rmpppmmpmpEndFacts4 : List SFact := bittt_node_rmpppmmpmpEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpmpEndFacts3
theorem bittt_node_rmpppmmpmpEndSigns4_checked :
    replaySigns .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts3 bittt_node_rmpppmmpmpEndSignData4 = some bittt_node_rmpppmmpmpEndFacts4 := by
  decide +kernel

def bittt_node_rmpppmmpmpEndSignData5 : List SignStep := (bittt_node_rmpppmmpmpEnd.signs.drop 32).take 5
def bittt_node_rmpppmmpmpEndFacts5 : List SFact := bittt_node_rmpppmmpmpEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpmpEndFacts4
theorem bittt_node_rmpppmmpmpEndSigns5_checked :
    replaySigns .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts4 bittt_node_rmpppmmpmpEndSignData5 = some bittt_node_rmpppmmpmpEndFacts5 := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndSigns_checked :
    replaySigns .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts0 bittt_node_rmpppmmpmpEnd.signs = some bittt_node_rmpppmmpmpEndFacts5 := by
  let chunks := bittt_node_rmpppmmpmpEndSignData1 ++ (bittt_node_rmpppmmpmpEndSignData2 ++ (bittt_node_rmpppmmpmpEndSignData3 ++ (bittt_node_rmpppmmpmpEndSignData4 ++ (bittt_node_rmpppmmpmpEndSignData5))))
  have hSteps : chunks = bittt_node_rmpppmmpmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts0 steps = some bittt_node_rmpppmmpmpEndFacts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmpmpEndSigns1_checked (replaySigns_compose bittt_node_rmpppmmpmpEndSigns2_checked (replaySigns_compose bittt_node_rmpppmmpmpEndSigns3_checked (replaySigns_compose bittt_node_rmpppmmpmpEndSigns4_checked (bittt_node_rmpppmmpmpEndSigns5_checked)))))

theorem bittt_node_rmpppmmpmpEndSeeds0_checked :
    (listSlice bittt_node_rmpppmmpmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndSeeds1_checked :
    (listSlice bittt_node_rmpppmmpmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndSeeds2_checked :
    (listSlice bittt_node_rmpppmmpmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndSeeds3_checked :
    (listSlice bittt_node_rmpppmmpmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndSeeds4_checked :
    (listSlice bittt_node_rmpppmmpmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndSeeds5_checked :
    (listSlice bittt_node_rmpppmmpmpEnd.area.seeds (40,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndSeeds_checked : bittt_node_rmpppmmpmpEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmpmpEndSeeds0_checked, bittt_node_rmpppmmpmpEndSeeds1_checked, bittt_node_rmpppmmpmpEndSeeds2_checked, bittt_node_rmpppmmpmpEndSeeds3_checked, bittt_node_rmpppmmpmpEndSeeds4_checked, bittt_node_rmpppmmpmpEndSeeds5_checked]

def bittt_node_rmpppmmpmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (700979) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (34271564289) 200000000000))⟩,
    ⟨18, true, ((mkRat (1554070443) 5000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (9577477503) 50000000000))⟩,
    ⟨34, true, ((mkRat (842869418391) 1000000000000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (823) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (28256303569) 200000000000))⟩,
    ⟨139, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (207599608161) 250000000000))⟩,
    ⟨13, false, ((mkRat (455631) 500000))⟩,
    ⟨14, false, ((mkRat (180610761507) 500000000000))⟩,
    ⟨15, false, ((mkRat (4471107003) 12500000000))⟩,
    ⟨24, false, ((mkRat (455631) 500000))⟩,
    ⟨28, false, ((mkRat (455631) 500000))⟩,
    ⟨34, false, ((mkRat (989585185191) 1000000000000))⟩,
    ⟨35, false, ((mkRat (107965126777) 200000000000))⟩,
    ⟨38, false, ((mkRat (4773748499) 5000000000))⟩,
    ⟨45, false, ((mkRat (357661042419) 1000000000000))⟩,
    ⟨58, false, ((mkRat (1205323791) 5000000000))⟩,
    ⟨123, false, ((mkRat (6225360053) 10000000000))⟩,
    ⟨138, false, ((mkRat (202898162867) 250000000000))⟩,
    ⟨145, false, ((mkRat (52130572941) 200000000000))⟩,
    ⟨148, false, ((mkRat (59709491323) 250000000000))⟩,
    ⟨235, false, ((mkRat (74689975617) 200000000000))⟩,
    ⟨238, false, ((mkRat (24287453993) 50000000000))⟩,
    ⟨348, false, ((mkRat (135368204091) 200000000000))⟩,
    ⟨12, true, ((mkRat (455907) 1000000))⟩,
    ⟨258, false, ((mkRat (626713) 1000000))⟩,
    ⟨39, false, ((mkRat (2331) 4000))⟩,
    ⟨256, false, ((mkRat (3749) 20000))⟩,
    ⟨135, true, ((mkRat (136079) 1000000))⟩,
    ⟨345, true, ((mkRat (169121) 1000000))⟩,
    ⟨138, true, ((mkRat (315129) 1000000))⟩,
    ⟨136, true, ((mkRat (72103) 500000))⟩,
    ⟨346, true, ((mkRat (174343) 1000000))⟩,
    ⟨39, true, ((mkRat (45779) 200000))⟩,
    ⟨48, true, ((mkRat (40231) 200000))⟩,
    ⟨489, true, ((mkRat (25281) 250000))⟩,
    ⟨135, true, ((mkRat (207627) 1000000))⟩,
    ⟨56, true, ((mkRat (773) 6250))⟩,
    ⟨589, true, ((mkRat (105221) 1000000))⟩,
    ⟨35, false, ((mkRat (266139) 500000))⟩,
    ⟨16, false, ((mkRat (84257) 125000))⟩,
    ⟨49, true, ((mkRat (353119) 1000000))⟩,
    ⟨35, true, ((mkRat (3871) 12500))⟩,
    ⟨358, false, ((mkRat (55207) 100000))⟩,
    ⟨89, true, ((mkRat (291221) 1000000))⟩,
    ⟨348, true, ((mkRat (71781) 250000))⟩,
    ⟨238, true, ((mkRat (117287) 1000000))⟩,
    ⟨258, true, ((mkRat (1033) 4000))⟩,
    ⟨358, true, ((mkRat (7411) 20000))⟩,
    ⟨459, true, ((mkRat (76133) 500000))⟩,
    ⟨345, true, ((mkRat (61621) 250000))⟩,
    ⟨136, true, ((mkRat (4961) 31250))⟩,
    ⟨35, false, ((mkRat (307) 625))⟩,
    ⟨45, true, ((mkRat (36837) 250000))⟩,
    ⟨258, false, ((mkRat (515499) 1000000))⟩,
    ⟨39, false, ((mkRat (570529) 1000000))⟩,
    ⟨149, true, ((mkRat (53863) 500000))⟩,
    ⟨489, true, ((mkRat (107173) 1000000))⟩,
    ⟨36, false, ((mkRat (111697) 500000))⟩,
    ⟨56, true, ((mkRat (6241) 50000))⟩,
    ⟨368, false, ((mkRat (398073) 1000000))⟩,
    ⟨28, true, ((mkRat (542799) 1000000))⟩,
    ⟨35, true, ((mkRat (15541) 50000))⟩,
    ⟨49, true, ((mkRat (196307) 500000))⟩,
    ⟨123, true, ((mkRat (21547) 62500))⟩,
    ⟨348, true, ((mkRat (293173) 1000000))⟩,
    ⟨45, true, ((mkRat (36897) 250000))⟩,
    ⟨138, true, ((mkRat (325169) 1000000))⟩,
    ⟨139, true, ((mkRat (24639) 250000))⟩,
    ⟨136, true, ((mkRat (43007) 250000))⟩,
    ⟨346, true, ((mkRat (206249) 1000000))⟩,
    ⟨48, true, ((mkRat (206583) 1000000))⟩,
    ⟨489, true, ((mkRat (111469) 1000000))⟩,
    ⟨135, true, ((mkRat (214337) 1000000))⟩,
    ⟨56, true, ((mkRat (128433) 1000000))⟩,
    ⟨589, true, ((mkRat (111741) 1000000))⟩,
    ⟨25, true, ((mkRat (26109) 125000))⟩,
    ⟨456, true, ((mkRat (115423) 1000000))⟩,
    ⟨12, true, ((mkRat (473229) 1000000))⟩,
    ⟨16, false, ((mkRat (323117) 500000))⟩,
    ⟨28, true, ((mkRat (280061) 500000))⟩,
    ⟨35, true, ((mkRat (314433) 1000000))⟩,
    ⟨358, false, ((mkRat (547317) 1000000))⟩,
    ⟨49, true, ((mkRat (196427) 500000))⟩,
    ⟨89, true, ((mkRat (297741) 1000000))⟩,
    ⟨348, true, ((mkRat (297469) 1000000))⟩,
    ⟨238, true, ((mkRat (228501) 1000000))⟩,
    ⟨459, true, ((mkRat (168609) 1000000))⟩,
    ⟨345, true, ((mkRat (129737) 500000))⟩,
    ⟨16, false, ((mkRat (316961) 500000))⟩,
    ⟨46, false, ((mkRat (341291) 500000))⟩,
    ⟨136, true, ((mkRat (86649) 500000))⟩,
    ⟨346, true, ((mkRat (208709) 1000000))⟩,
    ⟨45, true, ((mkRat (150137) 1000000))⟩,
    ⟨258, false, ((mkRat (50013) 100000))⟩,
    ⟨39, false, ((mkRat (564009) 1000000))⟩,
    ⟨149, true, ((mkRat (13507) 125000))⟩,
    ⟨489, true, ((mkRat (112889) 1000000))⟩,
    ⟨359, true, ((mkRat (115979) 1000000))⟩,
    ⟨56, true, ((mkRat (65159) 500000))⟩,
    ⟨368, false, ((mkRat (395687) 1000000))⟩,
    ⟨35, true, ((mkRat (158159) 500000))⟩,
    ⟨358, false, ((mkRat (68179) 125000))⟩,
    ⟨49, true, ((mkRat (205873) 500000))⟩,
    ⟨123, true, ((mkRat (179649) 500000))⟩,
    ⟨348, true, ((mkRat (298889) 1000000))⟩,
    ⟨45, true, ((mkRat (9409) 62500))⟩,
    ⟨39, true, ((mkRat (114467) 500000))⟩,
    ⟨48, true, ((mkRat (52193) 250000))⟩,
    ⟨489, true, ((mkRat (29247) 250000))⟩,
    ⟨135, true, ((mkRat (107911) 500000))⟩,
    ⟨56, true, ((mkRat (65921) 500000))⟩,
    ⟨589, true, ((mkRat (57449) 500000))⟩,
    ⟨25, true, ((mkRat (214203) 1000000))⟩,
    ⟨456, true, ((mkRat (7247) 62500))⟩,
    ⟨13, true, ((mkRat (703497) 1000000))⟩,
    ⟨28, true, ((mkRat (565453) 1000000))⟩,
    ⟨35, true, ((mkRat (158921) 500000))⟩,
    ⟨358, false, ((mkRat (135977) 250000))⟩,
    ⟨49, true, ((mkRat (412153) 1000000))⟩,
    ⟨89, true, ((mkRat (150449) 500000))⟩,
    ⟨348, true, ((mkRat (75747) 250000))⟩,
    ⟨238, true, ((mkRat (24387) 100000))⟩,
    ⟨459, true, ((mkRat (173839) 1000000))⟩,
    ⟨345, true, ((mkRat (52487) 200000))⟩,
    ⟨136, true, ((mkRat (21757) 125000))⟩,
    ⟨346, true, ((mkRat (209269) 1000000))⟩,
    ⟨15, true, ((mkRat (171997) 1000000))⟩,
    ⟨45, true, ((mkRat (151603) 1000000))⟩,
    ⟨258, false, ((mkRat (495379) 1000000))⟩,
    ⟨39, false, ((mkRat (140213) 250000))⟩,
    ⟨149, true, ((mkRat (13527) 125000))⟩,
    ⟨359, true, ((mkRat (116091) 1000000))⟩,
    ⟨56, true, ((mkRat (66247) 500000))⟩,
    ⟨368, false, ((mkRat (49247) 125000))⟩,
    ⟨12, true, ((mkRat (599) 1250))⟩,
    ⟨13, true, ((mkRat (705661) 1000000))⟩,
    ⟨35, true, ((mkRat (159247) 500000))⟩,
    ⟨358, false, ((mkRat (67907) 125000))⟩,
    ⟨49, true, ((mkRat (209221) 500000))⟩,
    ⟨123, true, ((mkRat (45007) 125000))⟩,
    ⟨15, true, ((mkRat (8621) 50000))⟩,
    ⟨45, true, ((mkRat (75873) 500000))⟩,
    ⟨39, true, ((mkRat (230393) 1000000))⟩,
    ⟨239, true, ((mkRat (799) 8000))⟩,
    ⟨48, true, ((mkRat (210341) 1000000))⟩,
    ⟨489, true, ((mkRat (1491) 12500))⟩,
    ⟨135, true, ((mkRat (215899) 1000000))⟩,
    ⟨56, true, ((mkRat (133059) 1000000))⟩,
    ⟨245, true, ((mkRat (147703) 1000000))⟩,
    ⟨589, true, ((mkRat (117011) 1000000))⟩,
    ⟨25, true, ((mkRat (27049) 125000))⟩,
    ⟨13, true, ((mkRat (706813) 1000000))⟩,
    ⟨28, true, ((mkRat (283821) 500000))⟩,
    ⟨35, true, ((mkRat (319059) 1000000))⟩,
    ⟨358, false, ((mkRat (542691) 1000000))⟩,
    ⟨49, true, ((mkRat (83717) 200000))⟩,
    ⟨89, true, ((mkRat (303011) 1000000))⟩,
    ⟨348, true, ((mkRat (954) 3125))⟩,
    ⟨238, true, ((mkRat (248621) 1000000))⟩,
    ⟨459, true, ((mkRat (87733) 500000))⟩,
    ⟨345, true, ((mkRat (2627) 10000))⟩,
    ⟨359, true, ((mkRat (58207) 500000))⟩,
    ⟨136, true, ((mkRat (174699) 1000000))⟩,
    ⟨346, true, ((mkRat (209319) 1000000))⟩,
    ⟨15, true, ((mkRat (172717) 1000000))⟩,
    ⟨45, true, ((mkRat (152393) 1000000))⟩,
    ⟨258, false, ((mkRat (98751) 200000))⟩,
    ⟨39, false, ((mkRat (558739) 1000000))⟩,
    ⟨149, true, ((mkRat (108323) 1000000))⟩,
    ⟨56, true, ((mkRat (133343) 1000000))⟩,
    ⟨368, false, ((mkRat (78673) 200000))⟩,
    ⟨12, true, ((mkRat (482109) 1000000))⟩,
    ⟨13, true, ((mkRat (28307) 40000))⟩,
    ⟨35, true, ((mkRat (319343) 1000000))⟩,
    ⟨358, false, ((mkRat (542407) 1000000))⟩,
    ⟨49, true, ((mkRat (420859) 1000000))⟩,
    ⟨123, true, ((mkRat (360699) 1000000))⟩,
    ⟨15, true, ((mkRat (172893) 1000000))⟩,
    ⟨45, true, ((mkRat (19057) 125000))⟩,
    ⟨138, true, ((mkRat (335811) 1000000))⟩,
    ⟨39, true, ((mkRat (23139) 100000))⟩,
    ⟨239, true, ((mkRat (101197) 1000000))⟩,
    ⟨48, true, ((mkRat (211219) 1000000))⟩,
    ⟨489, true, ((mkRat (24097) 200000))⟩,
    ⟨135, true, ((mkRat (43193) 200000))⟩,
    ⟨56, true, ((mkRat (133621) 1000000))⟩,
    ⟨245, true, ((mkRat (148043) 1000000))⟩,
    ⟨258, true, ((mkRat (16181) 62500))⟩,
    ⟨589, true, ((mkRat (29467) 250000))⟩,
    ⟨25, true, ((mkRat (108699) 500000))⟩,
    ⟨13, true, ((mkRat (708201) 1000000))⟩,
    ⟨28, true, ((mkRat (284647) 500000))⟩,
    ⟨35, true, ((mkRat (319621) 1000000))⟩,
    ⟨358, false, ((mkRat (542129) 1000000))⟩,
    ⟨49, true, ((mkRat (210461) 500000))⟩,
    ⟨89, true, ((mkRat (75967) 250000))⟩,
    ⟨348, true, ((mkRat (61297) 200000))⟩,
    ⟨238, true, ((mkRat (50049) 200000))⟩,
    ⟨459, true, ((mkRat (17609) 100000))⟩,
    ⟨345, true, ((mkRat (65691) 250000))⟩,
    ⟨359, true, ((mkRat (58427) 500000))⟩,
    ⟨136, true, ((mkRat (87487) 500000))⟩,
    ⟨346, true, ((mkRat (52333) 250000))⟩,
    ⟨15, true, ((mkRat (34607) 200000))⟩,
    ⟨45, true, ((mkRat (152811) 1000000))⟩,
    ⟨258, false, ((mkRat (24653) 50000))⟩,
    ⟨345, false, ((mkRat (114827) 250000))⟩,
    ⟨39, false, ((mkRat (278941) 500000))⟩,
    ⟨149, true, ((mkRat (54183) 500000))⟩,
    ⟨56, true, ((mkRat (133733) 1000000))⟩,
    ⟨368, false, ((mkRat (393083) 1000000))⟩,
    ⟨12, true, ((mkRat (483433) 1000000))⟩,
    ⟨13, true, ((mkRat (708621) 1000000))⟩,
    ⟨35, true, ((mkRat (319733) 1000000))⟩,
    ⟨358, false, ((mkRat (542017) 1000000))⟩,
    ⟨49, true, ((mkRat (421901) 1000000))⟩,
    ⟨123, true, ((mkRat (180487) 500000))⟩,
    ⟨15, true, ((mkRat (21639) 125000))⟩,
    ⟨45, true, ((mkRat (38209) 250000))⟩,
    ⟨138, true, ((mkRat (67393) 200000))⟩,
    ⟨39, true, ((mkRat (232291) 1000000))⟩,
    ⟨239, true, ((mkRat (101821) 1000000))⟩,
    ⟨48, true, ((mkRat (211681) 1000000))⟩,
    ⟨489, true, ((mkRat (120987) 1000000))⟩,
    ⟨135, true, ((mkRat (215993) 1000000))⟩,
    ⟨56, true, ((mkRat (133877) 1000000))⟩,
    ⟨245, true, ((mkRat (148199) 1000000))⟩,
    ⟨258, true, ((mkRat (129771) 500000))⟩,
    ⟨589, true, ((mkRat (118229) 1000000))⟩,
    ⟨25, true, ((mkRat (109049) 500000))⟩,
    ⟨13, true, ((mkRat (354419) 500000))⟩,
    ⟨28, true, ((mkRat (7133) 12500))⟩,
    ⟨35, true, ((mkRat (319877) 1000000))⟩,
    ⟨358, false, ((mkRat (541873) 1000000))⟩,
    ⟨49, true, ((mkRat (210963) 500000))⟩,
    ⟨89, true, ((mkRat (304229) 1000000))⟩,
    ⟨134, false, ((mkRat (15749) 31250))⟩,
    ⟨348, true, ((mkRat (306987) 1000000))⟩,
    ⟨238, true, ((mkRat (12547) 50000))⟩,
    ⟨459, true, ((mkRat (176357) 1000000))⟩,
    ⟨345, true, ((mkRat (262791) 1000000))⟩,
    ⟨359, true, ((mkRat (29283) 250000))⟩,
    ⟨136, true, ((mkRat (1751) 10000))⟩,
    ⟨346, true, ((mkRat (209337) 1000000))⟩,
    ⟨15, true, ((mkRat (8659) 50000))⟩,
    ⟨45, true, ((mkRat (153023) 1000000))⟩,
    ⟨258, false, ((mkRat (123187) 250000))⟩,
    ⟨345, false, ((mkRat (57349) 125000))⟩,
    ⟨39, false, ((mkRat (557521) 1000000))⟩,
    ⟨149, true, ((mkRat (3387) 31250))⟩,
    ⟨56, true, ((mkRat (133971) 1000000))⟩,
    ⟨368, false, ((mkRat (78591) 200000))⟩,
    ⟨12, true, ((mkRat (242139) 500000))⟩,
    ⟨13, true, ((mkRat (14181) 20000))⟩,
    ⟨35, true, ((mkRat (319971) 1000000))⟩,
    ⟨358, false, ((mkRat (541779) 1000000))⟩,
    ⟨49, true, ((mkRat (21119) 50000))⟩,
    ⟨123, true, ((mkRat (3611) 10000))⟩,
    ⟨15, true, ((mkRat (173231) 1000000))⟩,
    ⟨45, true, ((mkRat (153043) 1000000))⟩,
    ⟨138, true, ((mkRat (168729) 500000))⟩,
    ⟨39, true, ((mkRat (29107) 125000))⟩,
    ⟨239, true, ((mkRat (20429) 200000))⟩,
    ⟨48, true, ((mkRat (212189) 1000000))⟩,
    ⟨489, true, ((mkRat (24241) 200000))⟩,
    ⟨135, true, ((mkRat (108003) 500000))⟩,
    ⟨56, true, ((mkRat (134039) 1000000))⟩,
    ⟨245, true, ((mkRat (148307) 1000000))⟩,
    ⟨258, true, ((mkRat (259919) 1000000))⟩,
    ⟨589, true, ((mkRat (5919) 50000))⟩,
    ⟨25, true, ((mkRat (218577) 1000000))⟩,
    ⟨13, true, ((mkRat (88651) 125000))⟩,
    ⟨28, true, ((mkRat (71437) 125000))⟩,
    ⟨35, true, ((mkRat (320039) 1000000))⟩,
    ⟨358, false, ((mkRat (541711) 1000000))⟩,
    ⟨49, true, ((mkRat (264) 625))⟩,
    ⟨89, true, ((mkRat (15219) 50000))⟩,
    ⟨134, false, ((mkRat (503439) 1000000))⟩,
    ⟨348, true, ((mkRat (61441) 200000))⟩,
    ⟨238, true, ((mkRat (62813) 250000))⟩,
    ⟨459, true, ((mkRat (44121) 250000))⟩,
    ⟨345, true, ((mkRat (52561) 200000))⟩,
    ⟨359, true, ((mkRat (117297) 1000000))⟩,
    ⟨136, true, ((mkRat (43793) 250000))⟩,
    ⟨346, true, ((mkRat (209339) 1000000))⟩,
    ⟨15, true, ((mkRat (173269) 1000000))⟩,
    ⟨45, true, ((mkRat (153229) 1000000))⟩,
    ⟨345, false, ((mkRat (458499) 1000000))⟩,
    ⟨39, false, ((mkRat (55737) 100000))⟩,
    ⟨149, true, ((mkRat (13549) 125000))⟩,
    ⟨56, true, ((mkRat (134131) 1000000))⟩,
    ⟨368, false, ((mkRat (392873) 1000000))⟩,
    ⟨13, true, ((mkRat (354657) 500000))⟩,
    ⟨35, true, ((mkRat (320131) 1000000))⟩,
    ⟨358, false, ((mkRat (541619) 1000000))⟩,
    ⟨49, true, ((mkRat (422713) 1000000))⟩,
    ⟨123, true, ((mkRat (90293) 250000))⟩,
    ⟨15, true, ((mkRat (173309) 1000000))⟩,
    ⟨45, true, ((mkRat (153249) 1000000))⟩,
    ⟨138, true, ((mkRat (10553) 31250))⟩,
    ⟨39, true, ((mkRat (233203) 1000000))⟩,
    ⟨239, true, ((mkRat (102319) 1000000))⟩,
    ⟨48, true, ((mkRat (53113) 250000))⟩,
    ⟨56, true, ((mkRat (67077) 500000))⟩,
    ⟨489, true, ((mkRat (121319) 1000000))⟩,
    ⟨135, true, ((mkRat (216013) 1000000))⟩,
    ⟨245, true, ((mkRat (148381) 1000000))⟩,
    ⟨258, true, ((mkRat (130077) 500000))⟩,
    ⟨589, true, ((mkRat (23689) 200000))⟩,
    ⟨25, true, ((mkRat (218881) 1000000))⟩,
    ⟨13, true, ((mkRat (709453) 1000000))⟩,
    ⟨28, true, ((mkRat (114407) 200000))⟩,
    ⟨35, true, ((mkRat (160077) 500000))⟩,
    ⟨358, false, ((mkRat (135399) 250000))⟩,
    ⟨49, true, ((mkRat (422733) 1000000))⟩,
    ⟨89, true, ((mkRat (60889) 200000))⟩,
    ⟨134, false, ((mkRat (503139) 1000000))⟩,
    ⟨348, true, ((mkRat (307319) 1000000))⟩,
    ⟨459, true, ((mkRat (17657) 100000))⟩,
    ⟨345, true, ((mkRat (131407) 500000))⟩,
    ⟨359, true, ((mkRat (29349) 250000))⟩,
    ⟨136, true, ((mkRat (8761) 50000))⟩,
    ⟨15, true, ((mkRat (17333) 100000))⟩,
    ⟨149, true, ((mkRat (21679) 200000))⟩,
    ⟨56, true, ((mkRat (26847) 200000))⟩,
    ⟨368, false, ((mkRat (24551) 62500))⟩,
    ⟨13, true, ((mkRat (709497) 1000000))⟩,
    ⟨35, true, ((mkRat (64047) 200000))⟩,
    ⟨358, false, ((mkRat (108303) 200000))⟩,
    ⟨123, true, ((mkRat (18061) 50000))⟩,
    ⟨15, true, ((mkRat (173361) 1000000))⟩,
    ⟨45, true, ((mkRat (153361) 1000000))⟩,
    ⟨138, true, ((mkRat (67567) 200000))⟩,
    ⟨39, true, ((mkRat (29177) 125000))⟩,
    ⟨48, true, ((mkRat (1063) 5000))⟩,
    ⟨56, true, ((mkRat (26851) 200000))⟩,
    ⟨135, true, ((mkRat (108009) 500000))⟩,
    ⟨258, true, ((mkRat (2603) 10000))⟩,
    ⟨589, true, ((mkRat (4739) 40000))⟩,
    ⟨25, true, ((mkRat (109537) 500000))⟩,
    ⟨35, true, ((mkRat (64051) 200000))⟩,
    ⟨358, false, ((mkRat (108299) 200000))⟩,
    ⟨49, true, ((mkRat (422931) 1000000))⟩,
    ⟨89, true, ((mkRat (12179) 40000))⟩,
    ⟨459, true, ((mkRat (176621) 1000000))⟩,
    ⟨45, true, ((mkRat (30683) 200000))⟩,
    ⟨39, false, ((mkRat (22291) 40000))⟩,
    ⟨56, true, ((mkRat (33577) 250000))⟩,
    ⟨368, false, ((mkRat (78553) 200000))⟩,
    ⟨35, true, ((mkRat (80077) 250000))⟩,
    ⟨49, true, ((mkRat (105759) 250000))⟩,
    ⟨56, true, ((mkRat (134321) 1000000))⟩,
    ⟨489, true, ((mkRat (121409) 1000000))⟩,
    ⟨35, true, ((mkRat (320321) 1000000))⟩,
    ⟨358, false, ((mkRat (541429) 1000000))⟩,
    ⟨348, true, ((mkRat (307409) 1000000))⟩,
    ⟨356, false, ((mkRat (20747) 125000))⟩]
theorem bittt_node_rmpppmmpmpEndRecords_eq : bittt_node_rmpppmmpmpEndRecords = bittt_node_rmpppmmpmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmpmpEndArea0_checked :
    bittt_node_rmpppmmpmpEnd.area.checkSlice .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 bittt_node_rmpppmmpmpEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndArea1_checked :
    bittt_node_rmpppmmpmpEnd.area.checkSlice .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 bittt_node_rmpppmmpmpEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndArea2_checked :
    bittt_node_rmpppmmpmpEnd.area.checkSlice .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 bittt_node_rmpppmmpmpEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndArea3_checked :
    bittt_node_rmpppmmpmpEnd.area.checkSlice .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 bittt_node_rmpppmmpmpEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndArea4_checked :
    bittt_node_rmpppmmpmpEnd.area.checkSlice .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 bittt_node_rmpppmmpmpEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndArea5_checked :
    bittt_node_rmpppmmpmpEnd.area.checkSlice .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 bittt_node_rmpppmmpmpEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndArea6_checked :
    bittt_node_rmpppmmpmpEnd.area.checkSlice .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 bittt_node_rmpppmmpmpEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndArea7_checked :
    bittt_node_rmpppmmpmpEnd.area.checkSlice .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 bittt_node_rmpppmmpmpEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndArea8_checked :
    bittt_node_rmpppmmpmpEnd.area.checkSlice .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 bittt_node_rmpppmmpmpEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndArea9_checked :
    bittt_node_rmpppmmpmpEnd.area.checkSlice .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 bittt_node_rmpppmmpmpEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndArea10_checked :
    bittt_node_rmpppmmpmpEnd.area.checkSlice .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 bittt_node_rmpppmmpmpEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndArea11_checked :
    bittt_node_rmpppmmpmpEnd.area.checkSlice .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 bittt_node_rmpppmmpmpEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndArea12_checked :
    bittt_node_rmpppmmpmpEnd.area.checkSlice .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 bittt_node_rmpppmmpmpEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndArea13_checked :
    bittt_node_rmpppmmpmpEnd.area.checkSlice .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 bittt_node_rmpppmmpmpEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndArea14_checked :
    bittt_node_rmpppmmpmpEnd.area.checkSlice .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 bittt_node_rmpppmmpmpEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndArea15_checked :
    bittt_node_rmpppmmpmpEnd.area.checkSlice .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 bittt_node_rmpppmmpmpEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndArea16_checked :
    bittt_node_rmpppmmpmpEnd.area.checkSlice .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 bittt_node_rmpppmmpmpEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndArea17_checked :
    bittt_node_rmpppmmpmpEnd.area.checkSlice .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 bittt_node_rmpppmmpmpEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndArea18_checked :
    bittt_node_rmpppmmpmpEnd.area.checkSlice .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 bittt_node_rmpppmmpmpEndRecords (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndArea19_checked :
    bittt_node_rmpppmmpmpEnd.area.checkSlice .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 bittt_node_rmpppmmpmpEndRecords (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndArea20_checked :
    bittt_node_rmpppmmpmpEnd.area.checkSlice .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 bittt_node_rmpppmmpmpEndRecords (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndArea21_checked :
    bittt_node_rmpppmmpmpEnd.area.checkSlice .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 bittt_node_rmpppmmpmpEndRecords (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndArea22_checked :
    bittt_node_rmpppmmpmpEnd.area.checkSlice .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 bittt_node_rmpppmmpmpEndRecords (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndArea23_checked :
    bittt_node_rmpppmmpmpEnd.area.checkSlice .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 bittt_node_rmpppmmpmpEndRecords (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndArea24_checked :
    bittt_node_rmpppmmpmpEnd.area.checkSlice .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 bittt_node_rmpppmmpmpEndRecords (288,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndArea25_checked :
    bittt_node_rmpppmmpmpEnd.area.checkSlice .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 bittt_node_rmpppmmpmpEndRecords (300,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndArea26_checked :
    bittt_node_rmpppmmpmpEnd.area.checkSlice .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 bittt_node_rmpppmmpmpEndRecords (312,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndArea27_checked :
    bittt_node_rmpppmmpmpEnd.area.checkSlice .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 bittt_node_rmpppmmpmpEndRecords (324,10) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmpEndArea_checked :
    bittt_node_rmpppmmpmpEnd.area.check .bittt bittt_node_rmpppmmpmpEndInput bittt_node_rmpppmmpmpEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmpmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 10)] bittt_node_rmpppmmpmpEndRecords_eq (by decide +kernel) bittt_node_rmpppmmpmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmpmpEndArea0_checked, bittt_node_rmpppmmpmpEndArea1_checked, bittt_node_rmpppmmpmpEndArea2_checked, bittt_node_rmpppmmpmpEndArea3_checked, bittt_node_rmpppmmpmpEndArea4_checked, bittt_node_rmpppmmpmpEndArea5_checked, bittt_node_rmpppmmpmpEndArea6_checked, bittt_node_rmpppmmpmpEndArea7_checked, bittt_node_rmpppmmpmpEndArea8_checked, bittt_node_rmpppmmpmpEndArea9_checked, bittt_node_rmpppmmpmpEndArea10_checked, bittt_node_rmpppmmpmpEndArea11_checked, bittt_node_rmpppmmpmpEndArea12_checked, bittt_node_rmpppmmpmpEndArea13_checked, bittt_node_rmpppmmpmpEndArea14_checked, bittt_node_rmpppmmpmpEndArea15_checked, bittt_node_rmpppmmpmpEndArea16_checked, bittt_node_rmpppmmpmpEndArea17_checked, bittt_node_rmpppmmpmpEndArea18_checked, bittt_node_rmpppmmpmpEndArea19_checked, bittt_node_rmpppmmpmpEndArea20_checked, bittt_node_rmpppmmpmpEndArea21_checked, bittt_node_rmpppmmpmpEndArea22_checked, bittt_node_rmpppmmpmpEndArea23_checked, bittt_node_rmpppmmpmpEndArea24_checked, bittt_node_rmpppmmpmpEndArea25_checked, bittt_node_rmpppmmpmpEndArea26_checked, bittt_node_rmpppmmpmpEndArea27_checked]

theorem bittt_node_rmpppmmpmpEnd_checked : bittt_node_rmpppmmpmpEnd.check .bittt bittt_node_rmpppmmpmpEndInput (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  apply WeightedLeaf.check_of_parts bittt_node_rmpppmmpmpEndSigns_checked bittt_node_rmpppmmpmpEndArea_checked
  rw [← bittt_node_rmpppmmpmpEndRecords_eq]
  decide +kernel

def bittt_node_rmpppmmpmp : Branch :=
  .refine bittt_node_rmpppmmpmpStage0 (.refine bittt_node_rmpppmmpmpStage1 (.weighted bittt_node_rmpppmmpmpEnd))

theorem bittt_node_rmpppmmpmp_checked : bittt_node_rmpppmmpmp.check .bittt [((mkRat (347) 500), (mkRat (911901) 1000000)), ((mkRat (65877) 125000), (mkRat (911901) 1000000)), ((mkRat (101951) 1000000), (mkRat (198233) 500000)), ((mkRat (101951) 1000000), (mkRat (198233) 500000)), ((mkRat (47277) 200000), (mkRat (82287) 200000)), ((mkRat (3267) 10000), (mkRat (573749) 1000000)), ((mkRat (425041) 1000000), (mkRat (867061) 1000000)), ((mkRat (34081) 250000), (mkRat (102929) 250000)), ((mkRat (124323) 200000), 1), ((mkRat (25789) 62500), (mkRat (438397) 500000)), ((mkRat (43889) 100000), (mkRat (856467) 1000000)), ((mkRat (34709) 40000), 1), ((mkRat (18407) 40000), (mkRat (436403) 500000)), ((mkRat (187173) 500000), (mkRat (169109) 200000))] (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  change bittt_node_rmpppmmpmpStage0.check .bittt bittt_node_rmpppmmpmpStage0Input (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) && (bittt_node_rmpppmmpmpStage1.check .bittt bittt_node_rmpppmmpmpStage1Input (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) && (bittt_node_rmpppmmpmpEnd.check .bittt bittt_node_rmpppmmpmpEndInput (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))) = true
  rw [bittt_node_rmpppmmpmpStage0_checked, bittt_node_rmpppmmpmpStage1_checked, bittt_node_rmpppmmpmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
