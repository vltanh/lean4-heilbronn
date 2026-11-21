module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmmpppmmmmpm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpppmmmmpmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-11591084893) 62500000000)),
    .box (0, 3, 9) true ((mkRat (-8390999119) 62500000000)),
    .box (0, 4, 5) false ((mkRat (-2405455437) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-8614946619) 50000000000)),
    .box (1, 2, 9) true ((mkRat (3422361199) 62500000000)),
    .box (1, 5, 7) true ((mkRat (61076172703) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (851278407) 50000000000)),
    .box (1, 8, 9) false ((mkRat (85958759547) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (4595502741) 62500000000)),
    .box (3, 5, 8) false ((mkRat (-6080423427) 200000000000)),
    .box (3, 6, 8) false ((mkRat (91524748047) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-73234819049) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (6054990063) 125000000000)),
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 4, ((0, 4, 6), false)⟩ 8 4 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 9), [], 1, ((1, 6, 9), false)⟩ 4 1 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (686359179337) 1000000000000)),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 0, 7, 8, 9⟩ ((6, 8, 9), false)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (428911) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (98366877651) 1000000000000))),
    (.floor (0, 1, 6) false, ((mkRat (48392741397) 500000000000))),
    (.floor (0, 1, 7) false, ((mkRat (304907254057) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (28010149439) 31250000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (67884542939) 500000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (450133) 500000))),
    (.cap (0, 1, 8) false .box, ((mkRat (396259732161) 500000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (450133) 500000))),
    (.cap (0, 2, 7) true .box, ((mkRat (99064820507) 125000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247332587391) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (403442819111) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (47401277901) 50000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (115091161521) 125000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (78868334319) 100000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (412398128599) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (349945355877) 500000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (388511) 500000))),
    (.cap (1, 4, 7) false .box, ((mkRat (268061112501) 500000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (349533430863) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (174190072383) 250000000000)))], #[⟨.relation (.fan (0, 3, 7) 9), [46, 33, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (310443) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 13, 8, 12, 56], ⟨areaIndex (0, 4, 5), true, ((mkRat (176047) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [9, 13, 8, 15, 56], ⟨areaIndex (0, 5, 7), true, ((mkRat (117881) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [27, 9, 32, 7, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (292169) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [32, 10, 34, 9, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (95449) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [59, 1, 19, 7, 51], ⟨areaIndex (0, 4, 7), true, ((mkRat (12379) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [28, 1, 20, 7, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (313681) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [26, 57, 35, 7, 54], ⟨areaIndex (0, 4, 6), true, ((mkRat (71331) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 6⟩), [29, 4, 21, 9, 52], ⟨areaIndex (0, 6, 7), true, ((mkRat (6017) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 61, 39, 9, 55], ⟨areaIndex (0, 7, 8), true, ((mkRat (4547) 31250))⟩⟩,
    ⟨.relation (.six 0 3 1 4 6 7), [18, 9, 36, 0, 21, 7, 53], ⟨areaIndex (0, 3, 6), true, ((mkRat (5473) 15625))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [16, 58, 23, 4, 17, 9, 44], ⟨areaIndex (1, 3, 5), true, ((mkRat (137413) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [25, 64, 35, 9, 26, 58, 48], ⟨areaIndex (3, 5, 6), true, ((mkRat (2807) 20000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [7, 21, 59, 3, 9, 18, 48], ⟨areaIndex (1, 3, 6), true, ((mkRat (95673) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [62, 6, 7, 17, 1, 23, 41], ⟨areaIndex (2, 4, 5), true, ((mkRat (33651) 250000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 7 8), [9, 37, 32, 63, 65, 26, 47], ⟨areaIndex (4, 6, 7), true, ((mkRat (96349) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 3 7 9), [60, 11, 15, 27, 10, 39, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (97317) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 71, 7, 21, 1, 29, 51], ⟨areaIndex (0, 6, 7), true, ((mkRat (215219) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [0, 38, 7, 22, 1, 31, 51], ⟨areaIndex (0, 6, 9), true, ((mkRat (47113) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 40, 27, 15, 11, 60, 47], ⟨areaIndex (4, 7, 9), true, ((mkRat (143387) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [60, 46, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (618437) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [37, 63, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (164331) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [38, 63, 74], ⟨areaIndex (0, 4, 9), true, ((mkRat (212057) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [26, 69, 18], ⟨areaIndex (1, 3, 4), true, ((mkRat (188673) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [26, 68, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (6527) 20000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 60, 75], ⟨areaIndex (3, 4, 7), true, ((mkRat (82959) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [28, 34, 72], ⟨areaIndex (3, 4, 8), true, ((mkRat (283317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [43, 70, 57, 6, 10, 24, 28], ⟨areaIndex (3, 5, 9), true, ((mkRat (120809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [45, 80, 57, 8, 9, 81], ⟨areaIndex (3, 5, 7), true, ((mkRat (260123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [45, 26, 63, 66, 65, 32, 39], ⟨areaIndex (6, 7, 8), true, ((mkRat (19587) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 6, true⟩, [46, 60, 15, 10, 3, 69, 21], ⟨areaIndex (1, 6, 9), true, ((mkRat (52391) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [46, 60, 15, 10, 77, 82, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (35703) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [46, 60, 15, 10, 14, 30, 85], ⟨areaIndex (6, 8, 9), true, ((mkRat (7259) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [76, 83, 13, 8, 7, 78], ⟨areaIndex (0, 4, 5), true, ((mkRat (99283) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [76, 83, 13, 8, 9, 15], ⟨areaIndex (0, 5, 7), true, ((mkRat (29587) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [76, 83, 13, 8, 45, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (169449) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [50, 38, 74, 63, 65, 39, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (2473) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [53, 71, 21, 18, 0, 7, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (69497) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [53, 71, 21, 18, 67, 80, 84], ⟨areaIndex (3, 5, 6), true, ((mkRat (191473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [91, 35, 94, 26, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (69913) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [91, 35, 94, 26, 7, 89], ⟨areaIndex (0, 4, 6), true, ((mkRat (150229) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 1, 4, 9, 3), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 1, 4) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 9) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 4, 9) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 1, 3) false), ((mkRat (428911) 1000000))⟩, ⟨.seed (.cap (0, 1, 9) false .box), ((mkRat (388015096133) 500000000000))⟩, ⟨.seed (.cost (0, 3, 9) true [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 9) true .box), ((mkRat (627781179617) 1000000000000))⟩⟩) ⟨areaIndex (0, 1, 3), areaIndex (0, 3, 9), areaIndex (0, 1, 9), (mkRat (20164) 15625)⟩, [0, 76], ⟨areaIndex (0, 1, 9), true, ((mkRat (111683) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [45, 26, 93], ⟨areaIndex (0, 4, 6), false, ((mkRat (68071) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [83, 8, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (306809) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [71, 96, 73], ⟨areaIndex (0, 4, 7), true, ((mkRat (461797) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [37, 96, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (336229) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [38, 96, 74], ⟨areaIndex (0, 4, 9), true, ((mkRat (431681) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [26, 94, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (377473) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 34, 87], ⟨areaIndex (3, 4, 8), true, ((mkRat (82203) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 88], ⟨areaIndex (3, 6, 8), true, ((mkRat (4721) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 13, 8, 102, 76], ⟨areaIndex (0, 4, 5), true, ((mkRat (24963) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [32, 99, 34, 9, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (98177) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [26, 106, 35, 7, 91], ⟨areaIndex (0, 4, 6), true, ((mkRat (30077) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 100, 39, 9, 55], ⟨areaIndex (0, 7, 8), true, ((mkRat (154269) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [16, 90, 23, 4, 17, 9, 44], ⟨areaIndex (1, 3, 5), true, ((mkRat (137493) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [7, 21, 81, 95, 9, 18, 48], ⟨areaIndex (1, 3, 6), true, ((mkRat (211027) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [79, 6, 7, 17, 1, 23, 41], ⟨areaIndex (2, 4, 5), true, ((mkRat (7059) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 7), [95, 81, 21, 7, 4, 26, 51], ⟨areaIndex (0, 6, 7), true, ((mkRat (28239) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [109, 28, 40, 7, 15, 104, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (46029) 250000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 5 9), [8, 38, 13, 26, 99, 35, 98], ⟨areaIndex (3, 5, 9), true, ((mkRat (134657) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 7 8), [9, 37, 32, 108, 109, 26, 47], ⟨areaIndex (4, 6, 7), true, ((mkRat (48983) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [0, 38, 7, 86, 1, 31, 51], ⟨areaIndex (0, 6, 9), true, ((mkRat (10177) 50000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 40, 104, 15, 101, 107, 47], ⟨areaIndex (4, 7, 9), true, ((mkRat (155003) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [112, 6, 106], ⟨areaIndex (0, 2, 4), true, ((mkRat (108471) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [115, 8, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (320657) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [107, 46, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (615709) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [37, 108, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (67277) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [38, 108, 117], ⟨areaIndex (0, 4, 9), true, ((mkRat (17877) 40000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [26, 111, 18], ⟨areaIndex (1, 3, 4), true, ((mkRat (397027) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 107, 118], ⟨areaIndex (3, 4, 7), true, ((mkRat (17309) 50000))⟩⟩,
    ⟨.relation (.contact 0), [119], ⟨areaIndex (0, 1, 3), true, ((mkRat (108471) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [45, 103, 106, 8, 9, 125], ⟨areaIndex (3, 5, 7), true, ((mkRat (297333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 6, true⟩, [46, 107, 15, 120, 95, 111, 21], ⟨areaIndex (1, 6, 9), true, ((mkRat (112301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [46, 107, 15, 120, 122, 104, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (4681) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [46, 107, 15, 120, 14, 105, 92], ⟨areaIndex (6, 8, 9), true, ((mkRat (59729) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 4, false⟩, [47, 34, 114, 120, 45, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (824413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [47, 34, 114, 120, 9, 32], ⟨areaIndex (3, 7, 9), true, ((mkRat (6221) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [121, 115, 13, 8, 126, 97], ⟨areaIndex (0, 1, 5), true, ((mkRat (49637) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [121, 115, 13, 8, 7, 123], ⟨areaIndex (0, 4, 5), true, ((mkRat (202891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [121, 115, 13, 8, 45, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (10569) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [131, 38, 117, 108, 109, 39, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (99911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [53, 116, 21, 18, 126, 7, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (69903) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [53, 116, 21, 18, 110, 103, 127], ⟨areaIndex (3, 5, 6), true, ((mkRat (3232) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [135, 35, 138, 26, 126, 1, 133], ⟨areaIndex (0, 1, 6), true, ((mkRat (14073) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [135, 35, 138, 26, 7, 134], ⟨areaIndex (0, 4, 6), true, ((mkRat (15113) 100000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 1, 4, 9, 3), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 1, 4) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 9) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 4, 9) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 1, 3) false), ((mkRat (428911) 1000000))⟩, ⟨.seed (.cap (0, 1, 9) false .box), ((mkRat (388015096133) 500000000000))⟩, ⟨.seed (.cost (0, 3, 9) true [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 9) true .box), ((mkRat (627781179617) 1000000000000))⟩⟩) ⟨areaIndex (0, 1, 3), areaIndex (0, 3, 9), areaIndex (0, 1, 9), (mkRat (20164) 15625)⟩, [126, 121], ⟨areaIndex (0, 1, 9), true, ((mkRat (226873) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [45, 26, 137], ⟨areaIndex (0, 4, 6), false, ((mkRat (337107) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [46, 132, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (12287) 20000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [116, 140, 113], ⟨areaIndex (0, 4, 7), true, ((mkRat (7422) 15625))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [37, 140, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (33713) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [38, 140, 117], ⟨areaIndex (0, 4, 9), true, ((mkRat (44767) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [26, 138, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (24553) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [28, 132, 118], ⟨areaIndex (3, 4, 7), true, ((mkRat (347539) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 34, 129], ⟨areaIndex (3, 4, 8), true, ((mkRat (20987) 62500))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 130], ⟨areaIndex (3, 6, 8), true, ((mkRat (152729) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 13, 8, 146, 143], ⟨areaIndex (0, 4, 5), true, ((mkRat (203453) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [9, 13, 8, 15, 143], ⟨areaIndex (0, 5, 7), true, ((mkRat (23827) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [26, 151, 35, 7, 135], ⟨areaIndex (0, 4, 6), true, ((mkRat (151207) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 144, 39, 9, 55], ⟨areaIndex (0, 7, 8), true, ((mkRat (156033) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [16, 152, 23, 4, 17, 9, 44], ⟨areaIndex (1, 3, 5), true, ((mkRat (34407) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [7, 21, 148, 139, 9, 18, 48], ⟨areaIndex (1, 3, 6), true, ((mkRat (213753) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [124, 6, 7, 17, 1, 23, 41], ⟨areaIndex (2, 4, 5), true, ((mkRat (71607) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 7), [139, 148, 21, 7, 4, 26, 51], ⟨areaIndex (0, 6, 7), true, ((mkRat (114749) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [154, 28, 40, 7, 15, 149, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (185283) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 5 9), [8, 38, 13, 26, 120, 35, 142], ⟨areaIndex (3, 5, 9), true, ((mkRat (69887) 500000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 7 8), [9, 37, 32, 153, 154, 26, 47], ⟨areaIndex (4, 6, 7), true, ((mkRat (4911) 50000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [126, 38, 7, 128, 1, 31, 51], ⟨areaIndex (0, 6, 9), true, ((mkRat (213831) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 40, 149, 15, 145, 132, 47], ⟨areaIndex (4, 7, 9), true, ((mkRat (31253) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [157, 6, 151], ⟨areaIndex (0, 2, 4), true, ((mkRat (439667) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [160, 8, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (162887) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [161, 153, 158], ⟨areaIndex (0, 4, 7), true, ((mkRat (19157) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [37, 153, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (337207) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [38, 153, 162], ⟨areaIndex (0, 4, 9), true, ((mkRat (229019) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [26, 156, 18], ⟨areaIndex (1, 3, 4), true, ((mkRat (399753) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 132, 163], ⟨areaIndex (3, 4, 7), true, ((mkRat (348801) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [164], ⟨areaIndex (0, 1, 3), true, ((mkRat (439667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [45, 147, 151, 8, 9, 170], ⟨areaIndex (3, 5, 7), true, ((mkRat (61673) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [45, 26, 153, 137, 166, 170], ⟨areaIndex (4, 6, 7), true, ((mkRat (9833) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 6, true⟩, [46, 132, 15, 165, 139, 156, 21], ⟨areaIndex (1, 6, 9), true, ((mkRat (22561) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [46, 132, 15, 165, 167, 149, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (37777) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [46, 132, 15, 165, 14, 150, 136], ⟨areaIndex (6, 8, 9), true, ((mkRat (120277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 4, false⟩, [47, 34, 159, 165, 45, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (82333) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [47, 34, 159, 165, 9, 32], ⟨areaIndex (3, 7, 9), true, ((mkRat (50019) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [143, 160, 13, 8, 171, 141], ⟨areaIndex (0, 1, 5), true, ((mkRat (1009) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [143, 160, 13, 8, 7, 168], ⟨areaIndex (0, 4, 5), true, ((mkRat (102511) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [143, 160, 13, 8, 45, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (168931) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [177, 38, 162, 153, 154, 39, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (100119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [53, 173, 21, 18, 171, 7, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (563001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [53, 173, 21, 18, 155, 147, 172], ⟨areaIndex (3, 5, 6), true, ((mkRat (211517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [181, 35, 184, 26, 171, 1, 179], ⟨areaIndex (0, 1, 6), true, ((mkRat (141799) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [181, 35, 184, 26, 7, 180], ⟨areaIndex (0, 4, 6), true, ((mkRat (75789) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [45, 26, 183], ⟨areaIndex (0, 4, 6), false, ((mkRat (33333) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [46, 178, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (76731) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [173, 186, 158], ⟨areaIndex (0, 4, 7), true, ((mkRat (239703) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [37, 186, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (168789) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [38, 186, 162], ⟨areaIndex (0, 4, 9), true, ((mkRat (458409) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [26, 184, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (397517) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [28, 178, 163], ⟨areaIndex (3, 4, 7), true, ((mkRat (349303) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 34, 175], ⟨areaIndex (3, 4, 8), true, ((mkRat (84277) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 176], ⟨areaIndex (3, 6, 8), true, ((mkRat (306277) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [165, 1, 191, 171, 45], ⟨areaIndex (0, 1, 9), true, ((mkRat (29293) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 13, 8, 191, 188], ⟨areaIndex (0, 4, 5), true, ((mkRat (102623) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [9, 13, 8, 15, 188], ⟨areaIndex (0, 5, 7), true, ((mkRat (119233) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [26, 197, 35, 7, 181], ⟨areaIndex (0, 4, 6), true, ((mkRat (151609) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [193, 199, 26, 189, 45], ⟨areaIndex (4, 6, 7), true, ((mkRat (49297) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 189, 39, 9, 55], ⟨areaIndex (0, 7, 8), true, ((mkRat (7831) 50000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [16, 198, 23, 4, 17, 9, 44], ⟨areaIndex (1, 3, 5), true, ((mkRat (27529) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [7, 21, 193, 185, 9, 18, 48], ⟨areaIndex (1, 3, 6), true, ((mkRat (53607) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [169, 6, 7, 17, 1, 23, 41], ⟨areaIndex (2, 4, 5), true, ((mkRat (28699) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 7), [185, 193, 21, 7, 4, 26, 51], ⟨areaIndex (0, 6, 7), true, ((mkRat (115193) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [201, 28, 40, 7, 15, 194, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (185537) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 5 9), [8, 38, 13, 26, 165, 35, 187], ⟨areaIndex (3, 5, 9), true, ((mkRat (71393) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [171, 38, 7, 174, 1, 31, 51], ⟨areaIndex (0, 6, 9), true, ((mkRat (53811) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 40, 194, 15, 190, 178, 47], ⟨areaIndex (4, 7, 9), true, ((mkRat (7831) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [204, 6, 197], ⟨areaIndex (0, 2, 4), true, ((mkRat (441741) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [207, 8, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (164393) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [200, 199, 205], ⟨areaIndex (0, 4, 7), true, ((mkRat (480589) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [37, 199, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (337609) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [38, 199, 208], ⟨areaIndex (0, 4, 9), true, ((mkRat (459853) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [26, 203, 18], ⟨areaIndex (1, 3, 4), true, ((mkRat (100107) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 178, 209], ⟨areaIndex (3, 4, 7), true, ((mkRat (174829) 500000))⟩⟩,
    ⟨.relation (.contact 0), [210], ⟨areaIndex (0, 1, 3), true, ((mkRat (441741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [45, 192, 197, 8, 9, 216], ⟨areaIndex (3, 5, 7), true, ((mkRat (7793) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [45, 26, 199, 183, 212, 216], ⟨areaIndex (4, 6, 7), true, ((mkRat (98759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 6, true⟩, [46, 178, 15, 211, 185, 203, 21], ⟨areaIndex (1, 6, 9), true, ((mkRat (22609) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [46, 178, 15, 211, 213, 194, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (75731) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [46, 178, 15, 211, 14, 195, 182], ⟨areaIndex (6, 8, 9), true, ((mkRat (60241) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 4, false⟩, [47, 34, 206, 211, 45, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (205673) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [47, 34, 206, 211, 9, 32], ⟨areaIndex (3, 7, 9), true, ((mkRat (100333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [188, 207, 13, 8, 217, 196], ⟨areaIndex (0, 1, 5), true, ((mkRat (102429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [188, 207, 13, 8, 7, 214], ⟨areaIndex (0, 4, 5), true, ((mkRat (41093) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [188, 207, 13, 8, 45, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (675467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [223, 38, 208, 199, 201, 39, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (100191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [53, 219, 21, 18, 217, 7, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (112871) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [53, 219, 21, 18, 202, 192, 218], ⟨areaIndex (3, 5, 6), true, ((mkRat (5323) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [227, 35, 230, 26, 217, 1, 225], ⟨areaIndex (0, 1, 6), true, ((mkRat (142313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [227, 35, 230, 26, 7, 226], ⟨areaIndex (0, 4, 6), true, ((mkRat (151697) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [45, 26, 229], ⟨areaIndex (0, 4, 6), false, ((mkRat (41497) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [46, 224, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (613553) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [219, 232, 205], ⟨areaIndex (0, 4, 7), true, ((mkRat (240421) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [37, 232, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (337697) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [38, 232, 208], ⟨areaIndex (0, 4, 9), true, ((mkRat (459941) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [26, 230, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (9973) 25000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [28, 224, 209], ⟨areaIndex (3, 4, 7), true, ((mkRat (349953) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 34, 221], ⟨areaIndex (3, 4, 8), true, ((mkRat (168731) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 222], ⟨areaIndex (3, 6, 8), true, ((mkRat (153241) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [211, 1, 237, 217, 45], ⟨areaIndex (0, 1, 9), true, ((mkRat (14767) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 13, 8, 237, 234], ⟨areaIndex (0, 4, 5), true, ((mkRat (205577) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [9, 13, 8, 15, 234], ⟨areaIndex (0, 5, 7), true, ((mkRat (11929) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [26, 243, 35, 7, 227], ⟨areaIndex (0, 4, 6), true, ((mkRat (4741) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [239, 245, 26, 235, 45], ⟨areaIndex (4, 6, 7), true, ((mkRat (19773) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 235, 39, 9, 55], ⟨areaIndex (0, 7, 8), true, ((mkRat (156811) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [16, 244, 23, 4, 17, 9, 44], ⟨areaIndex (1, 3, 5), true, ((mkRat (27531) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [7, 21, 239, 231, 9, 18, 48], ⟨areaIndex (1, 3, 6), true, ((mkRat (53681) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [215, 6, 7, 17, 1, 23, 41], ⟨areaIndex (2, 4, 5), true, ((mkRat (28713) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 7), [231, 239, 21, 7, 4, 26, 51], ⟨areaIndex (0, 6, 7), true, ((mkRat (9231) 40000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [247, 28, 40, 7, 15, 240, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (185609) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 5 9), [8, 38, 13, 26, 211, 35, 233], ⟨areaIndex (3, 5, 9), true, ((mkRat (36053) 250000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [217, 38, 7, 220, 1, 31, 51], ⟨areaIndex (0, 6, 9), true, ((mkRat (215827) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 40, 240, 15, 236, 224, 47], ⟨areaIndex (4, 7, 9), true, ((mkRat (39193) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [250, 6, 243], ⟨areaIndex (0, 2, 4), true, ((mkRat (221071) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [253, 8, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (82553) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [246, 245, 251], ⟨areaIndex (0, 4, 7), true, ((mkRat (60169) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [37, 245, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (21107) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [38, 245, 254], ⟨areaIndex (0, 4, 9), true, ((mkRat (460539) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [26, 249, 18], ⟨areaIndex (1, 3, 4), true, ((mkRat (100181) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 224, 255], ⟨areaIndex (3, 4, 7), true, ((mkRat (70021) 200000))⟩⟩,
    ⟨.relation (.contact 0), [256], ⟨areaIndex (0, 1, 3), true, ((mkRat (221071) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [45, 238, 243, 8, 9, 262], ⟨areaIndex (3, 5, 7), true, ((mkRat (312747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [45, 26, 245, 229, 258, 262], ⟨areaIndex (4, 6, 7), true, ((mkRat (12367) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 6, true⟩, [46, 224, 15, 257, 231, 249, 21], ⟨areaIndex (1, 6, 9), true, ((mkRat (113161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [46, 224, 15, 257, 259, 240, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (30321) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [46, 224, 15, 257, 14, 241, 228], ⟨areaIndex (6, 8, 9), true, ((mkRat (30137) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 4, false⟩, [47, 34, 252, 257, 45, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (82239) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [47, 34, 252, 257, 9, 32], ⟨areaIndex (3, 7, 9), true, ((mkRat (100473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [234, 253, 13, 8, 263, 242], ⟨areaIndex (0, 1, 5), true, ((mkRat (102831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [234, 253, 13, 8, 7, 260], ⟨areaIndex (0, 4, 5), true, ((mkRat (51417) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [234, 253, 13, 8, 45, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (675317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [269, 38, 254, 245, 247, 39, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (12527) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [53, 265, 21, 18, 263, 7, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (564617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [53, 265, 21, 18, 248, 238, 264], ⟨areaIndex (3, 5, 6), true, ((mkRat (53337) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [273, 35, 276, 26, 263, 1, 271], ⟨areaIndex (0, 1, 6), true, ((mkRat (28487) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [273, 35, 276, 26, 7, 272], ⟨areaIndex (0, 4, 6), true, ((mkRat (75879) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [45, 26, 275], ⟨areaIndex (0, 4, 6), false, ((mkRat (165857) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [46, 270, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (613413) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [265, 278, 251], ⟨areaIndex (0, 4, 7), true, ((mkRat (481469) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [37, 278, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (168879) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [38, 278, 254], ⟨areaIndex (0, 4, 9), true, ((mkRat (92117) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [26, 276, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (99837) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [28, 270, 255], ⟨areaIndex (3, 4, 7), true, ((mkRat (70049) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 34, 267], ⟨areaIndex (3, 4, 8), true, ((mkRat (67521) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 268], ⟨areaIndex (3, 6, 8), true, ((mkRat (76637) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [257, 1, 283, 263, 45], ⟨areaIndex (0, 1, 9), true, ((mkRat (236881) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 13, 8, 283, 280], ⟨areaIndex (0, 4, 5), true, ((mkRat (102861) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [9, 13, 8, 15, 280], ⟨areaIndex (0, 5, 7), true, ((mkRat (119317) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [26, 289, 35, 7, 273], ⟨areaIndex (0, 4, 6), true, ((mkRat (75883) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [285, 291, 26, 281, 45], ⟨areaIndex (4, 6, 7), true, ((mkRat (24747) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 281, 39, 9, 55], ⟨areaIndex (0, 7, 8), true, ((mkRat (31379) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [16, 290, 23, 4, 17, 9, 44], ⟨areaIndex (1, 3, 5), true, ((mkRat (137659) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [7, 21, 285, 277, 9, 18, 48], ⟨areaIndex (1, 3, 6), true, ((mkRat (42963) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [261, 6, 7, 17, 1, 23, 41], ⟨areaIndex (2, 4, 5), true, ((mkRat (28719) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 7), [277, 285, 21, 7, 4, 26, 51], ⟨areaIndex (0, 6, 7), true, ((mkRat (46179) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [293, 28, 40, 7, 15, 286, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (4641) 25000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 5 9), [8, 38, 13, 26, 257, 35, 279], ⟨areaIndex (3, 5, 9), true, ((mkRat (72363) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [263, 38, 7, 266, 1, 31, 51], ⟨areaIndex (0, 6, 9), true, ((mkRat (216029) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 40, 286, 15, 282, 270, 47], ⟨areaIndex (4, 7, 9), true, ((mkRat (78421) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [296, 6, 289], ⟨areaIndex (0, 2, 4), true, ((mkRat (442317) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [299, 8, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (165363) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [292, 291, 297], ⟨areaIndex (0, 4, 7), true, ((mkRat (481649) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [37, 291, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (168883) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [38, 291, 300], ⟨areaIndex (0, 4, 9), true, ((mkRat (92159) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [26, 295, 18], ⟨areaIndex (1, 3, 4), true, ((mkRat (80163) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 270, 301], ⟨areaIndex (3, 4, 7), true, ((mkRat (70063) 200000))⟩⟩,
    ⟨.relation (.contact 0), [302], ⟨areaIndex (0, 1, 3), true, ((mkRat (442317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [45, 284, 289, 8, 9, 308], ⟨areaIndex (3, 5, 7), true, ((mkRat (313067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [45, 26, 291, 275, 304, 308], ⟨areaIndex (4, 6, 7), true, ((mkRat (19803) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 6, true⟩, [46, 270, 15, 303, 277, 295, 21], ⟨areaIndex (1, 6, 9), true, ((mkRat (22639) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [46, 270, 15, 303, 305, 286, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (15167) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [46, 270, 15, 303, 14, 287, 274], ⟨areaIndex (6, 8, 9), true, ((mkRat (12057) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 4, false⟩, [47, 34, 298, 303, 45, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (411141) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [47, 34, 298, 303, 9, 32], ⟨areaIndex (3, 7, 9), true, ((mkRat (25131) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [280, 299, 13, 8, 309, 288], ⟨areaIndex (0, 1, 5), true, ((mkRat (102973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [280, 299, 13, 8, 7, 306], ⟨areaIndex (0, 4, 5), true, ((mkRat (205753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [280, 299, 13, 8, 45, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (135049) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [315, 38, 300, 291, 293, 39, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (50113) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [53, 311, 21, 18, 309, 7, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (564731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [53, 311, 21, 18, 294, 284, 310], ⟨areaIndex (3, 5, 6), true, ((mkRat (213481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [319, 35, 322, 26, 309, 1, 317], ⟨areaIndex (0, 1, 6), true, ((mkRat (35621) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [319, 35, 322, 26, 7, 318], ⟨areaIndex (0, 4, 6), true, ((mkRat (75893) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [45, 26, 321], ⟨areaIndex (0, 4, 6), false, ((mkRat (829) 2500))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [46, 316, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (306681) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [311, 324, 297], ⟨areaIndex (0, 4, 7), true, ((mkRat (15053) 31250))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [37, 324, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (168893) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [38, 324, 300], ⟨areaIndex (0, 4, 9), true, ((mkRat (92163) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [26, 322, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (399481) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [28, 316, 301], ⟨areaIndex (3, 4, 7), true, ((mkRat (175183) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 34, 313], ⟨areaIndex (3, 4, 8), true, ((mkRat (33767) 100000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 314], ⟨areaIndex (3, 6, 8), true, ((mkRat (30657) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [303, 1, 329, 309, 45], ⟨areaIndex (0, 1, 9), true, ((mkRat (237113) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 13, 8, 329, 326], ⟨areaIndex (0, 4, 5), true, ((mkRat (102887) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [9, 13, 8, 15, 326], ⟨areaIndex (0, 5, 7), true, ((mkRat (119327) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [26, 335, 35, 7, 319], ⟨areaIndex (0, 4, 6), true, ((mkRat (151789) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [331, 337, 26, 327, 45], ⟨areaIndex (4, 6, 7), true, ((mkRat (24759) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 327, 39, 9, 55], ⟨areaIndex (0, 7, 8), true, ((mkRat (6277) 40000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [16, 336, 23, 4, 17, 9, 44], ⟨areaIndex (1, 3, 5), true, ((mkRat (137661) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [7, 21, 331, 323, 9, 18, 48], ⟨areaIndex (1, 3, 6), true, ((mkRat (214853) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [307, 6, 7, 17, 1, 23, 41], ⟨areaIndex (2, 4, 5), true, ((mkRat (28721) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 7), [323, 331, 21, 7, 4, 26, 51], ⟨areaIndex (0, 6, 7), true, ((mkRat (7217) 31250))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [339, 28, 40, 7, 15, 332, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (46413) 250000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 5 9), [8, 38, 13, 26, 303, 35, 325], ⟨areaIndex (3, 5, 9), true, ((mkRat (3623) 25000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [309, 38, 7, 312, 1, 31, 51], ⟨areaIndex (0, 6, 9), true, ((mkRat (6753) 31250))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 40, 332, 15, 328, 316, 47], ⟨areaIndex (4, 7, 9), true, ((mkRat (15687) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [342, 6, 335], ⟨areaIndex (0, 2, 4), true, ((mkRat (442379) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [345, 8, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (8273) 25000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [338, 337, 343], ⟨areaIndex (0, 4, 7), true, ((mkRat (481769) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [37, 337, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (337789) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [38, 337, 346], ⟨areaIndex (0, 4, 9), true, ((mkRat (92177) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [26, 341, 18], ⟨areaIndex (1, 3, 4), true, ((mkRat (400853) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 316, 347], ⟨areaIndex (3, 4, 7), true, ((mkRat (175197) 500000))⟩⟩,
    ⟨.relation (.contact 0), [348], ⟨areaIndex (0, 1, 3), true, ((mkRat (442379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [45, 330, 335, 8, 9, 354], ⟨areaIndex (3, 5, 7), true, ((mkRat (313167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [45, 26, 337, 321, 350, 354], ⟨areaIndex (4, 6, 7), true, ((mkRat (99047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 6, true⟩, [46, 316, 15, 349, 323, 341, 21], ⟨areaIndex (1, 6, 9), true, ((mkRat (113209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [46, 316, 15, 349, 351, 332, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (9481) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [46, 316, 15, 349, 14, 333, 320], ⟨areaIndex (6, 8, 9), true, ((mkRat (120579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 4, false⟩, [47, 34, 344, 349, 45, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (822241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [47, 34, 344, 349, 9, 32], ⟨areaIndex (3, 7, 9), true, ((mkRat (100543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [326, 345, 13, 8, 355, 334], ⟨areaIndex (0, 1, 5), true, ((mkRat (51513) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [326, 345, 13, 8, 7, 352], ⟨areaIndex (0, 4, 5), true, ((mkRat (25723) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [326, 345, 13, 8, 45, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (675219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [361, 38, 346, 337, 339, 39, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (10023) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [53, 357, 21, 18, 355, 7, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (141193) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [53, 357, 21, 18, 340, 330, 356], ⟨areaIndex (3, 5, 6), true, ((mkRat (213523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [365, 35, 368, 26, 355, 1, 363], ⟨areaIndex (0, 1, 6), true, ((mkRat (142501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [365, 35, 368, 26, 7, 364], ⟨areaIndex (0, 4, 6), true, ((mkRat (37949) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [45, 26, 367], ⟨areaIndex (0, 4, 6), false, ((mkRat (331559) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [46, 362, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (613343) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [357, 370, 343], ⟨areaIndex (0, 4, 7), true, ((mkRat (481787) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [37, 370, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (84449) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [38, 370, 346], ⟨areaIndex (0, 4, 9), true, ((mkRat (115223) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [26, 368, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (399523) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [28, 362, 347], ⟨areaIndex (3, 4, 7), true, ((mkRat (350413) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 34, 359], ⟨areaIndex (3, 4, 8), true, ((mkRat (10553) 31250))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 360], ⟨areaIndex (3, 6, 8), true, ((mkRat (306579) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [349, 1, 375, 355, 45], ⟨areaIndex (0, 1, 9), true, ((mkRat (47439) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 13, 8, 375, 372], ⟨areaIndex (0, 4, 5), true, ((mkRat (6431) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [9, 13, 8, 15, 372], ⟨areaIndex (0, 5, 7), true, ((mkRat (119331) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [26, 381, 35, 7, 365], ⟨areaIndex (0, 4, 6), true, ((mkRat (151797) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [377, 383, 26, 373, 45], ⟨areaIndex (4, 6, 7), true, ((mkRat (49527) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 373, 39, 9, 55], ⟨areaIndex (0, 7, 8), true, ((mkRat (78469) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [16, 382, 23, 4, 17, 9, 44], ⟨areaIndex (1, 3, 5), true, ((mkRat (68831) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [7, 21, 377, 369, 9, 18, 48], ⟨areaIndex (1, 3, 6), true, ((mkRat (214867) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [353, 6, 7, 17, 1, 23, 41], ⟨areaIndex (2, 4, 5), true, ((mkRat (143609) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 7), [369, 377, 21, 7, 4, 26, 51], ⟨areaIndex (0, 6, 7), true, ((mkRat (115481) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [385, 28, 40, 7, 15, 378, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (92829) 500000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 5 9), [8, 38, 13, 26, 349, 35, 371], ⟨areaIndex (3, 5, 9), true, ((mkRat (4531) 31250))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [355, 38, 7, 358, 1, 31, 51], ⟨areaIndex (0, 6, 9), true, ((mkRat (108061) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 40, 378, 15, 374, 362, 47], ⟨areaIndex (4, 7, 9), true, ((mkRat (1961) 12500))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [388, 6, 381], ⟨areaIndex (0, 2, 4), true, ((mkRat (442401) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [391, 8, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (20687) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [384, 383, 389], ⟨areaIndex (0, 4, 7), true, ((mkRat (481813) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [37, 383, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (337797) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [38, 383, 392], ⟨areaIndex (0, 4, 9), true, ((mkRat (460919) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [26, 387, 18], ⟨areaIndex (1, 3, 4), true, ((mkRat (400867) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 362, 393], ⟨areaIndex (3, 4, 7), true, ((mkRat (350423) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [394], ⟨areaIndex (0, 1, 3), true, ((mkRat (442401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [45, 376, 381, 8, 9, 400], ⟨areaIndex (3, 5, 7), true, ((mkRat (783) 2500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [45, 26, 383, 367, 396, 400], ⟨areaIndex (4, 6, 7), true, ((mkRat (49529) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 6, true⟩, [46, 362, 15, 395, 369, 387, 21], ⟨areaIndex (1, 6, 9), true, ((mkRat (56607) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [46, 362, 15, 395, 397, 378, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (75853) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [46, 362, 15, 395, 14, 379, 366], ⟨areaIndex (6, 8, 9), true, ((mkRat (60291) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 4, false⟩, [47, 34, 390, 395, 45, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (32889) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [47, 34, 390, 395, 9, 32], ⟨areaIndex (3, 7, 9), true, ((mkRat (2011) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [372, 391, 13, 8, 401, 380], ⟨areaIndex (0, 1, 5), true, ((mkRat (20609) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [372, 391, 13, 8, 7, 398], ⟨areaIndex (0, 4, 5), true, ((mkRat (51449) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [372, 391, 13, 8, 45, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (675209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [407, 38, 392, 383, 385, 39, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (100231) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [53, 403, 21, 18, 401, 7, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (282393) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [53, 403, 21, 18, 386, 376, 402], ⟨areaIndex (3, 5, 6), true, ((mkRat (6673) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [411, 35, 414, 26, 401, 1, 409], ⟨areaIndex (0, 1, 6), true, ((mkRat (35627) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [411, 35, 414, 26, 7, 410], ⟨areaIndex (0, 4, 6), true, ((mkRat (759) 5000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [45, 26, 413], ⟨areaIndex (0, 4, 6), false, ((mkRat (66309) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [46, 408, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (76667) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [403, 416, 389], ⟨areaIndex (0, 4, 7), true, ((mkRat (24091) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [37, 416, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (1689) 5000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [38, 416, 392], ⟨areaIndex (0, 4, 9), true, ((mkRat (230461) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [26, 414, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (24971) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [28, 408, 393], ⟨areaIndex (3, 4, 7), true, ((mkRat (35043) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 34, 405], ⟨areaIndex (3, 4, 8), true, ((mkRat (168853) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 406], ⟨areaIndex (3, 6, 8), true, ((mkRat (153291) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [395, 1, 421, 401, 45], ⟨areaIndex (0, 1, 9), true, ((mkRat (9489) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 13, 8, 421, 418], ⟨areaIndex (0, 4, 5), true, ((mkRat (205799) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [28, 401, 399, 395, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (175701) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [26, 427, 35, 7, 411], ⟨areaIndex (0, 4, 6), true, ((mkRat (151801) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [423, 429, 26, 419, 45], ⟨areaIndex (4, 6, 7), true, ((mkRat (99061) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 419, 39, 9, 55], ⟨areaIndex (0, 7, 8), true, ((mkRat (78471) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [7, 21, 423, 415, 9, 18, 48], ⟨areaIndex (1, 3, 6), true, ((mkRat (26859) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [399, 6, 7, 17, 1, 23, 41], ⟨areaIndex (2, 4, 5), true, ((mkRat (14361) 100000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [423, 6, 419, 23, 9, 433, 45], ⟨areaIndex (2, 5, 7), true, ((mkRat (89487) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 7), [415, 423, 21, 7, 4, 26, 51], ⟨areaIndex (0, 6, 7), true, ((mkRat (230969) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [431, 28, 40, 7, 15, 424, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (185659) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 5 9), [8, 38, 13, 26, 395, 35, 417], ⟨areaIndex (3, 5, 9), true, ((mkRat (72509) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [401, 38, 7, 404, 1, 31, 51], ⟨areaIndex (0, 6, 9), true, ((mkRat (54033) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [401, 393, 399, 15, 1, 408, 45], ⟨areaIndex (1, 7, 9), true, ((mkRat (117287) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 40, 424, 15, 420, 408, 47], ⟨areaIndex (4, 7, 9), true, ((mkRat (39221) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [433, 6, 427], ⟨areaIndex (0, 2, 4), true, ((mkRat (442409) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [437, 8, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (165509) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [430, 429, 435], ⟨areaIndex (0, 4, 7), true, ((mkRat (481831) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [37, 429, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (337801) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [38, 429, 438], ⟨areaIndex (0, 4, 9), true, ((mkRat (460933) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [26, 432, 18], ⟨areaIndex (1, 3, 4), true, ((mkRat (50109) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 408, 440], ⟨areaIndex (3, 4, 7), true, ((mkRat (175217) 500000))⟩⟩,
    ⟨.relation (.contact 0), [441], ⟨areaIndex (0, 1, 3), true, ((mkRat (442409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [45, 422, 427, 8, 9, 447], ⟨areaIndex (3, 5, 7), true, ((mkRat (31321) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [45, 26, 429, 413, 443, 447], ⟨areaIndex (4, 6, 7), true, ((mkRat (99063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 6, true⟩, [46, 408, 15, 442, 415, 432, 21], ⟨areaIndex (1, 6, 9), true, ((mkRat (1769) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [46, 408, 15, 442, 444, 424, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (15171) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [46, 408, 15, 442, 14, 425, 412], ⟨areaIndex (6, 8, 9), true, ((mkRat (120583) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [47, 34, 436, 442, 9, 32], ⟨areaIndex (3, 7, 9), true, ((mkRat (12569) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [418, 437, 13, 8, 448, 426], ⟨areaIndex (0, 1, 5), true, ((mkRat (25763) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [418, 437, 13, 8, 7, 445], ⟨areaIndex (0, 4, 5), true, ((mkRat (1029) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [418, 437, 13, 8, 45, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (135041) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [49, 37, 14, 429, 15, 440, 40], ⟨areaIndex (6, 7, 9), true, ((mkRat (100533) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 5, true⟩, [52, 454, 439, 428, 17, 23, 434], ⟨areaIndex (2, 5, 9), true, ((mkRat (2811) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [53, 450, 21, 18, 448, 7, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (564791) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [53, 450, 21, 18, 386, 422, 449], ⟨areaIndex (3, 5, 6), true, ((mkRat (10677) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [457, 35, 461, 26, 448, 1, 455], ⟨areaIndex (0, 1, 6), true, ((mkRat (14251) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [457, 35, 461, 26, 7, 456], ⟨areaIndex (0, 4, 6), true, ((mkRat (75901) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 5), [459, 6, 13], ⟨areaIndex (0, 2, 9), true, ((mkRat (7461) 25000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [45, 26, 460], ⟨areaIndex (0, 4, 6), false, ((mkRat (16577) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [46, 454, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (306667) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [450, 463, 435], ⟨areaIndex (0, 4, 7), true, ((mkRat (240917) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [37, 463, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (168901) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [38, 463, 438], ⟨areaIndex (0, 4, 9), true, ((mkRat (230467) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [38, 18, 451], ⟨areaIndex (1, 4, 9), true, ((mkRat (18701) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [26, 461, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (19977) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [28, 454, 440], ⟨areaIndex (3, 4, 7), true, ((mkRat (87609) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 34, 452], ⟨areaIndex (3, 4, 8), true, ((mkRat (33771) 100000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [454, 31, 458], ⟨areaIndex (3, 6, 7), true, ((mkRat (58817) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 453], ⟨areaIndex (3, 6, 8), true, ((mkRat (306583) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [442, 1, 469, 448, 45], ⟨areaIndex (0, 1, 9), true, ((mkRat (237237) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [8, 476, 448, 13, 466], ⟨areaIndex (0, 1, 5), true, ((mkRat (51527) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 13, 8, 469, 466], ⟨areaIndex (0, 4, 5), true, ((mkRat (205801) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [9, 13, 8, 15, 466], ⟨areaIndex (0, 5, 7), true, ((mkRat (119333) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 7⟩), [472, 8, 471, 9, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (313213) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [472, 463, 26, 467, 45], ⟨areaIndex (4, 6, 7), true, ((mkRat (12383) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 467, 39, 9, 55], ⟨areaIndex (0, 7, 8), true, ((mkRat (9809) 62500))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [7, 21, 472, 462, 9, 18, 48], ⟨areaIndex (1, 3, 6), true, ((mkRat (107437) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [446, 6, 7, 17, 1, 23, 41], ⟨areaIndex (2, 4, 5), true, ((mkRat (143611) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [472, 6, 467, 23, 9, 484, 45], ⟨areaIndex (2, 5, 7), true, ((mkRat (5593) 31250))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 7), [462, 472, 21, 7, 4, 26, 51], ⟨areaIndex (0, 6, 7), true, ((mkRat (57743) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [482, 28, 40, 7, 15, 473, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (9283) 50000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 5 9), [8, 38, 13, 26, 442, 35, 465], ⟨areaIndex (3, 5, 9), true, ((mkRat (36257) 250000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [448, 38, 7, 451, 1, 31, 51], ⟨areaIndex (0, 6, 9), true, ((mkRat (43227) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 40, 473, 15, 468, 454, 47], ⟨areaIndex (4, 7, 9), true, ((mkRat (31377) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [17, 6, 477], ⟨areaIndex (0, 1, 2), true, ((mkRat (144527) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [484, 6, 478], ⟨areaIndex (0, 2, 4), true, ((mkRat (110603) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [485, 6, 479], ⟨areaIndex (0, 2, 7), true, ((mkRat (391309) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [488, 8, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (82757) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [38, 463, 489], ⟨areaIndex (0, 4, 9), true, ((mkRat (460937) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [481, 18, 21], ⟨areaIndex (1, 4, 7), true, ((mkRat (35633) 125000))⟩⟩,
    ⟨.relation (.contact 0), [492], ⟨areaIndex (0, 1, 3), true, ((mkRat (110603) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 3, true⟩, [46, 454, 15, 494, 497, 52], ⟨areaIndex (1, 3, 9), false, ((mkRat (267751) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 1, false⟩, [47, 34, 487, 494, 41, 42], ⟨areaIndex (0, 1, 9), false, ((mkRat (774329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 2, false⟩, [53, 481, 21, 18, 491, 492, 493], ⟨areaIndex (0, 2, 6), true, ((mkRat (166697) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [53, 481, 21, 18, 386, 471, 480], ⟨areaIndex (3, 5, 6), true, ((mkRat (213541) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 493 (0, 2, 7) true, [((mkRat (-391309) 1000000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 497 (0, 1, 3) false, [((mkRat (-110603) 250000), []), (1, [0])]⟩,
    ⟨.endpoint 496 (1, 4, 7) false, [((mkRat (-35633) 125000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 17 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 480 (3, 5, 7) false, [((mkRat (-313213) 1000000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 500 (0, 2, 6) true, [((mkRat (-166697) 500000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 474 (3, 6, 7) false, [((mkRat (-58817) 200000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 490 (4, 7, 9) false, [((mkRat (-31377) 200000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 501 (3, 5, 6) false, [((mkRat (-213541) 1000000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 479 (0, 5, 7) true, [((mkRat (-119333) 1000000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 486 (0, 6, 7) false, [((mkRat (-57743) 250000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 483 (1, 3, 6) true, [((mkRat (-107437) 500000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 21 (1, 6, 7) false, [((mkRat (-93) 1000), []), (1, [0, 6]), (-1, [0, 8]), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 494 (0, 3, 9) true, [((mkRat (-82757) 250000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 495 (0, 4, 9) false, [((mkRat (-460937) 1000000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 475 (3, 6, 8) false, [((mkRat (-306583) 1000000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 458 (6, 7, 9) false, [((mkRat (-100533) 1000000), []), (-1, [6, 9]), (1, [6, 13]), (1, [7, 8]), (-1, [7, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (0, 2, 3, 9) [5] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.pentagon ⟨⟨(3, 9, 4, 1, 0), true, ((mkRat (3049) 10000), (mkRat (547) 1000), (mkRat (3049) 10000)), ⟨.record 28, (mkRat (93) 1000)⟩, ⟨.record 470, (mkRat (18701) 62500)⟩, ⟨.record 1, (mkRat (93) 1000)⟩, ⟨.record 494, (mkRat (82757) 250000)⟩, ⟨.record 498, (mkRat (267751) 500000)⟩, ⟨.record 497, (mkRat (110603) 250000)⟩, ⟨.record 499, (mkRat (774329) 1000000)⟩⟩, true, ⟨.record 466, (mkRat (306667) 500000)⟩⟩, [((mkRat (-9060653) 12500000), [0]), ((mkRat (522729) 390625), [0, 12])]⟩,
    ⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 9 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 32 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 473 (3, 4, 8) false, [((mkRat (-133771) 100000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 39 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 6 (0, 2, 5) true, [((mkRat (-93) 1000), []), (1, [1, 5])]⟩,
    ⟨.endpoint 26 (3, 4, 6) true, [((mkRat (907) 1000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 37 (4, 6, 8) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 40 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 464 (0, 2, 9) true, [((mkRat (-7461) 25000), []), (1, [1, 13])]⟩,
    ⟨.endpoint 34 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 35 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (1, 7, 8, 4) [6] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 11]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.relation (.contact 0), [(1, [0]), (-1, [1])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    ⟨.top .deficits, [((mkRat (-2029) 250), []), (2, [2]), (3, [2, 3]), (-5, [2, 8]), (2, [3]), (-5, [3, 11]), (5, [8]), (5, [11])]⟩],
    [⟨0, 1, true, ((mkRat (444509) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (110603) 250000))⟩,
    ⟨2, 0, false, ((mkRat (70889) 100000))⟩,
    ⟨3, 4, false, ((mkRat (124179) 200000))⟩,
    ⟨3, 5, false, ((mkRat (424999) 1000000))⟩,
    ⟨4, 4, false, ((mkRat (298453) 500000))⟩,
    ⟨5, 7, true, ((mkRat (46291) 125000))⟩,
    ⟨6, 6, false, ((mkRat (621523) 1000000))⟩,
    ⟨7, 13, false, ((mkRat (774863) 1000000))⟩,
    ⟨8, 7, true, ((mkRat (386957) 1000000))⟩,
    ⟨9, 4, true, ((mkRat (229781) 1000000))⟩,
    ⟨10, 7, true, ((mkRat (80829) 200000))⟩,
    ⟨11, 7, true, ((mkRat (111629) 250000))⟩,
    ⟨12, 7, true, ((mkRat (608753) 1000000))⟩,
    ⟨13, 13, true, ((mkRat (95133) 250000))⟩,
    ⟨14, 12, true, ((mkRat (500243) 1000000))⟩,
    ⟨15, 6, false, ((mkRat (295319) 500000))⟩,
    ⟨16, 13, false, ((mkRat (757703) 1000000))⟩,
    ⟨17, 0, true, ((mkRat (444509) 1000000))⟩,
    ⟨17, 1, false, ((mkRat (70889) 100000))⟩,
    ⟨18, 13, true, ((mkRat (197157) 500000))⟩,
    ⟨19, 12, true, ((mkRat (541667) 1000000))⟩,
    ⟨20, 2, true, ((mkRat (131191) 1000000))⟩,
    ⟨21, 9, true, ((mkRat (787261) 1000000))⟩,
    ⟨22, 3, true, ((mkRat (131191) 1000000))⟩,
    ⟨23, 10, false, ((mkRat (54741) 62500))⟩,
    ⟨24, 10, true, ((mkRat (103979) 200000))⟩,
    ⟨25, 9, false, ((mkRat (109389) 125000))⟩,
    ⟨25, 10, true, ((mkRat (284173) 500000))⟩,
    ⟨25, 11, true, ((mkRat (221787) 250000))⟩,
    ⟨2, 0, false, ((mkRat (140803) 200000))⟩,
    ⟨3, 4, false, ((mkRat (229651) 500000))⟩,
    ⟨3, 5, false, ((mkRat (21539) 62500))⟩,
    ⟨26, 5, true, ((mkRat (131191) 1000000))⟩,
    ⟨27, 6, false, ((mkRat (590011) 1000000))⟩,
    ⟨28, 7, false, ((mkRat (109389) 125000))⟩,
    ⟨29, 8, true, ((mkRat (17813) 25000))⟩,
    ⟨30, 13, true, ((mkRat (105249) 250000))⟩,
    ⟨31, 12, false, ((mkRat (851547) 1000000))⟩,
    ⟨32, 6, true, ((mkRat (126203) 500000))⟩,
    ⟨9, 4, true, ((mkRat (243179) 1000000))⟩,
    ⟨12, 7, true, ((mkRat (624021) 1000000))⟩,
    ⟨15, 6, false, ((mkRat (576703) 1000000))⟩,
    ⟨16, 13, false, ((mkRat (740637) 1000000))⟩,
    ⟨17, 1, false, ((mkRat (140803) 200000))⟩,
    ⟨33, 3, false, ((mkRat (376153) 1000000))⟩,
    ⟨34, 0, false, ((mkRat (348833) 500000))⟩,
    ⟨35, 1, false, ((mkRat (348833) 500000))⟩,
    ⟨36, 10, false, ((mkRat (874987) 1000000))⟩,
    ⟨37, 9, false, ((mkRat (437483) 500000))⟩,
    ⟨37, 11, true, ((mkRat (182459) 200000))⟩,
    ⟨38, 8, true, ((mkRat (367809) 500000))⟩,
    ⟨20, 2, true, ((mkRat (133301) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (447227) 1000000))⟩,
    ⟨21, 2, false, ((mkRat (123003) 500000))⟩,
    ⟨21, 9, true, ((mkRat (396029) 500000))⟩,
    ⟨22, 3, true, ((mkRat (133301) 1000000))⟩,
    ⟨23, 10, false, ((mkRat (874607) 1000000))⟩,
    ⟨25, 9, false, ((mkRat (437273) 500000))⟩,
    ⟨25, 10, true, ((mkRat (580541) 1000000))⟩,
    ⟨3, 1, true, ((mkRat (46367) 100000))⟩,
    ⟨3, 4, false, ((mkRat (216587) 500000))⟩,
    ⟨3, 5, false, ((mkRat (160593) 500000))⟩,
    ⟨26, 5, true, ((mkRat (133301) 1000000))⟩,
    ⟨27, 6, false, ((mkRat (140973) 250000))⟩,
    ⟨28, 7, false, ((mkRat (437273) 500000))⟩,
    ⟨30, 13, true, ((mkRat (427769) 1000000))⟩,
    ⟨31, 12, false, ((mkRat (425047) 500000))⟩,
    ⟨32, 6, true, ((mkRat (256509) 1000000))⟩,
    ⟨9, 4, true, ((mkRat (3884) 15625))⟩,
    ⟨12, 7, true, ((mkRat (313329) 500000))⟩,
    ⟨16, 13, false, ((mkRat (739329) 1000000))⟩,
    ⟨17, 0, true, ((mkRat (46367) 100000))⟩,
    ⟨33, 3, false, ((mkRat (74927) 200000))⟩,
    ⟨34, 0, false, ((mkRat (345891) 500000))⟩,
    ⟨35, 1, false, ((mkRat (345891) 500000))⟩,
    ⟨36, 10, false, ((mkRat (109317) 125000))⟩,
    ⟨37, 9, false, ((mkRat (437267) 500000))⟩,
    ⟨37, 11, true, ((mkRat (229381) 250000))⟩,
    ⟨38, 8, true, ((mkRat (737509) 1000000))⟩],
    [((mkRat (46367) 100000), (mkRat (345891) 500000)), ((mkRat (46367) 100000), (mkRat (345891) 500000)), ((mkRat (133301) 1000000), (mkRat (123003) 500000)), ((mkRat (133301) 1000000), (mkRat (74927) 200000)), ((mkRat (3884) 15625), (mkRat (216587) 500000)), ((mkRat (133301) 1000000), (mkRat (160593) 500000)), ((mkRat (256509) 1000000), (mkRat (140973) 250000)), ((mkRat (313329) 500000), (mkRat (437273) 500000)), ((mkRat (737509) 1000000), 1), ((mkRat (396029) 500000), (mkRat (437267) 500000)), ((mkRat (580541) 1000000), (mkRat (109317) 125000)), ((mkRat (229381) 250000), 1), ((mkRat (541667) 1000000), (mkRat (425047) 500000)), ((mkRat (427769) 1000000), (mkRat (739329) 1000000))]⟩⟩

def bittt_node_rpmpmmpppmmmmpmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-60992148081) 125000000000)),
    .box (0, 3, 9) true ((mkRat (-54660193859) 250000000000)),
    .box (0, 4, 5) false ((mkRat (-12824848289) 100000000000)),
    .box (0, 4, 6) false ((mkRat (7112654071) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-52937696017) 200000000000)),
    .box (0, 5, 8) true ((mkRat (3300892117) 62500000000)),
    .box (1, 2, 9) true ((mkRat (-48019009857) 250000000000)),
    .box (1, 3, 5) false ((mkRat (311630603) 500000000000)),
    .box (1, 3, 9) true ((mkRat (1409428213) 62500000000)),
    .box (1, 5, 6) true ((mkRat (-16712796447) 250000000000)),
    .box (1, 5, 7) true ((mkRat (-46678151961) 250000000000)),
    .box (1, 5, 8) true ((mkRat (-48883753937) 250000000000)),
    .box (1, 5, 9) true ((mkRat (-30813750527) 500000000000)),
    .box (1, 6, 9) false ((mkRat (4108644729) 50000000000)),
    .box (1, 8, 9) false ((mkRat (-2382007697) 500000000000)),
    .box (2, 4, 5) true ((mkRat (37806948817) 500000000000)),
    .box (2, 4, 9) false ((mkRat (14449344957) 1000000000000)),
    .box (2, 5, 6) false ((mkRat (23713325289) 500000000000)),
    .box (2, 5, 7) false ((mkRat (-60657613307) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-1742393323) 40000000000)),
    .box (2, 5, 9) false ((mkRat (-23442321521) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (-41977926757) 500000000000)),
    .box (2, 6, 8) false ((mkRat (13491926441) 500000000000)),
    .box (2, 6, 9) false ((mkRat (3828754769) 50000000000)),
    .box (3, 4, 5) true ((mkRat (-328427785759) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-43637366781) 125000000000)),
    .box (3, 5, 9) false ((mkRat (-34285259649) 500000000000)),
    .box (3, 6, 8) false ((mkRat (-7301903021) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-117075617349) 500000000000)),
    .box (4, 5, 9) true ((mkRat (-79885829539) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (1373764329) 100000000000)),
    .box (5, 6, 7) false ((mkRat (1570258537) 62500000000)),
    .box (6, 7, 9) false ((mkRat (6830721071) 125000000000)),
    .box (6, 8, 9) false ((mkRat (21649048037) 500000000000)),
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(0, 2, 4), [5], 6, ((2, 4, 6), false)⟩ true ((mkRat (345891) 500000)),
    .capacity ⟨(0, 2, 7), [5], 9, ((2, 7, 9), false)⟩ true ((mkRat (151246719897) 250000000000)),
    .capacity ⟨(0, 2, 8), [5], 9, ((2, 8, 9), false)⟩ true ((mkRat (345891) 500000)),
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (128485526653) 200000000000)),
    .plucker ⟨7, 0, 2, 5, 9⟩ ((5, 7, 9), false)],
    ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (34196079803) 100000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (46367) 100000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 7) true, ((mkRat (18362676643) 50000000000))),
    (.floor (0, 2, 8) true, ((mkRat (10635708827) 25000000000))),
    (.cost (0, 2, 9) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (90783754219) 100000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 8) true, ((mkRat (43898931049) 62500000000))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (117563336221) 500000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (49422446199) 100000000000))),
    (.floor (1, 3, 4) true, ((mkRat (22977524161) 62500000000))),
    (.floor (1, 4, 5) false, ((mkRat (31504103741) 250000000000))),
    (.cost (1, 4, 7) false [6], ((mkRat (279) 1000))),
    (.cost (1, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 6) true, ((mkRat (105097570167) 500000000000))),
    (.cost (2, 3, 7) true [9], ((mkRat (279) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (345891) 500000))),
    (.cap (0, 2, 4) true .box, ((mkRat (345891) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (982230843399) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (776223312791) 1000000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (922613304159) 1000000000000))),
    (.cap (0, 5, 7) true .box, ((mkRat (280514703707) 1000000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (132019558063) 200000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (741233) 1000000))),
    (.cap (1, 7, 9) false .box, ((mkRat (3276323271) 7812500000))),
    (.cap (2, 3, 4) true .box, ((mkRat (308801378107) 500000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (432535807681) 1000000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (520750978829) 1000000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (412624461523) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (642425899867) 1000000000000)))], #[⟨.relation (.fan (0, 3, 4) 6), [43, 32, 13], ⟨areaIndex (0, 3, 6), false, ((mkRat (796231) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [44, 37, 17], ⟨areaIndex (0, 3, 9), false, ((mkRat (36889) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [44, 37, 12], ⟨areaIndex (0, 7, 9), false, ((mkRat (6316) 15625))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [27, 29, 32], ⟨areaIndex (2, 3, 4), true, ((mkRat (79239) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [50, 29, 32], ⟨areaIndex (2, 3, 6), false, ((mkRat (431603) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 9), [51, 31, 37], ⟨areaIndex (2, 3, 9), false, ((mkRat (30817) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [8, 15, 9, 14, 56], ⟨areaIndex (0, 4, 5), true, ((mkRat (93503) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [33, 10, 36, 8, 45], ⟨areaIndex (3, 4, 7), true, ((mkRat (301377) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [36, 12, 38, 10, 45], ⟨areaIndex (3, 7, 9), true, ((mkRat (98079) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [62, 0, 23, 8, 47], ⟨areaIndex (0, 4, 7), true, ((mkRat (426171) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 6⟩), [35, 1, 24, 10, 48], ⟨areaIndex (0, 6, 7), true, ((mkRat (215787) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [36, 1, 25, 10, 48], ⟨areaIndex (0, 7, 8), true, ((mkRat (64989) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 8, 9⟩), [31, 66, 5, 40, 57], ⟨areaIndex (2, 7, 8), true, ((mkRat (57199) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [36, 64, 39, 10, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (2027) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 8⟩), [67, 23, 39, 20, 53], ⟨areaIndex (1, 7, 8), true, ((mkRat (94371) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 8, 9⟩), [31, 69, 20, 40, 49], ⟨areaIndex (2, 7, 8), true, ((mkRat (130527) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [18, 9, 22, 2, 19, 8, 41], ⟨areaIndex (2, 4, 5), true, ((mkRat (34119) 200000))⟩⟩,
    ⟨.relation (.six 0 5 2 3 7 9), [28, 15, 63, 4, 31, 9, 46], ⟨areaIndex (2, 3, 9), true, ((mkRat (77923) 500000))⟩⟩,
    ⟨.relation (.six 0 5 2 3 7 9), [28, 15, 63, 4, 31, 9, 60], ⟨areaIndex (0, 5, 7), true, ((mkRat (88663) 500000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 6), [58, 16, 32, 6, 29, 11, 59], ⟨areaIndex (0, 4, 8), true, ((mkRat (164193) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 9), [9, 30, 15, 58, 12, 71, 42], ⟨areaIndex (3, 5, 9), true, ((mkRat (39893) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 7), [35, 3, 65, 58, 10, 29, 55], ⟨areaIndex (2, 4, 7), true, ((mkRat (175451) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [21, 4, 8, 19, 0, 26, 41], ⟨areaIndex (2, 4, 5), true, ((mkRat (183971) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 3 4 8 9), [33, 31, 38, 76, 34, 70, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (327) 2000))⟩⟩,
    ⟨.relation (.six 2 9 0 3 7 8), [36, 7, 68, 72, 11, 31, 44], ⟨areaIndex (2, 8, 9), true, ((mkRat (150137) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 2 7 9), [5, 38, 31, 11, 7, 36, 52], ⟨areaIndex (0, 7, 9), true, ((mkRat (4817) 20000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 40, 33, 80, 74, 63, 45], ⟨areaIndex (4, 7, 9), true, ((mkRat (199253) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [2, 78, 8, 79, 3, 38, 50], ⟨areaIndex (0, 8, 9), true, ((mkRat (78783) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [75, 9, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (86393) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 9)), [72, 31, 63], ⟨areaIndex (2, 3, 7), true, ((mkRat (13877) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 63, 81], ⟨areaIndex (3, 4, 7), true, ((mkRat (97583) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [42, 77, 61, 4, 10, 84, 85], ⟨areaIndex (3, 5, 7), true, ((mkRat (22253) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 7, false⟩, [44, 86, 73, 9, 44], ⟨areaIndex (0, 5, 7), false, ((mkRat (59541) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 2, 3, false⟩, [44, 63, 80, 83, 2, 84], ⟨areaIndex (2, 3, 9), true, ((mkRat (831) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [45, 38, 82, 83, 10, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (104789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 9, 0, 5, true⟩, [51, 89, 31, 88, 4, 9, 87], ⟨areaIndex (0, 5, 9), false, ((mkRat (86731) 1000000))⟩⟩]⟩, .interval 15 90⟩

def bittt_node_rpmpmmpppmmmmpmStage0Input : Box := [((mkRat (428911) 1000000), (mkRat (450133) 500000)), ((mkRat (428911) 1000000), (mkRat (450133) 500000)), ((mkRat (51647) 500000), (mkRat (16381) 62500)), ((mkRat (51647) 500000), (mkRat (197781) 500000)), ((mkRat (229341) 1000000), (mkRat (133379) 200000)), ((mkRat (116681) 1000000), (mkRat (567623) 1000000)), ((mkRat (112827) 500000), (mkRat (624247) 1000000)), ((mkRat (34907) 100000), (mkRat (220079) 250000)), ((mkRat (710887) 1000000), 1), ((mkRat (191857) 250000), (mkRat (220079) 250000)), ((mkRat (50317) 100000), (mkRat (880317) 1000000)), ((mkRat (177423) 200000), 1), ((mkRat (479259) 1000000), (mkRat (862001) 1000000)), ((mkRat (360183) 1000000), (mkRat (77601) 100000))]

def bittt_node_rpmpmmpppmmmmpmStage0Facts0 : List SFact := (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))

def bittt_node_rpmpmmpppmmmmpmStage0SignData1 : List SignStep := (bittt_node_rpmpmmpppmmmmpmStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmmpmStage0Facts1 : List SFact := bittt_node_rpmpmmpppmmmmpmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpmStage0Facts0
theorem bittt_node_rpmpmmpppmmmmpmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts0 bittt_node_rpmpmmpppmmmmpmStage0SignData1 = some bittt_node_rpmpmmpppmmmmpmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpmStage0SignData2 : List SignStep := (bittt_node_rpmpmmpppmmmmpmStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmmpmStage0Facts2 : List SFact := bittt_node_rpmpmmpppmmmmpmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpmStage0Facts1
theorem bittt_node_rpmpmmpppmmmmpmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts1 bittt_node_rpmpmmpppmmmmpmStage0SignData2 = some bittt_node_rpmpmmpppmmmmpmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpmStage0SignData3 : List SignStep := (bittt_node_rpmpmmpppmmmmpmStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmmpmStage0Facts3 : List SFact := bittt_node_rpmpmmpppmmmmpmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpmStage0Facts2
theorem bittt_node_rpmpmmpppmmmmpmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts2 bittt_node_rpmpmmpppmmmmpmStage0SignData3 = some bittt_node_rpmpmmpppmmmmpmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpmStage0SignData4 : List SignStep := (bittt_node_rpmpmmpppmmmmpmStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmmpmStage0Facts4 : List SFact := bittt_node_rpmpmmpppmmmmpmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpmStage0Facts3
theorem bittt_node_rpmpmmpppmmmmpmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts3 bittt_node_rpmpmmpppmmmmpmStage0SignData4 = some bittt_node_rpmpmmpppmmmmpmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpmStage0SignData5 : List SignStep := (bittt_node_rpmpmmpppmmmmpmStage0.signs.drop 32).take 7
def bittt_node_rpmpmmpppmmmmpmStage0Facts5 : List SFact := bittt_node_rpmpmmpppmmmmpmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpmStage0Facts4
theorem bittt_node_rpmpmmpppmmmmpmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts4 bittt_node_rpmpmmpppmmmmpmStage0SignData5 = some bittt_node_rpmpmmpppmmmmpmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts0 bittt_node_rpmpmmpppmmmmpmStage0.signs = some bittt_node_rpmpmmpppmmmmpmStage0Facts5 := by
  let chunks := bittt_node_rpmpmmpppmmmmpmStage0SignData1 ++ (bittt_node_rpmpmmpppmmmmpmStage0SignData2 ++ (bittt_node_rpmpmmpppmmmmpmStage0SignData3 ++ (bittt_node_rpmpmmpppmmmmpmStage0SignData4 ++ (bittt_node_rpmpmmpppmmmmpmStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmmpmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts0 steps = some bittt_node_rpmpmmpppmmmmpmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmmpmStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmpmStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmpmStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmpmStage0Signs4_checked (bittt_node_rpmpmmpppmmmmpmStage0Signs5_checked)))))

theorem bittt_node_rpmpmmpppmmmmpmStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Seeds6_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Seeds_checked : bittt_node_rpmpmmpppmmmmpmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmpmStage0Seeds0_checked, bittt_node_rpmpmmpppmmmmpmStage0Seeds1_checked, bittt_node_rpmpmmpppmmmmpmStage0Seeds2_checked, bittt_node_rpmpmmpppmmmmpmStage0Seeds3_checked, bittt_node_rpmpmmpppmmmmpmStage0Seeds4_checked, bittt_node_rpmpmmpppmmmmpmStage0Seeds5_checked, bittt_node_rpmpmmpppmmmmpmStage0Seeds6_checked]

def bittt_node_rpmpmmpppmmmmpmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (428911) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (98366877651) 1000000000000))⟩,
    ⟨16, true, ((mkRat (48392741397) 500000000000))⟩,
    ⟨17, true, ((mkRat (304907254057) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (28010149439) 31250000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (67884542939) 500000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨149, true, ((mkRat (279) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (450133) 500000))⟩,
    ⟨18, false, ((mkRat (396259732161) 500000000000))⟩,
    ⟨24, false, ((mkRat (450133) 500000))⟩,
    ⟨27, false, ((mkRat (99064820507) 125000000000))⟩,
    ⟨34, false, ((mkRat (247332587391) 250000000000))⟩,
    ⟨37, false, ((mkRat (403442819111) 500000000000))⟩,
    ⟨38, false, ((mkRat (47401277901) 50000000000))⟩,
    ⟨47, false, ((mkRat (115091161521) 125000000000))⟩,
    ⟨48, false, ((mkRat (78868334319) 100000000000))⟩,
    ⟨49, false, ((mkRat (412398128599) 500000000000))⟩,
    ⟨134, false, ((mkRat (349945355877) 500000000000))⟩,
    ⟨137, false, ((mkRat (388511) 500000))⟩,
    ⟨147, false, ((mkRat (268061112501) 500000000000))⟩,
    ⟨345, false, ((mkRat (349533430863) 500000000000))⟩,
    ⟨347, false, ((mkRat (174190072383) 250000000000))⟩,
    ⟨39, false, ((mkRat (310443) 500000))⟩,
    ⟨45, true, ((mkRat (176047) 1000000))⟩,
    ⟨57, true, ((mkRat (117881) 1000000))⟩,
    ⟨347, true, ((mkRat (292169) 1000000))⟩,
    ⟨379, true, ((mkRat (95449) 1000000))⟩,
    ⟨47, true, ((mkRat (12379) 31250))⟩,
    ⟨134, true, ((mkRat (313681) 1000000))⟩,
    ⟨46, true, ((mkRat (71331) 500000))⟩,
    ⟨67, true, ((mkRat (6017) 31250))⟩,
    ⟨78, true, ((mkRat (4547) 31250))⟩,
    ⟨36, true, ((mkRat (5473) 15625))⟩,
    ⟨135, true, ((mkRat (137413) 1000000))⟩,
    ⟨356, true, ((mkRat (2807) 20000))⟩,
    ⟨136, true, ((mkRat (95673) 500000))⟩,
    ⟨245, true, ((mkRat (33651) 250000))⟩,
    ⟨467, true, ((mkRat (96349) 1000000))⟩,
    ⟨489, true, ((mkRat (97317) 1000000))⟩,
    ⟨67, true, ((mkRat (215219) 1000000))⟩,
    ⟨69, true, ((mkRat (47113) 250000))⟩,
    ⟨479, true, ((mkRat (143387) 1000000))⟩,
    ⟨39, false, ((mkRat (618437) 1000000))⟩,
    ⟨48, true, ((mkRat (164331) 500000))⟩,
    ⟨49, true, ((mkRat (212057) 500000))⟩,
    ⟨134, true, ((mkRat (188673) 500000))⟩,
    ⟨345, true, ((mkRat (6527) 20000))⟩,
    ⟨347, true, ((mkRat (82959) 250000))⟩,
    ⟨348, true, ((mkRat (283317) 1000000))⟩,
    ⟨359, true, ((mkRat (120809) 1000000))⟩,
    ⟨357, true, ((mkRat (260123) 1000000))⟩,
    ⟨678, true, ((mkRat (19587) 200000))⟩,
    ⟨169, true, ((mkRat (52391) 500000))⟩,
    ⟨489, true, ((mkRat (35703) 250000))⟩,
    ⟨689, true, ((mkRat (7259) 62500))⟩,
    ⟨45, true, ((mkRat (99283) 500000))⟩,
    ⟨57, true, ((mkRat (29587) 250000))⟩,
    ⟨345, false, ((mkRat (169449) 250000))⟩,
    ⟨678, true, ((mkRat (2473) 25000))⟩,
    ⟨36, true, ((mkRat (69497) 125000))⟩,
    ⟨356, true, ((mkRat (191473) 1000000))⟩,
    ⟨16, true, ((mkRat (69913) 500000))⟩,
    ⟨46, true, ((mkRat (150229) 1000000))⟩,
    ⟨19, true, ((mkRat (111683) 500000))⟩,
    ⟨46, false, ((mkRat (68071) 200000))⟩,
    ⟨39, true, ((mkRat (306809) 1000000))⟩,
    ⟨47, true, ((mkRat (461797) 1000000))⟩,
    ⟨48, true, ((mkRat (336229) 1000000))⟩,
    ⟨49, true, ((mkRat (431681) 1000000))⟩,
    ⟨345, true, ((mkRat (377473) 1000000))⟩,
    ⟨348, true, ((mkRat (82203) 250000))⟩,
    ⟨368, true, ((mkRat (4721) 15625))⟩,
    ⟨45, true, ((mkRat (24963) 125000))⟩,
    ⟨379, true, ((mkRat (98177) 1000000))⟩,
    ⟨46, true, ((mkRat (30077) 200000))⟩,
    ⟨78, true, ((mkRat (154269) 1000000))⟩,
    ⟨135, true, ((mkRat (137493) 1000000))⟩,
    ⟨136, true, ((mkRat (211027) 1000000))⟩,
    ⟨245, true, ((mkRat (7059) 50000))⟩,
    ⟨67, true, ((mkRat (28239) 125000))⟩,
    ⟨89, true, ((mkRat (46029) 250000))⟩,
    ⟨359, true, ((mkRat (134657) 1000000))⟩,
    ⟨467, true, ((mkRat (48983) 500000))⟩,
    ⟨69, true, ((mkRat (10177) 50000))⟩,
    ⟨479, true, ((mkRat (155003) 1000000))⟩,
    ⟨24, true, ((mkRat (108471) 250000))⟩,
    ⟨39, true, ((mkRat (320657) 1000000))⟩,
    ⟨39, false, ((mkRat (615709) 1000000))⟩,
    ⟨48, true, ((mkRat (67277) 200000))⟩,
    ⟨49, true, ((mkRat (17877) 40000))⟩,
    ⟨134, true, ((mkRat (397027) 1000000))⟩,
    ⟨347, true, ((mkRat (17309) 50000))⟩,
    ⟨13, true, ((mkRat (108471) 250000))⟩,
    ⟨357, true, ((mkRat (297333) 1000000))⟩,
    ⟨169, true, ((mkRat (112301) 1000000))⟩,
    ⟨489, true, ((mkRat (4681) 31250))⟩,
    ⟨689, true, ((mkRat (59729) 500000))⟩,
    ⟨49, false, ((mkRat (824413) 1000000))⟩,
    ⟨379, true, ((mkRat (6221) 62500))⟩,
    ⟨15, true, ((mkRat (49637) 500000))⟩,
    ⟨45, true, ((mkRat (202891) 1000000))⟩,
    ⟨345, false, ((mkRat (10569) 15625))⟩,
    ⟨678, true, ((mkRat (99911) 1000000))⟩,
    ⟨36, true, ((mkRat (69903) 125000))⟩,
    ⟨356, true, ((mkRat (3232) 15625))⟩,
    ⟨16, true, ((mkRat (14073) 100000))⟩,
    ⟨46, true, ((mkRat (15113) 100000))⟩,
    ⟨19, true, ((mkRat (226873) 1000000))⟩,
    ⟨46, false, ((mkRat (337107) 1000000))⟩,
    ⟨39, false, ((mkRat (12287) 20000))⟩,
    ⟨47, true, ((mkRat (7422) 15625))⟩,
    ⟨48, true, ((mkRat (33713) 100000))⟩,
    ⟨49, true, ((mkRat (44767) 100000))⟩,
    ⟨345, true, ((mkRat (24553) 62500))⟩,
    ⟨347, true, ((mkRat (347539) 1000000))⟩,
    ⟨348, true, ((mkRat (20987) 62500))⟩,
    ⟨368, true, ((mkRat (152729) 500000))⟩,
    ⟨45, true, ((mkRat (203453) 1000000))⟩,
    ⟨57, true, ((mkRat (23827) 200000))⟩,
    ⟨46, true, ((mkRat (151207) 1000000))⟩,
    ⟨78, true, ((mkRat (156033) 1000000))⟩,
    ⟨135, true, ((mkRat (34407) 250000))⟩,
    ⟨136, true, ((mkRat (213753) 1000000))⟩,
    ⟨245, true, ((mkRat (71607) 500000))⟩,
    ⟨67, true, ((mkRat (114749) 500000))⟩,
    ⟨89, true, ((mkRat (185283) 1000000))⟩,
    ⟨359, true, ((mkRat (69887) 500000))⟩,
    ⟨467, true, ((mkRat (4911) 50000))⟩,
    ⟨69, true, ((mkRat (213831) 1000000))⟩,
    ⟨479, true, ((mkRat (31253) 200000))⟩,
    ⟨24, true, ((mkRat (439667) 1000000))⟩,
    ⟨39, true, ((mkRat (162887) 500000))⟩,
    ⟨47, true, ((mkRat (19157) 40000))⟩,
    ⟨48, true, ((mkRat (337207) 1000000))⟩,
    ⟨49, true, ((mkRat (229019) 500000))⟩,
    ⟨134, true, ((mkRat (399753) 1000000))⟩,
    ⟨347, true, ((mkRat (348801) 1000000))⟩,
    ⟨13, true, ((mkRat (439667) 1000000))⟩,
    ⟨357, true, ((mkRat (61673) 200000))⟩,
    ⟨467, true, ((mkRat (9833) 100000))⟩,
    ⟨169, true, ((mkRat (22561) 200000))⟩,
    ⟨489, true, ((mkRat (37777) 250000))⟩,
    ⟨689, true, ((mkRat (120277) 1000000))⟩,
    ⟨49, false, ((mkRat (82333) 100000))⟩,
    ⟨379, true, ((mkRat (50019) 500000))⟩,
    ⟨15, true, ((mkRat (1009) 10000))⟩,
    ⟨45, true, ((mkRat (102511) 500000))⟩,
    ⟨345, false, ((mkRat (168931) 250000))⟩,
    ⟨678, true, ((mkRat (100119) 1000000))⟩,
    ⟨36, true, ((mkRat (563001) 1000000))⟩,
    ⟨356, true, ((mkRat (211517) 1000000))⟩,
    ⟨16, true, ((mkRat (141799) 1000000))⟩,
    ⟨46, true, ((mkRat (75789) 500000))⟩,
    ⟨46, false, ((mkRat (33333) 100000))⟩,
    ⟨39, false, ((mkRat (76731) 125000))⟩,
    ⟨47, true, ((mkRat (239703) 500000))⟩,
    ⟨48, true, ((mkRat (168789) 500000))⟩,
    ⟨49, true, ((mkRat (458409) 1000000))⟩,
    ⟨345, true, ((mkRat (397517) 1000000))⟩,
    ⟨347, true, ((mkRat (349303) 1000000))⟩,
    ⟨348, true, ((mkRat (84277) 250000))⟩,
    ⟨368, true, ((mkRat (306277) 1000000))⟩,
    ⟨19, true, ((mkRat (29293) 125000))⟩,
    ⟨45, true, ((mkRat (102623) 500000))⟩,
    ⟨57, true, ((mkRat (119233) 1000000))⟩,
    ⟨46, true, ((mkRat (151609) 1000000))⟩,
    ⟨467, true, ((mkRat (49297) 500000))⟩,
    ⟨78, true, ((mkRat (7831) 50000))⟩,
    ⟨135, true, ((mkRat (27529) 200000))⟩,
    ⟨136, true, ((mkRat (53607) 250000))⟩,
    ⟨245, true, ((mkRat (28699) 200000))⟩,
    ⟨67, true, ((mkRat (115193) 500000))⟩,
    ⟨89, true, ((mkRat (185537) 1000000))⟩,
    ⟨359, true, ((mkRat (71393) 500000))⟩,
    ⟨69, true, ((mkRat (53811) 250000))⟩,
    ⟨479, true, ((mkRat (7831) 50000))⟩,
    ⟨24, true, ((mkRat (441741) 1000000))⟩,
    ⟨39, true, ((mkRat (164393) 500000))⟩,
    ⟨47, true, ((mkRat (480589) 1000000))⟩,
    ⟨48, true, ((mkRat (337609) 1000000))⟩,
    ⟨49, true, ((mkRat (459853) 1000000))⟩,
    ⟨134, true, ((mkRat (100107) 250000))⟩,
    ⟨347, true, ((mkRat (174829) 500000))⟩,
    ⟨13, true, ((mkRat (441741) 1000000))⟩,
    ⟨357, true, ((mkRat (7793) 25000))⟩,
    ⟨467, true, ((mkRat (98759) 1000000))⟩,
    ⟨169, true, ((mkRat (22609) 200000))⟩,
    ⟨489, true, ((mkRat (75731) 500000))⟩,
    ⟨689, true, ((mkRat (60241) 500000))⟩,
    ⟨49, false, ((mkRat (205673) 250000))⟩,
    ⟨379, true, ((mkRat (100333) 1000000))⟩,
    ⟨15, true, ((mkRat (102429) 1000000))⟩,
    ⟨45, true, ((mkRat (41093) 200000))⟩,
    ⟨345, false, ((mkRat (675467) 1000000))⟩,
    ⟨678, true, ((mkRat (100191) 1000000))⟩,
    ⟨36, true, ((mkRat (112871) 200000))⟩,
    ⟨356, true, ((mkRat (5323) 25000))⟩,
    ⟨16, true, ((mkRat (142313) 1000000))⟩,
    ⟨46, true, ((mkRat (151697) 1000000))⟩,
    ⟨46, false, ((mkRat (41497) 125000))⟩,
    ⟨39, false, ((mkRat (613553) 1000000))⟩,
    ⟨47, true, ((mkRat (240421) 500000))⟩,
    ⟨48, true, ((mkRat (337697) 1000000))⟩,
    ⟨49, true, ((mkRat (459941) 1000000))⟩,
    ⟨345, true, ((mkRat (9973) 25000))⟩,
    ⟨347, true, ((mkRat (349953) 1000000))⟩,
    ⟨348, true, ((mkRat (168731) 500000))⟩,
    ⟨368, true, ((mkRat (153241) 500000))⟩,
    ⟨19, true, ((mkRat (14767) 62500))⟩,
    ⟨45, true, ((mkRat (205577) 1000000))⟩,
    ⟨57, true, ((mkRat (11929) 100000))⟩,
    ⟨46, true, ((mkRat (4741) 31250))⟩,
    ⟨467, true, ((mkRat (19773) 200000))⟩,
    ⟨78, true, ((mkRat (156811) 1000000))⟩,
    ⟨135, true, ((mkRat (27531) 200000))⟩,
    ⟨136, true, ((mkRat (53681) 250000))⟩,
    ⟨245, true, ((mkRat (28713) 200000))⟩,
    ⟨67, true, ((mkRat (9231) 40000))⟩,
    ⟨89, true, ((mkRat (185609) 1000000))⟩,
    ⟨359, true, ((mkRat (36053) 250000))⟩,
    ⟨69, true, ((mkRat (215827) 1000000))⟩,
    ⟨479, true, ((mkRat (39193) 250000))⟩,
    ⟨24, true, ((mkRat (221071) 500000))⟩,
    ⟨39, true, ((mkRat (82553) 250000))⟩,
    ⟨47, true, ((mkRat (60169) 125000))⟩,
    ⟨48, true, ((mkRat (21107) 62500))⟩,
    ⟨49, true, ((mkRat (460539) 1000000))⟩,
    ⟨134, true, ((mkRat (100181) 250000))⟩,
    ⟨347, true, ((mkRat (70021) 200000))⟩,
    ⟨13, true, ((mkRat (221071) 500000))⟩,
    ⟨357, true, ((mkRat (312747) 1000000))⟩,
    ⟨467, true, ((mkRat (12367) 125000))⟩,
    ⟨169, true, ((mkRat (113161) 1000000))⟩,
    ⟨489, true, ((mkRat (30321) 200000))⟩,
    ⟨689, true, ((mkRat (30137) 250000))⟩,
    ⟨49, false, ((mkRat (82239) 100000))⟩,
    ⟨379, true, ((mkRat (100473) 1000000))⟩,
    ⟨15, true, ((mkRat (102831) 1000000))⟩,
    ⟨45, true, ((mkRat (51417) 250000))⟩,
    ⟨345, false, ((mkRat (675317) 1000000))⟩,
    ⟨678, true, ((mkRat (12527) 125000))⟩,
    ⟨36, true, ((mkRat (564617) 1000000))⟩,
    ⟨356, true, ((mkRat (53337) 250000))⟩,
    ⟨16, true, ((mkRat (28487) 200000))⟩,
    ⟨46, true, ((mkRat (75879) 500000))⟩,
    ⟨46, false, ((mkRat (165857) 500000))⟩,
    ⟨39, false, ((mkRat (613413) 1000000))⟩,
    ⟨47, true, ((mkRat (481469) 1000000))⟩,
    ⟨48, true, ((mkRat (168879) 500000))⟩,
    ⟨49, true, ((mkRat (92117) 200000))⟩,
    ⟨345, true, ((mkRat (99837) 250000))⟩,
    ⟨347, true, ((mkRat (70049) 200000))⟩,
    ⟨348, true, ((mkRat (67521) 200000))⟩,
    ⟨368, true, ((mkRat (76637) 250000))⟩,
    ⟨19, true, ((mkRat (236881) 1000000))⟩,
    ⟨45, true, ((mkRat (102861) 500000))⟩,
    ⟨57, true, ((mkRat (119317) 1000000))⟩,
    ⟨46, true, ((mkRat (75883) 500000))⟩,
    ⟨467, true, ((mkRat (24747) 250000))⟩,
    ⟨78, true, ((mkRat (31379) 200000))⟩,
    ⟨135, true, ((mkRat (137659) 1000000))⟩,
    ⟨136, true, ((mkRat (42963) 200000))⟩,
    ⟨245, true, ((mkRat (28719) 200000))⟩,
    ⟨67, true, ((mkRat (46179) 200000))⟩,
    ⟨89, true, ((mkRat (4641) 25000))⟩,
    ⟨359, true, ((mkRat (72363) 500000))⟩,
    ⟨69, true, ((mkRat (216029) 1000000))⟩,
    ⟨479, true, ((mkRat (78421) 500000))⟩,
    ⟨24, true, ((mkRat (442317) 1000000))⟩,
    ⟨39, true, ((mkRat (165363) 500000))⟩,
    ⟨47, true, ((mkRat (481649) 1000000))⟩,
    ⟨48, true, ((mkRat (168883) 500000))⟩,
    ⟨49, true, ((mkRat (92159) 200000))⟩,
    ⟨134, true, ((mkRat (80163) 200000))⟩,
    ⟨347, true, ((mkRat (70063) 200000))⟩,
    ⟨13, true, ((mkRat (442317) 1000000))⟩,
    ⟨357, true, ((mkRat (313067) 1000000))⟩,
    ⟨467, true, ((mkRat (19803) 200000))⟩,
    ⟨169, true, ((mkRat (22639) 200000))⟩,
    ⟨489, true, ((mkRat (15167) 100000))⟩,
    ⟨689, true, ((mkRat (12057) 100000))⟩,
    ⟨49, false, ((mkRat (411141) 500000))⟩,
    ⟨379, true, ((mkRat (25131) 250000))⟩,
    ⟨15, true, ((mkRat (102973) 1000000))⟩,
    ⟨45, true, ((mkRat (205753) 1000000))⟩,
    ⟨345, false, ((mkRat (135049) 200000))⟩,
    ⟨678, true, ((mkRat (50113) 500000))⟩,
    ⟨36, true, ((mkRat (564731) 1000000))⟩,
    ⟨356, true, ((mkRat (213481) 1000000))⟩,
    ⟨16, true, ((mkRat (35621) 250000))⟩,
    ⟨46, true, ((mkRat (75893) 500000))⟩,
    ⟨46, false, ((mkRat (829) 2500))⟩,
    ⟨39, false, ((mkRat (306681) 500000))⟩,
    ⟨47, true, ((mkRat (15053) 31250))⟩,
    ⟨48, true, ((mkRat (168893) 500000))⟩,
    ⟨49, true, ((mkRat (92163) 200000))⟩,
    ⟨345, true, ((mkRat (399481) 1000000))⟩,
    ⟨347, true, ((mkRat (175183) 500000))⟩,
    ⟨348, true, ((mkRat (33767) 100000))⟩,
    ⟨368, true, ((mkRat (30657) 100000))⟩,
    ⟨19, true, ((mkRat (237113) 1000000))⟩,
    ⟨45, true, ((mkRat (102887) 500000))⟩,
    ⟨57, true, ((mkRat (119327) 1000000))⟩,
    ⟨46, true, ((mkRat (151789) 1000000))⟩,
    ⟨467, true, ((mkRat (24759) 250000))⟩,
    ⟨78, true, ((mkRat (6277) 40000))⟩,
    ⟨135, true, ((mkRat (137661) 1000000))⟩,
    ⟨136, true, ((mkRat (214853) 1000000))⟩,
    ⟨245, true, ((mkRat (28721) 200000))⟩,
    ⟨67, true, ((mkRat (7217) 31250))⟩,
    ⟨89, true, ((mkRat (46413) 250000))⟩,
    ⟨359, true, ((mkRat (3623) 25000))⟩,
    ⟨69, true, ((mkRat (6753) 31250))⟩,
    ⟨479, true, ((mkRat (15687) 100000))⟩,
    ⟨24, true, ((mkRat (442379) 1000000))⟩,
    ⟨39, true, ((mkRat (8273) 25000))⟩,
    ⟨47, true, ((mkRat (481769) 1000000))⟩,
    ⟨48, true, ((mkRat (337789) 1000000))⟩,
    ⟨49, true, ((mkRat (92177) 200000))⟩,
    ⟨134, true, ((mkRat (400853) 1000000))⟩,
    ⟨347, true, ((mkRat (175197) 500000))⟩,
    ⟨13, true, ((mkRat (442379) 1000000))⟩,
    ⟨357, true, ((mkRat (313167) 1000000))⟩,
    ⟨467, true, ((mkRat (99047) 1000000))⟩,
    ⟨169, true, ((mkRat (113209) 1000000))⟩,
    ⟨489, true, ((mkRat (9481) 62500))⟩,
    ⟨689, true, ((mkRat (120579) 1000000))⟩,
    ⟨49, false, ((mkRat (822241) 1000000))⟩,
    ⟨379, true, ((mkRat (100543) 1000000))⟩,
    ⟨15, true, ((mkRat (51513) 500000))⟩,
    ⟨45, true, ((mkRat (25723) 125000))⟩,
    ⟨345, false, ((mkRat (675219) 1000000))⟩,
    ⟨678, true, ((mkRat (10023) 100000))⟩,
    ⟨36, true, ((mkRat (141193) 250000))⟩,
    ⟨356, true, ((mkRat (213523) 1000000))⟩,
    ⟨16, true, ((mkRat (142501) 1000000))⟩,
    ⟨46, true, ((mkRat (37949) 250000))⟩,
    ⟨46, false, ((mkRat (331559) 1000000))⟩,
    ⟨39, false, ((mkRat (613343) 1000000))⟩,
    ⟨47, true, ((mkRat (481787) 1000000))⟩,
    ⟨48, true, ((mkRat (84449) 250000))⟩,
    ⟨49, true, ((mkRat (115223) 250000))⟩,
    ⟨345, true, ((mkRat (399523) 1000000))⟩,
    ⟨347, true, ((mkRat (350413) 1000000))⟩,
    ⟨348, true, ((mkRat (10553) 31250))⟩,
    ⟨368, true, ((mkRat (306579) 1000000))⟩,
    ⟨19, true, ((mkRat (47439) 200000))⟩,
    ⟨45, true, ((mkRat (6431) 31250))⟩,
    ⟨57, true, ((mkRat (119331) 1000000))⟩,
    ⟨46, true, ((mkRat (151797) 1000000))⟩,
    ⟨467, true, ((mkRat (49527) 500000))⟩,
    ⟨78, true, ((mkRat (78469) 500000))⟩,
    ⟨135, true, ((mkRat (68831) 500000))⟩,
    ⟨136, true, ((mkRat (214867) 1000000))⟩,
    ⟨245, true, ((mkRat (143609) 1000000))⟩,
    ⟨67, true, ((mkRat (115481) 500000))⟩,
    ⟨89, true, ((mkRat (92829) 500000))⟩,
    ⟨359, true, ((mkRat (4531) 31250))⟩,
    ⟨69, true, ((mkRat (108061) 500000))⟩,
    ⟨479, true, ((mkRat (1961) 12500))⟩,
    ⟨24, true, ((mkRat (442401) 1000000))⟩,
    ⟨39, true, ((mkRat (20687) 62500))⟩,
    ⟨47, true, ((mkRat (481813) 1000000))⟩,
    ⟨48, true, ((mkRat (337797) 1000000))⟩,
    ⟨49, true, ((mkRat (460919) 1000000))⟩,
    ⟨134, true, ((mkRat (400867) 1000000))⟩,
    ⟨347, true, ((mkRat (350423) 1000000))⟩,
    ⟨13, true, ((mkRat (442401) 1000000))⟩,
    ⟨357, true, ((mkRat (783) 2500))⟩,
    ⟨467, true, ((mkRat (49529) 500000))⟩,
    ⟨169, true, ((mkRat (56607) 500000))⟩,
    ⟨489, true, ((mkRat (75853) 500000))⟩,
    ⟨689, true, ((mkRat (60291) 500000))⟩,
    ⟨49, false, ((mkRat (32889) 40000))⟩,
    ⟨379, true, ((mkRat (2011) 20000))⟩,
    ⟨15, true, ((mkRat (20609) 200000))⟩,
    ⟨45, true, ((mkRat (51449) 250000))⟩,
    ⟨345, false, ((mkRat (675209) 1000000))⟩,
    ⟨678, true, ((mkRat (100231) 1000000))⟩,
    ⟨36, true, ((mkRat (282393) 500000))⟩,
    ⟨356, true, ((mkRat (6673) 31250))⟩,
    ⟨16, true, ((mkRat (35627) 250000))⟩,
    ⟨46, true, ((mkRat (759) 5000))⟩,
    ⟨46, false, ((mkRat (66309) 200000))⟩,
    ⟨39, false, ((mkRat (76667) 125000))⟩,
    ⟨47, true, ((mkRat (24091) 50000))⟩,
    ⟨48, true, ((mkRat (1689) 5000))⟩,
    ⟨49, true, ((mkRat (230461) 500000))⟩,
    ⟨345, true, ((mkRat (24971) 62500))⟩,
    ⟨347, true, ((mkRat (35043) 100000))⟩,
    ⟨348, true, ((mkRat (168853) 500000))⟩,
    ⟨368, true, ((mkRat (153291) 500000))⟩,
    ⟨19, true, ((mkRat (9489) 40000))⟩,
    ⟨45, true, ((mkRat (205799) 1000000))⟩,
    ⟨139, true, ((mkRat (175701) 1000000))⟩,
    ⟨46, true, ((mkRat (151801) 1000000))⟩,
    ⟨467, true, ((mkRat (99061) 1000000))⟩,
    ⟨78, true, ((mkRat (78471) 500000))⟩,
    ⟨136, true, ((mkRat (26859) 125000))⟩,
    ⟨245, true, ((mkRat (14361) 100000))⟩,
    ⟨257, true, ((mkRat (89487) 500000))⟩,
    ⟨67, true, ((mkRat (230969) 1000000))⟩,
    ⟨89, true, ((mkRat (185659) 1000000))⟩,
    ⟨359, true, ((mkRat (72509) 500000))⟩,
    ⟨69, true, ((mkRat (54033) 250000))⟩,
    ⟨179, true, ((mkRat (117287) 1000000))⟩,
    ⟨479, true, ((mkRat (39221) 250000))⟩,
    ⟨24, true, ((mkRat (442409) 1000000))⟩,
    ⟨39, true, ((mkRat (165509) 500000))⟩,
    ⟨47, true, ((mkRat (481831) 1000000))⟩,
    ⟨48, true, ((mkRat (337801) 1000000))⟩,
    ⟨49, true, ((mkRat (460933) 1000000))⟩,
    ⟨134, true, ((mkRat (50109) 125000))⟩,
    ⟨347, true, ((mkRat (175217) 500000))⟩,
    ⟨13, true, ((mkRat (442409) 1000000))⟩,
    ⟨357, true, ((mkRat (31321) 100000))⟩,
    ⟨467, true, ((mkRat (99063) 1000000))⟩,
    ⟨169, true, ((mkRat (1769) 15625))⟩,
    ⟨489, true, ((mkRat (15171) 100000))⟩,
    ⟨689, true, ((mkRat (120583) 1000000))⟩,
    ⟨379, true, ((mkRat (12569) 125000))⟩,
    ⟨15, true, ((mkRat (25763) 250000))⟩,
    ⟨45, true, ((mkRat (1029) 5000))⟩,
    ⟨345, false, ((mkRat (135041) 200000))⟩,
    ⟨679, true, ((mkRat (100533) 1000000))⟩,
    ⟨259, true, ((mkRat (2811) 25000))⟩,
    ⟨36, true, ((mkRat (564791) 1000000))⟩,
    ⟨356, true, ((mkRat (10677) 50000))⟩,
    ⟨16, true, ((mkRat (14251) 100000))⟩,
    ⟨46, true, ((mkRat (75901) 500000))⟩,
    ⟨29, true, ((mkRat (7461) 25000))⟩,
    ⟨46, false, ((mkRat (16577) 50000))⟩,
    ⟨39, false, ((mkRat (306667) 500000))⟩,
    ⟨47, true, ((mkRat (240917) 500000))⟩,
    ⟨48, true, ((mkRat (168901) 500000))⟩,
    ⟨49, true, ((mkRat (230467) 500000))⟩,
    ⟨149, true, ((mkRat (18701) 62500))⟩,
    ⟨345, true, ((mkRat (19977) 50000))⟩,
    ⟨347, true, ((mkRat (87609) 250000))⟩,
    ⟨348, true, ((mkRat (33771) 100000))⟩,
    ⟨367, true, ((mkRat (58817) 200000))⟩,
    ⟨368, true, ((mkRat (306583) 1000000))⟩,
    ⟨19, true, ((mkRat (237237) 1000000))⟩,
    ⟨15, true, ((mkRat (51527) 500000))⟩,
    ⟨45, true, ((mkRat (205801) 1000000))⟩,
    ⟨57, true, ((mkRat (119333) 1000000))⟩,
    ⟨357, true, ((mkRat (313213) 1000000))⟩,
    ⟨467, true, ((mkRat (12383) 125000))⟩,
    ⟨78, true, ((mkRat (9809) 62500))⟩,
    ⟨136, true, ((mkRat (107437) 500000))⟩,
    ⟨245, true, ((mkRat (143611) 1000000))⟩,
    ⟨257, true, ((mkRat (5593) 31250))⟩,
    ⟨67, true, ((mkRat (57743) 250000))⟩,
    ⟨89, true, ((mkRat (9283) 50000))⟩,
    ⟨359, true, ((mkRat (36257) 250000))⟩,
    ⟨69, true, ((mkRat (43227) 200000))⟩,
    ⟨479, true, ((mkRat (31377) 200000))⟩,
    ⟨12, true, ((mkRat (144527) 500000))⟩,
    ⟨24, true, ((mkRat (110603) 250000))⟩,
    ⟨27, true, ((mkRat (391309) 1000000))⟩,
    ⟨39, true, ((mkRat (82757) 250000))⟩,
    ⟨49, true, ((mkRat (460937) 1000000))⟩,
    ⟨147, true, ((mkRat (35633) 125000))⟩,
    ⟨13, true, ((mkRat (110603) 250000))⟩,
    ⟨139, false, ((mkRat (267751) 500000))⟩,
    ⟨19, false, ((mkRat (774329) 1000000))⟩,
    ⟨26, true, ((mkRat (166697) 500000))⟩,
    ⟨356, true, ((mkRat (213541) 1000000))⟩]
theorem bittt_node_rpmpmmpppmmmmpmStage0Records_eq : bittt_node_rpmpmmpppmmmmpmStage0Records = bittt_node_rpmpmmpppmmmmpmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmmpmStage0Area0_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area1_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area2_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area3_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area4_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area5_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area6_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area7_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area8_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area9_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area10_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area11_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area12_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area13_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area14_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area15_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area16_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area17_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area18_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area19_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area20_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area21_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area22_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area23_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area24_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area25_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area26_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area27_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area28_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area29_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area30_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area31_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area32_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area33_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area34_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area35_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area36_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area37_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records (444,2) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Area_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.area.check .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmmpmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 2)] bittt_node_rpmpmmpppmmmmpmStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpppmmmmpmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmpmStage0Area0_checked, bittt_node_rpmpmmpppmmmmpmStage0Area1_checked, bittt_node_rpmpmmpppmmmmpmStage0Area2_checked, bittt_node_rpmpmmpppmmmmpmStage0Area3_checked, bittt_node_rpmpmmpppmmmmpmStage0Area4_checked, bittt_node_rpmpmmpppmmmmpmStage0Area5_checked, bittt_node_rpmpmmpppmmmmpmStage0Area6_checked, bittt_node_rpmpmmpppmmmmpmStage0Area7_checked, bittt_node_rpmpmmpppmmmmpmStage0Area8_checked, bittt_node_rpmpmmpppmmmmpmStage0Area9_checked, bittt_node_rpmpmmpppmmmmpmStage0Area10_checked, bittt_node_rpmpmmpppmmmmpmStage0Area11_checked, bittt_node_rpmpmmpppmmmmpmStage0Area12_checked, bittt_node_rpmpmmpppmmmmpmStage0Area13_checked, bittt_node_rpmpmmpppmmmmpmStage0Area14_checked, bittt_node_rpmpmmpppmmmmpmStage0Area15_checked, bittt_node_rpmpmmpppmmmmpmStage0Area16_checked, bittt_node_rpmpmmpppmmmmpmStage0Area17_checked, bittt_node_rpmpmmpppmmmmpmStage0Area18_checked, bittt_node_rpmpmmpppmmmmpmStage0Area19_checked, bittt_node_rpmpmmpppmmmmpmStage0Area20_checked, bittt_node_rpmpmmpppmmmmpmStage0Area21_checked, bittt_node_rpmpmmpppmmmmpmStage0Area22_checked, bittt_node_rpmpmmpppmmmmpmStage0Area23_checked, bittt_node_rpmpmmpppmmmmpmStage0Area24_checked, bittt_node_rpmpmmpppmmmmpmStage0Area25_checked, bittt_node_rpmpmmpppmmmmpmStage0Area26_checked, bittt_node_rpmpmmpppmmmmpmStage0Area27_checked, bittt_node_rpmpmmpppmmmmpmStage0Area28_checked, bittt_node_rpmpmmpppmmmmpmStage0Area29_checked, bittt_node_rpmpmmpppmmmmpmStage0Area30_checked, bittt_node_rpmpmmpppmmmmpmStage0Area31_checked, bittt_node_rpmpmmpppmmmmpmStage0Area32_checked, bittt_node_rpmpmmpppmmmmpmStage0Area33_checked, bittt_node_rpmpmmpppmmmmpmStage0Area34_checked, bittt_node_rpmpmmpppmmmmpmStage0Area35_checked, bittt_node_rpmpmmpppmmmmpmStage0Area36_checked, bittt_node_rpmpmmpppmmmmpmStage0Area37_checked]

theorem bittt_node_rpmpmmpppmmmmpmStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Factors3_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Factors4_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpmStage0.coordinate.factors (32,7)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Factors_checked : bittt_node_rpmpmmpppmmmmpmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmpmStage0Factors0_checked, bittt_node_rpmpmmpppmmmmpmStage0Factors1_checked, bittt_node_rpmpmmpppmmmmpmStage0Factors2_checked, bittt_node_rpmpmmpppmmmmpmStage0Factors3_checked, bittt_node_rpmpmmpppmmmmpmStage0Factors4_checked]

def bittt_node_rpmpmmpppmmmmpmStage0CutData1 : List Cut := (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppmmmmpmStage0CutBox1 : Box := [((mkRat (110603) 250000), (mkRat (70889) 100000)), ((mkRat (444509) 1000000), (mkRat (450133) 500000)), ((mkRat (51647) 500000), (mkRat (16381) 62500)), ((mkRat (51647) 500000), (mkRat (197781) 500000)), ((mkRat (229341) 1000000), (mkRat (124179) 200000)), ((mkRat (116681) 1000000), (mkRat (424999) 1000000)), ((mkRat (112827) 500000), (mkRat (624247) 1000000)), ((mkRat (34907) 100000), (mkRat (220079) 250000)), ((mkRat (710887) 1000000), 1), ((mkRat (191857) 250000), (mkRat (220079) 250000)), ((mkRat (50317) 100000), (mkRat (880317) 1000000)), ((mkRat (177423) 200000), 1), ((mkRat (479259) 1000000), (mkRat (862001) 1000000)), ((mkRat (360183) 1000000), (mkRat (77601) 100000))]
theorem bittt_node_rpmpmmpppmmmmpmStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0CutData1 = some bittt_node_rpmpmmpppmmmmpmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpmStage0CutData2 : List Cut := (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpppmmmmpmStage0CutBox2 : Box := [((mkRat (110603) 250000), (mkRat (70889) 100000)), ((mkRat (444509) 1000000), (mkRat (450133) 500000)), ((mkRat (51647) 500000), (mkRat (16381) 62500)), ((mkRat (51647) 500000), (mkRat (197781) 500000)), ((mkRat (229341) 1000000), (mkRat (298453) 500000)), ((mkRat (116681) 1000000), (mkRat (424999) 1000000)), ((mkRat (112827) 500000), (mkRat (621523) 1000000)), ((mkRat (386957) 1000000), (mkRat (220079) 250000)), ((mkRat (710887) 1000000), 1), ((mkRat (191857) 250000), (mkRat (220079) 250000)), ((mkRat (50317) 100000), (mkRat (880317) 1000000)), ((mkRat (177423) 200000), 1), ((mkRat (479259) 1000000), (mkRat (862001) 1000000)), ((mkRat (360183) 1000000), (mkRat (774863) 1000000))]
theorem bittt_node_rpmpmmpppmmmmpmStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpmStage0CutBox1 bittt_node_rpmpmmpppmmmmpmStage0CutData2 = some bittt_node_rpmpmmpppmmmmpmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpmStage0CutData3 : List Cut := (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpppmmmmpmStage0CutBox3 : Box := [((mkRat (110603) 250000), (mkRat (70889) 100000)), ((mkRat (444509) 1000000), (mkRat (450133) 500000)), ((mkRat (51647) 500000), (mkRat (16381) 62500)), ((mkRat (51647) 500000), (mkRat (197781) 500000)), ((mkRat (229781) 1000000), (mkRat (298453) 500000)), ((mkRat (116681) 1000000), (mkRat (424999) 1000000)), ((mkRat (112827) 500000), (mkRat (621523) 1000000)), ((mkRat (608753) 1000000), (mkRat (220079) 250000)), ((mkRat (710887) 1000000), 1), ((mkRat (191857) 250000), (mkRat (220079) 250000)), ((mkRat (50317) 100000), (mkRat (880317) 1000000)), ((mkRat (177423) 200000), 1), ((mkRat (479259) 1000000), (mkRat (862001) 1000000)), ((mkRat (95133) 250000), (mkRat (774863) 1000000))]
theorem bittt_node_rpmpmmpppmmmmpmStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpmStage0CutBox2 bittt_node_rpmpmmpppmmmmpmStage0CutData3 = some bittt_node_rpmpmmpppmmmmpmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpmStage0CutData4 : List Cut := (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpppmmmmpmStage0CutBox4 : Box := [((mkRat (444509) 1000000), (mkRat (70889) 100000)), ((mkRat (444509) 1000000), (mkRat (70889) 100000)), ((mkRat (51647) 500000), (mkRat (16381) 62500)), ((mkRat (51647) 500000), (mkRat (197781) 500000)), ((mkRat (229781) 1000000), (mkRat (298453) 500000)), ((mkRat (116681) 1000000), (mkRat (424999) 1000000)), ((mkRat (112827) 500000), (mkRat (295319) 500000)), ((mkRat (608753) 1000000), (mkRat (220079) 250000)), ((mkRat (710887) 1000000), 1), ((mkRat (191857) 250000), (mkRat (220079) 250000)), ((mkRat (50317) 100000), (mkRat (880317) 1000000)), ((mkRat (177423) 200000), 1), ((mkRat (500243) 1000000), (mkRat (862001) 1000000)), ((mkRat (95133) 250000), (mkRat (757703) 1000000))]
theorem bittt_node_rpmpmmpppmmmmpmStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpmStage0CutBox3 bittt_node_rpmpmmpppmmmmpmStage0CutData4 = some bittt_node_rpmpmmpppmmmmpmStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpmStage0CutData5 : List Cut := (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpppmmmmpmStage0CutBox5 : Box := [((mkRat (444509) 1000000), (mkRat (70889) 100000)), ((mkRat (444509) 1000000), (mkRat (70889) 100000)), ((mkRat (131191) 1000000), (mkRat (16381) 62500)), ((mkRat (131191) 1000000), (mkRat (197781) 500000)), ((mkRat (229781) 1000000), (mkRat (298453) 500000)), ((mkRat (116681) 1000000), (mkRat (424999) 1000000)), ((mkRat (112827) 500000), (mkRat (295319) 500000)), ((mkRat (608753) 1000000), (mkRat (220079) 250000)), ((mkRat (710887) 1000000), 1), ((mkRat (787261) 1000000), (mkRat (220079) 250000)), ((mkRat (50317) 100000), (mkRat (880317) 1000000)), ((mkRat (177423) 200000), 1), ((mkRat (541667) 1000000), (mkRat (862001) 1000000)), ((mkRat (197157) 500000), (mkRat (757703) 1000000))]
theorem bittt_node_rpmpmmpppmmmmpmStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpmStage0CutBox4 bittt_node_rpmpmmpppmmmmpmStage0CutData5 = some bittt_node_rpmpmmpppmmmmpmStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpmStage0CutData6 : List Cut := (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpppmmmmpmStage0CutBox6 : Box := [((mkRat (444509) 1000000), (mkRat (70889) 100000)), ((mkRat (444509) 1000000), (mkRat (70889) 100000)), ((mkRat (131191) 1000000), (mkRat (16381) 62500)), ((mkRat (131191) 1000000), (mkRat (197781) 500000)), ((mkRat (229781) 1000000), (mkRat (298453) 500000)), ((mkRat (116681) 1000000), (mkRat (424999) 1000000)), ((mkRat (112827) 500000), (mkRat (295319) 500000)), ((mkRat (608753) 1000000), (mkRat (220079) 250000)), ((mkRat (710887) 1000000), 1), ((mkRat (787261) 1000000), (mkRat (109389) 125000)), ((mkRat (284173) 500000), (mkRat (54741) 62500)), ((mkRat (221787) 250000), 1), ((mkRat (541667) 1000000), (mkRat (862001) 1000000)), ((mkRat (197157) 500000), (mkRat (757703) 1000000))]
theorem bittt_node_rpmpmmpppmmmmpmStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpmStage0CutBox5 bittt_node_rpmpmmpppmmmmpmStage0CutData6 = some bittt_node_rpmpmmpppmmmmpmStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpmStage0CutData7 : List Cut := (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpppmmmmpmStage0CutBox7 : Box := [((mkRat (444509) 1000000), (mkRat (140803) 200000)), ((mkRat (444509) 1000000), (mkRat (70889) 100000)), ((mkRat (131191) 1000000), (mkRat (16381) 62500)), ((mkRat (131191) 1000000), (mkRat (197781) 500000)), ((mkRat (229781) 1000000), (mkRat (229651) 500000)), ((mkRat (131191) 1000000), (mkRat (21539) 62500)), ((mkRat (112827) 500000), (mkRat (590011) 1000000)), ((mkRat (608753) 1000000), (mkRat (220079) 250000)), ((mkRat (710887) 1000000), 1), ((mkRat (787261) 1000000), (mkRat (109389) 125000)), ((mkRat (284173) 500000), (mkRat (54741) 62500)), ((mkRat (221787) 250000), 1), ((mkRat (541667) 1000000), (mkRat (862001) 1000000)), ((mkRat (197157) 500000), (mkRat (757703) 1000000))]
theorem bittt_node_rpmpmmpppmmmmpmStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpmStage0CutBox6 bittt_node_rpmpmmpppmmmmpmStage0CutData7 = some bittt_node_rpmpmmpppmmmmpmStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpmStage0CutData8 : List Cut := (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpppmmmmpmStage0CutBox8 : Box := [((mkRat (444509) 1000000), (mkRat (140803) 200000)), ((mkRat (444509) 1000000), (mkRat (70889) 100000)), ((mkRat (131191) 1000000), (mkRat (16381) 62500)), ((mkRat (131191) 1000000), (mkRat (197781) 500000)), ((mkRat (229781) 1000000), (mkRat (229651) 500000)), ((mkRat (131191) 1000000), (mkRat (21539) 62500)), ((mkRat (126203) 500000), (mkRat (590011) 1000000)), ((mkRat (608753) 1000000), (mkRat (109389) 125000)), ((mkRat (17813) 25000), 1), ((mkRat (787261) 1000000), (mkRat (109389) 125000)), ((mkRat (284173) 500000), (mkRat (54741) 62500)), ((mkRat (221787) 250000), 1), ((mkRat (541667) 1000000), (mkRat (851547) 1000000)), ((mkRat (105249) 250000), (mkRat (757703) 1000000))]
theorem bittt_node_rpmpmmpppmmmmpmStage0Cut8_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpmStage0CutBox7 bittt_node_rpmpmmpppmmmmpmStage0CutData8 = some bittt_node_rpmpmmpppmmmmpmStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpmStage0CutData9 : List Cut := (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpppmmmmpmStage0CutBox9 : Box := [((mkRat (444509) 1000000), (mkRat (140803) 200000)), ((mkRat (444509) 1000000), (mkRat (140803) 200000)), ((mkRat (131191) 1000000), (mkRat (16381) 62500)), ((mkRat (131191) 1000000), (mkRat (197781) 500000)), ((mkRat (243179) 1000000), (mkRat (229651) 500000)), ((mkRat (131191) 1000000), (mkRat (21539) 62500)), ((mkRat (126203) 500000), (mkRat (576703) 1000000)), ((mkRat (624021) 1000000), (mkRat (109389) 125000)), ((mkRat (17813) 25000), 1), ((mkRat (787261) 1000000), (mkRat (109389) 125000)), ((mkRat (284173) 500000), (mkRat (54741) 62500)), ((mkRat (221787) 250000), 1), ((mkRat (541667) 1000000), (mkRat (851547) 1000000)), ((mkRat (105249) 250000), (mkRat (740637) 1000000))]
theorem bittt_node_rpmpmmpppmmmmpmStage0Cut9_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpmStage0CutBox8 bittt_node_rpmpmmpppmmmmpmStage0CutData9 = some bittt_node_rpmpmmpppmmmmpmStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpmStage0CutData10 : List Cut := (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpppmmmmpmStage0CutBox10 : Box := [((mkRat (444509) 1000000), (mkRat (348833) 500000)), ((mkRat (444509) 1000000), (mkRat (348833) 500000)), ((mkRat (131191) 1000000), (mkRat (16381) 62500)), ((mkRat (131191) 1000000), (mkRat (376153) 1000000)), ((mkRat (243179) 1000000), (mkRat (229651) 500000)), ((mkRat (131191) 1000000), (mkRat (21539) 62500)), ((mkRat (126203) 500000), (mkRat (576703) 1000000)), ((mkRat (624021) 1000000), (mkRat (109389) 125000)), ((mkRat (17813) 25000), 1), ((mkRat (787261) 1000000), (mkRat (437483) 500000)), ((mkRat (284173) 500000), (mkRat (874987) 1000000)), ((mkRat (221787) 250000), 1), ((mkRat (541667) 1000000), (mkRat (851547) 1000000)), ((mkRat (105249) 250000), (mkRat (740637) 1000000))]
theorem bittt_node_rpmpmmpppmmmmpmStage0Cut10_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpmStage0CutBox9 bittt_node_rpmpmmpppmmmmpmStage0CutData10 = some bittt_node_rpmpmmpppmmmmpmStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpmStage0CutData11 : List Cut := (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmpppmmmmpmStage0CutBox11 : Box := [((mkRat (444509) 1000000), (mkRat (348833) 500000)), ((mkRat (447227) 1000000), (mkRat (348833) 500000)), ((mkRat (133301) 1000000), (mkRat (123003) 500000)), ((mkRat (131191) 1000000), (mkRat (376153) 1000000)), ((mkRat (243179) 1000000), (mkRat (229651) 500000)), ((mkRat (131191) 1000000), (mkRat (21539) 62500)), ((mkRat (126203) 500000), (mkRat (576703) 1000000)), ((mkRat (624021) 1000000), (mkRat (109389) 125000)), ((mkRat (367809) 500000), 1), ((mkRat (787261) 1000000), (mkRat (437483) 500000)), ((mkRat (284173) 500000), (mkRat (874987) 1000000)), ((mkRat (182459) 200000), 1), ((mkRat (541667) 1000000), (mkRat (851547) 1000000)), ((mkRat (105249) 250000), (mkRat (740637) 1000000))]
theorem bittt_node_rpmpmmpppmmmmpmStage0Cut11_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpmStage0CutBox10 bittt_node_rpmpmmpppmmmmpmStage0CutData11 = some bittt_node_rpmpmmpppmmmmpmStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpmStage0CutData12 : List Cut := (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmpppmmmmpmStage0CutBox12 : Box := [((mkRat (444509) 1000000), (mkRat (348833) 500000)), ((mkRat (447227) 1000000), (mkRat (348833) 500000)), ((mkRat (133301) 1000000), (mkRat (123003) 500000)), ((mkRat (133301) 1000000), (mkRat (376153) 1000000)), ((mkRat (243179) 1000000), (mkRat (229651) 500000)), ((mkRat (131191) 1000000), (mkRat (21539) 62500)), ((mkRat (126203) 500000), (mkRat (576703) 1000000)), ((mkRat (624021) 1000000), (mkRat (109389) 125000)), ((mkRat (367809) 500000), 1), ((mkRat (396029) 500000), (mkRat (437273) 500000)), ((mkRat (580541) 1000000), (mkRat (874607) 1000000)), ((mkRat (182459) 200000), 1), ((mkRat (541667) 1000000), (mkRat (851547) 1000000)), ((mkRat (105249) 250000), (mkRat (740637) 1000000))]
theorem bittt_node_rpmpmmpppmmmmpmStage0Cut12_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpmStage0CutBox11 bittt_node_rpmpmmpppmmmmpmStage0CutData12 = some bittt_node_rpmpmmpppmmmmpmStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpmStage0CutData13 : List Cut := (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmpppmmmmpmStage0CutBox13 : Box := [((mkRat (444509) 1000000), (mkRat (348833) 500000)), ((mkRat (46367) 100000), (mkRat (348833) 500000)), ((mkRat (133301) 1000000), (mkRat (123003) 500000)), ((mkRat (133301) 1000000), (mkRat (376153) 1000000)), ((mkRat (243179) 1000000), (mkRat (216587) 500000)), ((mkRat (133301) 1000000), (mkRat (160593) 500000)), ((mkRat (126203) 500000), (mkRat (140973) 250000)), ((mkRat (624021) 1000000), (mkRat (109389) 125000)), ((mkRat (367809) 500000), 1), ((mkRat (396029) 500000), (mkRat (437273) 500000)), ((mkRat (580541) 1000000), (mkRat (874607) 1000000)), ((mkRat (182459) 200000), 1), ((mkRat (541667) 1000000), (mkRat (851547) 1000000)), ((mkRat (105249) 250000), (mkRat (740637) 1000000))]
theorem bittt_node_rpmpmmpppmmmmpmStage0Cut13_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpmStage0CutBox12 bittt_node_rpmpmmpppmmmmpmStage0CutData13 = some bittt_node_rpmpmmpppmmmmpmStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpmStage0CutData14 : List Cut := (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmpppmmmmpmStage0CutBox14 : Box := [((mkRat (444509) 1000000), (mkRat (348833) 500000)), ((mkRat (46367) 100000), (mkRat (348833) 500000)), ((mkRat (133301) 1000000), (mkRat (123003) 500000)), ((mkRat (133301) 1000000), (mkRat (376153) 1000000)), ((mkRat (3884) 15625), (mkRat (216587) 500000)), ((mkRat (133301) 1000000), (mkRat (160593) 500000)), ((mkRat (256509) 1000000), (mkRat (140973) 250000)), ((mkRat (624021) 1000000), (mkRat (437273) 500000)), ((mkRat (367809) 500000), 1), ((mkRat (396029) 500000), (mkRat (437273) 500000)), ((mkRat (580541) 1000000), (mkRat (874607) 1000000)), ((mkRat (182459) 200000), 1), ((mkRat (541667) 1000000), (mkRat (425047) 500000)), ((mkRat (427769) 1000000), (mkRat (740637) 1000000))]
theorem bittt_node_rpmpmmpppmmmmpmStage0Cut14_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpmStage0CutBox13 bittt_node_rpmpmmpppmmmmpmStage0CutData14 = some bittt_node_rpmpmmpppmmmmpmStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpmStage0CutData15 : List Cut := (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.updates.drop 70).take 5
def bittt_node_rpmpmmpppmmmmpmStage0CutBox15 : Box := [((mkRat (46367) 100000), (mkRat (345891) 500000)), ((mkRat (46367) 100000), (mkRat (348833) 500000)), ((mkRat (133301) 1000000), (mkRat (123003) 500000)), ((mkRat (133301) 1000000), (mkRat (74927) 200000)), ((mkRat (3884) 15625), (mkRat (216587) 500000)), ((mkRat (133301) 1000000), (mkRat (160593) 500000)), ((mkRat (256509) 1000000), (mkRat (140973) 250000)), ((mkRat (313329) 500000), (mkRat (437273) 500000)), ((mkRat (367809) 500000), 1), ((mkRat (396029) 500000), (mkRat (437273) 500000)), ((mkRat (580541) 1000000), (mkRat (874607) 1000000)), ((mkRat (182459) 200000), 1), ((mkRat (541667) 1000000), (mkRat (425047) 500000)), ((mkRat (427769) 1000000), (mkRat (739329) 1000000))]
theorem bittt_node_rpmpmmpppmmmmpmStage0Cut15_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpmStage0CutBox14 bittt_node_rpmpmmpppmmmmpmStage0CutData15 = some bittt_node_rpmpmmpppmmmmpmStage0CutBox15 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpmStage0CutData16 : List Cut := (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.updates.drop 75).take 5
def bittt_node_rpmpmmpppmmmmpmStage0CutBox16 : Box := [((mkRat (46367) 100000), (mkRat (345891) 500000)), ((mkRat (46367) 100000), (mkRat (345891) 500000)), ((mkRat (133301) 1000000), (mkRat (123003) 500000)), ((mkRat (133301) 1000000), (mkRat (74927) 200000)), ((mkRat (3884) 15625), (mkRat (216587) 500000)), ((mkRat (133301) 1000000), (mkRat (160593) 500000)), ((mkRat (256509) 1000000), (mkRat (140973) 250000)), ((mkRat (313329) 500000), (mkRat (437273) 500000)), ((mkRat (737509) 1000000), 1), ((mkRat (396029) 500000), (mkRat (437267) 500000)), ((mkRat (580541) 1000000), (mkRat (109317) 125000)), ((mkRat (229381) 250000), 1), ((mkRat (541667) 1000000), (mkRat (425047) 500000)), ((mkRat (427769) 1000000), (mkRat (739329) 1000000))]
theorem bittt_node_rpmpmmpppmmmmpmStage0Cut16_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpmStage0CutBox15 bittt_node_rpmpmmpppmmmmpmStage0CutData16 = some bittt_node_rpmpmmpppmmmmpmStage0CutBox16 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0.coordinate.updates = some bittt_node_rpmpmmpppmmmmpmStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppmmmmpmStage0CutData1 ++ (bittt_node_rpmpmmpppmmmmpmStage0CutData2 ++ (bittt_node_rpmpmmpppmmmmpmStage0CutData3 ++ (bittt_node_rpmpmmpppmmmmpmStage0CutData4 ++ (bittt_node_rpmpmmpppmmmmpmStage0CutData5 ++ (bittt_node_rpmpmmpppmmmmpmStage0CutData6 ++ (bittt_node_rpmpmmpppmmmmpmStage0CutData7 ++ (bittt_node_rpmpmmpppmmmmpmStage0CutData8 ++ (bittt_node_rpmpmmpppmmmmpmStage0CutData9 ++ (bittt_node_rpmpmmpppmmmmpmStage0CutData10 ++ (bittt_node_rpmpmmpppmmmmpmStage0CutData11 ++ (bittt_node_rpmpmmpppmmmmpmStage0CutData12 ++ (bittt_node_rpmpmmpppmmmmpmStage0CutData13 ++ (bittt_node_rpmpmmpppmmmmpmStage0CutData14 ++ (bittt_node_rpmpmmpppmmmmpmStage0CutData15 ++ (bittt_node_rpmpmmpppmmmmpmStage0CutData16)))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpppmmmmpmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppmmmmpmStage0CutBox16 = bittt_node_rpmpmmpppmmmmpmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpmStage0Input updates = some bittt_node_rpmpmmpppmmmmpmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpmStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpmStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpmStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpmStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpmStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpmStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpmStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpmStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpmStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpmStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpmStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpmStage0Cut14_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpmStage0Cut15_checked (bittt_node_rpmpmmpppmmmmpmStage0Cut16_checked)))))))))))))))))

theorem bittt_node_rpmpmmpppmmmmpmStage0Coordinate_checked :
    bittt_node_rpmpmmpppmmmmpmStage0.coordinate.check .bittt bittt_node_rpmpmmpppmmmmpmStage0Input bittt_node_rpmpmmpppmmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmmpmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmmmmpmStage0Factors_checked bittt_node_rpmpmmpppmmmmpmStage0Cuts_checked

theorem bittt_node_rpmpmmpppmmmmpmStage0_checked : bittt_node_rpmpmmpppmmmmpmStage0.check .bittt bittt_node_rpmpmmpppmmmmpmStage0Input (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmmmmpmStage0Signs_checked bittt_node_rpmpmmpppmmmmpmStage0Area_checked (bittt_node_rpmpmmpppmmmmpmStage0Records_eq ▸ bittt_node_rpmpmmpppmmmmpmStage0Coordinate_checked)

def bittt_node_rpmpmmpppmmmmpmEndInput : Box := [((mkRat (46367) 100000), (mkRat (345891) 500000)), ((mkRat (46367) 100000), (mkRat (345891) 500000)), ((mkRat (133301) 1000000), (mkRat (123003) 500000)), ((mkRat (133301) 1000000), (mkRat (74927) 200000)), ((mkRat (3884) 15625), (mkRat (216587) 500000)), ((mkRat (133301) 1000000), (mkRat (160593) 500000)), ((mkRat (256509) 1000000), (mkRat (140973) 250000)), ((mkRat (313329) 500000), (mkRat (437273) 500000)), ((mkRat (737509) 1000000), 1), ((mkRat (396029) 500000), (mkRat (437267) 500000)), ((mkRat (580541) 1000000), (mkRat (109317) 125000)), ((mkRat (229381) 250000), 1), ((mkRat (541667) 1000000), (mkRat (425047) 500000)), ((mkRat (427769) 1000000), (mkRat (739329) 1000000))]

def bittt_node_rpmpmmpppmmmmpmEndFacts0 : List SFact := (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))

def bittt_node_rpmpmmpppmmmmpmEndSignData1 : List SignStep := (bittt_node_rpmpmmpppmmmmpmEnd.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmmpmEndFacts1 : List SFact := bittt_node_rpmpmmpppmmmmpmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpmEndFacts0
theorem bittt_node_rpmpmmpppmmmmpmEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpmEndInput bittt_node_rpmpmmpppmmmmpmEndFacts0 bittt_node_rpmpmmpppmmmmpmEndSignData1 = some bittt_node_rpmpmmpppmmmmpmEndFacts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpmEndSignData2 : List SignStep := (bittt_node_rpmpmmpppmmmmpmEnd.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmmpmEndFacts2 : List SFact := bittt_node_rpmpmmpppmmmmpmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpmEndFacts1
theorem bittt_node_rpmpmmpppmmmmpmEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpmEndInput bittt_node_rpmpmmpppmmmmpmEndFacts1 bittt_node_rpmpmmpppmmmmpmEndSignData2 = some bittt_node_rpmpmmpppmmmmpmEndFacts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpmEndSignData3 : List SignStep := (bittt_node_rpmpmmpppmmmmpmEnd.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmmpmEndFacts3 : List SFact := bittt_node_rpmpmmpppmmmmpmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpmEndFacts2
theorem bittt_node_rpmpmmpppmmmmpmEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpmEndInput bittt_node_rpmpmmpppmmmmpmEndFacts2 bittt_node_rpmpmmpppmmmmpmEndSignData3 = some bittt_node_rpmpmmpppmmmmpmEndFacts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpmEndSignData4 : List SignStep := (bittt_node_rpmpmmpppmmmmpmEnd.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmmpmEndFacts4 : List SFact := bittt_node_rpmpmmpppmmmmpmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpmEndFacts3
theorem bittt_node_rpmpmmpppmmmmpmEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpmEndInput bittt_node_rpmpmmpppmmmmpmEndFacts3 bittt_node_rpmpmmpppmmmmpmEndSignData4 = some bittt_node_rpmpmmpppmmmmpmEndFacts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpmEndSignData5 : List SignStep := (bittt_node_rpmpmmpppmmmmpmEnd.signs.drop 32).take 8
def bittt_node_rpmpmmpppmmmmpmEndFacts5 : List SFact := bittt_node_rpmpmmpppmmmmpmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpmEndFacts4
theorem bittt_node_rpmpmmpppmmmmpmEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpmEndInput bittt_node_rpmpmmpppmmmmpmEndFacts4 bittt_node_rpmpmmpppmmmmpmEndSignData5 = some bittt_node_rpmpmmpppmmmmpmEndFacts5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpmEndSignData6 : List SignStep := (bittt_node_rpmpmmpppmmmmpmEnd.signs.drop 40).take 3
def bittt_node_rpmpmmpppmmmmpmEndFacts6 : List SFact := bittt_node_rpmpmmpppmmmmpmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpmEndFacts5
theorem bittt_node_rpmpmmpppmmmmpmEndSigns6_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpmEndInput bittt_node_rpmpmmpppmmmmpmEndFacts5 bittt_node_rpmpmmpppmmmmpmEndSignData6 = some bittt_node_rpmpmmpppmmmmpmEndFacts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmEndSigns_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpmEndInput bittt_node_rpmpmmpppmmmmpmEndFacts0 bittt_node_rpmpmmpppmmmmpmEnd.signs = some bittt_node_rpmpmmpppmmmmpmEndFacts6 := by
  let chunks := bittt_node_rpmpmmpppmmmmpmEndSignData1 ++ (bittt_node_rpmpmmpppmmmmpmEndSignData2 ++ (bittt_node_rpmpmmpppmmmmpmEndSignData3 ++ (bittt_node_rpmpmmpppmmmmpmEndSignData4 ++ (bittt_node_rpmpmmpppmmmmpmEndSignData5 ++ (bittt_node_rpmpmmpppmmmmpmEndSignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmmpmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmmpmEndInput bittt_node_rpmpmmpppmmmmpmEndFacts0 steps = some bittt_node_rpmpmmpppmmmmpmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmmpmEndSigns1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmpmEndSigns2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmpmEndSigns3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmpmEndSigns4_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmpmEndSigns5_checked (bittt_node_rpmpmmpppmmmmpmEndSigns6_checked))))))

theorem bittt_node_rpmpmmpppmmmmpmEndSeeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpmEndInput bittt_node_rpmpmmpppmmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmEndSeeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpmEndInput bittt_node_rpmpmmpppmmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmEndSeeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpmEndInput bittt_node_rpmpmmpppmmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmEndSeeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpmEndInput bittt_node_rpmpmmpppmmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmEndSeeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpmEndInput bittt_node_rpmpmmpppmmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmEndSeeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpmEndInput bittt_node_rpmpmmpppmmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmEndSeeds6_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpmEnd.area.seeds (48,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpmEndInput bittt_node_rpmpmmpppmmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmEndSeeds_checked : bittt_node_rpmpmmpppmmmmpmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpmEndInput bittt_node_rpmpmmpppmmmmpmEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmpmEndSeeds0_checked, bittt_node_rpmpmmpppmmmmpmEndSeeds1_checked, bittt_node_rpmpmmpppmmmmpmEndSeeds2_checked, bittt_node_rpmpmmpppmmmmpmEndSeeds3_checked, bittt_node_rpmpmmpppmmmmpmEndSeeds4_checked, bittt_node_rpmpmmpppmmmmpmEndSeeds5_checked, bittt_node_rpmpmmpppmmmmpmEndSeeds6_checked]

def bittt_node_rpmpmmpppmmmmpmEndRecords : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (34196079803) 100000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (46367) 100000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨27, true, ((mkRat (18362676643) 50000000000))⟩,
    ⟨28, true, ((mkRat (10635708827) 25000000000))⟩,
    ⟨29, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (90783754219) 100000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (43898931049) 62500000000))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (117563336221) 500000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (49422446199) 100000000000))⟩,
    ⟨134, true, ((mkRat (22977524161) 62500000000))⟩,
    ⟨145, true, ((mkRat (31504103741) 250000000000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (105097570167) 500000000000))⟩,
    ⟨237, true, ((mkRat (279) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨279, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (345891) 500000))⟩,
    ⟨24, false, ((mkRat (345891) 500000))⟩,
    ⟨34, false, ((mkRat (982230843399) 1000000000000))⟩,
    ⟨37, false, ((mkRat (776223312791) 1000000000000))⟩,
    ⟨38, false, ((mkRat (922613304159) 1000000000000))⟩,
    ⟨57, false, ((mkRat (280514703707) 1000000000000))⟩,
    ⟨134, false, ((mkRat (132019558063) 200000000000))⟩,
    ⟨137, false, ((mkRat (741233) 1000000))⟩,
    ⟨179, false, ((mkRat (3276323271) 7812500000))⟩,
    ⟨234, false, ((mkRat (308801378107) 500000000000))⟩,
    ⟨237, false, ((mkRat (432535807681) 1000000000000))⟩,
    ⟨238, false, ((mkRat (520750978829) 1000000000000))⟩,
    ⟨247, false, ((mkRat (412624461523) 500000000000))⟩,
    ⟨347, false, ((mkRat (642425899867) 1000000000000))⟩,
    ⟨36, false, ((mkRat (796231) 1000000))⟩,
    ⟨39, false, ((mkRat (36889) 62500))⟩,
    ⟨79, false, ((mkRat (6316) 15625))⟩,
    ⟨234, true, ((mkRat (79239) 200000))⟩,
    ⟨236, false, ((mkRat (431603) 1000000))⟩,
    ⟨239, false, ((mkRat (30817) 125000))⟩,
    ⟨45, true, ((mkRat (93503) 500000))⟩,
    ⟨347, true, ((mkRat (301377) 1000000))⟩,
    ⟨379, true, ((mkRat (98079) 1000000))⟩,
    ⟨47, true, ((mkRat (426171) 1000000))⟩,
    ⟨67, true, ((mkRat (215787) 1000000))⟩,
    ⟨78, true, ((mkRat (64989) 500000))⟩,
    ⟨278, true, ((mkRat (57199) 500000))⟩,
    ⟨78, true, ((mkRat (2027) 12500))⟩,
    ⟨178, true, ((mkRat (94371) 1000000))⟩,
    ⟨278, true, ((mkRat (130527) 1000000))⟩,
    ⟨245, true, ((mkRat (34119) 200000))⟩,
    ⟨239, true, ((mkRat (77923) 500000))⟩,
    ⟨57, true, ((mkRat (88663) 500000))⟩,
    ⟨48, true, ((mkRat (164193) 500000))⟩,
    ⟨359, true, ((mkRat (39893) 250000))⟩,
    ⟨247, true, ((mkRat (175451) 500000))⟩,
    ⟨245, true, ((mkRat (183971) 1000000))⟩,
    ⟨489, true, ((mkRat (327) 2000))⟩,
    ⟨289, true, ((mkRat (150137) 1000000))⟩,
    ⟨79, true, ((mkRat (4817) 20000))⟩,
    ⟨479, true, ((mkRat (199253) 1000000))⟩,
    ⟨89, true, ((mkRat (78783) 250000))⟩,
    ⟨39, true, ((mkRat (86393) 250000))⟩,
    ⟨237, true, ((mkRat (13877) 40000))⟩,
    ⟨347, true, ((mkRat (97583) 250000))⟩,
    ⟨357, true, ((mkRat (22253) 50000))⟩,
    ⟨57, false, ((mkRat (59541) 250000))⟩,
    ⟨239, true, ((mkRat (831) 5000))⟩,
    ⟨379, true, ((mkRat (104789) 1000000))⟩,
    ⟨59, false, ((mkRat (86731) 1000000))⟩]
theorem bittt_node_rpmpmmpppmmmmpmEndRecords_eq : bittt_node_rpmpmmpppmmmmpmEndRecords = bittt_node_rpmpmmpppmmmmpmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmmpmEndArea0_checked :
    bittt_node_rpmpmmpppmmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmEndInput bittt_node_rpmpmmpppmmmmpmEndFacts6 bittt_node_rpmpmmpppmmmmpmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmEndArea1_checked :
    bittt_node_rpmpmmpppmmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmEndInput bittt_node_rpmpmmpppmmmmpmEndFacts6 bittt_node_rpmpmmpppmmmmpmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmEndArea2_checked :
    bittt_node_rpmpmmpppmmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpmEndInput bittt_node_rpmpmmpppmmmmpmEndFacts6 bittt_node_rpmpmmpppmmmmpmEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpmEndArea_checked :
    bittt_node_rpmpmmpppmmmmpmEnd.area.check .bittt bittt_node_rpmpmmpppmmmmpmEndInput bittt_node_rpmpmmpppmmmmpmEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmmpmEndRecords [(0, 12), (12, 12), (24, 12)] bittt_node_rpmpmmpppmmmmpmEndRecords_eq (by decide +kernel) bittt_node_rpmpmmpppmmmmpmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmpmEndArea0_checked, bittt_node_rpmpmmpppmmmmpmEndArea1_checked, bittt_node_rpmpmmpppmmmmpmEndArea2_checked]

theorem bittt_node_rpmpmmpppmmmmpmEnd_checked : bittt_node_rpmpmmpppmmmmpmEnd.check .bittt bittt_node_rpmpmmpppmmmmpmEndInput (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rpmpmmpppmmmmpmEndSigns_checked bittt_node_rpmpmmpppmmmmpmEndArea_checked
  rw [← bittt_node_rpmpmmpppmmmmpmEndRecords_eq]
  decide +kernel

def bittt_node_rpmpmmpppmmmmpm : Branch :=
  .refine bittt_node_rpmpmmpppmmmmpmStage0 (.area bittt_node_rpmpmmpppmmmmpmEnd)

theorem bittt_node_rpmpmmpppmmmmpm_checked : bittt_node_rpmpmmpppmmmmpm.check .bittt [((mkRat (428911) 1000000), (mkRat (450133) 500000)), ((mkRat (428911) 1000000), (mkRat (450133) 500000)), ((mkRat (51647) 500000), (mkRat (16381) 62500)), ((mkRat (51647) 500000), (mkRat (197781) 500000)), ((mkRat (229341) 1000000), (mkRat (133379) 200000)), ((mkRat (116681) 1000000), (mkRat (567623) 1000000)), ((mkRat (112827) 500000), (mkRat (624247) 1000000)), ((mkRat (34907) 100000), (mkRat (220079) 250000)), ((mkRat (710887) 1000000), 1), ((mkRat (191857) 250000), (mkRat (220079) 250000)), ((mkRat (50317) 100000), (mkRat (880317) 1000000)), ((mkRat (177423) 200000), 1), ((mkRat (479259) 1000000), (mkRat (862001) 1000000)), ((mkRat (360183) 1000000), (mkRat (77601) 100000))] (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) = true := by
  change bittt_node_rpmpmmpppmmmmpmStage0.check .bittt bittt_node_rpmpmmpppmmmmpmStage0Input (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) && (bittt_node_rpmpmmpppmmmmpmEnd.check .bittt bittt_node_rpmpmmpppmmmmpmEndInput (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))) = true
  rw [bittt_node_rpmpmmpppmmmmpmStage0_checked, bittt_node_rpmpmmpppmmmmpmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
