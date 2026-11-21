module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmmpmpmmmpm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpmpmmmpmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-34401781361) 226750000000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 5) false ((mkRat (16881646899) 226750000000)),
    .box (0, 4, 9) false ((mkRat (-97455392217) 226750000000)),
    .box (1, 2, 9) true ((mkRat (-1461) 40000)),
    .box (1, 8, 9) false ((mkRat (92773793861) 1000000000000)),
    .box (2, 4, 9) false ((mkRat (20313659119) 226750000000)),
    .box (2, 6, 7) false ((mkRat (18553629803) 250000000000)),
    .box (3, 5, 8) false ((mkRat (7730037161) 500000000000)),
    .box (4, 5, 7) true ((mkRat (29982771363) 1000000000000)),
    .box (5, 8, 9) false ((mkRat (42681028399) 500000000000)),
    .support ⟨(0, 1, 5), [], 8, ((1, 5, 8), true)⟩ 7 8 true,
    .support ⟨(0, 1, 6), [], 7, ((0, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 4, ((0, 4, 6), false)⟩ 8 4 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(5, 6, 9), [], 8, ((6, 8, 9), false)⟩ 7 8 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨6, 7, 5, .triangle (0, 1, 2), 5, false⟩,
    .plucker ⟨0, 1, 5, 6, 9⟩ ((0, 6, 9), false),
    .plucker ⟨1, 0, 6, 7, 9⟩ ((1, 6, 9), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨7, 0, 3, 6, 9⟩ ((6, 7, 9), false)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (353477) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (353477) 1000000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 7) true [9], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [5], ((mkRat (279) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [5], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 5, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6], ((mkRat (279) 1000))),
    (.cost (4, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (813404077) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (953333623) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (477343619) 500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (813272341) 1000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (853009567) 1000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (377755669187) 500000000000))),
    (.cap (0, 8, 9) false .box, ((mkRat (724902861391) 1000000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (634083599) 1000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (77784387157) 113375000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (321641887) 500000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (20146707043) 31250000000)))], #[⟨.relation (.fan (0, 3, 8) 9), [58, 42, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (290667) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [7, 14, 8, 13, 62], ⟨areaIndex (0, 3, 5), true, ((mkRat (119771) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [10, 15, 11, 14, 63], ⟨areaIndex (0, 4, 5), true, ((mkRat (124829) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [29, 6, 34, 3, 69], ⟨areaIndex (2, 3, 4), true, ((mkRat (148947) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [34, 8, 42, 6, 66], ⟨areaIndex (0, 3, 9), true, ((mkRat (99531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 26, 6, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (35531) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [31, 71, 43, 6, 65], ⟨areaIndex (0, 4, 6), true, ((mkRat (130521) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [32, 75, 31, 9, 56], ⟨areaIndex (4, 6, 7), true, ((mkRat (50919) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [34, 21, 42, 11, 69], ⟨areaIndex (4, 8, 9), true, ((mkRat (155657) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [37, 1, 27, 6, 23, 75, 59], ⟨areaIndex (1, 3, 6), true, ((mkRat (1837) 12500))⟩⟩,
    ⟨.relation (.six 0 7 3 6 8 9), [38, 20, 42, 16, 39, 19, 57], ⟨areaIndex (6, 8, 9), true, ((mkRat (95697) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [45, 20, 77, 13, 46, 19, 59], ⟨areaIndex (5, 8, 9), true, ((mkRat (123877) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [30, 17, 43, 8, 31, 14, 60], ⟨areaIndex (3, 5, 6), true, ((mkRat (1219) 10000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 24, 72, 2, 6, 22, 55], ⟨areaIndex (1, 3, 5), true, ((mkRat (2511) 25000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [34, 2, 11, 82, 73, 24, 56], ⟨areaIndex (1, 5, 9), true, ((mkRat (6107) 62500))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [74, 5, 6, 22, 1, 28, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (113023) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 33, 19, 30, 14, 32, 56], ⟨areaIndex (5, 7, 8), true, ((mkRat (65433) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [9, 42, 20, 33, 11, 40, 58], ⟨areaIndex (4, 7, 9), true, ((mkRat (162619) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 2 3 4), [3, 44, 72, 13, 4, 35, 56], ⟨areaIndex (2, 5, 7), true, ((mkRat (69813) 500000))⟩⟩,
    ⟨.relation (.six 5 8 0 1 3 4), [0, 45, 74, 14, 1, 36, 56], ⟨areaIndex (1, 5, 8), true, ((mkRat (152319) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [31, 56, 75], ⟨areaIndex (0, 3, 6), false, ((mkRat (76783) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [81, 70, 12], ⟨areaIndex (0, 3, 6), true, ((mkRat (334671) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [41, 73, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (192531) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [42, 58, 73], ⟨areaIndex (0, 8, 9), false, ((mkRat (82659) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [47, 75, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (316521) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 85], ⟨areaIndex (0, 7, 8), true, ((mkRat (158433) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 80], ⟨areaIndex (0, 8, 9), true, ((mkRat (309877) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 78, 25], ⟨areaIndex (1, 3, 4), true, ((mkRat (2081) 6250))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [76, 25, 27], ⟨areaIndex (1, 4, 7), true, ((mkRat (143919) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [31, 81, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (3079) 10000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 41, 86], ⟨areaIndex (3, 4, 7), true, ((mkRat (348619) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 42, 77], ⟨areaIndex (3, 4, 8), true, ((mkRat (341657) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [42, 39, 79], ⟨areaIndex (3, 6, 8), true, ((mkRat (281697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [53, 82, 70, 2, 9, 97, 99], ⟨areaIndex (4, 5, 7), true, ((mkRat (66857) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 6, 7, true⟩, [53, 82, 70, 2, 16, 27, 37], ⟨areaIndex (5, 6, 7), true, ((mkRat (128979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [55, 84, 71, 5, 73, 29, 34], ⟨areaIndex (3, 5, 9), true, ((mkRat (104987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [56, 31, 75, 90, 54, 55], ⟨areaIndex (0, 2, 6), false, ((mkRat (103439) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [56, 31, 75, 90, 9, 99], ⟨areaIndex (4, 6, 7), true, ((mkRat (27751) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [89, 81, 12, 70, 1, 96, 25], ⟨areaIndex (1, 4, 5), true, ((mkRat (7629) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [58, 42, 95, 73, 58], ⟨areaIndex (0, 3, 9), false, ((mkRat (550457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [61, 46, 15, 71, 3, 72, 29], ⟨areaIndex (2, 3, 5), true, ((mkRat (99099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [61, 46, 15, 71, 94, 49, 52], ⟨areaIndex (5, 7, 8), true, ((mkRat (166221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [61, 48, 18, 75, 94, 49, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (117407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [62, 110, 14, 13, 58, 40], ⟨areaIndex (3, 5, 8), false, ((mkRat (44199) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 7, false⟩, [62, 110, 14, 13, 59, 49], ⟨areaIndex (4, 5, 7), false, ((mkRat (141641) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [92, 80, 15, 14, 93, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (142117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [92, 80, 15, 14, 56, 100, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (651379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [64, 106, 27, 25, 0, 6, 91], ⟨areaIndex (0, 3, 6), true, ((mkRat (214591) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 2, 5, true⟩, [64, 106, 27, 25, 22, 84, 87], ⟨areaIndex (2, 5, 6), true, ((mkRat (4111) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [64, 106, 27, 25, 82, 98, 35], ⟨areaIndex (3, 5, 6), true, ((mkRat (2454) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 5, 9, false⟩, [64, 106, 27, 25, 83, 46, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (24221) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [115, 43, 118, 31, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (130189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [115, 43, 118, 31, 6, 114], ⟨areaIndex (0, 4, 6), true, ((mkRat (139943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [115, 43, 118, 31, 66, 112], ⟨areaIndex (3, 6, 8), false, ((mkRat (306173) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [66, 77, 42, 34, 56, 60], ⟨areaIndex (0, 4, 9), false, ((mkRat (419703) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [66, 77, 42, 34, 82, 107, 88], ⟨areaIndex (1, 5, 9), true, ((mkRat (10999) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [67, 51, 41, 104, 100, 45, 49], ⟨areaIndex (4, 8, 9), true, ((mkRat (77919) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [67, 51, 41, 104, 101, 50, 111], ⟨areaIndex (6, 8, 9), true, ((mkRat (124263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [122, 126, 42, 39, 58, 17], ⟨areaIndex (0, 8, 9), false, ((mkRat (129927) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [113, 103, 106, 43, 66, 112, 40], ⟨areaIndex (3, 6, 8), false, ((mkRat (304107) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [68, 50, 47, 43, 86, 51, 52], ⟨areaIndex (6, 7, 9), true, ((mkRat (51521) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [47, 121, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (325943) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 7) 5), [13, 12, 103], ⟨areaIndex (0, 6, 7), true, ((mkRat (314979) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [15, 12, 119], ⟨areaIndex (0, 6, 9), true, ((mkRat (61421) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [13, 14, 110], ⟨areaIndex (0, 7, 8), true, ((mkRat (352221) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [31, 118, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (21441) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 42, 125], ⟨areaIndex (3, 4, 8), true, ((mkRat (170919) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [41, 104, 51], ⟨areaIndex (3, 5, 7), true, ((mkRat (290987) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [42, 104, 80], ⟨areaIndex (3, 5, 8), true, ((mkRat (40233) 125000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [41, 39, 129], ⟨areaIndex (3, 6, 7), true, ((mkRat (144521) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [42, 39, 126], ⟨areaIndex (3, 6, 8), true, ((mkRat (310263) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [43, 48, 119], ⟨areaIndex (4, 5, 9), true, ((mkRat (61421) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [6, 13, 91, 114, 59], ⟨areaIndex (0, 3, 5), true, ((mkRat (138959) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [130, 15, 11, 14, 127], ⟨areaIndex (0, 4, 5), true, ((mkRat (36503) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [29, 6, 34, 3, 108], ⟨areaIndex (2, 3, 4), true, ((mkRat (78651) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [31, 142, 43, 6, 115], ⟨areaIndex (0, 4, 6), true, ((mkRat (140499) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [99, 144, 31, 9, 56], ⟨areaIndex (4, 6, 7), true, ((mkRat (114513) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [34, 95, 42, 11, 108], ⟨areaIndex (4, 8, 9), true, ((mkRat (33921) 200000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [45, 20, 146, 13, 140, 133, 59], ⟨areaIndex (5, 8, 9), true, ((mkRat (157003) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 107, 143, 2, 6, 22, 55], ⟨areaIndex (1, 3, 5), true, ((mkRat (1299) 12500))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [6, 27, 99, 120, 91, 25, 59], ⟨areaIndex (1, 3, 6), true, ((mkRat (166689) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [96, 5, 6, 22, 1, 109, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (2953) 25000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 135, 133, 134, 14, 99, 56], ⟨areaIndex (5, 7, 8), true, ((mkRat (93329) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [9, 42, 20, 135, 11, 40, 58], ⟨areaIndex (4, 7, 9), true, ((mkRat (168749) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 2 3 4), [3, 102, 143, 13, 4, 136, 56], ⟨areaIndex (2, 5, 7), true, ((mkRat (149871) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 0 1 3 4), [0, 45, 96, 14, 1, 137, 56], ⟨areaIndex (1, 5, 8), true, ((mkRat (16091) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [150, 5, 142], ⟨areaIndex (0, 2, 4), true, ((mkRat (89283) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [31, 56, 144], ⟨areaIndex (0, 3, 6), false, ((mkRat (189463) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [47, 144, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (326499) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 151], ⟨areaIndex (0, 7, 8), true, ((mkRat (186329) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 147], ⟨areaIndex (0, 8, 9), true, ((mkRat (343003) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 149, 25], ⟨areaIndex (1, 3, 4), true, ((mkRat (352689) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [145, 25, 27], ⟨areaIndex (1, 4, 7), true, ((mkRat (300513) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 41, 152], ⟨areaIndex (3, 4, 7), true, ((mkRat (354749) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 42, 146], ⟨areaIndex (3, 4, 8), true, ((mkRat (71121) 200000))⟩⟩,
    ⟨.relation (.contact 0), [155], ⟨areaIndex (0, 1, 3), true, ((mkRat (89283) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [53, 148, 141, 2, 9, 161, 162], ⟨areaIndex (4, 5, 7), true, ((mkRat (21653) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 6, 7, true⟩, [53, 148, 141, 2, 131, 27, 138], ⟨areaIndex (5, 6, 7), true, ((mkRat (134299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [105, 117, 12, 5, 73, 29, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (26543) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [56, 31, 144, 116, 54, 55], ⟨areaIndex (0, 2, 6), false, ((mkRat (821497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [56, 31, 144, 116, 9, 162], ⟨areaIndex (4, 6, 7), true, ((mkRat (115381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [156, 118, 12, 141, 1, 160, 25], ⟨areaIndex (1, 4, 5), true, ((mkRat (124867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [58, 42, 159, 73, 58], ⟨areaIndex (0, 3, 9), false, ((mkRat (517331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [123, 140, 15, 142, 3, 143, 29], ⟨areaIndex (2, 3, 5), true, ((mkRat (25031) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [123, 140, 15, 142, 158, 49, 52], ⟨areaIndex (5, 7, 8), true, ((mkRat (39063) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [123, 48, 132, 144, 158, 49, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (7749) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [127, 147, 15, 14, 157, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (146091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [127, 147, 15, 14, 56, 163, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (160823) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [64, 169, 27, 25, 164, 6, 91], ⟨areaIndex (0, 3, 6), true, ((mkRat (107941) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 2, 5, true⟩, [64, 169, 27, 25, 22, 150, 153], ⟨areaIndex (2, 5, 6), true, ((mkRat (4201) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [64, 169, 27, 25, 148, 134, 136], ⟨areaIndex (3, 5, 6), true, ((mkRat (16643) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 5, 9, false⟩, [64, 169, 27, 25, 124, 140, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (63747) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [176, 43, 179, 31, 164, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (26237) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [176, 43, 179, 31, 6, 175], ⟨areaIndex (0, 4, 6), true, ((mkRat (142277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [66, 146, 42, 34, 148, 170, 154], ⟨areaIndex (1, 5, 9), true, ((mkRat (57023) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [67, 51, 41, 167, 139, 50, 174], ⟨areaIndex (6, 8, 9), true, ((mkRat (129523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [128, 184, 42, 39, 58, 17], ⟨areaIndex (0, 8, 9), false, ((mkRat (161893) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [113, 166, 169, 43, 66, 112, 40], ⟨areaIndex (3, 6, 8), false, ((mkRat (608161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [68, 50, 47, 43, 152, 51, 52], ⟨areaIndex (6, 7, 9), true, ((mkRat (103927) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [150, 5, 175], ⟨areaIndex (0, 2, 4), true, ((mkRat (357211) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [47, 182, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (328277) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 7) 5), [13, 12, 166], ⟨areaIndex (0, 6, 7), true, ((mkRat (320299) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [15, 12, 180], ⟨areaIndex (0, 6, 9), true, ((mkRat (156747) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [13, 14, 173], ⟨areaIndex (0, 7, 8), true, ((mkRat (76263) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [31, 179, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (35243) 100000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [41, 167, 51], ⟨areaIndex (3, 5, 7), true, ((mkRat (73043) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [42, 167, 147], ⟨areaIndex (3, 5, 8), true, ((mkRat (14247) 40000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [41, 39, 187], ⟨areaIndex (3, 6, 7), true, ((mkRat (289927) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [42, 39, 184], ⟨areaIndex (3, 6, 8), true, ((mkRat (315523) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [43, 48, 180], ⟨areaIndex (4, 5, 9), true, ((mkRat (156747) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [6, 13, 91, 175, 59], ⟨areaIndex (0, 3, 5), true, ((mkRat (70281) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [189, 15, 11, 14, 185], ⟨areaIndex (0, 4, 5), true, ((mkRat (36703) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [29, 6, 34, 3, 171], ⟨areaIndex (2, 3, 4), true, ((mkRat (1339) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [31, 200, 43, 6, 176], ⟨areaIndex (0, 4, 6), true, ((mkRat (142381) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [162, 202, 31, 9, 56], ⟨areaIndex (4, 6, 7), true, ((mkRat (23211) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [34, 159, 42, 11, 171], ⟨areaIndex (4, 8, 9), true, ((mkRat (9321) 50000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [45, 20, 204, 13, 198, 192, 59], ⟨areaIndex (5, 8, 9), true, ((mkRat (21319) 125000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 170, 201, 2, 6, 22, 55], ⟨areaIndex (1, 3, 5), true, ((mkRat (105117) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [6, 27, 162, 181, 91, 25, 59], ⟨areaIndex (1, 3, 6), true, ((mkRat (33579) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [160, 5, 6, 22, 1, 172, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (2401) 20000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 163, 192, 193, 14, 162, 56], ⟨areaIndex (5, 7, 8), true, ((mkRat (101099) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [9, 42, 20, 163, 11, 40, 58], ⟨areaIndex (4, 7, 9), true, ((mkRat (42523) 250000))⟩⟩,
    ⟨.relation (.six 5 7 0 2 3 4), [3, 165, 201, 13, 188, 194, 56], ⟨areaIndex (2, 5, 7), true, ((mkRat (3837) 25000))⟩⟩,
    ⟨.relation (.six 5 8 0 1 3 4), [164, 45, 160, 14, 1, 195, 56], ⟨areaIndex (1, 5, 8), true, ((mkRat (5219) 31250))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [208, 5, 200], ⟨areaIndex (0, 2, 4), true, ((mkRat (179931) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [31, 56, 202], ⟨areaIndex (0, 3, 6), false, ((mkRat (75597) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [47, 202, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (328381) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 209], ⟨areaIndex (0, 7, 8), true, ((mkRat (194099) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 205], ⟨areaIndex (0, 8, 9), true, ((mkRat (44569) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 207, 25], ⟨areaIndex (1, 3, 4), true, ((mkRat (70779) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [203, 25, 27], ⟨areaIndex (1, 4, 7), true, ((mkRat (60411) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 41, 210], ⟨areaIndex (3, 4, 7), true, ((mkRat (89023) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 42, 204], ⟨areaIndex (3, 4, 8), true, ((mkRat (18621) 50000))⟩⟩,
    ⟨.relation (.contact 0), [213], ⟨areaIndex (0, 1, 3), true, ((mkRat (179931) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [53, 206, 199, 2, 9, 219, 220], ⟨areaIndex (4, 5, 7), true, ((mkRat (8707) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 6, 7, true⟩, [53, 206, 199, 2, 190, 27, 196], ⟨areaIndex (5, 6, 7), true, ((mkRat (135207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [168, 178, 12, 5, 73, 29, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (106559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [56, 31, 202, 177, 54, 55], ⟨areaIndex (0, 2, 6), false, ((mkRat (820363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [56, 31, 202, 177, 9, 220], ⟨areaIndex (4, 6, 7), true, ((mkRat (14531) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [214, 179, 12, 199, 1, 218, 25], ⟨areaIndex (1, 4, 5), true, ((mkRat (25019) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [58, 42, 217, 73, 58], ⟨areaIndex (0, 3, 9), false, ((mkRat (251891) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [123, 198, 15, 200, 3, 201, 29], ⟨areaIndex (2, 3, 5), true, ((mkRat (2531) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [123, 198, 15, 200, 216, 49, 52], ⟨areaIndex (5, 7, 8), true, ((mkRat (203247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [123, 48, 191, 202, 216, 49, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (25141) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [185, 205, 15, 14, 215, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (146827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [185, 205, 15, 14, 56, 221, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (79971) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [64, 227, 27, 25, 222, 6, 91], ⟨areaIndex (0, 3, 6), true, ((mkRat (216847) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 2, 5, true⟩, [64, 227, 27, 25, 22, 208, 211], ⟨areaIndex (2, 5, 6), true, ((mkRat (105837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [64, 227, 27, 25, 206, 193, 194], ⟨areaIndex (3, 5, 6), true, ((mkRat (6753) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 5, 9, false⟩, [64, 227, 27, 25, 183, 198, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (129197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [234, 43, 237, 31, 222, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (8237) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [234, 43, 237, 31, 6, 233], ⟨areaIndex (0, 4, 6), true, ((mkRat (143167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [234, 43, 237, 31, 221, 45], ⟨areaIndex (4, 6, 8), true, ((mkRat (94693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [66, 204, 42, 34, 206, 228, 212], ⟨areaIndex (1, 5, 9), true, ((mkRat (57877) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [67, 51, 41, 225, 197, 50, 232], ⟨areaIndex (6, 8, 9), true, ((mkRat (130587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [186, 243, 42, 39, 58, 17], ⟨areaIndex (0, 8, 9), false, ((mkRat (129509) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [113, 224, 227, 43, 66, 112, 40], ⟨areaIndex (3, 6, 8), false, ((mkRat (12163) 20000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [68, 50, 241, 43, 210, 51, 52], ⟨areaIndex (6, 7, 9), true, ((mkRat (2603) 25000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [208, 5, 233], ⟨areaIndex (0, 2, 4), true, ((mkRat (359877) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [241, 240, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (16543) 50000))⟩⟩,
    ⟨.relation (.fan (0, 6, 7) 5), [13, 12, 224], ⟨areaIndex (0, 6, 7), true, ((mkRat (321207) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [15, 12, 238], ⟨areaIndex (0, 6, 9), true, ((mkRat (315197) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [13, 14, 231], ⟨areaIndex (0, 7, 8), true, ((mkRat (389247) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [31, 237, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (14193) 40000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [41, 225, 51], ⟨areaIndex (3, 5, 7), true, ((mkRat (292559) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [42, 225, 205], ⟨areaIndex (3, 5, 8), true, ((mkRat (370111) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [41, 39, 246], ⟨areaIndex (3, 6, 7), true, ((mkRat (7253) 25000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [42, 39, 243], ⟨areaIndex (3, 6, 8), true, ((mkRat (316587) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [43, 241, 50], ⟨areaIndex (4, 5, 8), true, ((mkRat (280693) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [43, 48, 238], ⟨areaIndex (4, 5, 9), true, ((mkRat (315197) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [6, 13, 91, 233, 59], ⟨areaIndex (0, 3, 5), true, ((mkRat (140859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [248, 15, 11, 14, 244], ⟨areaIndex (0, 4, 5), true, ((mkRat (147189) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [29, 6, 34, 3, 229], ⟨areaIndex (2, 3, 4), true, ((mkRat (42969) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [31, 260, 43, 6, 234], ⟨areaIndex (0, 4, 6), true, ((mkRat (7161) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [220, 262, 31, 9, 56], ⟨areaIndex (4, 6, 7), true, ((mkRat (116549) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [221, 43, 31, 257, 234], ⟨areaIndex (4, 6, 8), true, ((mkRat (94939) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [34, 217, 42, 11, 229], ⟨areaIndex (4, 8, 9), true, ((mkRat (38787) 200000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [257, 20, 265, 13, 258, 251, 59], ⟨areaIndex (5, 8, 9), true, ((mkRat (43687) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 228, 261, 2, 6, 22, 55], ⟨areaIndex (1, 3, 5), true, ((mkRat (105557) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [6, 27, 220, 239, 91, 25, 59], ⟨areaIndex (1, 3, 6), true, ((mkRat (84153) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [218, 5, 6, 22, 1, 230, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (60133) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 221, 251, 252, 14, 220, 56], ⟨areaIndex (5, 7, 8), true, ((mkRat (103831) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [9, 42, 20, 221, 11, 40, 58], ⟨areaIndex (4, 7, 9), true, ((mkRat (171733) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 2 3 4), [3, 223, 261, 13, 247, 253, 56], ⟨areaIndex (2, 5, 7), true, ((mkRat (31) 200))⟩⟩,
    ⟨.relation (.six 5 8 0 1 3 4), [222, 257, 218, 14, 1, 254, 56], ⟨areaIndex (1, 5, 8), true, ((mkRat (42453) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [269, 5, 260], ⟨areaIndex (0, 2, 4), true, ((mkRat (72091) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [31, 56, 262], ⟨areaIndex (0, 3, 6), false, ((mkRat (755131) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [264, 262, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (331159) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 270], ⟨areaIndex (0, 7, 8), true, ((mkRat (196831) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 266], ⟨areaIndex (0, 8, 9), true, ((mkRat (90187) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 268, 25], ⟨areaIndex (1, 3, 4), true, ((mkRat (177153) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [263, 25, 27], ⟨areaIndex (1, 4, 7), true, ((mkRat (302549) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 41, 271], ⟨areaIndex (3, 4, 7), true, ((mkRat (357733) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 42, 265], ⟨areaIndex (3, 4, 8), true, ((mkRat (75987) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [43, 264, 50], ⟨areaIndex (4, 5, 8), true, ((mkRat (280939) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [274], ⟨areaIndex (0, 1, 3), true, ((mkRat (72091) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [53, 267, 259, 2, 9, 280, 281], ⟨areaIndex (4, 5, 7), true, ((mkRat (349001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 6, 7, true⟩, [53, 267, 259, 2, 249, 27, 255], ⟨areaIndex (5, 6, 7), true, ((mkRat (135421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [226, 236, 12, 5, 73, 29, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (106683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [56, 31, 262, 235, 54, 55], ⟨areaIndex (0, 2, 6), false, ((mkRat (819857) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [56, 31, 262, 235, 9, 281], ⟨areaIndex (4, 6, 7), true, ((mkRat (58393) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [275, 237, 12, 259, 1, 279, 25], ⟨areaIndex (1, 4, 5), true, ((mkRat (125181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [58, 42, 278, 73, 58], ⟨areaIndex (0, 3, 9), false, ((mkRat (249793) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [123, 258, 15, 260, 3, 261, 29], ⟨areaIndex (2, 3, 5), true, ((mkRat (50869) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [123, 48, 250, 262, 277, 49, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (126311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [244, 266, 15, 14, 276, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (4601) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [244, 266, 15, 14, 56, 282, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (319337) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [64, 289, 27, 25, 284, 6, 91], ⟨areaIndex (0, 3, 6), true, ((mkRat (434113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 2, 5, true⟩, [64, 289, 27, 25, 22, 269, 272], ⟨areaIndex (2, 5, 6), true, ((mkRat (26523) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [64, 289, 27, 25, 267, 252, 253], ⟨areaIndex (3, 5, 6), true, ((mkRat (21193) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 5, 9, false⟩, [64, 289, 27, 25, 242, 258, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (6489) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [295, 43, 298, 31, 284, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (26389) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [295, 43, 298, 31, 6, 294], ⟨areaIndex (0, 4, 6), true, ((mkRat (8967) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [295, 43, 298, 31, 282, 283], ⟨areaIndex (4, 6, 8), true, ((mkRat (12029) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [66, 265, 42, 34, 267, 290, 273], ⟨areaIndex (1, 5, 9), true, ((mkRat (23291) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [67, 51, 41, 287, 256, 50, 293], ⟨areaIndex (6, 8, 9), true, ((mkRat (4089) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [245, 304, 42, 39, 58, 17], ⟨areaIndex (0, 8, 9), false, ((mkRat (647539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [113, 286, 289, 43, 66, 112, 40], ⟨areaIndex (3, 6, 8), false, ((mkRat (608143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [68, 50, 302, 43, 271, 51, 52], ⟨areaIndex (6, 7, 9), true, ((mkRat (104357) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [269, 5, 294], ⟨areaIndex (0, 2, 4), true, ((mkRat (180249) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [302, 301, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (10397) 31250))⟩⟩,
    ⟨.relation (.fan (0, 6, 7) 5), [13, 12, 286], ⟨areaIndex (0, 6, 7), true, ((mkRat (321421) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [15, 12, 299], ⟨areaIndex (0, 6, 9), true, ((mkRat (15789) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [31, 298, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (44443) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [41, 287, 51], ⟨areaIndex (3, 5, 7), true, ((mkRat (292683) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [42, 287, 266], ⟨areaIndex (3, 5, 8), true, ((mkRat (374431) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [41, 39, 307], ⟨areaIndex (3, 6, 7), true, ((mkRat (290357) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [42, 39, 304], ⟨areaIndex (3, 6, 8), true, ((mkRat (19803) 62500))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [43, 302, 50], ⟨areaIndex (4, 5, 8), true, ((mkRat (35279) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [43, 48, 299], ⟨areaIndex (4, 5, 9), true, ((mkRat (15789) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [6, 13, 91, 294, 59], ⟨areaIndex (0, 3, 5), true, ((mkRat (70511) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [309, 15, 11, 14, 305], ⟨areaIndex (0, 4, 5), true, ((mkRat (29491) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [29, 6, 34, 3, 291], ⟨areaIndex (2, 3, 4), true, ((mkRat (4333) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [31, 320, 43, 6, 295], ⟨areaIndex (0, 4, 6), true, ((mkRat (8969) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [281, 322, 31, 9, 56], ⟨areaIndex (4, 6, 7), true, ((mkRat (116889) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [282, 43, 31, 317, 295], ⟨areaIndex (4, 6, 8), true, ((mkRat (4821) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [34, 278, 42, 11, 291], ⟨areaIndex (4, 8, 9), true, ((mkRat (39269) 200000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [317, 20, 325, 13, 318, 277, 59], ⟨areaIndex (5, 8, 9), true, ((mkRat (17683) 100000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 290, 321, 2, 6, 22, 55], ⟨areaIndex (1, 3, 5), true, ((mkRat (105699) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [6, 27, 281, 300, 91, 25, 59], ⟨areaIndex (1, 3, 6), true, ((mkRat (16859) 100000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [279, 5, 6, 22, 1, 292, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (120351) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 282, 277, 312, 14, 281, 56], ⟨areaIndex (5, 7, 8), true, ((mkRat (105193) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [9, 42, 20, 282, 11, 40, 58], ⟨areaIndex (4, 7, 9), true, ((mkRat (86233) 500000))⟩⟩,
    ⟨.relation (.six 5 7 0 2 3 4), [3, 285, 321, 13, 308, 313, 56], ⟨areaIndex (2, 5, 7), true, ((mkRat (155431) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 0 1 3 4), [284, 317, 279, 14, 1, 314, 56], ⟨areaIndex (1, 5, 8), true, ((mkRat (170983) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [329, 5, 320], ⟨areaIndex (0, 2, 4), true, ((mkRat (180403) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [31, 56, 322], ⟨areaIndex (0, 3, 6), false, ((mkRat (754847) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [324, 322, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (83231) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 330], ⟨areaIndex (0, 7, 8), true, ((mkRat (198193) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 326], ⟨areaIndex (0, 8, 9), true, ((mkRat (36283) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 328, 25], ⟨areaIndex (1, 3, 4), true, ((mkRat (35459) 100000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [323, 25, 27], ⟨areaIndex (1, 4, 7), true, ((mkRat (302889) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 41, 331], ⟨areaIndex (3, 4, 7), true, ((mkRat (179233) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 42, 325], ⟨areaIndex (3, 4, 8), true, ((mkRat (76469) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [43, 324, 50], ⟨areaIndex (4, 5, 8), true, ((mkRat (14121) 50000))⟩⟩,
    ⟨.relation (.contact 0), [334], ⟨areaIndex (0, 1, 3), true, ((mkRat (180403) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [53, 327, 319, 2, 9, 340, 341], ⟨areaIndex (4, 5, 7), true, ((mkRat (349397) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 6, 7, true⟩, [53, 327, 319, 2, 310, 27, 315], ⟨areaIndex (5, 6, 7), true, ((mkRat (67749) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [288, 297, 12, 5, 73, 29, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (26681) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [56, 31, 322, 296, 54, 55], ⟨areaIndex (0, 2, 6), false, ((mkRat (409843) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [56, 31, 322, 296, 9, 341], ⟨areaIndex (4, 6, 7), true, ((mkRat (23399) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [335, 298, 12, 319, 1, 339, 25], ⟨areaIndex (1, 4, 5), true, ((mkRat (31307) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [58, 42, 338, 73, 58], ⟨areaIndex (0, 3, 9), false, ((mkRat (15547) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [123, 318, 15, 320, 3, 321, 29], ⟨areaIndex (2, 3, 5), true, ((mkRat (50949) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [123, 48, 311, 322, 337, 49, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (31653) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [305, 326, 15, 14, 336, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (147487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [305, 326, 15, 14, 56, 342, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (25533) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [64, 349, 27, 25, 344, 6, 91], ⟨areaIndex (0, 3, 6), true, ((mkRat (434361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 2, 5, true⟩, [64, 349, 27, 25, 22, 329, 332], ⟨areaIndex (2, 5, 6), true, ((mkRat (13271) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [64, 349, 27, 25, 327, 312, 313], ⟨areaIndex (3, 5, 6), true, ((mkRat (169767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 5, 9, false⟩, [64, 349, 27, 25, 303, 318, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (65001) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [355, 43, 358, 31, 344, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (132017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [355, 43, 358, 31, 6, 354], ⟨areaIndex (0, 4, 6), true, ((mkRat (143587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [355, 43, 358, 31, 342, 343], ⟨areaIndex (4, 6, 8), true, ((mkRat (24213) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [66, 325, 42, 34, 327, 350, 333], ⟨areaIndex (1, 5, 9), true, ((mkRat (58359) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [67, 51, 41, 347, 316, 50, 353], ⟨areaIndex (6, 8, 9), true, ((mkRat (65469) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [306, 364, 42, 39, 58, 17], ⟨areaIndex (0, 8, 9), false, ((mkRat (40471) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [113, 346, 349, 43, 66, 112, 40], ⟨areaIndex (3, 6, 8), false, ((mkRat (608141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [68, 50, 362, 43, 331, 51, 52], ⟨areaIndex (6, 7, 9), true, ((mkRat (104463) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [329, 5, 354], ⟨areaIndex (0, 2, 4), true, ((mkRat (180419) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [362, 361, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (333439) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 7) 5), [13, 12, 346], ⟨areaIndex (0, 6, 7), true, ((mkRat (160749) 500000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [15, 12, 359], ⟨areaIndex (0, 6, 9), true, ((mkRat (158001) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [31, 358, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (355767) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [41, 347, 51], ⟨areaIndex (3, 5, 7), true, ((mkRat (73181) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [42, 347, 326], ⟨areaIndex (3, 5, 8), true, ((mkRat (188277) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [41, 39, 367], ⟨areaIndex (3, 6, 7), true, ((mkRat (290463) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [42, 39, 364], ⟨areaIndex (3, 6, 8), true, ((mkRat (158469) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [43, 362, 50], ⟨areaIndex (4, 5, 8), true, ((mkRat (70713) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [43, 48, 359], ⟨areaIndex (4, 5, 9), true, ((mkRat (158001) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [6, 13, 91, 354, 59], ⟨areaIndex (0, 3, 5), true, ((mkRat (1129) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [369, 15, 11, 14, 365], ⟨areaIndex (0, 4, 5), true, ((mkRat (73781) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [29, 6, 34, 3, 351], ⟨areaIndex (2, 3, 4), true, ((mkRat (34809) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [31, 380, 43, 6, 355], ⟨areaIndex (0, 4, 6), true, ((mkRat (71799) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [341, 382, 31, 9, 56], ⟨areaIndex (4, 6, 7), true, ((mkRat (117029) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [342, 43, 31, 377, 355], ⟨areaIndex (4, 6, 8), true, ((mkRat (19383) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [34, 338, 42, 11, 351], ⟨areaIndex (4, 8, 9), true, ((mkRat (49389) 250000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [377, 20, 385, 13, 378, 337, 59], ⟨areaIndex (5, 8, 9), true, ((mkRat (89001) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 350, 381, 2, 6, 22, 55], ⟨areaIndex (1, 3, 5), true, ((mkRat (105771) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [6, 27, 341, 360, 91, 25, 59], ⟨areaIndex (1, 3, 6), true, ((mkRat (84359) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [339, 5, 6, 22, 1, 352, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (15049) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 342, 337, 372, 14, 341, 56], ⟨areaIndex (5, 7, 8), true, ((mkRat (211747) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [9, 42, 20, 342, 11, 40, 58], ⟨areaIndex (4, 7, 9), true, ((mkRat (172701) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 2 3 4), [3, 345, 381, 13, 368, 373, 56], ⟨areaIndex (2, 5, 7), true, ((mkRat (38913) 250000))⟩⟩,
    ⟨.relation (.six 5 8 0 1 3 4), [344, 377, 339, 14, 1, 374, 56], ⟨areaIndex (1, 5, 8), true, ((mkRat (85767) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [389, 5, 380], ⟨areaIndex (0, 2, 4), true, ((mkRat (180477) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [31, 56, 382], ⟨areaIndex (0, 3, 6), false, ((mkRat (754753) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [384, 382, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (333513) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 390], ⟨areaIndex (0, 7, 8), true, ((mkRat (397747) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 386], ⟨areaIndex (0, 8, 9), true, ((mkRat (182001) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 388, 25], ⟨areaIndex (1, 3, 4), true, ((mkRat (177359) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [383, 25, 27], ⟨areaIndex (1, 4, 7), true, ((mkRat (303029) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 41, 391], ⟨areaIndex (3, 4, 7), true, ((mkRat (358701) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 42, 385], ⟨areaIndex (3, 4, 8), true, ((mkRat (95889) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [43, 384, 50], ⟨areaIndex (4, 5, 8), true, ((mkRat (56583) 200000))⟩⟩,
    ⟨.relation (.contact 0), [394], ⟨areaIndex (0, 1, 3), true, ((mkRat (180477) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [53, 387, 379, 2, 9, 400, 401], ⟨areaIndex (4, 5, 7), true, ((mkRat (349559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 6, 7, true⟩, [53, 387, 379, 2, 370, 27, 375], ⟨areaIndex (5, 6, 7), true, ((mkRat (33883) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [348, 357, 12, 5, 73, 29, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (106737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [56, 31, 382, 356, 54, 55], ⟨areaIndex (0, 2, 6), false, ((mkRat (819629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [56, 31, 382, 356, 9, 401], ⟨areaIndex (4, 6, 7), true, ((mkRat (117063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [395, 358, 12, 379, 1, 399, 25], ⟨areaIndex (1, 4, 5), true, ((mkRat (1957) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [58, 42, 398, 73, 58], ⟨areaIndex (0, 3, 9), false, ((mkRat (124083) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [123, 378, 15, 380, 3, 381, 29], ⟨areaIndex (2, 3, 5), true, ((mkRat (101979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [123, 48, 371, 382, 397, 49, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (126763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [365, 386, 15, 14, 396, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (36893) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [365, 386, 15, 14, 56, 402, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (12763) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [64, 409, 27, 25, 404, 6, 91], ⟨areaIndex (0, 3, 6), true, ((mkRat (86893) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 2, 5, true⟩, [64, 409, 27, 25, 22, 389, 392], ⟨areaIndex (2, 5, 6), true, ((mkRat (53103) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [64, 409, 27, 25, 387, 372, 373], ⟨areaIndex (3, 5, 6), true, ((mkRat (169857) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 5, 9, false⟩, [64, 409, 27, 25, 363, 378, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (65043) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [415, 43, 418, 31, 404, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (132049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [415, 43, 418, 31, 6, 414], ⟨areaIndex (0, 4, 6), true, ((mkRat (143639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [415, 43, 418, 31, 402, 403], ⟨areaIndex (4, 6, 8), true, ((mkRat (97127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [66, 385, 42, 34, 387, 410, 393], ⟨areaIndex (1, 5, 9), true, ((mkRat (58423) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [67, 51, 41, 407, 376, 50, 413], ⟨areaIndex (6, 8, 9), true, ((mkRat (130977) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [366, 424, 42, 39, 58, 17], ⟨areaIndex (0, 8, 9), false, ((mkRat (129507) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [113, 406, 409, 43, 66, 112, 40], ⟨areaIndex (3, 6, 8), false, ((mkRat (30407) 50000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [389, 5, 414], ⟨areaIndex (0, 2, 4), true, ((mkRat (90241) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [422, 421, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (166883) 500000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [15, 12, 419], ⟨areaIndex (0, 6, 9), true, ((mkRat (158043) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [31, 418, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (355857) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [41, 407, 51], ⟨areaIndex (3, 5, 7), true, ((mkRat (292737) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [42, 407, 386], ⟨areaIndex (3, 5, 8), true, ((mkRat (377739) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [42, 39, 424], ⟨areaIndex (3, 6, 8), true, ((mkRat (316977) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [43, 422, 50], ⟨areaIndex (4, 5, 8), true, ((mkRat (283127) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [43, 48, 419], ⟨areaIndex (4, 5, 9), true, ((mkRat (158043) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [6, 13, 91, 414, 59], ⟨areaIndex (0, 3, 5), true, ((mkRat (3529) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [428, 15, 11, 14, 425], ⟨areaIndex (0, 4, 5), true, ((mkRat (147609) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [29, 6, 34, 3, 411], ⟨areaIndex (2, 3, 4), true, ((mkRat (21807) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [31, 437, 43, 6, 415], ⟨areaIndex (0, 4, 6), true, ((mkRat (35911) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [401, 439, 31, 9, 56], ⟨areaIndex (4, 6, 7), true, ((mkRat (117079) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [402, 43, 31, 434, 415], ⟨areaIndex (4, 6, 8), true, ((mkRat (48579) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [34, 398, 42, 11, 411], ⟨areaIndex (4, 8, 9), true, ((mkRat (99121) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [434, 20, 442, 13, 435, 397, 59], ⟨areaIndex (5, 8, 9), true, ((mkRat (178581) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 410, 438, 2, 6, 22, 55], ⟨areaIndex (1, 3, 5), true, ((mkRat (105811) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [6, 27, 401, 420, 91, 25, 59], ⟨areaIndex (1, 3, 6), true, ((mkRat (168763) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [399, 5, 6, 22, 1, 412, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (30103) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 402, 397, 430, 14, 401, 56], ⟨areaIndex (5, 7, 8), true, ((mkRat (26551) 125000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [9, 42, 20, 402, 11, 40, 58], ⟨areaIndex (4, 7, 9), true, ((mkRat (172819) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 2 3 4), [3, 405, 438, 13, 427, 431, 56], ⟨areaIndex (2, 5, 7), true, ((mkRat (155747) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 0 1 3 4), [404, 434, 399, 14, 1, 432, 56], ⟨areaIndex (1, 5, 8), true, ((mkRat (859) 5000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [446, 5, 437], ⟨areaIndex (0, 2, 4), true, ((mkRat (361021) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [31, 56, 439], ⟨areaIndex (0, 3, 6), false, ((mkRat (754707) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [441, 439, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (166901) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 447], ⟨areaIndex (0, 7, 8), true, ((mkRat (49801) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 443], ⟨areaIndex (0, 8, 9), true, ((mkRat (364581) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 445, 25], ⟨areaIndex (1, 3, 4), true, ((mkRat (354763) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [440, 25, 27], ⟨areaIndex (1, 4, 7), true, ((mkRat (303079) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 41, 448], ⟨areaIndex (3, 4, 7), true, ((mkRat (358819) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 42, 442], ⟨areaIndex (3, 4, 8), true, ((mkRat (192121) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [43, 441, 50], ⟨areaIndex (4, 5, 8), true, ((mkRat (141579) 500000))⟩⟩,
    ⟨.relation (.contact 0), [451], ⟨areaIndex (0, 1, 3), true, ((mkRat (361021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [53, 444, 436, 2, 9, 457, 458], ⟨areaIndex (4, 5, 7), true, ((mkRat (174813) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [408, 417, 12, 5, 73, 29, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (106743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [56, 31, 439, 416, 54, 55], ⟨areaIndex (0, 2, 6), false, ((mkRat (409801) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [56, 31, 439, 416, 9, 458], ⟨areaIndex (4, 6, 7), true, ((mkRat (14637) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [452, 418, 12, 436, 1, 456, 25], ⟨areaIndex (1, 4, 5), true, ((mkRat (15657) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [58, 42, 455, 73, 58], ⟨areaIndex (0, 3, 9), false, ((mkRat (495753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [123, 435, 15, 437, 3, 438, 29], ⟨areaIndex (2, 3, 5), true, ((mkRat (12753) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [123, 48, 429, 439, 454, 49, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (31709) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [425, 443, 15, 14, 453, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (73807) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [425, 443, 15, 14, 56, 459, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (12761) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [64, 465, 27, 25, 461, 6, 91], ⟨areaIndex (0, 3, 6), true, ((mkRat (434513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 2, 5, true⟩, [64, 465, 27, 25, 22, 446, 449], ⟨areaIndex (2, 5, 6), true, ((mkRat (106223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [64, 465, 27, 25, 444, 430, 431], ⟨areaIndex (3, 5, 6), true, ((mkRat (1699) 10000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 5, 9, false⟩, [64, 465, 27, 25, 423, 435, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (130123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [471, 43, 474, 31, 461, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (26413) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [471, 43, 474, 31, 6, 470], ⟨areaIndex (0, 4, 6), true, ((mkRat (35917) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [471, 43, 474, 31, 459, 460], ⟨areaIndex (4, 6, 8), true, ((mkRat (97277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [66, 442, 42, 34, 444, 466, 450], ⟨areaIndex (1, 5, 9), true, ((mkRat (116911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [67, 51, 41, 463, 433, 50, 469], ⟨areaIndex (6, 8, 9), true, ((mkRat (26199) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [426, 480, 42, 39, 58, 17], ⟨areaIndex (0, 8, 9), false, ((mkRat (323767) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [446, 5, 470], ⟨areaIndex (0, 2, 4), true, ((mkRat (180513) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [478, 477, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (66789) 200000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [15, 12, 475], ⟨areaIndex (0, 6, 9), true, ((mkRat (316123) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [31, 474, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (3559) 10000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [41, 463, 51], ⟨areaIndex (3, 5, 7), true, ((mkRat (292743) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [42, 463, 443], ⟨areaIndex (3, 5, 8), true, ((mkRat (94581) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [42, 39, 480], ⟨areaIndex (3, 6, 8), true, ((mkRat (63399) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [43, 478, 50], ⟨areaIndex (4, 5, 8), true, ((mkRat (283277) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [43, 48, 475], ⟨areaIndex (4, 5, 9), true, ((mkRat (316123) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [6, 13, 91, 470, 59], ⟨areaIndex (0, 3, 5), true, ((mkRat (17647) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [483, 15, 11, 14, 481], ⟨areaIndex (0, 4, 5), true, ((mkRat (29527) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [29, 6, 34, 3, 467], ⟨areaIndex (2, 3, 4), true, ((mkRat (8733) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [31, 492, 43, 6, 471], ⟨areaIndex (0, 4, 6), true, ((mkRat (143671) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [459, 43, 31, 489, 471], ⟨areaIndex (4, 6, 8), true, ((mkRat (19459) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [34, 455, 42, 11, 467], ⟨areaIndex (4, 8, 9), true, ((mkRat (99291) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [489, 20, 496, 13, 490, 454, 59], ⟨areaIndex (5, 8, 9), true, ((mkRat (178863) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 466, 493, 2, 6, 22, 55], ⟨areaIndex (1, 3, 5), true, ((mkRat (105831) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [6, 27, 458, 476, 91, 25, 59], ⟨areaIndex (1, 3, 6), true, ((mkRat (33757) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [456, 5, 6, 22, 1, 468, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (6021) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 459, 454, 485, 14, 458, 56], ⟨areaIndex (5, 7, 8), true, ((mkRat (106369) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [9, 42, 20, 459, 11, 40, 58], ⟨areaIndex (4, 7, 9), true, ((mkRat (86443) 500000))⟩⟩,
    ⟨.relation (.six 5 7 0 2 3 4), [3, 462, 493, 13, 482, 486, 56], ⟨areaIndex (2, 5, 7), true, ((mkRat (155793) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 0 1 3 4), [461, 489, 456, 14, 1, 487, 56], ⟨areaIndex (1, 5, 8), true, ((mkRat (171933) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [500, 5, 492], ⟨areaIndex (0, 2, 4), true, ((mkRat (72211) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [31, 56, 494], ⟨areaIndex (0, 3, 6), false, ((mkRat (18867) 25000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [495, 494, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (166983) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 501], ⟨areaIndex (0, 7, 8), true, ((mkRat (199369) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 497], ⟨areaIndex (0, 8, 9), true, ((mkRat (364863) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 499, 25], ⟨areaIndex (1, 3, 4), true, ((mkRat (70957) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 41, 502], ⟨areaIndex (3, 4, 7), true, ((mkRat (179443) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 42, 496], ⟨areaIndex (3, 4, 8), true, ((mkRat (192291) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [43, 495, 50], ⟨areaIndex (4, 5, 8), true, ((mkRat (56659) 200000))⟩⟩,
    ⟨.relation (.contact 0), [505], ⟨areaIndex (0, 1, 3), true, ((mkRat (72211) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [464, 473, 12, 5, 73, 29, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (21349) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [56, 31, 494, 472, 54, 55], ⟨areaIndex (0, 2, 6), false, ((mkRat (163917) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [56, 31, 494, 472, 9, 511], ⟨areaIndex (4, 6, 7), true, ((mkRat (29279) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [506, 474, 12, 491, 1, 510, 25], ⟨areaIndex (1, 4, 5), true, ((mkRat (6263) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [58, 42, 509, 73, 58], ⟨areaIndex (0, 3, 9), false, ((mkRat (495471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [123, 490, 15, 492, 3, 493, 29], ⟨areaIndex (2, 3, 5), true, ((mkRat (102047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [123, 48, 484, 494, 508, 49, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (126873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [481, 497, 15, 14, 507, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (73819) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [481, 497, 15, 14, 56, 512, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (638001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [64, 517, 27, 25, 514, 6, 91], ⟨areaIndex (0, 3, 6), true, ((mkRat (434537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 2, 5, true⟩, [64, 517, 27, 25, 22, 500, 503], ⟨areaIndex (2, 5, 6), true, ((mkRat (106231) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [64, 517, 27, 25, 498, 485, 486], ⟨areaIndex (3, 5, 6), true, ((mkRat (84961) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 5, 9, false⟩, [64, 517, 27, 25, 479, 490, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (130141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [523, 43, 526, 31, 514, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (132073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [523, 43, 526, 31, 6, 522], ⟨areaIndex (0, 4, 6), true, ((mkRat (71841) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [523, 43, 526, 31, 512, 513], ⟨areaIndex (4, 6, 8), true, ((mkRat (48677) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [66, 496, 42, 34, 498, 518, 504], ⟨areaIndex (1, 5, 9), true, ((mkRat (7309) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [67, 51, 41, 515, 488, 50, 521], ⟨areaIndex (6, 8, 9), true, ((mkRat (131003) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [530, 529, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (83509) 250000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [15, 12, 527], ⟨areaIndex (0, 6, 9), true, ((mkRat (316141) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [31, 526, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (177961) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [41, 515, 51], ⟨areaIndex (3, 5, 7), true, ((mkRat (58549) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [42, 39, 532], ⟨areaIndex (3, 6, 8), true, ((mkRat (317003) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [43, 530, 50], ⟨areaIndex (4, 5, 8), true, ((mkRat (141677) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [43, 48, 527], ⟨areaIndex (4, 5, 9), true, ((mkRat (316141) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [6, 13, 91, 522, 59], ⟨areaIndex (0, 3, 5), true, ((mkRat (70593) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [533, 15, 11, 14, 481], ⟨areaIndex (0, 4, 5), true, ((mkRat (2307) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [29, 6, 34, 3, 519], ⟨areaIndex (2, 3, 4), true, ((mkRat (174759) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [31, 541, 43, 6, 523], ⟨areaIndex (0, 4, 6), true, ((mkRat (35921) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [512, 43, 31, 538, 523], ⟨areaIndex (4, 6, 8), true, ((mkRat (97363) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [34, 509, 42, 11, 519], ⟨areaIndex (4, 8, 9), true, ((mkRat (49687) 250000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [538, 20, 545, 13, 539, 508, 59], ⟨areaIndex (5, 8, 9), true, ((mkRat (44751) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 518, 542, 2, 6, 22, 55], ⟨areaIndex (1, 3, 5), true, ((mkRat (105841) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [6, 27, 511, 528, 91, 25, 59], ⟨areaIndex (1, 3, 6), true, ((mkRat (168797) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [510, 5, 6, 22, 1, 520, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (15053) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 512, 508, 535, 14, 511, 56], ⟨areaIndex (5, 7, 8), true, ((mkRat (212903) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [9, 42, 20, 512, 11, 40, 58], ⟨areaIndex (4, 7, 9), true, ((mkRat (172919) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [549, 5, 541], ⟨areaIndex (0, 2, 4), true, ((mkRat (22567) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [31, 56, 543], ⟨areaIndex (0, 3, 6), false, ((mkRat (754667) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [544, 543, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (334047) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 550], ⟨areaIndex (0, 7, 8), true, ((mkRat (398903) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 546], ⟨areaIndex (0, 8, 9), true, ((mkRat (91251) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 548, 25], ⟨areaIndex (1, 3, 4), true, ((mkRat (354797) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 41, 551], ⟨areaIndex (3, 4, 7), true, ((mkRat (358919) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 42, 545], ⟨areaIndex (3, 4, 8), true, ((mkRat (96187) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [43, 544, 50], ⟨areaIndex (4, 5, 8), true, ((mkRat (283363) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [552], ⟨areaIndex (0, 1, 3), true, ((mkRat (22567) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [516, 525, 12, 5, 73, 29, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (106747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [56, 31, 543, 524, 9, 558], ⟨areaIndex (4, 6, 7), true, ((mkRat (937) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [553, 526, 12, 540, 1, 557, 25], ⟨areaIndex (1, 4, 5), true, ((mkRat (62631) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [58, 42, 556, 73, 58], ⟨areaIndex (0, 3, 9), false, ((mkRat (49533) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [123, 539, 15, 541, 3, 542, 29], ⟨areaIndex (2, 3, 5), true, ((mkRat (51029) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [123, 48, 534, 543, 555, 49, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (126891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [481, 546, 15, 14, 554, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (147649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [481, 546, 15, 14, 56, 559, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (637977) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [64, 563, 27, 25, 561, 6, 91], ⟨areaIndex (0, 3, 6), true, ((mkRat (434549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [64, 563, 27, 25, 547, 535, 536], ⟨areaIndex (3, 5, 6), true, ((mkRat (42483) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 5, 9, false⟩, [64, 563, 27, 25, 531, 539, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (2603) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [569, 43, 571, 31, 6, 568], ⟨areaIndex (0, 4, 6), true, ((mkRat (143689) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [569, 43, 571, 31, 559, 560], ⟨areaIndex (4, 6, 8), true, ((mkRat (6087) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [67, 51, 41, 562, 537, 50, 567], ⟨areaIndex (6, 8, 9), true, ((mkRat (2047) 15625))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [574, 573, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (334081) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [31, 571, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (88983) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [41, 562, 51], ⟨areaIndex (3, 5, 7), true, ((mkRat (292747) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [42, 39, 575], ⟨areaIndex (3, 6, 8), true, ((mkRat (19813) 62500))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [43, 574, 50], ⟨areaIndex (4, 5, 8), true, ((mkRat (4428) 15625))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [43, 48, 572], ⟨areaIndex (4, 5, 9), true, ((mkRat (6323) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [576, 15, 11, 14, 481], ⟨areaIndex (0, 4, 5), true, ((mkRat (73827) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [29, 6, 34, 3, 565], ⟨areaIndex (2, 3, 4), true, ((mkRat (174809) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [31, 582, 43, 6, 569], ⟨areaIndex (0, 4, 6), true, ((mkRat (14369) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [558, 584, 31, 9, 56], ⟨areaIndex (4, 6, 7), true, ((mkRat (14641) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [559, 43, 31, 580, 569], ⟨areaIndex (4, 6, 8), true, ((mkRat (24349) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [34, 556, 42, 11, 565], ⟨areaIndex (4, 8, 9), true, ((mkRat (198831) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [580, 20, 587, 13, 581, 555, 59], ⟨areaIndex (5, 8, 9), true, ((mkRat (89537) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 564, 583, 2, 6, 22, 55], ⟨areaIndex (1, 3, 5), true, ((mkRat (21169) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [557, 5, 6, 22, 1, 566, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (60213) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [9, 42, 20, 559, 11, 40, 58], ⟨areaIndex (4, 7, 9), true, ((mkRat (34587) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [590, 5, 582], ⟨areaIndex (0, 2, 4), true, ((mkRat (9027) 25000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [585, 25, 27], ⟨areaIndex (1, 4, 7), true, ((mkRat (37891) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 41, 591], ⟨areaIndex (3, 4, 7), true, ((mkRat (71787) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 42, 587], ⟨areaIndex (3, 4, 8), true, ((mkRat (384831) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [42, 562, 588], ⟨areaIndex (3, 5, 8), true, ((mkRat (378821) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [43, 586, 50], ⟨areaIndex (4, 5, 8), true, ((mkRat (70849) 250000))⟩⟩,
    ⟨.relation (.contact 0), [592], ⟨areaIndex (0, 1, 3), true, ((mkRat (9027) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [56, 31, 584, 570, 9, 594], ⟨areaIndex (4, 6, 7), true, ((mkRat (11713) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [481, 588, 15, 14, 56, 595, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (127593) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [64, 599, 27, 25, 589, 577, 578], ⟨areaIndex (3, 5, 6), true, ((mkRat (169937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [600, 43, 601, 31, 595, 597], ⟨areaIndex (4, 6, 8), true, ((mkRat (97411) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 592 (0, 2, 4) true, [((mkRat (-9027) 25000), []), (1, [1])]⟩,
    ⟨.endpoint 598 (0, 1, 3) false, [((mkRat (-9027) 25000), []), (1, [0])]⟩,
    ⟨.endpoint 594 (3, 4, 7) false, [((mkRat (-271787) 200000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 595 (3, 4, 8) false, [((mkRat (-1384831) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 593 (1, 4, 7) false, [((mkRat (-37891) 125000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 22 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 602 (4, 6, 8) true, [((mkRat (-97411) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 591 (4, 7, 9) false, [((mkRat (-34587) 200000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 43 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 13 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 14 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 27 (1, 6, 7) false, [((mkRat (-93) 1000), []), (1, [0, 6]), (-1, [0, 8]), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 596 (3, 5, 8) false, [((mkRat (-378821) 1000000), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 579 (3, 6, 8) false, [((mkRat (-19813) 62500), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 8 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 9 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 40 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 49 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 41 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 34 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 11 (0, 4, 9) false, [((mkRat (-347) 500), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩],
    [⟨0, 1, true, ((mkRat (9027) 25000))⟩,
    ⟨1, 0, true, ((mkRat (9027) 25000))⟩,
    ⟨2, 9, true, ((mkRat (244369) 500000))⟩,
    ⟨3, 10, true, ((mkRat (517289) 1000000))⟩,
    ⟨4, 0, false, ((mkRat (418517) 500000))⟩,
    ⟨5, 1, true, ((mkRat (189399) 500000))⟩,
    ⟨5, 5, false, ((mkRat (589309) 1000000))⟩,
    ⟨6, 7, false, ((mkRat (179351) 200000))⟩,
    ⟨7, 13, false, ((mkRat (727463) 1000000))⟩,
    ⟨8, 6, true, ((mkRat (109223) 500000))⟩,
    ⟨9, 5, true, ((mkRat (183343) 1000000))⟩,
    ⟨10, 4, true, ((mkRat (187841) 1000000))⟩,
    ⟨11, 7, true, ((mkRat (240983) 500000))⟩,
    ⟨12, 4, false, ((mkRat (570599) 1000000))⟩,
    ⟨13, 6, false, ((mkRat (11999) 20000))⟩,
    ⟨14, 0, true, ((mkRat (189399) 500000))⟩,
    ⟨14, 1, false, ((mkRat (418517) 500000))⟩,
    ⟨15, 2, true, ((mkRat (55553) 500000))⟩,
    ⟨16, 11, true, ((mkRat (751473) 1000000))⟩,
    ⟨17, 8, true, ((mkRat (184863) 250000))⟩,
    ⟨18, 3, true, ((mkRat (55553) 500000))⟩,
    ⟨19, 10, false, ((mkRat (439693) 500000))⟩,
    ⟨2, 9, true, ((mkRat (102981) 200000))⟩,
    ⟨3, 10, true, ((mkRat (272019) 500000))⟩,
    ⟨20, 9, false, ((mkRat (878951) 1000000))⟩,
    ⟨4, 0, false, ((mkRat (819413) 1000000))⟩,
    ⟨5, 0, true, ((mkRat (379647) 1000000))⟩,
    ⟨5, 1, true, ((mkRat (77639) 200000))⟩,
    ⟨5, 4, false, ((mkRat (536253) 1000000))⟩,
    ⟨5, 5, false, ((mkRat (26221) 50000))⟩,
    ⟨6, 7, false, ((mkRat (891631) 1000000))⟩,
    ⟨21, 12, false, ((mkRat (439441) 500000))⟩,
    ⟨22, 13, true, ((mkRat (21053) 62500))⟩,
    ⟨7, 13, false, ((mkRat (722103) 1000000))⟩,
    ⟨8, 6, true, ((mkRat (235167) 1000000))⟩,
    ⟨9, 5, true, ((mkRat (4743) 25000))⟩,
    ⟨10, 4, true, ((mkRat (98107) 500000))⟩,
    ⟨11, 7, true, ((mkRat (100891) 200000))⟩,
    ⟨23, 12, true, ((mkRat (29257) 40000))⟩,
    ⟨13, 6, false, ((mkRat (117999) 200000))⟩,
    ⟨14, 0, true, ((mkRat (77639) 200000))⟩,
    ⟨14, 1, false, ((mkRat (819413) 1000000))⟩,
    ⟨24, 2, false, ((mkRat (1561) 4000))⟩,
    ⟨24, 3, false, ((mkRat (1561) 4000))⟩,
    ⟨25, 10, false, ((mkRat (439441) 500000))⟩,
    ⟨26, 9, false, ((mkRat (878871) 1000000))⟩,
    ⟨15, 2, true, ((mkRat (22699) 200000))⟩,
    ⟨16, 11, true, ((mkRat (151149) 200000))⟩,
    ⟨17, 8, true, ((mkRat (751209) 1000000))⟩,
    ⟨18, 3, true, ((mkRat (22699) 200000))⟩,
    ⟨19, 10, false, ((mkRat (219623) 250000))⟩,
    ⟨2, 9, true, ((mkRat (259191) 500000))⟩,
    ⟨3, 10, true, ((mkRat (273797) 500000))⟩,
    ⟨20, 9, false, ((mkRat (878431) 1000000))⟩,
    ⟨4, 0, false, ((mkRat (811109) 1000000))⟩,
    ⟨5, 0, true, ((mkRat (398683) 1000000))⟩,
    ⟨5, 1, true, ((mkRat (81157) 200000))⟩,
    ⟨5, 4, false, ((mkRat (513093) 1000000))⟩,
    ⟨5, 5, false, ((mkRat (125847) 250000))⟩,
    ⟨6, 7, false, ((mkRat (878071) 1000000))⟩,
    ⟨21, 12, false, ((mkRat (439211) 500000))⟩,
    ⟨22, 13, true, ((mkRat (339979) 1000000))⟩,
    ⟨7, 13, false, ((mkRat (720187) 1000000))⟩,
    ⟨8, 6, true, ((mkRat (240717) 1000000))⟩,
    ⟨9, 5, true, ((mkRat (194713) 1000000))⟩,
    ⟨10, 4, true, ((mkRat (199623) 1000000))⟩,
    ⟨11, 7, true, ((mkRat (32531) 62500))⟩,
    ⟨23, 12, true, ((mkRat (146517) 200000))⟩,
    ⟨13, 6, false, ((mkRat (293311) 500000))⟩,
    ⟨14, 0, true, ((mkRat (81157) 200000))⟩,
    ⟨14, 1, false, ((mkRat (811109) 1000000))⟩,
    ⟨24, 2, false, ((mkRat (194303) 500000))⟩,
    ⟨24, 3, false, ((mkRat (194303) 500000))⟩,
    ⟨25, 10, false, ((mkRat (439211) 500000))⟩,
    ⟨26, 9, false, ((mkRat (43921) 50000))⟩],
    [((mkRat (81157) 200000), (mkRat (811109) 1000000)), ((mkRat (81157) 200000), (mkRat (811109) 1000000)), ((mkRat (22699) 200000), (mkRat (194303) 500000)), ((mkRat (22699) 200000), (mkRat (194303) 500000)), ((mkRat (199623) 1000000), (mkRat (513093) 1000000)), ((mkRat (194713) 1000000), (mkRat (125847) 250000)), ((mkRat (240717) 1000000), (mkRat (293311) 500000)), ((mkRat (32531) 62500), (mkRat (878071) 1000000)), ((mkRat (751209) 1000000), 1), ((mkRat (259191) 500000), (mkRat (43921) 50000)), ((mkRat (273797) 500000), (mkRat (439211) 500000)), ((mkRat (151149) 200000), 1), ((mkRat (146517) 200000), (mkRat (439211) 500000)), ((mkRat (339979) 1000000), (mkRat (720187) 1000000))]⟩⟩

def bittt_node_rpmpmmpmpmmmpmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-73132792767) 250000000000)),
    .box (0, 3, 9) true ((mkRat (345264933) 250000000000)),
    .box (0, 4, 5) false ((mkRat (-500425359) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-226358005339) 500000000000)),
    .box (0, 6, 9) false ((mkRat (20584988077) 500000000000)),
    .box (0, 8, 9) false ((mkRat (78980654089) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-42413700719) 200000000000)),
    .box (1, 5, 6) true ((mkRat (18759455013) 250000000000)),
    .box (1, 5, 7) true ((mkRat (75126049069) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (7938278693) 500000000000)),
    .box (1, 8, 9) false ((mkRat (4950546761) 250000000000)),
    .box (2, 4, 9) false ((mkRat (-65118147437) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (843842189) 31250000000)),
    .box (2, 5, 8) false ((mkRat (79695944183) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (3412404549) 250000000000)),
    .box (2, 6, 7) false ((mkRat (-5235243191) 250000000000)),
    .box (2, 6, 9) false ((mkRat (-7371218569) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-8600339607) 100000000000)),
    .box (3, 5, 8) false ((mkRat (-126834483581) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (69614360909) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (20101687339) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-12011782107) 100000000000)),
    .box (4, 5, 9) true ((mkRat (-21852225761) 500000000000)),
    .box (5, 8, 9) false ((mkRat (34414427601) 500000000000)),
    .box (6, 8, 9) false ((mkRat (442932667) 7812500000)),
    .support ⟨(0, 1, 6), [], 7, ((0, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 4, ((0, 4, 6), false)⟩ 8 4 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 6), [], 2, ((2, 5, 6), false)⟩ 0 2 true,
    .support ⟨(1, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(6, 7, 9), [], 1, ((1, 6, 9), false)⟩ 4 1 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (81157) 200000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (81157) 200000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (212246344191) 250000000000))),
    (.cost (0, 3, 7) true [9], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [5], ((mkRat (279) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [5], ((mkRat (279) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (16870595039) 100000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (35051951771) 100000000000))),
    (.floor (1, 2, 8) true, ((mkRat (36421394989) 100000000000))),
    (.floor (1, 2, 9) true, ((mkRat (42413700719) 200000000000))),
    (.cost (1, 3, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 6, 7) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (47368595597) 200000000000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 6) true, ((mkRat (123795162001) 1000000000000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (657897809881) 1000000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (811109) 1000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (811109) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (39484755399) 40000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (158632306909) 200000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (93785081897) 100000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (94116623491) 100000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (31705948849) 40000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (167967216679) 200000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (179034281773) 250000000000))),
    (.cap (0, 8, 9) false .box, ((mkRat (346125769737) 500000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (116287160697) 200000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (661232809503) 1000000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (135622322027) 200000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (24489135069) 40000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (615985769049) 1000000000000)))], #[⟨.relation (.fan (0, 3, 4) 6), [61, 39, 10], ⟨areaIndex (0, 3, 6), false, ((mkRat (801119) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [63, 48, 23], ⟨areaIndex (0, 3, 9), false, ((mkRat (565851) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [8, 16, 9, 15, 67], ⟨areaIndex (0, 3, 5), true, ((mkRat (126357) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [12, 17, 13, 16, 68], ⟨areaIndex (0, 4, 5), true, ((mkRat (32679) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [41, 9, 48, 7, 71], ⟨areaIndex (0, 3, 9), true, ((mkRat (211613) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [41, 1, 31, 7, 66], ⟨areaIndex (1, 3, 4), true, ((mkRat (292337) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [33, 13, 41, 4, 61], ⟨areaIndex (2, 4, 9), true, ((mkRat (25593) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [39, 77, 49, 7, 70], ⟨areaIndex (0, 4, 6), true, ((mkRat (137791) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 3, 7⟩), [35, 18, 43, 6, 74], ⟨areaIndex (2, 6, 7), true, ((mkRat (70139) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [41, 23, 48, 13, 75], ⟨areaIndex (4, 8, 9), true, ((mkRat (39979) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [24, 77, 34, 1, 25, 7, 60], ⟨areaIndex (1, 3, 5), true, ((mkRat (67597) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 9), [25, 13, 37, 1, 28, 77, 60], ⟨areaIndex (1, 5, 9), true, ((mkRat (31103) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 6 7), [82, 1, 32, 4, 26, 81, 64], ⟨areaIndex (1, 2, 6), true, ((mkRat (26319) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [43, 1, 32, 7, 29, 81, 64], ⟨areaIndex (1, 3, 6), true, ((mkRat (152307) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 6 8 9), [44, 22, 48, 18, 45, 21, 62], ⟨areaIndex (6, 8, 9), true, ((mkRat (4907) 50000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [50, 22, 83, 15, 51, 21, 64], ⟨areaIndex (5, 8, 9), true, ((mkRat (126077) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [38, 19, 49, 9, 39, 16, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (125071) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 5 6 7), [14, 26, 18, 25, 15, 86, 58], ⟨areaIndex (5, 6, 7), true, ((mkRat (10387) 100000))⟩⟩,
    ⟨.relation (.six 1 2 0 5 7 8), [15, 27, 21, 25, 16, 26, 58], ⟨areaIndex (5, 7, 8), true, ((mkRat (140473) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [79, 5, 7, 25, 1, 34, 59], ⟨areaIndex (2, 4, 5), true, ((mkRat (35381) 250000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [11, 48, 22, 40, 13, 46, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (20663) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [39, 61, 81], ⟨areaIndex (0, 3, 6), false, ((mkRat (94541) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [90, 76, 14], ⟨areaIndex (0, 3, 6), true, ((mkRat (86107) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [47, 78, 22], ⟨areaIndex (0, 3, 7), true, ((mkRat (397613) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [48, 63, 78], ⟨areaIndex (0, 8, 9), false, ((mkRat (316619) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [52, 81, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (323791) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [15, 14, 91], ⟨areaIndex (0, 6, 7), true, ((mkRat (28987) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [15, 16, 92], ⟨areaIndex (0, 7, 8), true, ((mkRat (326473) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [16, 17, 89], ⟨areaIndex (0, 8, 9), true, ((mkRat (312077) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [39, 87, 30], ⟨areaIndex (1, 3, 4), true, ((mkRat (338307) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 47, 94], ⟨areaIndex (3, 4, 7), true, ((mkRat (43913) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 48, 83], ⟨areaIndex (3, 4, 8), true, ((mkRat (86479) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [48, 45, 88], ⟨areaIndex (3, 6, 8), true, ((mkRat (14207) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [58, 25, 5, 2, 7, 103, 33], ⟨areaIndex (3, 4, 5), true, ((mkRat (337717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [58, 25, 5, 2, 96, 87, 35], ⟨areaIndex (3, 5, 6), true, ((mkRat (79507) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [58, 25, 5, 2, 13, 31, 80], ⟨areaIndex (4, 5, 9), true, ((mkRat (284401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 6, 7, true⟩, [59, 84, 76, 2, 100, 32, 43], ⟨areaIndex (5, 6, 7), true, ((mkRat (7357) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [60, 93, 77, 5, 78, 36, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (22739) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [61, 107, 77, 76, 101, 46, 54], ⟨areaIndex (5, 7, 8), true, ((mkRat (43219) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [61, 39, 81, 96, 11, 104], ⟨areaIndex (4, 6, 7), true, ((mkRat (57211) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [95, 108, 14, 76, 1, 103, 30], ⟨areaIndex (1, 4, 5), true, ((mkRat (123163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [63, 48, 102, 78, 63], ⟨areaIndex (0, 3, 9), false, ((mkRat (266387) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [66, 109, 17, 77, 3, 33, 36], ⟨areaIndex (2, 3, 5), true, ((mkRat (1702) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [66, 53, 20, 81, 101, 54, 57], ⟨areaIndex (6, 7, 8), true, ((mkRat (118853) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [67, 112, 16, 15, 63, 46], ⟨areaIndex (3, 5, 8), false, ((mkRat (682189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 7, false⟩, [67, 112, 16, 15, 64, 54], ⟨areaIndex (4, 5, 7), false, ((mkRat (684643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [98, 89, 17, 16, 99, 13], ⟨areaIndex (0, 4, 5), true, ((mkRat (149477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [98, 89, 17, 16, 61, 105, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (632713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [69, 113, 32, 30, 0, 7, 97], ⟨areaIndex (0, 3, 6), true, ((mkRat (471417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [69, 113, 32, 30, 84, 107, 42], ⟨areaIndex (3, 5, 6), true, ((mkRat (47647) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 5, 9, false⟩, [69, 113, 32, 30, 85, 109, 56], ⟨areaIndex (5, 6, 9), true, ((mkRat (32449) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [121, 49, 123, 39, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (5559) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [121, 49, 123, 39, 7, 120], ⟨areaIndex (0, 4, 6), true, ((mkRat (3669) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [121, 49, 123, 39, 71, 118], ⟨areaIndex (3, 6, 8), false, ((mkRat (580689) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [71, 83, 48, 41, 61, 65], ⟨areaIndex (0, 4, 9), false, ((mkRat (82507) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [72, 56, 47, 111, 106, 55, 117], ⟨areaIndex (6, 8, 9), true, ((mkRat (31709) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [127, 129, 48, 45, 63, 19], ⟨areaIndex (0, 8, 9), false, ((mkRat (124511) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [119, 110, 113, 49, 71, 118, 46], ⟨areaIndex (3, 6, 8), false, ((mkRat (288007) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [73, 55, 52, 49, 94, 56, 57], ⟨areaIndex (6, 7, 9), true, ((mkRat (25979) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [52, 126, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (8319) 25000))⟩⟩,
    ⟨.relation (.fan (0, 6, 7) 5), [15, 14, 110], ⟨areaIndex (0, 6, 7), true, ((mkRat (16657) 50000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [17, 14, 124], ⟨areaIndex (0, 6, 9), true, ((mkRat (78949) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [15, 16, 112], ⟨areaIndex (0, 7, 8), true, ((mkRat (89719) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [39, 123, 49], ⟨areaIndex (3, 4, 5), true, ((mkRat (94147) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [47, 111, 56], ⟨areaIndex (3, 5, 7), true, ((mkRat (59939) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [47, 45, 132], ⟨areaIndex (3, 6, 7), true, ((mkRat (72479) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [48, 45, 129], ⟨areaIndex (3, 6, 8), true, ((mkRat (78209) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [49, 53, 124], ⟨areaIndex (4, 5, 9), true, ((mkRat (78949) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 15, 97, 120, 64], ⟨areaIndex (0, 3, 5), true, ((mkRat (919) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [133, 17, 13, 16, 130], ⟨areaIndex (0, 4, 5), true, ((mkRat (153381) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [39, 143, 49, 7, 121], ⟨areaIndex (0, 4, 6), true, ((mkRat (147333) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [41, 102, 48, 13, 115], ⟨areaIndex (4, 8, 9), true, ((mkRat (87809) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [24, 143, 116, 1, 25, 7, 60], ⟨areaIndex (1, 3, 5), true, ((mkRat (70867) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [50, 22, 145, 15, 141, 136, 64], ⟨areaIndex (5, 8, 9), true, ((mkRat (82669) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [41, 2, 13, 146, 78, 114, 61], ⟨areaIndex (1, 5, 9), true, ((mkRat (134811) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [7, 32, 104, 125, 97, 30, 64], ⟨areaIndex (1, 3, 6), true, ((mkRat (35011) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [103, 5, 7, 25, 1, 116, 59], ⟨areaIndex (2, 4, 5), true, ((mkRat (148621) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [15, 105, 136, 137, 16, 104, 61], ⟨areaIndex (5, 7, 8), true, ((mkRat (202599) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [11, 48, 22, 105, 13, 46, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (8597) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [52, 144, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (333333) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [15, 16, 151], ⟨areaIndex (0, 7, 8), true, ((mkRat (388599) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [16, 17, 147], ⟨areaIndex (0, 8, 9), true, ((mkRat (175669) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [39, 149, 30], ⟨areaIndex (1, 3, 4), true, ((mkRat (72211) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 47, 152], ⟨areaIndex (3, 4, 7), true, ((mkRat (17897) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 48, 145], ⟨areaIndex (3, 4, 8), true, ((mkRat (180809) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 6, 7, true⟩, [59, 146, 142, 2, 134, 32, 139], ⟨areaIndex (5, 6, 7), true, ((mkRat (7877) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [60, 150, 143, 5, 78, 36, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (114733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [61, 39, 144, 122, 11, 157], ⟨areaIndex (4, 6, 7), true, ((mkRat (14851) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 6, true⟩, [62, 47, 22, 78, 125, 149, 32], ⟨areaIndex (1, 6, 9), true, ((mkRat (108011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [63, 48, 155, 78, 63], ⟨areaIndex (0, 3, 9), false, ((mkRat (493513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [128, 141, 17, 143, 3, 33, 36], ⟨areaIndex (2, 3, 5), true, ((mkRat (109213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [128, 141, 17, 143, 154, 54, 57], ⟨areaIndex (5, 7, 8), true, ((mkRat (10307) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [128, 53, 135, 144, 154, 54, 57], ⟨areaIndex (6, 7, 8), true, ((mkRat (126319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [130, 147, 17, 16, 153, 13], ⟨areaIndex (0, 4, 5), true, ((mkRat (153467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [130, 147, 17, 16, 61, 158, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (312143) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [69, 161, 32, 30, 0, 7, 97], ⟨areaIndex (0, 3, 6), true, ((mkRat (471479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [69, 161, 32, 30, 146, 137, 138], ⟨areaIndex (3, 5, 6), true, ((mkRat (51141) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 5, 9, false⟩, [69, 161, 32, 30, 148, 141, 56], ⟨areaIndex (5, 6, 9), true, ((mkRat (137179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [168, 49, 170, 39, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (27919) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [168, 49, 170, 39, 7, 167], ⟨areaIndex (0, 4, 6), true, ((mkRat (29867) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [168, 49, 170, 39, 158, 50], ⟨areaIndex (4, 6, 8), true, ((mkRat (11929) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [72, 56, 47, 160, 140, 55, 166], ⟨areaIndex (6, 8, 9), true, ((mkRat (66319) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [131, 175, 48, 45, 63, 19], ⟨areaIndex (0, 8, 9), false, ((mkRat (154999) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [119, 159, 161, 49, 71, 118, 46], ⟨areaIndex (3, 6, 8), false, ((mkRat (35997) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [73, 55, 174, 49, 152, 56, 57], ⟨areaIndex (6, 7, 9), true, ((mkRat (52459) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [174, 173, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (337767) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 7) 5), [15, 14, 159], ⟨areaIndex (0, 6, 7), true, ((mkRat (17177) 50000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [17, 14, 171], ⟨areaIndex (0, 6, 9), true, ((mkRat (323179) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [15, 16, 165], ⟨areaIndex (0, 7, 8), true, ((mkRat (19607) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [39, 170, 49], ⟨areaIndex (3, 4, 5), true, ((mkRat (97641) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [47, 160, 56], ⟨areaIndex (3, 5, 7), true, ((mkRat (300733) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [47, 45, 178], ⟨areaIndex (3, 6, 7), true, ((mkRat (145459) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [48, 45, 175], ⟨areaIndex (3, 6, 8), true, ((mkRat (159319) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [49, 174, 55], ⟨areaIndex (4, 5, 8), true, ((mkRat (35179) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [49, 53, 171], ⟨areaIndex (4, 5, 9), true, ((mkRat (323179) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 15, 97, 167, 64], ⟨areaIndex (0, 3, 5), true, ((mkRat (74363) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [179, 17, 13, 16, 176], ⟨areaIndex (0, 4, 5), true, ((mkRat (77383) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [39, 190, 49, 7, 168], ⟨areaIndex (0, 4, 6), true, ((mkRat (149529) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [158, 49, 39, 187, 168], ⟨areaIndex (4, 6, 8), true, ((mkRat (19159) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [41, 155, 48, 13, 163], ⟨areaIndex (4, 8, 9), true, ((mkRat (49247) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [24, 190, 164, 1, 25, 7, 60], ⟨areaIndex (1, 3, 5), true, ((mkRat (28411) 200000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [187, 22, 193, 15, 188, 182, 64], ⟨areaIndex (5, 8, 9), true, ((mkRat (181927) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [7, 32, 157, 172, 97, 30, 64], ⟨areaIndex (1, 3, 6), true, ((mkRat (17627) 100000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [156, 5, 7, 25, 1, 164, 59], ⟨areaIndex (2, 4, 5), true, ((mkRat (75631) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [11, 48, 22, 158, 13, 46, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (173497) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [3, 53, 33, 181, 4, 45, 61], ⟨areaIndex (2, 6, 9), true, ((mkRat (124533) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [192, 191, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (84581) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [16, 17, 195], ⟨areaIndex (0, 8, 9), true, ((mkRat (367927) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [39, 196, 30], ⟨areaIndex (1, 3, 4), true, ((mkRat (36227) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 47, 198], ⟨areaIndex (3, 4, 7), true, ((mkRat (359497) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 48, 193], ⟨areaIndex (3, 4, 8), true, ((mkRat (95747) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [49, 192, 55], ⟨areaIndex (4, 5, 8), true, ((mkRat (56359) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 6, 9, true⟩, [58, 25, 5, 2, 181, 162, 199], ⟨areaIndex (5, 6, 9), true, ((mkRat (70381) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 6, 7, true⟩, [59, 194, 189, 2, 180, 32, 185], ⟨areaIndex (5, 6, 7), true, ((mkRat (159571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [60, 197, 190, 5, 78, 36, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (115119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [61, 39, 191, 169, 11, 203], ⟨areaIndex (4, 6, 7), true, ((mkRat (749) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 6, true⟩, [62, 47, 22, 78, 172, 196, 32], ⟨areaIndex (1, 6, 9), true, ((mkRat (54113) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [63, 48, 201, 78, 63], ⟨areaIndex (0, 3, 9), false, ((mkRat (119231) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [63, 48, 201, 78, 19, 186], ⟨areaIndex (6, 8, 9), true, ((mkRat (67113) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [176, 195, 17, 16, 200, 13], ⟨areaIndex (0, 4, 5), true, ((mkRat (154849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [176, 195, 17, 16, 61, 204, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (619583) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [69, 209, 32, 30, 0, 7, 97], ⟨areaIndex (0, 3, 6), true, ((mkRat (471493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [69, 209, 32, 30, 194, 183, 184], ⟨areaIndex (3, 5, 6), true, ((mkRat (12949) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [214, 49, 216, 39, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (139949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [214, 49, 216, 39, 7, 213], ⟨areaIndex (0, 4, 6), true, ((mkRat (37669) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [214, 49, 216, 39, 204, 205], ⟨areaIndex (4, 6, 8), true, ((mkRat (12473) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [177, 212, 48, 45, 63, 19], ⟨areaIndex (0, 8, 9), false, ((mkRat (309981) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [119, 207, 209, 49, 71, 118, 46], ⟨areaIndex (3, 6, 8), false, ((mkRat (28797) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [73, 55, 219, 49, 198, 56, 57], ⟨areaIndex (6, 7, 9), true, ((mkRat (105153) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [219, 218, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (17173) 50000))⟩⟩,
    ⟨.relation (.fan (0, 6, 7) 5), [15, 14, 207], ⟨areaIndex (0, 6, 7), true, ((mkRat (345571) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [17, 14, 206], ⟨areaIndex (0, 6, 9), true, ((mkRat (163381) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [39, 216, 49], ⟨areaIndex (3, 4, 5), true, ((mkRat (12287) 31250))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [47, 208, 56], ⟨areaIndex (3, 5, 7), true, ((mkRat (301119) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [47, 45, 222], ⟨areaIndex (3, 6, 7), true, ((mkRat (291153) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [49, 219, 55], ⟨areaIndex (4, 5, 8), true, ((mkRat (35723) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 15, 97, 213, 64], ⟨areaIndex (0, 3, 5), true, ((mkRat (14931) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [223, 17, 13, 16, 220], ⟨areaIndex (0, 4, 5), true, ((mkRat (38907) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [39, 231, 49, 7, 214], ⟨areaIndex (0, 4, 6), true, ((mkRat (150793) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [204, 49, 39, 229, 214], ⟨areaIndex (4, 6, 8), true, ((mkRat (100383) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [41, 201, 48, 13, 211], ⟨areaIndex (4, 8, 9), true, ((mkRat (8283) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [48, 225, 45, 201, 211], ⟨areaIndex (6, 8, 9), true, ((mkRat (16933) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [24, 231, 164, 1, 25, 7, 60], ⟨areaIndex (1, 3, 5), true, ((mkRat (71117) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [7, 32, 203, 217, 97, 30, 64], ⟨areaIndex (1, 3, 6), true, ((mkRat (176637) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [202, 5, 7, 25, 1, 164, 59], ⟨areaIndex (2, 4, 5), true, ((mkRat (75701) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [16, 41, 201, 226, 17, 204, 61], ⟨areaIndex (5, 8, 9), true, ((mkRat (38279) 200000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [11, 48, 22, 204, 13, 46, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (2744) 15625))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [3, 53, 33, 225, 4, 45, 61], ⟨areaIndex (2, 6, 9), true, ((mkRat (125393) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [233, 232, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (21511) 62500))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [16, 17, 239], ⟨areaIndex (0, 8, 9), true, ((mkRat (75479) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [39, 237, 30], ⟨areaIndex (1, 3, 4), true, ((mkRat (362637) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 47, 240], ⟨areaIndex (3, 4, 7), true, ((mkRat (22601) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 48, 234], ⟨areaIndex (3, 4, 8), true, ((mkRat (15723) 40000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [48, 45, 235], ⟨areaIndex (3, 6, 8), true, ((mkRat (40183) 125000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [49, 233, 55], ⟨areaIndex (4, 5, 8), true, ((mkRat (286383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 6, 9, true⟩, [58, 25, 5, 2, 225, 210, 241], ⟨areaIndex (5, 6, 9), true, ((mkRat (17693) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 6, 7, true⟩, [59, 236, 230, 2, 224, 32, 228], ⟨areaIndex (5, 6, 7), true, ((mkRat (160009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [60, 238, 231, 5, 78, 36, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (5757) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [61, 39, 232, 215, 11, 245], ⟨areaIndex (4, 6, 7), true, ((mkRat (7539) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [63, 48, 243, 78, 63], ⟨areaIndex (0, 3, 9), false, ((mkRat (7304) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [63, 48, 243, 78, 19, 247], ⟨areaIndex (6, 8, 9), true, ((mkRat (6929) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [220, 239, 17, 16, 242, 13], ⟨areaIndex (0, 4, 5), true, ((mkRat (31147) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [220, 239, 17, 16, 61, 246, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (12361) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [69, 252, 32, 30, 0, 7, 97], ⟨areaIndex (0, 3, 6), true, ((mkRat (29469) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [69, 252, 32, 30, 236, 226, 227], ⟨areaIndex (3, 5, 6), true, ((mkRat (103893) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [256, 49, 258, 39, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (28013) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [256, 49, 258, 39, 7, 255], ⟨areaIndex (0, 4, 6), true, ((mkRat (151183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [256, 49, 258, 39, 246, 248], ⟨areaIndex (4, 6, 8), true, ((mkRat (639) 6250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [221, 254, 48, 45, 63, 19], ⟨areaIndex (0, 8, 9), false, ((mkRat (123991) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [119, 250, 252, 49, 71, 118, 46], ⟨areaIndex (3, 6, 8), false, ((mkRat (575937) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [261, 260, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (346423) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [17, 14, 249], ⟨areaIndex (0, 6, 9), true, ((mkRat (40943) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [39, 258, 49], ⟨areaIndex (3, 4, 5), true, ((mkRat (196893) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [47, 251, 56], ⟨areaIndex (3, 5, 7), true, ((mkRat (15057) 50000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [49, 261, 55], ⟨areaIndex (4, 5, 8), true, ((mkRat (3603) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [264, 17, 13, 16, 262], ⟨areaIndex (0, 4, 5), true, ((mkRat (78037) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [39, 269, 49, 7, 256], ⟨areaIndex (0, 4, 6), true, ((mkRat (75617) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [246, 49, 39, 268, 256], ⟨areaIndex (4, 6, 8), true, ((mkRat (102519) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [41, 243, 48, 13, 253], ⟨areaIndex (4, 8, 9), true, ((mkRat (213153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [48, 265, 45, 243, 253], ⟨areaIndex (6, 8, 9), true, ((mkRat (140247) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [24, 269, 164, 1, 25, 7, 60], ⟨areaIndex (1, 3, 5), true, ((mkRat (142327) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [7, 32, 245, 259, 97, 30, 64], ⟨areaIndex (1, 3, 6), true, ((mkRat (44249) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [244, 5, 7, 25, 1, 164, 59], ⟨areaIndex (2, 4, 5), true, ((mkRat (37861) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [16, 41, 243, 266, 17, 246, 61], ⟨areaIndex (5, 8, 9), true, ((mkRat (196347) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [11, 48, 22, 246, 13, 46, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (22077) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [271, 270, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (346753) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [16, 17, 277], ⟨areaIndex (0, 8, 9), true, ((mkRat (382347) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [39, 275, 30], ⟨areaIndex (1, 3, 4), true, ((mkRat (90749) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 47, 278], ⟨areaIndex (3, 4, 7), true, ((mkRat (45327) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 48, 272], ⟨areaIndex (3, 4, 8), true, ((mkRat (399153) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [48, 45, 273], ⟨areaIndex (3, 6, 8), true, ((mkRat (326247) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [49, 271, 55], ⟨areaIndex (4, 5, 8), true, ((mkRat (288519) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [60, 276, 269, 5, 78, 36, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (57573) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [61, 39, 270, 257, 11, 282], ⟨areaIndex (4, 6, 7), true, ((mkRat (120939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [63, 48, 280, 78, 63], ⟨areaIndex (0, 3, 9), false, ((mkRat (57813) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [63, 48, 280, 78, 19, 284], ⟨areaIndex (6, 8, 9), true, ((mkRat (142227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [262, 277, 17, 16, 279, 13], ⟨areaIndex (0, 4, 5), true, ((mkRat (39031) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [262, 277, 17, 16, 61, 283, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (308567) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [69, 287, 32, 30, 0, 7, 97], ⟨areaIndex (0, 3, 6), true, ((mkRat (471509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [69, 287, 32, 30, 274, 266, 267], ⟨areaIndex (3, 5, 6), true, ((mkRat (207949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [291, 49, 293, 39, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (28027) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [291, 49, 293, 39, 7, 290], ⟨areaIndex (0, 4, 6), true, ((mkRat (75733) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [291, 49, 293, 39, 283, 285], ⟨areaIndex (4, 6, 8), true, ((mkRat (103629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [263, 289, 48, 45, 63, 19], ⟨areaIndex (0, 8, 9), false, ((mkRat (619953) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [296, 295, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (69619) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [39, 293, 49], ⟨areaIndex (3, 4, 5), true, ((mkRat (393949) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [47, 286, 56], ⟨areaIndex (3, 5, 7), true, ((mkRat (150573) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [48, 45, 289], ⟨areaIndex (3, 6, 8), true, ((mkRat (328227) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [49, 296, 55], ⟨areaIndex (4, 5, 8), true, ((mkRat (289629) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [298, 17, 13, 16, 297], ⟨areaIndex (0, 4, 5), true, ((mkRat (78163) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [39, 303, 49, 7, 291], ⟨areaIndex (0, 4, 6), true, ((mkRat (151497) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [283, 49, 39, 302, 291], ⟨areaIndex (4, 6, 8), true, ((mkRat (103797) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [48, 19, 301, 280, 63], ⟨areaIndex (6, 8, 9), true, ((mkRat (28607) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [41, 280, 48, 13, 288], ⟨areaIndex (4, 8, 9), true, ((mkRat (216431) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [24, 303, 164, 1, 25, 7, 60], ⟨areaIndex (1, 3, 5), true, ((mkRat (142379) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [7, 32, 282, 294, 97, 30, 64], ⟨areaIndex (1, 3, 6), true, ((mkRat (44293) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [281, 5, 7, 25, 1, 164, 59], ⟨areaIndex (2, 4, 5), true, ((mkRat (30297) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [16, 41, 280, 299, 17, 283, 61], ⟨areaIndex (5, 8, 9), true, ((mkRat (99479) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [11, 48, 22, 283, 13, 46, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (177219) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [305, 304, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (174147) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [16, 17, 311], ⟨areaIndex (0, 8, 9), true, ((mkRat (192479) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [39, 309, 30], ⟨areaIndex (1, 3, 4), true, ((mkRat (90793) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 47, 312], ⟨areaIndex (3, 4, 7), true, ((mkRat (363219) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 48, 307], ⟨areaIndex (3, 4, 8), true, ((mkRat (402431) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [48, 45, 306], ⟨areaIndex (3, 6, 8), true, ((mkRat (65807) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [49, 305, 55], ⟨areaIndex (4, 5, 8), true, ((mkRat (289797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [60, 310, 303, 5, 78, 36, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (7197) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [61, 39, 304, 292, 11, 316], ⟨areaIndex (4, 6, 7), true, ((mkRat (15141) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [63, 48, 314, 78, 63], ⟨areaIndex (0, 3, 9), false, ((mkRat (459893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [63, 48, 314, 78, 19, 318], ⟨areaIndex (6, 8, 9), true, ((mkRat (3607) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [297, 311, 17, 16, 313, 13], ⟨areaIndex (0, 4, 5), true, ((mkRat (31271) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [297, 311, 17, 16, 61, 317, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (616641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [69, 321, 32, 30, 0, 7, 97], ⟨areaIndex (0, 3, 6), true, ((mkRat (471511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [69, 321, 32, 30, 308, 299, 300], ⟨areaIndex (3, 5, 6), true, ((mkRat (208011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [325, 49, 327, 39, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (140173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [325, 49, 327, 39, 7, 324], ⟨areaIndex (0, 4, 6), true, ((mkRat (75811) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [325, 49, 327, 39, 317, 319], ⟨areaIndex (4, 6, 8), true, ((mkRat (104399) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [330, 329, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (349021) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [39, 327, 49], ⟨areaIndex (3, 4, 5), true, ((mkRat (394011) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [47, 320, 56], ⟨areaIndex (3, 5, 7), true, ((mkRat (9411) 31250))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [48, 45, 323], ⟨areaIndex (3, 6, 8), true, ((mkRat (8257) 25000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [49, 330, 55], ⟨areaIndex (4, 5, 8), true, ((mkRat (290399) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [331, 17, 13, 16, 297], ⟨areaIndex (0, 4, 5), true, ((mkRat (31293) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [39, 336, 49, 7, 325], ⟨areaIndex (0, 4, 6), true, ((mkRat (151639) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [317, 49, 39, 335, 325], ⟨areaIndex (4, 6, 8), true, ((mkRat (10449) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [48, 19, 334, 314, 63], ⟨areaIndex (6, 8, 9), true, ((mkRat (144791) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [41, 314, 48, 13, 322], ⟨areaIndex (4, 8, 9), true, ((mkRat (218187) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [24, 336, 164, 1, 25, 7, 60], ⟨areaIndex (1, 3, 5), true, ((mkRat (17801) 125000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [7, 32, 316, 328, 97, 30, 64], ⟨areaIndex (1, 3, 6), true, ((mkRat (177277) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [315, 5, 7, 25, 1, 164, 59], ⟨areaIndex (2, 4, 5), true, ((mkRat (30301) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [16, 41, 314, 332, 17, 317, 61], ⟨areaIndex (5, 8, 9), true, ((mkRat (200333) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [11, 48, 22, 317, 13, 46, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (22193) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [338, 337, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (349129) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [16, 17, 344], ⟨areaIndex (0, 8, 9), true, ((mkRat (386333) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [39, 342, 30], ⟨areaIndex (1, 3, 4), true, ((mkRat (363277) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 47, 345], ⟨areaIndex (3, 4, 7), true, ((mkRat (45443) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 48, 340], ⟨areaIndex (3, 4, 8), true, ((mkRat (404187) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [48, 45, 339], ⟨areaIndex (3, 6, 8), true, ((mkRat (330791) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [49, 338, 55], ⟨areaIndex (4, 5, 8), true, ((mkRat (29049) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [60, 343, 336, 5, 78, 36, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (23031) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [61, 39, 337, 326, 11, 349], ⟨areaIndex (4, 6, 7), true, ((mkRat (121231) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [63, 48, 347, 78, 63], ⟨areaIndex (0, 3, 9), false, ((mkRat (229259) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [63, 48, 347, 78, 19, 351], ⟨areaIndex (6, 8, 9), true, ((mkRat (72743) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [297, 344, 17, 16, 346, 13], ⟨areaIndex (0, 4, 5), true, ((mkRat (156481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [297, 344, 17, 16, 61, 350, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (308189) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [69, 354, 32, 30, 0, 7, 97], ⟨areaIndex (0, 3, 6), true, ((mkRat (471513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [69, 354, 32, 30, 341, 332, 333], ⟨areaIndex (3, 5, 6), true, ((mkRat (104021) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [358, 49, 360, 39, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (140193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [358, 49, 360, 39, 7, 357], ⟨areaIndex (0, 4, 6), true, ((mkRat (75853) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [358, 49, 360, 39, 350, 352], ⟨areaIndex (4, 6, 8), true, ((mkRat (104813) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [363, 362, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (349519) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [39, 360, 49], ⟨areaIndex (3, 4, 5), true, ((mkRat (197021) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [47, 353, 56], ⟨areaIndex (3, 5, 7), true, ((mkRat (60231) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [48, 45, 356], ⟨areaIndex (3, 6, 8), true, ((mkRat (165743) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [49, 363, 55], ⟨areaIndex (4, 5, 8), true, ((mkRat (290813) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [364, 17, 13, 16, 297], ⟨areaIndex (0, 4, 5), true, ((mkRat (156539) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [39, 369, 49, 7, 358], ⟨areaIndex (0, 4, 6), true, ((mkRat (75857) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [350, 49, 39, 368, 358], ⟨areaIndex (4, 6, 8), true, ((mkRat (52431) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [48, 19, 367, 347, 63], ⟨areaIndex (6, 8, 9), true, ((mkRat (36443) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [41, 347, 48, 13, 355], ⟨areaIndex (4, 8, 9), true, ((mkRat (219121) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [24, 369, 164, 1, 25, 7, 60], ⟨areaIndex (1, 3, 5), true, ((mkRat (17803) 125000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [7, 32, 349, 361, 97, 30, 64], ⟨areaIndex (1, 3, 6), true, ((mkRat (177333) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [348, 5, 7, 25, 1, 164, 59], ⟨areaIndex (2, 4, 5), true, ((mkRat (151517) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [16, 41, 347, 365, 17, 350, 61], ⟨areaIndex (5, 8, 9), true, ((mkRat (201059) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [11, 48, 22, 350, 13, 46, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (88859) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [371, 370, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (43697) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [16, 17, 377], ⟨areaIndex (0, 8, 9), true, ((mkRat (387059) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [39, 375, 30], ⟨areaIndex (1, 3, 4), true, ((mkRat (363333) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 47, 378], ⟨areaIndex (3, 4, 7), true, ((mkRat (181859) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 48, 373], ⟨areaIndex (3, 4, 8), true, ((mkRat (405121) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [48, 45, 372], ⟨areaIndex (3, 6, 8), true, ((mkRat (82943) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [49, 371, 55], ⟨areaIndex (4, 5, 8), true, ((mkRat (145431) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [60, 376, 369, 5, 78, 36, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (115157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [61, 39, 370, 359, 11, 382], ⟨areaIndex (4, 6, 7), true, ((mkRat (24257) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [63, 48, 380, 78, 63], ⟨areaIndex (0, 3, 9), false, ((mkRat (7153) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [63, 48, 380, 78, 19, 384], ⟨areaIndex (6, 8, 9), true, ((mkRat (146147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [297, 377, 17, 16, 379, 13], ⟨areaIndex (0, 4, 5), true, ((mkRat (39137) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [297, 377, 17, 16, 61, 383, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (616237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [69, 387, 32, 30, 0, 7, 97], ⟨areaIndex (0, 3, 6), true, ((mkRat (235757) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [69, 387, 32, 30, 374, 365, 366], ⟨areaIndex (3, 5, 6), true, ((mkRat (104029) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [391, 49, 393, 39, 7, 390], ⟨areaIndex (0, 4, 6), true, ((mkRat (151751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [391, 49, 393, 39, 383, 385], ⟨areaIndex (4, 6, 8), true, ((mkRat (52517) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [395, 394, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (69957) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [39, 393, 49], ⟨areaIndex (3, 4, 5), true, ((mkRat (197029) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [47, 386, 56], ⟨areaIndex (3, 5, 7), true, ((mkRat (301157) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [48, 45, 389], ⟨areaIndex (3, 6, 8), true, ((mkRat (332147) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [49, 395, 55], ⟨areaIndex (4, 5, 8), true, ((mkRat (145517) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [396, 17, 13, 16, 297], ⟨areaIndex (0, 4, 5), true, ((mkRat (156579) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [39, 401, 49, 7, 391], ⟨areaIndex (0, 4, 6), true, ((mkRat (30351) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [383, 49, 39, 400, 391], ⟨areaIndex (4, 6, 8), true, ((mkRat (5253) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [48, 19, 399, 380, 63], ⟨areaIndex (6, 8, 9), true, ((mkRat (73151) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [41, 380, 48, 13, 388], ⟨areaIndex (4, 8, 9), true, ((mkRat (6863) 31250))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [24, 401, 164, 1, 25, 7, 60], ⟨areaIndex (1, 3, 5), true, ((mkRat (4451) 31250))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [381, 5, 7, 25, 1, 164, 59], ⟨areaIndex (2, 4, 5), true, ((mkRat (151523) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [16, 41, 380, 397, 17, 383, 61], ⟨areaIndex (5, 8, 9), true, ((mkRat (201443) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [11, 48, 22, 383, 13, 46, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (177811) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [403, 402, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (69963) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [16, 17, 408], ⟨areaIndex (0, 8, 9), true, ((mkRat (387443) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 47, 409], ⟨areaIndex (3, 4, 7), true, ((mkRat (363811) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 48, 405], ⟨areaIndex (3, 4, 8), true, ((mkRat (25351) 62500))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [48, 45, 404], ⟨areaIndex (3, 6, 8), true, ((mkRat (166151) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [49, 403, 55], ⟨areaIndex (4, 5, 8), true, ((mkRat (14553) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [60, 407, 401, 5, 78, 36, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (57579) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [61, 39, 402, 392, 11, 412], ⟨areaIndex (4, 6, 7), true, ((mkRat (60657) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [63, 48, 411, 78, 63], ⟨areaIndex (0, 3, 9), false, ((mkRat (7147) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [63, 48, 411, 78, 19, 414], ⟨areaIndex (6, 8, 9), true, ((mkRat (73251) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [297, 408, 17, 16, 410, 13], ⟨areaIndex (0, 4, 5), true, ((mkRat (19573) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [297, 408, 17, 16, 61, 413, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (616163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [69, 417, 32, 30, 406, 397, 398], ⟨areaIndex (3, 5, 6), true, ((mkRat (208067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [421, 49, 422, 39, 7, 420], ⟨areaIndex (0, 4, 6), true, ((mkRat (75887) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [421, 49, 422, 39, 413, 415], ⟨areaIndex (4, 6, 8), true, ((mkRat (1643) 15625))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [424, 423, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (174963) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [39, 422, 49], ⟨areaIndex (3, 4, 5), true, ((mkRat (394067) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [47, 416, 56], ⟨areaIndex (3, 5, 7), true, ((mkRat (150579) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [48, 45, 419], ⟨areaIndex (3, 6, 8), true, ((mkRat (166251) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [49, 424, 55], ⟨areaIndex (4, 5, 8), true, ((mkRat (18197) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [425, 17, 13, 16, 297], ⟨areaIndex (0, 4, 5), true, ((mkRat (783) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [39, 430, 49, 7, 421], ⟨areaIndex (0, 4, 6), true, ((mkRat (151777) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [412, 431, 39, 11, 61], ⟨areaIndex (4, 6, 7), true, ((mkRat (60661) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [413, 49, 39, 429, 421], ⟨areaIndex (4, 6, 8), true, ((mkRat (52583) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [48, 19, 428, 411, 63], ⟨areaIndex (6, 8, 9), true, ((mkRat (18323) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [41, 411, 48, 13, 418], ⟨areaIndex (4, 8, 9), true, ((mkRat (109939) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [24, 430, 164, 1, 25, 7, 60], ⟨areaIndex (1, 3, 5), true, ((mkRat (35609) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [16, 41, 411, 426, 17, 413, 61], ⟨areaIndex (5, 8, 9), true, ((mkRat (201647) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [11, 48, 22, 413, 13, 46, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (8893) 50000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [432, 30, 32], ⟨areaIndex (1, 4, 7), true, ((mkRat (153661) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 47, 438], ⟨areaIndex (3, 4, 7), true, ((mkRat (18193) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 48, 435], ⟨areaIndex (3, 4, 8), true, ((mkRat (202939) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [48, 45, 434], ⟨areaIndex (3, 6, 8), true, ((mkRat (41573) 125000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [49, 433, 55], ⟨areaIndex (4, 5, 8), true, ((mkRat (145583) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [61, 39, 431, 392, 11, 440], ⟨areaIndex (4, 6, 7), true, ((mkRat (12133) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [297, 437, 17, 16, 61, 441, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (154031) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [69, 444, 32, 30, 436, 426, 427], ⟨areaIndex (3, 5, 6), true, ((mkRat (208071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [445, 49, 446, 39, 441, 443], ⟨areaIndex (4, 6, 8), true, ((mkRat (52607) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 9 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 11 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 46 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 440 (3, 4, 7) false, [((mkRat (-68193) 50000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 441 (3, 4, 8) false, [((mkRat (-702939) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 54 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 439 (1, 4, 7) false, [((mkRat (-153661) 500000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 25 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 447 (4, 6, 8) true, [((mkRat (-52607) 500000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 47 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 435 (4, 8, 9) false, [((mkRat (-109939) 500000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 41 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 49 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 15 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 16 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 32 (1, 6, 7) false, [((mkRat (-93) 1000), []), (1, [0, 6]), (-1, [0, 8]), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 13 (0, 4, 9) false, [((mkRat (-347) 500), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 442 (3, 6, 8) false, [((mkRat (-41573) 125000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.endpoint 48 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩],
    [⟨0, 2, true, ((mkRat (114657) 1000000))⟩,
    ⟨1, 11, true, ((mkRat (151357) 200000))⟩,
    ⟨2, 8, true, ((mkRat (752833) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (114657) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (175647) 200000))⟩,
    ⟨5, 9, true, ((mkRat (262819) 500000))⟩,
    ⟨6, 10, true, ((mkRat (286549) 500000))⟩,
    ⟨7, 9, false, ((mkRat (175641) 200000))⟩,
    ⟨8, 0, false, ((mkRat (15977) 20000))⟩,
    ⟨9, 0, true, ((mkRat (205183) 500000))⟩,
    ⟨9, 1, true, ((mkRat (417899) 1000000))⟩,
    ⟨9, 4, false, ((mkRat (496991) 1000000))⟩,
    ⟨9, 5, false, ((mkRat (487587) 1000000))⟩,
    ⟨10, 7, false, ((mkRat (86221) 100000))⟩,
    ⟨11, 12, false, ((mkRat (878201) 1000000))⟩,
    ⟨12, 13, false, ((mkRat (712043) 1000000))⟩,
    ⟨13, 13, true, ((mkRat (683) 2000))⟩,
    ⟨14, 6, true, ((mkRat (122341) 500000))⟩,
    ⟨15, 5, true, ((mkRat (197929) 1000000))⟩,
    ⟨16, 4, true, ((mkRat (6451) 31250))⟩,
    ⟨17, 7, true, ((mkRat (53157) 100000))⟩,
    ⟨18, 12, true, ((mkRat (146631) 200000))⟩,
    ⟨19, 6, false, ((mkRat (113401) 200000))⟩,
    ⟨20, 0, true, ((mkRat (417899) 1000000))⟩,
    ⟨20, 1, false, ((mkRat (15977) 20000))⟩,
    ⟨21, 2, false, ((mkRat (96951) 250000))⟩,
    ⟨21, 3, false, ((mkRat (96951) 250000))⟩,
    ⟨22, 10, false, ((mkRat (878201) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (116417) 1000000))⟩,
    ⟨1, 11, true, ((mkRat (380359) 500000))⟩,
    ⟨2, 8, true, ((mkRat (188567) 250000))⟩,
    ⟨3, 3, true, ((mkRat (116417) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (877919) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (528217) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (575771) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (877873) 1000000))⟩,
    ⟨8, 0, false, ((mkRat (796859) 1000000))⟩,
    ⟨9, 0, true, ((mkRat (211941) 500000))⟩,
    ⟨9, 1, true, ((mkRat (53741) 125000))⟩,
    ⟨9, 4, false, ((mkRat (483719) 1000000))⟩,
    ⟨9, 5, false, ((mkRat (18981) 40000))⟩,
    ⟨10, 7, false, ((mkRat (430917) 500000))⟩,
    ⟨11, 12, false, ((mkRat (438933) 500000))⟩,
    ⟨12, 13, false, ((mkRat (355629) 500000))⟩,
    ⟨13, 13, true, ((mkRat (85951) 250000))⟩,
    ⟨14, 6, true, ((mkRat (3873) 15625))⟩,
    ⟨15, 5, true, ((mkRat (5051) 25000))⟩,
    ⟨16, 4, true, ((mkRat (13083) 62500))⟩,
    ⟨17, 7, true, ((mkRat (542743) 1000000))⟩,
    ⟨18, 12, true, ((mkRat (91753) 125000))⟩,
    ⟨19, 6, false, ((mkRat (564693) 1000000))⟩,
    ⟨20, 0, true, ((mkRat (53741) 125000))⟩,
    ⟨20, 1, false, ((mkRat (796859) 1000000))⟩,
    ⟨21, 2, false, ((mkRat (48323) 125000))⟩,
    ⟨21, 3, false, ((mkRat (48323) 125000))⟩,
    ⟨22, 10, false, ((mkRat (438933) 500000))⟩,
    ⟨0, 2, true, ((mkRat (29177) 250000))⟩,
    ⟨1, 11, true, ((mkRat (761197) 1000000))⟩,
    ⟨2, 8, true, ((mkRat (755493) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (29177) 250000))⟩,
    ⟨4, 10, false, ((mkRat (877819) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (132161) 250000))⟩,
    ⟨6, 10, true, ((mkRat (288107) 500000))⟩,
    ⟨7, 9, false, ((mkRat (877811) 1000000))⟩,
    ⟨8, 0, false, ((mkRat (159211) 200000))⟩,
    ⟨9, 0, true, ((mkRat (432313) 1000000))⟩,
    ⟨9, 1, true, ((mkRat (437087) 1000000))⟩,
    ⟨9, 4, false, ((mkRat (477789) 1000000))⟩,
    ⟨9, 5, false, ((mkRat (47023) 100000))⟩,
    ⟨10, 7, false, ((mkRat (861763) 1000000))⟩,
    ⟨11, 12, false, ((mkRat (877809) 1000000))⟩,
    ⟨12, 13, false, ((mkRat (71111) 100000))⟩,
    ⟨13, 13, true, ((mkRat (172093) 500000))⟩,
    ⟨23, 12, false, ((mkRat (438841) 500000))⟩,
    ⟨14, 6, true, ((mkRat (2493) 10000))⟩,
    ⟨15, 5, true, ((mkRat (203659) 1000000))⟩,
    ⟨16, 4, true, ((mkRat (210351) 1000000))⟩,
    ⟨17, 7, true, ((mkRat (34333) 62500))⟩,
    ⟨18, 12, true, ((mkRat (734169) 1000000))⟩,
    ⟨19, 6, false, ((mkRat (563631) 1000000))⟩,
    ⟨20, 0, true, ((mkRat (437087) 1000000))⟩,
    ⟨20, 1, false, ((mkRat (159211) 200000))⟩,
    ⟨21, 2, false, ((mkRat (193191) 500000))⟩,
    ⟨21, 3, false, ((mkRat (193191) 500000))⟩,
    ⟨22, 10, false, ((mkRat (877809) 1000000))⟩],
    [((mkRat (437087) 1000000), (mkRat (159211) 200000)), ((mkRat (437087) 1000000), (mkRat (159211) 200000)), ((mkRat (29177) 250000), (mkRat (193191) 500000)), ((mkRat (29177) 250000), (mkRat (193191) 500000)), ((mkRat (210351) 1000000), (mkRat (477789) 1000000)), ((mkRat (203659) 1000000), (mkRat (47023) 100000)), ((mkRat (2493) 10000), (mkRat (563631) 1000000)), ((mkRat (34333) 62500), (mkRat (861763) 1000000)), ((mkRat (755493) 1000000), 1), ((mkRat (132161) 250000), (mkRat (877811) 1000000)), ((mkRat (288107) 500000), (mkRat (877809) 1000000)), ((mkRat (761197) 1000000), 1), ((mkRat (734169) 1000000), (mkRat (438841) 500000)), ((mkRat (172093) 500000), (mkRat (71111) 100000))]⟩⟩

def bittt_node_rpmpmmpmpmmmpmEnd : WeightedLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-165775563479) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-1266368369) 250000000000)),
    .box (0, 4, 5) false ((mkRat (-1433129607) 50000000000)),
    .box (0, 4, 6) false ((mkRat (41834855733) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-22970444799) 50000000000)),
    .box (0, 6, 7) false ((mkRat (79748033037) 1000000000000)),
    .box (0, 6, 9) false ((mkRat (-1247974011) 500000000000)),
    .box (0, 8, 9) false ((mkRat (65371517697) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-449452653) 2000000000)),
    .box (1, 5, 6) true ((mkRat (36655274103) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (13883893493) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-39083638923) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (14695218083) 200000000000)),
    .box (1, 8, 9) false ((mkRat (2588341017) 1000000000000)),
    .box (2, 4, 9) false ((mkRat (-39558855589) 500000000000)),
    .box (2, 5, 7) false ((mkRat (-3639698029) 125000000000)),
    .box (2, 5, 8) false ((mkRat (12367534307) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-15779911909) 500000000000)),
    .box (2, 6, 7) false ((mkRat (-3989225999) 62500000000)),
    .box (2, 6, 8) false ((mkRat (3132352709) 62500000000)),
    .box (2, 6, 9) false ((mkRat (-13333010923) 500000000000)),
    .box (3, 4, 5) true ((mkRat (-37250411047) 250000000000)),
    .box (3, 5, 8) false ((mkRat (-160198907437) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (13902356723) 250000000000)),
    .box (3, 6, 8) false ((mkRat (37902165731) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-76229348289) 500000000000)),
    .box (4, 5, 9) true ((mkRat (-22577584759) 250000000000)),
    .box (5, 8, 9) false ((mkRat (3002447829) 50000000000)),
    .box (6, 8, 9) false ((mkRat (29687186167) 1000000000000)),
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 6), [], 2, ((2, 5, 6), false)⟩ 0 2 true,
    .support ⟨(1, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(6, 7, 9), [], 1, ((1, 6, 9), false)⟩ 4 1 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩], ⟨[(.floor (0, 1, 3) false, ((mkRat (437087) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (1089657891) 10000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (437087) 1000000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (212677237519) 250000000000))),
    (.cost (0, 3, 7) true [9], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [5], ((mkRat (279) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [5], ((mkRat (279) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (36409539031) 200000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (7404690867) 20000000000))),
    (.floor (1, 2, 8) true, ((mkRat (98379979047) 250000000000))),
    (.floor (1, 2, 9) true, ((mkRat (449452653) 2000000000))),
    (.cost (1, 3, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 6, 7) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (62939279121) 250000000000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 6) true, ((mkRat (8697402447) 62500000000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (25348142521) 40000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (159211) 200000))),
    (.cap (0, 2, 4) true .box, ((mkRat (159211) 200000))),
    (.cap (0, 3, 4) true .box, ((mkRat (61648702671) 62500000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (197409730739) 250000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (116593902061) 125000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (58643938503) 62500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (197242805131) 250000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (104689092539) 125000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (86923490773) 125000000000))),
    (.cap (0, 8, 9) false .box, ((mkRat (169839302049) 250000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (761103) 1000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (138056891411) 250000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (322970302099) 500000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (168068606123) 250000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (601004222847) 1000000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (606095931441) 1000000000000)))], #[⟨.relation (.fan (0, 3, 8) 9), [62, 48, 22], ⟨areaIndex (0, 3, 9), false, ((mkRat (35047) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [8, 15, 9, 14, 66], ⟨areaIndex (0, 3, 5), true, ((mkRat (130127) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [11, 16, 12, 15, 67], ⟨areaIndex (0, 4, 5), true, ((mkRat (133197) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [41, 9, 48, 7, 71], ⟨areaIndex (0, 3, 9), true, ((mkRat (213689) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [41, 1, 30, 7, 65], ⟨areaIndex (1, 3, 4), true, ((mkRat (293723) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [32, 12, 41, 5, 60], ⟨areaIndex (2, 4, 9), true, ((mkRat (109171) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [39, 76, 49, 7, 70], ⟨areaIndex (0, 4, 6), true, ((mkRat (70829) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 3, 6⟩), [35, 31, 43, 25, 68], ⟨areaIndex (2, 6, 7), true, ((mkRat (147081) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [41, 21, 47, 12, 74], ⟨areaIndex (4, 7, 9), true, ((mkRat (65261) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [41, 22, 48, 12, 74], ⟨areaIndex (4, 8, 9), true, ((mkRat (16137) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [23, 76, 33, 1, 24, 7, 59], ⟨areaIndex (1, 3, 5), true, ((mkRat (14071) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 9), [24, 12, 37, 1, 27, 76, 59], ⟨areaIndex (1, 5, 9), true, ((mkRat (129543) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 6 7), [81, 1, 31, 5, 25, 80, 63], ⟨areaIndex (1, 2, 6), true, ((mkRat (22759) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [43, 1, 31, 7, 28, 80, 63], ⟨areaIndex (1, 3, 6), true, ((mkRat (38523) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 6 8 9), [44, 21, 48, 17, 45, 20, 61], ⟨areaIndex (6, 8, 9), true, ((mkRat (98577) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [38, 18, 49, 9, 39, 15, 64], ⟨areaIndex (3, 5, 6), true, ((mkRat (62827) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 5 6 7), [13, 25, 17, 24, 14, 86, 57], ⟨areaIndex (5, 6, 7), true, ((mkRat (111979) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 5 7 8), [14, 26, 20, 24, 15, 25, 57], ⟨areaIndex (5, 7, 8), true, ((mkRat (15303) 100000))⟩⟩,
    ⟨.relation (.six 1 2 0 5 8 9), [15, 27, 22, 24, 16, 26, 57], ⟨areaIndex (5, 8, 9), true, ((mkRat (32919) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 9), [82, 3, 21, 29, 12, 31, 63], ⟨areaIndex (1, 6, 9), true, ((mkRat (93161) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [78, 6, 7, 24, 1, 33, 58], ⟨areaIndex (2, 4, 5), true, ((mkRat (36141) 250000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [10, 48, 21, 40, 12, 46, 62], ⟨areaIndex (4, 7, 9), true, ((mkRat (2597) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [39, 60, 80], ⟨areaIndex (0, 3, 6), false, ((mkRat (375861) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [89, 75, 13], ⟨areaIndex (0, 3, 6), true, ((mkRat (348781) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [47, 77, 21], ⟨areaIndex (0, 3, 7), true, ((mkRat (399689) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [48, 62, 77], ⟨areaIndex (0, 8, 9), false, ((mkRat (626063) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [51, 80, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (163829) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [14, 13, 90], ⟨areaIndex (0, 6, 7), true, ((mkRat (297979) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [14, 15, 91], ⟨areaIndex (0, 7, 8), true, ((mkRat (33903) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [15, 16, 92], ⟨areaIndex (0, 8, 9), true, ((mkRat (79419) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [39, 87, 29], ⟨areaIndex (1, 3, 4), true, ((mkRat (85023) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 9)), [52, 29, 93], ⟨areaIndex (1, 4, 9), true, ((mkRat (279161) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 47, 95], ⟨areaIndex (3, 4, 7), true, ((mkRat (22013) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 48, 83], ⟨areaIndex (3, 4, 8), true, ((mkRat (34737) 100000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [48, 45, 88], ⟨areaIndex (3, 6, 8), true, ((mkRat (284577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [57, 24, 6, 2, 7, 104, 32], ⟨areaIndex (3, 4, 5), true, ((mkRat (17631) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [57, 24, 6, 2, 97, 87, 34], ⟨areaIndex (3, 5, 6), true, ((mkRat (172113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [57, 24, 6, 2, 12, 105, 79], ⟨areaIndex (4, 5, 9), true, ((mkRat (297073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 6, 7, true⟩, [58, 84, 75, 2, 101, 31, 43], ⟨areaIndex (5, 6, 7), true, ((mkRat (150961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [59, 94, 76, 6, 77, 36, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (114917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [60, 109, 76, 75, 102, 46, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (180953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [60, 39, 80, 97, 10, 106], ⟨areaIndex (4, 6, 7), true, ((mkRat (23203) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [96, 110, 13, 75, 1, 104, 29], ⟨areaIndex (1, 4, 5), true, ((mkRat (123569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [62, 48, 103, 77, 62], ⟨areaIndex (0, 3, 9), false, ((mkRat (130519) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [65, 111, 16, 76, 4, 32, 36], ⟨areaIndex (2, 3, 5), true, ((mkRat (27657) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [65, 52, 19, 80, 102, 53, 56], ⟨areaIndex (6, 7, 8), true, ((mkRat (120319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [66, 114, 15, 14, 62, 46], ⟨areaIndex (3, 5, 8), false, ((mkRat (26833) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 7, false⟩, [66, 114, 15, 14, 63, 53], ⟨areaIndex (4, 5, 7), false, ((mkRat (168723) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [99, 92, 16, 15, 100, 12], ⟨areaIndex (0, 4, 5), true, ((mkRat (37941) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [99, 92, 16, 15, 60, 107, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (156979) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [69, 115, 31, 29, 0, 7, 98], ⟨areaIndex (0, 3, 6), true, ((mkRat (483501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [69, 115, 31, 29, 84, 109, 42], ⟨areaIndex (3, 5, 6), true, ((mkRat (99843) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 5, 9, false⟩, [69, 115, 31, 29, 85, 111, 55], ⟨areaIndex (5, 6, 9), true, ((mkRat (33761) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [123, 49, 125, 39, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (71981) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [123, 49, 125, 39, 7, 122], ⟨areaIndex (0, 4, 6), true, ((mkRat (5939) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [123, 49, 125, 39, 71, 120], ⟨areaIndex (3, 6, 8), false, ((mkRat (57249) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [71, 83, 48, 41, 60, 64], ⟨areaIndex (0, 4, 9), false, ((mkRat (822619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [72, 55, 47, 113, 108, 54, 119], ⟨areaIndex (6, 8, 9), true, ((mkRat (31967) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [129, 131, 48, 45, 62, 18], ⟨areaIndex (0, 8, 9), false, ((mkRat (153649) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [121, 112, 115, 49, 71, 120, 46], ⟨areaIndex (3, 6, 8), false, ((mkRat (566571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [73, 54, 51, 49, 95, 55, 56], ⟨areaIndex (6, 7, 9), true, ((mkRat (104233) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [51, 128, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (13379) 40000))⟩⟩,
    ⟨.relation (.fan (0, 6, 7) 5), [14, 13, 112], ⟨areaIndex (0, 6, 7), true, ((mkRat (336961) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [16, 13, 126], ⟨areaIndex (0, 6, 9), true, ((mkRat (80261) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [14, 15, 114], ⟨areaIndex (0, 7, 8), true, ((mkRat (366953) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [39, 125, 49], ⟨areaIndex (3, 4, 5), true, ((mkRat (192843) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [47, 113, 55], ⟨areaIndex (3, 5, 7), true, ((mkRat (300917) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [47, 45, 134], ⟨areaIndex (3, 6, 7), true, ((mkRat (290233) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [48, 45, 131], ⟨areaIndex (3, 6, 8), true, ((mkRat (78467) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [49, 52, 126], ⟨areaIndex (4, 5, 9), true, ((mkRat (80261) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 14, 98, 122, 63], ⟨areaIndex (0, 3, 5), true, ((mkRat (29793) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [135, 16, 12, 15, 132], ⟨areaIndex (0, 4, 5), true, ((mkRat (155627) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [39, 145, 49, 7, 123], ⟨areaIndex (0, 4, 6), true, ((mkRat (149047) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [41, 103, 48, 12, 117], ⟨areaIndex (4, 8, 9), true, ((mkRat (90107) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [23, 145, 118, 1, 24, 7, 59], ⟨areaIndex (1, 3, 5), true, ((mkRat (147899) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [50, 21, 147, 14, 143, 138, 63], ⟨areaIndex (5, 8, 9), true, ((mkRat (171069) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [41, 2, 12, 148, 77, 116, 60], ⟨areaIndex (1, 5, 9), true, ((mkRat (139597) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [7, 31, 106, 127, 98, 29, 63], ⟨areaIndex (1, 3, 6), true, ((mkRat (177971) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [104, 6, 7, 24, 1, 118, 58], ⟨areaIndex (2, 4, 5), true, ((mkRat (3801) 25000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [14, 107, 138, 139, 15, 106, 60], ⟨areaIndex (5, 7, 8), true, ((mkRat (104721) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [10, 48, 21, 107, 12, 46, 62], ⟨areaIndex (4, 7, 9), true, ((mkRat (6921) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [51, 146, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (335047) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [14, 15, 153], ⟨areaIndex (0, 7, 8), true, ((mkRat (197721) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [15, 16, 149], ⟨areaIndex (0, 8, 9), true, ((mkRat (357069) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [39, 151, 29], ⟨areaIndex (1, 3, 4), true, ((mkRat (363971) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 47, 154], ⟨areaIndex (3, 4, 7), true, ((mkRat (14361) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 48, 147], ⟨areaIndex (3, 4, 8), true, ((mkRat (183107) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 6, 7, true⟩, [58, 148, 144, 2, 136, 31, 141], ⟨areaIndex (5, 6, 7), true, ((mkRat (161367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [59, 152, 145, 6, 77, 36, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (2321) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [60, 39, 146, 124, 10, 159], ⟨areaIndex (4, 6, 7), true, ((mkRat (119683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 6, true⟩, [61, 47, 21, 77, 127, 151, 31], ⟨areaIndex (1, 6, 9), true, ((mkRat (109009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [62, 48, 157, 77, 62], ⟨areaIndex (0, 3, 9), false, ((mkRat (482683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [130, 143, 16, 145, 4, 32, 36], ⟨areaIndex (2, 3, 5), true, ((mkRat (27737) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [130, 52, 137, 146, 156, 53, 56], ⟨areaIndex (6, 7, 8), true, ((mkRat (15899) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [132, 149, 16, 15, 155, 12], ⟨areaIndex (0, 4, 5), true, ((mkRat (77857) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [132, 149, 16, 15, 60, 160, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (77297) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [69, 163, 31, 29, 0, 7, 98], ⟨areaIndex (0, 3, 6), true, ((mkRat (483749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [69, 163, 31, 29, 148, 139, 140], ⟨areaIndex (3, 5, 6), true, ((mkRat (106857) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 5, 9, false⟩, [69, 163, 31, 29, 150, 143, 55], ⟨areaIndex (5, 6, 9), true, ((mkRat (141503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [169, 49, 171, 39, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (36187) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [169, 49, 171, 39, 7, 168], ⟨areaIndex (0, 4, 6), true, ((mkRat (151359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [169, 49, 171, 39, 160, 50], ⟨areaIndex (4, 6, 8), true, ((mkRat (24259) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [72, 55, 47, 162, 142, 54, 167], ⟨areaIndex (6, 8, 9), true, ((mkRat (133779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [133, 176, 48, 45, 62, 18], ⟨areaIndex (0, 8, 9), false, ((mkRat (611273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [121, 161, 163, 49, 71, 120, 46], ⟨areaIndex (3, 6, 8), false, ((mkRat (566563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [73, 54, 175, 49, 154, 55, 56], ⟨areaIndex (6, 7, 9), true, ((mkRat (105279) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [175, 174, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (68279) 200000))⟩⟩,
    ⟨.relation (.fan (0, 6, 7) 5), [14, 13, 161], ⟨areaIndex (0, 6, 7), true, ((mkRat (347367) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [16, 13, 172], ⟨areaIndex (0, 6, 9), true, ((mkRat (327503) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [39, 171, 49], ⟨areaIndex (3, 4, 5), true, ((mkRat (199857) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [47, 162, 55], ⟨areaIndex (3, 5, 7), true, ((mkRat (6041) 20000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [47, 45, 179], ⟨areaIndex (3, 6, 7), true, ((mkRat (291279) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [48, 45, 176], ⟨areaIndex (3, 6, 8), true, ((mkRat (319779) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [49, 175, 54], ⟨areaIndex (4, 5, 8), true, ((mkRat (70759) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 14, 98, 168, 63], ⟨areaIndex (0, 3, 5), true, ((mkRat (150647) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [180, 16, 12, 15, 177], ⟨areaIndex (0, 4, 5), true, ((mkRat (78763) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [39, 189, 49, 7, 169], ⟨areaIndex (0, 4, 6), true, ((mkRat (9477) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [160, 49, 39, 187, 169], ⟨areaIndex (4, 6, 8), true, ((mkRat (97643) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [41, 157, 48, 12, 165], ⟨areaIndex (4, 8, 9), true, ((mkRat (12657) 62500))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [23, 189, 166, 1, 24, 7, 59], ⟨areaIndex (1, 3, 5), true, ((mkRat (14837) 100000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [7, 31, 159, 173, 98, 29, 63], ⟨areaIndex (1, 3, 6), true, ((mkRat (89659) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [158, 6, 7, 24, 1, 166, 58], ⟨areaIndex (2, 4, 5), true, ((mkRat (154867) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [15, 41, 157, 183, 16, 160, 60], ⟨areaIndex (5, 8, 9), true, ((mkRat (23499) 125000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [10, 48, 21, 160, 12, 46, 62], ⟨areaIndex (4, 7, 9), true, ((mkRat (174903) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [4, 52, 32, 182, 5, 45, 60], ⟨areaIndex (2, 6, 9), true, ((mkRat (2087) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [191, 190, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (13691) 40000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [15, 16, 196], ⟨areaIndex (0, 8, 9), true, ((mkRat (46749) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [39, 194, 29], ⟨areaIndex (1, 3, 4), true, ((mkRat (182659) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 47, 197], ⟨areaIndex (3, 4, 7), true, ((mkRat (360903) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 48, 192], ⟨areaIndex (3, 4, 8), true, ((mkRat (12141) 31250))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [49, 191, 54], ⟨areaIndex (4, 5, 8), true, ((mkRat (283643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 6, 9, true⟩, [57, 24, 6, 2, 182, 164, 198], ⟨areaIndex (5, 6, 9), true, ((mkRat (72339) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 6, 7, true⟩, [58, 193, 188, 2, 181, 31, 185], ⟨areaIndex (5, 6, 7), true, ((mkRat (163573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [59, 195, 189, 6, 77, 36, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (116479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [60, 39, 190, 170, 10, 202], ⟨areaIndex (4, 6, 7), true, ((mkRat (120913) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 6, true⟩, [61, 47, 21, 77, 173, 194, 31], ⟨areaIndex (1, 6, 9), true, ((mkRat (5463) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [62, 48, 200, 77, 62], ⟨areaIndex (0, 3, 9), false, ((mkRat (2911) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [62, 48, 200, 77, 18, 186], ⟨areaIndex (6, 8, 9), true, ((mkRat (137489) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [177, 196, 16, 15, 199, 12], ⟨areaIndex (0, 4, 5), true, ((mkRat (7883) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [177, 196, 16, 15, 60, 203, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (612983) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [69, 208, 31, 29, 0, 7, 98], ⟨areaIndex (0, 3, 6), true, ((mkRat (483833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [69, 208, 31, 29, 193, 183, 184], ⟨areaIndex (3, 5, 6), true, ((mkRat (216579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [213, 49, 215, 39, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (145203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [213, 49, 215, 39, 7, 212], ⟨areaIndex (0, 4, 6), true, ((mkRat (76493) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [213, 49, 215, 39, 203, 204], ⟨areaIndex (4, 6, 8), true, ((mkRat (101977) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [178, 211, 48, 45, 62, 18], ⟨areaIndex (0, 8, 9), false, ((mkRat (152817) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [121, 206, 208, 49, 71, 120, 46], ⟨areaIndex (3, 6, 8), false, ((mkRat (566561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [73, 54, 218, 49, 197, 55, 56], ⟨areaIndex (6, 7, 9), true, ((mkRat (105567) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [218, 217, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (347963) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 7) 5), [14, 13, 206], ⟨areaIndex (0, 6, 7), true, ((mkRat (349573) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [16, 13, 205], ⟨areaIndex (0, 6, 9), true, ((mkRat (165339) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [39, 215, 49], ⟨areaIndex (3, 4, 5), true, ((mkRat (402579) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [47, 207, 55], ⟨areaIndex (3, 5, 7), true, ((mkRat (302479) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [47, 45, 221], ⟨areaIndex (3, 6, 7), true, ((mkRat (291567) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [49, 218, 54], ⟨areaIndex (4, 5, 8), true, ((mkRat (287977) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 14, 98, 212, 63], ⟨areaIndex (0, 3, 5), true, ((mkRat (37869) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [222, 16, 12, 15, 219], ⟨areaIndex (0, 4, 5), true, ((mkRat (158527) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [39, 230, 49, 7, 213], ⟨areaIndex (0, 4, 6), true, ((mkRat (76559) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [203, 49, 39, 228, 213], ⟨areaIndex (4, 6, 8), true, ((mkRat (51317) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [41, 200, 48, 12, 210], ⟨areaIndex (4, 8, 9), true, ((mkRat (213249) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [48, 224, 45, 200, 210], ⟨areaIndex (6, 8, 9), true, ((mkRat (4397) 31250))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [23, 230, 166, 1, 24, 7, 59], ⟨areaIndex (1, 3, 5), true, ((mkRat (148599) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [7, 31, 202, 216, 98, 29, 63], ⟨areaIndex (1, 3, 6), true, ((mkRat (179783) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [201, 6, 7, 24, 1, 166, 58], ⟨areaIndex (2, 4, 5), true, ((mkRat (6201) 40000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [15, 41, 200, 225, 16, 203, 60], ⟨areaIndex (5, 8, 9), true, ((mkRat (198039) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [10, 48, 21, 203, 12, 46, 62], ⟨areaIndex (4, 7, 9), true, ((mkRat (177127) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [4, 52, 32, 224, 5, 45, 60], ⟨areaIndex (2, 6, 9), true, ((mkRat (67189) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [232, 231, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (21797) 62500))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [15, 16, 238], ⟨areaIndex (0, 8, 9), true, ((mkRat (384039) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [39, 236, 29], ⟨areaIndex (1, 3, 4), true, ((mkRat (365783) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 47, 239], ⟨areaIndex (3, 4, 7), true, ((mkRat (363127) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 48, 233], ⟨areaIndex (3, 4, 8), true, ((mkRat (399249) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [48, 45, 234], ⟨areaIndex (3, 6, 8), true, ((mkRat (20419) 62500))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [49, 232, 54], ⟨areaIndex (4, 5, 8), true, ((mkRat (144317) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 6, 9, true⟩, [57, 24, 6, 2, 224, 209, 240], ⟨areaIndex (5, 6, 9), true, ((mkRat (909) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 6, 7, true⟩, [58, 235, 229, 2, 223, 31, 227], ⟨areaIndex (5, 6, 7), true, ((mkRat (41023) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [59, 237, 230, 6, 77, 36, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (116503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [60, 39, 231, 214, 10, 244], ⟨areaIndex (4, 6, 7), true, ((mkRat (60901) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 6, true⟩, [61, 47, 21, 77, 216, 236, 31], ⟨areaIndex (1, 6, 9), true, ((mkRat (109369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [62, 48, 242, 77, 62], ⟨areaIndex (0, 3, 9), false, ((mkRat (455713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [62, 48, 242, 77, 18, 246], ⟨areaIndex (6, 8, 9), true, ((mkRat (28757) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [219, 238, 16, 15, 241, 12], ⟨areaIndex (0, 4, 5), true, ((mkRat (158647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [219, 238, 16, 15, 60, 245, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (611347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [69, 251, 31, 29, 0, 7, 98], ⟨areaIndex (0, 3, 6), true, ((mkRat (483893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [69, 251, 31, 29, 235, 225, 226], ⟨areaIndex (3, 5, 6), true, ((mkRat (108643) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [256, 49, 258, 39, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (145343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [256, 49, 258, 39, 7, 255], ⟨areaIndex (0, 4, 6), true, ((mkRat (76773) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [256, 49, 258, 39, 245, 247], ⟨areaIndex (4, 6, 8), true, ((mkRat (52321) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [220, 254, 48, 45, 62, 18], ⟨areaIndex (0, 8, 9), false, ((mkRat (611267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [121, 249, 251, 49, 71, 120, 46], ⟨areaIndex (3, 6, 8), false, ((mkRat (566559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [73, 54, 261, 49, 239, 55, 56], ⟨areaIndex (6, 7, 9), true, ((mkRat (26477) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [261, 260, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (87797) 250000))⟩⟩,
    ⟨.relation (.fan (0, 6, 7) 5), [14, 13, 249], ⟨areaIndex (0, 6, 7), true, ((mkRat (87523) 250000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [16, 13, 248], ⟨areaIndex (0, 6, 9), true, ((mkRat (4143) 12500))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [39, 258, 49], ⟨areaIndex (3, 4, 5), true, ((mkRat (201643) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [47, 250, 55], ⟨areaIndex (3, 5, 7), true, ((mkRat (302503) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [47, 45, 264], ⟨areaIndex (3, 6, 7), true, ((mkRat (72977) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [49, 261, 54], ⟨areaIndex (4, 5, 8), true, ((mkRat (145321) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 14, 98, 255, 63], ⟨areaIndex (0, 3, 5), true, ((mkRat (18987) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [265, 16, 12, 15, 262], ⟨areaIndex (0, 4, 5), true, ((mkRat (79509) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [39, 273, 49, 7, 256], ⟨areaIndex (0, 4, 6), true, ((mkRat (76801) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [245, 49, 39, 271, 256], ⟨areaIndex (4, 6, 8), true, ((mkRat (26237) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [41, 242, 48, 12, 253], ⟨areaIndex (4, 8, 9), true, ((mkRat (220001) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [48, 267, 45, 242, 253], ⟨areaIndex (6, 8, 9), true, ((mkRat (146011) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [23, 273, 166, 1, 24, 7, 59], ⟨areaIndex (1, 3, 5), true, ((mkRat (18589) 125000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [7, 31, 244, 259, 98, 29, 63], ⟨areaIndex (1, 3, 6), true, ((mkRat (180181) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [243, 6, 7, 24, 1, 166, 58], ⟨areaIndex (2, 4, 5), true, ((mkRat (155079) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [15, 41, 242, 268, 16, 245, 60], ⟨areaIndex (5, 8, 9), true, ((mkRat (203427) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [10, 48, 21, 245, 12, 46, 62], ⟨areaIndex (4, 7, 9), true, ((mkRat (178197) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [4, 52, 32, 267, 5, 45, 60], ⟨areaIndex (2, 6, 9), true, ((mkRat (134573) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [275, 274, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (7031) 20000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [15, 16, 281], ⟨areaIndex (0, 8, 9), true, ((mkRat (389427) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [39, 279, 29], ⟨areaIndex (1, 3, 4), true, ((mkRat (366181) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 47, 282], ⟨areaIndex (3, 4, 7), true, ((mkRat (364197) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 48, 276], ⟨areaIndex (3, 4, 8), true, ((mkRat (406001) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [48, 45, 277], ⟨areaIndex (3, 6, 8), true, ((mkRat (332011) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [49, 275, 54], ⟨areaIndex (4, 5, 8), true, ((mkRat (72737) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 6, 9, true⟩, [57, 24, 6, 2, 267, 252, 283], ⟨areaIndex (5, 6, 9), true, ((mkRat (72829) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 6, 7, true⟩, [58, 278, 272, 2, 266, 31, 270], ⟨areaIndex (5, 6, 7), true, ((mkRat (32853) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [59, 280, 273, 6, 77, 36, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (116511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [60, 39, 274, 257, 10, 287], ⟨areaIndex (4, 6, 7), true, ((mkRat (122147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 6, true⟩, [61, 47, 21, 77, 259, 279, 31], ⟨areaIndex (1, 6, 9), true, ((mkRat (13679) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [62, 48, 285, 77, 62], ⟨areaIndex (0, 3, 9), false, ((mkRat (18013) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [62, 48, 285, 77, 18, 289], ⟨areaIndex (6, 8, 9), true, ((mkRat (9243) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [262, 281, 16, 15, 284, 12], ⟨areaIndex (0, 4, 5), true, ((mkRat (159073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [262, 281, 16, 15, 60, 288, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (610319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [69, 294, 31, 29, 0, 7, 98], ⟨areaIndex (0, 3, 6), true, ((mkRat (120979) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [69, 294, 31, 29, 278, 268, 269], ⟨areaIndex (3, 5, 6), true, ((mkRat (54371) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [299, 49, 301, 39, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (145431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [299, 49, 301, 39, 7, 298], ⟨areaIndex (0, 4, 6), true, ((mkRat (153869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [299, 49, 301, 39, 288, 290], ⟨areaIndex (4, 6, 8), true, ((mkRat (531) 5000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [263, 297, 48, 45, 62, 18], ⟨areaIndex (0, 8, 9), false, ((mkRat (305633) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [121, 292, 294, 49, 71, 120, 46], ⟨areaIndex (3, 6, 8), false, ((mkRat (283279) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [48, 77, 285], ⟨areaIndex (0, 3, 8), true, ((mkRat (174029) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [304, 303, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (353069) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [16, 13, 291], ⟨areaIndex (0, 6, 9), true, ((mkRat (165829) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [39, 301, 49], ⟨areaIndex (3, 4, 5), true, ((mkRat (100871) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [47, 293, 55], ⟨areaIndex (3, 5, 7), true, ((mkRat (302511) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [49, 304, 54], ⟨areaIndex (4, 5, 8), true, ((mkRat (1461) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [308, 16, 12, 15, 305], ⟨areaIndex (0, 4, 5), true, ((mkRat (19913) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [41, 307, 48, 7, 71], ⟨areaIndex (0, 3, 9), true, ((mkRat (106991) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [39, 313, 49, 7, 299], ⟨areaIndex (0, 4, 6), true, ((mkRat (30781) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [288, 49, 39, 312, 299], ⟨areaIndex (4, 6, 8), true, ((mkRat (106391) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [41, 285, 48, 12, 296], ⟨areaIndex (4, 8, 9), true, ((mkRat (111873) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [48, 309, 45, 285, 296], ⟨areaIndex (6, 8, 9), true, ((mkRat (37229) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [23, 313, 166, 1, 24, 7, 59], ⟨areaIndex (1, 3, 5), true, ((mkRat (148777) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [7, 31, 287, 302, 98, 29, 63], ⟨areaIndex (1, 3, 6), true, ((mkRat (180381) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [286, 6, 7, 24, 1, 166, 58], ⟨areaIndex (2, 4, 5), true, ((mkRat (77563) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [15, 41, 285, 310, 16, 288, 60], ⟨areaIndex (5, 8, 9), true, ((mkRat (41269) 200000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [10, 48, 21, 288, 12, 46, 62], ⟨areaIndex (4, 7, 9), true, ((mkRat (17887) 100000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [4, 52, 32, 309, 5, 45, 60], ⟨areaIndex (2, 6, 9), true, ((mkRat (134629) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [47, 314, 21], ⟨areaIndex (0, 3, 7), true, ((mkRat (199991) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [48, 314, 285], ⟨areaIndex (0, 3, 8), true, ((mkRat (696409) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [316, 315, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (22081) 62500))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [15, 16, 322], ⟨areaIndex (0, 8, 9), true, ((mkRat (78469) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [39, 320, 29], ⟨areaIndex (1, 3, 4), true, ((mkRat (366381) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 47, 323], ⟨areaIndex (3, 4, 7), true, ((mkRat (36487) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 48, 317], ⟨areaIndex (3, 4, 8), true, ((mkRat (204873) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [48, 45, 318], ⟨areaIndex (3, 6, 8), true, ((mkRat (83729) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [49, 316, 54], ⟨areaIndex (4, 5, 8), true, ((mkRat (292391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 6, 9, true⟩, [57, 24, 6, 2, 309, 295, 324], ⟨areaIndex (5, 6, 9), true, ((mkRat (72871) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [59, 321, 313, 6, 314, 36, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (4663) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [60, 39, 315, 300, 10, 330], ⟨areaIndex (4, 6, 7), true, ((mkRat (30591) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 6, true⟩, [61, 47, 21, 314, 302, 320, 31], ⟨areaIndex (1, 6, 9), true, ((mkRat (54733) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [62, 48, 328, 314, 62], ⟨areaIndex (0, 3, 9), false, ((mkRat (447407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [62, 48, 328, 314, 18, 332], ⟨areaIndex (6, 8, 9), true, ((mkRat (37537) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [305, 322, 16, 15, 327, 12], ⟨areaIndex (0, 4, 5), true, ((mkRat (159339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [305, 322, 16, 15, 60, 331, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (152437) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [69, 336, 31, 29, 0, 7, 325], ⟨areaIndex (0, 3, 6), true, ((mkRat (48411) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [69, 336, 31, 29, 319, 310, 311], ⟨areaIndex (3, 5, 6), true, ((mkRat (108781) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [341, 49, 343, 39, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (3637) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [341, 49, 343, 39, 7, 340], ⟨areaIndex (0, 4, 6), true, ((mkRat (77027) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [341, 49, 343, 39, 331, 333], ⟨areaIndex (4, 6, 8), true, ((mkRat (107091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [71, 317, 48, 41, 7, 326], ⟨areaIndex (0, 3, 9), true, ((mkRat (107011) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [306, 339, 48, 45, 62, 18], ⟨areaIndex (0, 8, 9), false, ((mkRat (122253) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [47, 347, 21], ⟨areaIndex (0, 3, 7), true, ((mkRat (200011) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [48, 347, 328], ⟨areaIndex (0, 3, 8), true, ((mkRat (699367) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [346, 345, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (70829) 200000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [16, 13, 334], ⟨areaIndex (0, 6, 9), true, ((mkRat (165871) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [39, 343, 49], ⟨areaIndex (3, 4, 5), true, ((mkRat (201781) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [47, 335, 55], ⟨areaIndex (3, 5, 7), true, ((mkRat (12103) 40000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [49, 346, 54], ⟨areaIndex (4, 5, 8), true, ((mkRat (293091) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [351, 16, 12, 15, 348], ⟨areaIndex (0, 4, 5), true, ((mkRat (39867) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [41, 350, 48, 7, 71], ⟨areaIndex (0, 3, 9), true, ((mkRat (214431) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [39, 356, 49, 7, 341], ⟨areaIndex (0, 4, 6), true, ((mkRat (77037) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [331, 49, 39, 355, 341], ⟨areaIndex (4, 6, 8), true, ((mkRat (53599) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [41, 328, 48, 12, 338], ⟨areaIndex (4, 8, 9), true, ((mkRat (56453) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [23, 356, 166, 1, 24, 7, 59], ⟨areaIndex (1, 3, 5), true, ((mkRat (74407) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [7, 31, 330, 344, 349, 29, 63], ⟨areaIndex (1, 3, 6), true, ((mkRat (180537) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [329, 6, 7, 24, 1, 166, 58], ⟨areaIndex (2, 4, 5), true, ((mkRat (155149) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [15, 41, 328, 353, 16, 331, 60], ⟨areaIndex (5, 8, 9), true, ((mkRat (103961) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [10, 48, 21, 331, 12, 46, 62], ⟨areaIndex (4, 7, 9), true, ((mkRat (44811) 250000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [4, 52, 32, 352, 5, 45, 60], ⟨areaIndex (2, 6, 9), true, ((mkRat (2693) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [47, 357, 21], ⟨areaIndex (0, 3, 7), true, ((mkRat (400431) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [48, 357, 328], ⟨areaIndex (0, 3, 8), true, ((mkRat (10934) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [359, 358, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (11071) 31250))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [15, 16, 364], ⟨areaIndex (0, 8, 9), true, ((mkRat (196961) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [39, 362, 29], ⟨areaIndex (1, 3, 4), true, ((mkRat (366537) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 47, 365], ⟨areaIndex (3, 4, 7), true, ((mkRat (91311) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 48, 360], ⟨areaIndex (3, 4, 8), true, ((mkRat (102953) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [49, 359, 54], ⟨areaIndex (4, 5, 8), true, ((mkRat (146599) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 6, 9, true⟩, [57, 24, 6, 2, 352, 337, 366], ⟨areaIndex (5, 6, 9), true, ((mkRat (72891) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [59, 363, 356, 6, 357, 36, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (58333) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [60, 39, 358, 342, 10, 372], ⟨areaIndex (4, 6, 7), true, ((mkRat (30621) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 6, true⟩, [61, 47, 21, 357, 344, 362, 31], ⟨areaIndex (1, 6, 9), true, ((mkRat (10949) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [62, 48, 370, 357, 62], ⟨areaIndex (0, 3, 9), false, ((mkRat (44583) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [348, 364, 16, 15, 369, 12], ⟨areaIndex (0, 4, 5), true, ((mkRat (159487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [348, 364, 16, 15, 60, 373, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (609433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [69, 377, 31, 29, 0, 7, 367], ⟨areaIndex (0, 3, 6), true, ((mkRat (60549) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [69, 377, 31, 29, 361, 353, 354], ⟨areaIndex (3, 5, 6), true, ((mkRat (21761) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [381, 49, 383, 39, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (145507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [381, 49, 383, 39, 7, 380], ⟨areaIndex (0, 4, 6), true, ((mkRat (38539) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [381, 49, 383, 39, 373, 374], ⟨areaIndex (4, 6, 8), true, ((mkRat (21517) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [71, 360, 48, 41, 7, 368], ⟨areaIndex (0, 3, 9), true, ((mkRat (26811) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [47, 387, 21], ⟨areaIndex (0, 3, 7), true, ((mkRat (50061) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [48, 387, 370], ⟨areaIndex (0, 3, 8), true, ((mkRat (70141) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [386, 385, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (354741) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [16, 13, 375], ⟨areaIndex (0, 6, 9), true, ((mkRat (165891) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [39, 383, 49], ⟨areaIndex (3, 4, 5), true, ((mkRat (40361) 100000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [47, 376, 55], ⟨areaIndex (3, 5, 7), true, ((mkRat (151333) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [49, 386, 54], ⟨areaIndex (4, 5, 8), true, ((mkRat (58717) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 14, 388, 380, 63], ⟨areaIndex (0, 3, 5), true, ((mkRat (15239) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [390, 16, 12, 15, 348], ⟨areaIndex (0, 4, 5), true, ((mkRat (159559) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [41, 389, 48, 7, 71], ⟨areaIndex (0, 3, 9), true, ((mkRat (107357) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [39, 396, 49, 7, 381], ⟨areaIndex (0, 4, 6), true, ((mkRat (154167) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [372, 398, 39, 10, 60], ⟨areaIndex (4, 6, 7), true, ((mkRat (122519) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [373, 49, 39, 394, 381], ⟨areaIndex (4, 6, 8), true, ((mkRat (26911) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [41, 370, 48, 12, 379], ⟨areaIndex (4, 8, 9), true, ((mkRat (11347) 50000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [23, 396, 166, 1, 24, 7, 59], ⟨areaIndex (1, 3, 5), true, ((mkRat (29767) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [7, 31, 372, 384, 388, 29, 63], ⟨areaIndex (1, 3, 6), true, ((mkRat (45163) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [371, 6, 7, 24, 1, 166, 58], ⟨areaIndex (2, 4, 5), true, ((mkRat (155167) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [15, 41, 370, 392, 16, 373, 60], ⟨areaIndex (5, 8, 9), true, ((mkRat (104391) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [10, 48, 21, 373, 12, 46, 62], ⟨areaIndex (4, 7, 9), true, ((mkRat (3589) 20000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [4, 52, 32, 391, 5, 45, 60], ⟨areaIndex (2, 6, 9), true, ((mkRat (6733) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [47, 397, 21], ⟨areaIndex (0, 3, 7), true, ((mkRat (200357) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [48, 397, 370], ⟨areaIndex (0, 3, 8), true, ((mkRat (175409) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [400, 398, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (354811) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [15, 16, 405], ⟨areaIndex (0, 8, 9), true, ((mkRat (197391) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [39, 403, 29], ⟨areaIndex (1, 3, 4), true, ((mkRat (91663) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [399, 29, 31], ⟨areaIndex (1, 4, 7), true, ((mkRat (308519) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 47, 406], ⟨areaIndex (3, 4, 7), true, ((mkRat (7309) 20000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 48, 401], ⟨areaIndex (3, 4, 8), true, ((mkRat (20647) 50000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [49, 400, 54], ⟨areaIndex (4, 5, 8), true, ((mkRat (73411) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 6, 9, true⟩, [57, 24, 6, 2, 391, 378, 407], ⟨areaIndex (5, 6, 9), true, ((mkRat (72903) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [58, 402, 395, 2, 10, 413, 414], ⟨areaIndex (4, 5, 7), true, ((mkRat (387241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [59, 404, 396, 6, 397, 36, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (29181) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [60, 39, 398, 382, 10, 414], ⟨areaIndex (4, 6, 7), true, ((mkRat (122551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 6, true⟩, [61, 47, 21, 397, 384, 403, 31], ⟨areaIndex (1, 6, 9), true, ((mkRat (109507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [62, 48, 411, 397, 62], ⟨areaIndex (0, 3, 9), false, ((mkRat (44497) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [348, 405, 16, 15, 410, 12], ⟨areaIndex (0, 4, 5), true, ((mkRat (159569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [348, 405, 16, 15, 60, 415, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (304631) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [69, 420, 31, 29, 0, 7, 408], ⟨areaIndex (0, 3, 6), true, ((mkRat (484569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [69, 420, 31, 29, 402, 392, 393], ⟨areaIndex (3, 5, 6), true, ((mkRat (217647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [424, 49, 426, 39, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (72761) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [424, 49, 426, 39, 7, 423], ⟨areaIndex (0, 4, 6), true, ((mkRat (38553) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [424, 49, 426, 39, 415, 416], ⟨areaIndex (4, 6, 8), true, ((mkRat (21571) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [71, 401, 48, 41, 7, 409], ⟨areaIndex (0, 3, 9), true, ((mkRat (42949) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [47, 430, 21], ⟨areaIndex (0, 3, 7), true, ((mkRat (80149) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [48, 430, 411], ⟨areaIndex (0, 3, 8), true, ((mkRat (702527) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [429, 428, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (355067) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [16, 13, 417], ⟨areaIndex (0, 6, 9), true, ((mkRat (165903) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [39, 426, 49], ⟨areaIndex (3, 4, 5), true, ((mkRat (403647) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [47, 419, 55], ⟨areaIndex (3, 5, 7), true, ((mkRat (75681) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [49, 429, 54], ⟨areaIndex (4, 5, 8), true, ((mkRat (58771) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 14, 431, 423, 63], ⟨areaIndex (0, 3, 5), true, ((mkRat (152469) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [433, 16, 12, 15, 348], ⟨areaIndex (0, 4, 5), true, ((mkRat (19951) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [41, 432, 48, 7, 71], ⟨areaIndex (0, 3, 9), true, ((mkRat (214869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [39, 439, 49, 7, 424], ⟨areaIndex (0, 4, 6), true, ((mkRat (77109) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [414, 441, 39, 10, 60], ⟨areaIndex (4, 6, 7), true, ((mkRat (12257) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [415, 49, 39, 437, 424], ⟨areaIndex (4, 6, 8), true, ((mkRat (107887) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [41, 411, 48, 12, 422], ⟨areaIndex (4, 8, 9), true, ((mkRat (113779) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [23, 439, 166, 1, 24, 7, 59], ⟨areaIndex (1, 3, 5), true, ((mkRat (74423) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [7, 31, 414, 427, 431, 29, 63], ⟨areaIndex (1, 3, 6), true, ((mkRat (36143) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [412, 6, 7, 24, 1, 166, 58], ⟨areaIndex (2, 4, 5), true, ((mkRat (155181) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [15, 41, 411, 435, 16, 415, 60], ⟨areaIndex (5, 8, 9), true, ((mkRat (41851) 200000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [10, 48, 21, 415, 12, 46, 62], ⟨areaIndex (4, 7, 9), true, ((mkRat (89781) 500000))⟩⟩,
    ⟨.relation (.six 5 7 0 2 3 4), [4, 418, 32, 14, 5, 436, 60], ⟨areaIndex (2, 5, 7), true, ((mkRat (194391) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [4, 52, 32, 434, 5, 45, 60], ⟨areaIndex (2, 6, 9), true, ((mkRat (67333) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [47, 440, 21], ⟨areaIndex (0, 3, 7), true, ((mkRat (400869) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [48, 440, 411], ⟨areaIndex (0, 3, 8), true, ((mkRat (702651) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [443, 441, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (71021) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [15, 16, 448], ⟨areaIndex (0, 8, 9), true, ((mkRat (79051) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [39, 446, 29], ⟨areaIndex (1, 3, 4), true, ((mkRat (73343) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [442, 29, 31], ⟨areaIndex (1, 4, 7), true, ((mkRat (30857) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 47, 449], ⟨areaIndex (3, 4, 7), true, ((mkRat (182781) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 48, 444], ⟨areaIndex (3, 4, 8), true, ((mkRat (206779) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [49, 443, 54], ⟨areaIndex (4, 5, 8), true, ((mkRat (293887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 6, 9, true⟩, [57, 24, 6, 2, 434, 421, 451], ⟨areaIndex (5, 6, 9), true, ((mkRat (145823) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [58, 445, 438, 2, 10, 457, 458], ⟨areaIndex (4, 5, 7), true, ((mkRat (77459) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [59, 447, 439, 6, 440, 36, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (29189) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [60, 39, 441, 425, 10, 458], ⟨areaIndex (4, 6, 7), true, ((mkRat (122587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 6, true⟩, [61, 47, 21, 440, 427, 446, 31], ⟨areaIndex (1, 6, 9), true, ((mkRat (27379) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [62, 48, 455, 440, 62], ⟨areaIndex (0, 3, 9), false, ((mkRat (444497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [348, 448, 16, 15, 454, 12], ⟨areaIndex (0, 4, 5), true, ((mkRat (79807) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [348, 448, 16, 15, 60, 459, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (38073) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [69, 464, 31, 29, 0, 7, 452], ⟨areaIndex (0, 3, 6), true, ((mkRat (96933) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 2, 5, true⟩, [69, 464, 31, 29, 24, 447, 450], ⟨areaIndex (2, 5, 6), true, ((mkRat (60273) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [69, 464, 31, 29, 445, 435, 436], ⟨areaIndex (3, 5, 6), true, ((mkRat (217671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [468, 49, 471, 39, 7, 467], ⟨areaIndex (0, 4, 6), true, ((mkRat (154243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [468, 49, 471, 39, 459, 460], ⟨areaIndex (4, 6, 8), true, ((mkRat (108003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [71, 444, 48, 41, 7, 453], ⟨areaIndex (0, 3, 9), true, ((mkRat (107443) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [470, 6, 13], ⟨areaIndex (0, 2, 6), true, ((mkRat (153273) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [48, 474, 455], ⟨areaIndex (0, 3, 8), true, ((mkRat (703141) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [473, 472, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (177623) 500000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [16, 13, 461], ⟨areaIndex (0, 6, 9), true, ((mkRat (331823) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [39, 471, 49], ⟨areaIndex (3, 4, 5), true, ((mkRat (403671) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [47, 463, 55], ⟨areaIndex (3, 5, 7), true, ((mkRat (75689) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [477, 16, 12, 15, 348], ⟨areaIndex (0, 4, 5), true, ((mkRat (31927) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [41, 0, 456, 474, 60], ⟨areaIndex (1, 3, 9), true, ((mkRat (1211) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [41, 476, 48, 7, 71], ⟨areaIndex (0, 3, 9), true, ((mkRat (214953) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [39, 481, 49, 7, 468], ⟨areaIndex (0, 4, 6), true, ((mkRat (77123) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [41, 455, 48, 12, 466], ⟨areaIndex (4, 8, 9), true, ((mkRat (227899) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [456, 6, 7, 24, 1, 166, 58], ⟨areaIndex (2, 4, 5), true, ((mkRat (38797) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [15, 41, 455, 479, 16, 459, 60], ⟨areaIndex (5, 8, 9), true, ((mkRat (52379) 250000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [10, 48, 21, 459, 12, 46, 62], ⟨areaIndex (4, 7, 9), true, ((mkRat (22453) 125000))⟩⟩,
    ⟨.relation (.six 5 7 0 2 3 4), [4, 462, 32, 14, 5, 480, 60], ⟨areaIndex (2, 5, 7), true, ((mkRat (19441) 100000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [4, 52, 32, 478, 5, 45, 60], ⟨areaIndex (2, 6, 9), true, ((mkRat (134671) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 485, 456, 455, 1, 48, 60], ⟨areaIndex (1, 8, 9), true, ((mkRat (256703) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [48, 483, 455], ⟨areaIndex (0, 3, 8), true, ((mkRat (87901) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [48, 482, 491], ⟨areaIndex (1, 3, 8), true, ((mkRat (470803) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 47, 488], ⟨areaIndex (3, 4, 7), true, ((mkRat (45703) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 48, 485], ⟨areaIndex (3, 4, 8), true, ((mkRat (413899) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 6, 9, true⟩, [57, 24, 6, 2, 478, 465, 490], ⟨areaIndex (5, 6, 9), true, ((mkRat (18229) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [59, 486, 481, 6, 483, 36, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (58387) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [60, 39, 484, 469, 10, 494], ⟨areaIndex (4, 6, 7), true, ((mkRat (7663) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 1, 3, false⟩, [348, 487, 16, 15, 58, 493, 482], ⟨areaIndex (1, 3, 5), false, ((mkRat (115943) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [348, 487, 16, 15, 60, 495, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (152279) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 2, 5, true⟩, [69, 498, 31, 29, 24, 486, 489], ⟨areaIndex (2, 5, 6), true, ((mkRat (120551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [120, 487, 48, 497, 500, 73], ⟨areaIndex (4, 5, 9), false, ((mkRat (262073) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 5, 9, true⟩, [502, 496, 52, 49, 502], ⟨areaIndex (5, 6, 9), false, ((mkRat (169073) 500000))⟩⟩]⟩, .unit ⟨[.physical ⟨.order, [(1, [0]), (-1, [1])]⟩,
    .endpoint 1 false,
    .endpoint 2 true,
    .endpoint 3 false,
    .endpoint 4 false,
    .endpoint 5 false,
    .endpoint 6 false,
    .endpoint 7 true,
    .endpoint 8 true,
    .endpoint 10 true,
    .endpoint 12 true,
    .physical ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    .endpoint 8 false,
    .physical ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    .endpoint 0 false,
    .endpoint 7 false,
    .endpoint 12 false,
    .endpoint 13 true,
    .physical ⟨.endpoint 2 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    .endpoint 11 false,
    .physical ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    .physical ⟨.endpoint 6 (0, 2, 5) true, [((mkRat (-93) 1000), []), (1, [1, 5])]⟩,
    .physical ⟨.endpoint 475 (0, 2, 6) true, [((mkRat (-153273) 500000), []), (1, [1, 7])]⟩,
    .physical ⟨.endpoint 492 (0, 3, 8) true, [((mkRat (-87901) 125000), []), (-1, [2, 10]), (1, [11])]⟩,
    .physical ⟨.endpoint 130 (0, 4, 9) false, [((mkRat (822619) 1000000), []), (1, [3, 13]), (-1, [12])]⟩,
    .physical ⟨.endpoint 14 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    .endpoint 0 true,
    .endpoint 1 true,
    .endpoint 6 true,
    .endpoint 11 true,
    .physical ⟨.endpoint 15 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    .endpoint 9 true,
    .physical ⟨.endpoint 16 (0, 5, 9) false, [((mkRat (-93) 1000), []), (-1, [4, 13]), (1, [5, 12])]⟩,
    .physical ⟨.endpoint 21 (0, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [8, 13]), (1, [9, 12])]⟩,
    .endpoint 4 true,
    .endpoint 5 true,
    .physical ⟨.endpoint 24 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    .endpoint 2 false,
    .endpoint 9 false,
    .endpoint 10 false,
    .endpoint 13 false,
    .physical ⟨.endpoint 499 (1, 3, 5) false, [((mkRat (115943) 250000), []), (-1, [0]), (1, [0, 4]), (-1, [2, 4]), (1, [5])]⟩,
    .physical ⟨.endpoint 29 (1, 4, 6) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    .physical ⟨.endpoint 31 (1, 6, 7) false, [((mkRat (-93) 1000), []), (1, [0, 6]), (-1, [0, 8]), (-1, [6, 9]), (1, [7, 8])]⟩,
    .physical ⟨.endpoint 501 (2, 5, 6) false, [((mkRat (-120551) 1000000), []), (-1, [1, 5]), (1, [1, 7]), (-1, [4, 7]), (1, [5, 6])]⟩,
    .physical ⟨.endpoint 39 (3, 4, 6) true, [((mkRat (907) 1000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    .physical ⟨.endpoint 41 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    .physical ⟨.endpoint 45 (3, 6, 9) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 12]), (-1, [6, 13]), (-1, [7]), (1, [7, 12]), (1, [13])]⟩,
    .physical ⟨.endpoint 47 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    .endpoint 3 true,
    .physical ⟨.endpoint 48 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    .physical ⟨.endpoint 49 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    .physical ⟨.endpoint 52 (4, 6, 9) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [3, 13]), (-1, [6]), (1, [6, 13]), (-1, [7, 12]), (1, [12])]⟩,
    .physical ⟨.endpoint 503 (5, 6, 9) false, [((mkRat (169073) 500000), []), (1, [4, 7]), (-1, [4, 13]), (-1, [5, 6]), (1, [5, 12]), (1, [6, 13]), (-1, [7, 12])]⟩,
    .physical ⟨.endpoint 55 (5, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [4, 13]), (1, [5, 8]), (-1, [5, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    .physical ⟨.relation (.quad (0, 5, 8, 4) [6] false), [((mkRat (-449) 1000), []), (-1, [3, 11]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    .physical ⟨.relation (.contact 2), [(1, [0, 1]), (-1, [0, 3])]⟩], [(16, [0, 1]), (12, [0, 2]), (26, [0, 3]), (26, [0, 4]), (55, [0, 5]), (145, [0, 6]), (9, [0, 7]), (26, [0, 8]), (5, [0, 9]), (22, [0, 10]), (25, [11, 12]), (3, [13, 14]), (103, [13, 1]), (94, [13, 4]), (6, [13, 5]), (9, [13, 15]), (48, [13, 16]), (10, [13, 17]), (54, [18, 19]), (135, [20, 1]), (318, [20, 3]), (144, [20, 6]), (51, [20, 8]), (198, [20, 9]), (104, [20, 16]), (3, [21, 12]), (29, [22, 12]), (41, [23, 12]), (88, [24, 19]), (717, [25]), (3, [25, 26]), (43, [25, 27]), (105, [25, 3]), (13, [25, 28]), (127, [25, 9]), (180, [25, 29]), (25, [25, 10]), (1000, [30]), (27, [30, 27]), (214, [30, 8]), (264, [30, 31]), (147, [30, 9]), (24, [30, 29]), (19, [30, 10]), (74, [32, 27]), (17, [32, 3]), (36, [32, 28]), (353, [32, 9]), (143, [33, 34]), (69, [33, 35]), (151, [36]), (10, [36, 37]), (100, [36, 6]), (114, [36, 8]), (12, [36, 38]), (23, [36, 39]), (75, [36, 29]), (4, [36, 40]), (107, [41, 12]), (103, [42, 27]), (286, [43]), (167, [43, 27]), (226, [43, 4]), (70, [43, 5]), (26, [43, 10]), (37, [44, 12]), (78, [45, 27]), (79, [45, 5]), (87, [45, 16]), (567, [46]), (76, [46, 35]), (192, [46, 39]), (10, [47, 26]), (86, [47, 27]), (139, [47, 34]), (126, [47, 8]), (1, [47, 16]), (229, [48]), (10, [48, 26]), (74, [48, 27]), (8, [48, 49]), (101, [48, 34]), (69, [48, 35]), (202, [48, 28]), (148, [48, 39]), (3, [48, 16]), (763, [50]), (171, [50, 3]), (192, [50, 34]), (231, [50, 8]), (461, [51]), (209, [51, 8]), (110, [51, 29]), (99, [51, 16]), (423, [52]), (10, [52, 26]), (86, [52, 27]), (46, [52, 4]), (207, [52, 8]), (110, [52, 29]), (1, [52, 16]), (39, [53, 12]), (110, [53, 19]), (268, [54]), (10, [54, 26]), (74, [54, 27]), (204, [54, 3]), (253, [54, 28]), (137, [54, 9]), (2, [54, 16]), (24, [55, 19]), (49, [56, 19]), (1, [14, 1, 2]), (6, [14, 1, 28]), (2, [14, 1, 31]), (3, [14, 27, 39]), (3, [26, 27, 19]), (1, [14, 2, 34]), (1, [14, 2, 28]), (1, [14, 2, 12]), (9, [14, 49, 4]), (1, [14, 49, 5]), (1, [14, 49, 29]), (4, [14, 3, 19]), (5, [14, 49, 16]), (1, [14, 34, 12]), (2, [14, 34, 9]), (12, [14, 34, 19]), (1, [14, 34, 17]), (3, [26, 35, 12]), (4, [14, 5, 12]), (3, [26, 28, 16]), (2, [26, 12, 16]), (13, [1, 1, 2]), (1, [1, 2, 35]), (19, [1, 2, 9]), (11, [1, 2, 16]), (5, [27, 49, 15]), (2, [27, 34, 19]), (10, [1, 35, 28]), (1, [1, 35, 31]), (7, [1, 35, 19]), (5, [27, 7, 12]), (11, [2, 3, 35]), (9, [2, 34, 6]), (3, [2, 4, 28]), (1, [37, 4, 12]), (6, [2, 34, 16]), (2, [37, 12, 39]), (4, [37, 12, 16]), (2, [2, 9, 16]), (4, [49, 4, 15]), (29, [49, 4, 31]), (2, [49, 5, 15]), (5, [3, 35, 12]), (6, [49, 35, 19]), (2, [3, 5, 19]), (1, [49, 7, 16]), (2, [49, 29, 19]), (6, [3, 19, 16]), (14, [34, 8, 19]), (9, [34, 9, 19]), (5, [34, 19, 16]), (11, [34, 19, 17]), (8, [35, 6, 31]), (5, [35, 15, 12]), (12, [35, 8, 19]), (7, [35, 9, 16]), (4, [35, 19, 16]), (8, [8, 19, 16]), (14, [31, 9, 16]), (3, [39, 39, 39])]⟩⟩

def bittt_node_rpmpmmpmpmmmpmStage0Input : Box := [((mkRat (353477) 1000000), 1), ((mkRat (353477) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (3697) 20000), (mkRat (599747) 1000000)), ((mkRat (11441) 62500), (mkRat (644351) 1000000)), ((mkRat (217793) 1000000), (mkRat (611611) 1000000)), ((mkRat (198921) 500000), (mkRat (225621) 250000)), ((mkRat (739311) 1000000), 1), ((mkRat (243617) 500000), (mkRat (11027) 12500)), ((mkRat (501789) 1000000), (mkRat (441077) 500000)), ((mkRat (740663) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (728967) 1000000))]

def bittt_node_rpmpmmpmpmmmpmStage0Facts0 : List SFact := (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))

def bittt_node_rpmpmmpmpmmmpmStage0SignData1 : List SignStep := (bittt_node_rpmpmmpmpmmmpmStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpmpmmmpmStage0Facts1 : List SFact := bittt_node_rpmpmmpmpmmmpmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmpmStage0Facts0
theorem bittt_node_rpmpmmpmpmmmpmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts0 bittt_node_rpmpmmpmpmmmpmStage0SignData1 = some bittt_node_rpmpmmpmpmmmpmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage0SignData2 : List SignStep := (bittt_node_rpmpmmpmpmmmpmStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpmpmmmpmStage0Facts2 : List SFact := bittt_node_rpmpmmpmpmmmpmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmpmStage0Facts1
theorem bittt_node_rpmpmmpmpmmmpmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts1 bittt_node_rpmpmmpmpmmmpmStage0SignData2 = some bittt_node_rpmpmmpmpmmmpmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage0SignData3 : List SignStep := (bittt_node_rpmpmmpmpmmmpmStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpmpmmmpmStage0Facts3 : List SFact := bittt_node_rpmpmmpmpmmmpmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmpmStage0Facts2
theorem bittt_node_rpmpmmpmpmmmpmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts2 bittt_node_rpmpmmpmpmmmpmStage0SignData3 = some bittt_node_rpmpmmpmpmmmpmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage0SignData4 : List SignStep := (bittt_node_rpmpmmpmpmmmpmStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpmpmmmpmStage0Facts4 : List SFact := bittt_node_rpmpmmpmpmmmpmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmpmStage0Facts3
theorem bittt_node_rpmpmmpmpmmmpmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts3 bittt_node_rpmpmmpmpmmmpmStage0SignData4 = some bittt_node_rpmpmmpmpmmmpmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage0SignData5 : List SignStep := (bittt_node_rpmpmmpmpmmmpmStage0.signs.drop 32).take 8
def bittt_node_rpmpmmpmpmmmpmStage0Facts5 : List SFact := bittt_node_rpmpmmpmpmmmpmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmpmStage0Facts4
theorem bittt_node_rpmpmmpmpmmmpmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts4 bittt_node_rpmpmmpmpmmmpmStage0SignData5 = some bittt_node_rpmpmmpmpmmmpmStage0Facts5 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage0SignData6 : List SignStep := (bittt_node_rpmpmmpmpmmmpmStage0.signs.drop 40).take 1
def bittt_node_rpmpmmpmpmmmpmStage0Facts6 : List SFact := bittt_node_rpmpmmpmpmmmpmStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmpmStage0Facts5
theorem bittt_node_rpmpmmpmpmmmpmStage0Signs6_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts5 bittt_node_rpmpmmpmpmmmpmStage0SignData6 = some bittt_node_rpmpmmpmpmmmpmStage0Facts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts0 bittt_node_rpmpmmpmpmmmpmStage0.signs = some bittt_node_rpmpmmpmpmmmpmStage0Facts6 := by
  let chunks := bittt_node_rpmpmmpmpmmmpmStage0SignData1 ++ (bittt_node_rpmpmmpmpmmmpmStage0SignData2 ++ (bittt_node_rpmpmmpmpmmmpmStage0SignData3 ++ (bittt_node_rpmpmmpmpmmmpmStage0SignData4 ++ (bittt_node_rpmpmmpmpmmmpmStage0SignData5 ++ (bittt_node_rpmpmmpmpmmmpmStage0SignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpmpmmmpmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts0 steps = some bittt_node_rpmpmmpmpmmmpmStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmpmmmpmStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmpmStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmpmStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmpmStage0Signs4_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmpmStage0Signs5_checked (bittt_node_rpmpmmpmpmmmpmStage0Signs6_checked))))))

theorem bittt_node_rpmpmmpmpmmmpmStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Seeds6_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Seeds7_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Seeds8_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmStage0.area.seeds (64,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Seeds_checked : bittt_node_rpmpmmpmpmmmpmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmpmStage0Seeds0_checked, bittt_node_rpmpmmpmpmmmpmStage0Seeds1_checked, bittt_node_rpmpmmpmpmmmpmStage0Seeds2_checked, bittt_node_rpmpmmpmpmmmpmStage0Seeds3_checked, bittt_node_rpmpmmpmpmmmpmStage0Seeds4_checked, bittt_node_rpmpmmpmpmmmpmStage0Seeds5_checked, bittt_node_rpmpmmpmpmmmpmStage0Seeds6_checked, bittt_node_rpmpmmpmpmmmpmStage0Seeds7_checked, bittt_node_rpmpmmpmpmmmpmStage0Seeds8_checked]

def bittt_node_rpmpmmpmpmmmpmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (353477) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (353477) 1000000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (279) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (279) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨358, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (279) 1000))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (813404077) 1000000000))⟩,
    ⟨38, false, ((mkRat (953333623) 1000000000))⟩,
    ⟨47, false, ((mkRat (477343619) 500000000))⟩,
    ⟨48, false, ((mkRat (813272341) 1000000000))⟩,
    ⟨49, false, ((mkRat (853009567) 1000000000))⟩,
    ⟨78, false, ((mkRat (377755669187) 500000000000))⟩,
    ⟨89, false, ((mkRat (724902861391) 1000000000000))⟩,
    ⟨147, false, ((mkRat (634083599) 1000000000))⟩,
    ⟨345, false, ((mkRat (77784387157) 113375000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨357, false, ((mkRat (321641887) 500000000))⟩,
    ⟨458, false, ((mkRat (20146707043) 31250000000))⟩,
    ⟨39, false, ((mkRat (290667) 500000))⟩,
    ⟨35, true, ((mkRat (119771) 1000000))⟩,
    ⟨45, true, ((mkRat (124829) 1000000))⟩,
    ⟨234, true, ((mkRat (148947) 1000000))⟩,
    ⟨39, true, ((mkRat (99531) 500000))⟩,
    ⟨134, true, ((mkRat (35531) 125000))⟩,
    ⟨46, true, ((mkRat (130521) 1000000))⟩,
    ⟨467, true, ((mkRat (50919) 500000))⟩,
    ⟨489, true, ((mkRat (155657) 1000000))⟩,
    ⟨136, true, ((mkRat (1837) 12500))⟩,
    ⟨689, true, ((mkRat (95697) 1000000))⟩,
    ⟨589, true, ((mkRat (123877) 1000000))⟩,
    ⟨356, true, ((mkRat (1219) 10000))⟩,
    ⟨135, true, ((mkRat (2511) 25000))⟩,
    ⟨159, true, ((mkRat (6107) 62500))⟩,
    ⟨245, true, ((mkRat (113023) 1000000))⟩,
    ⟨578, true, ((mkRat (65433) 500000))⟩,
    ⟨479, true, ((mkRat (162619) 1000000))⟩,
    ⟨257, true, ((mkRat (69813) 500000))⟩,
    ⟨158, true, ((mkRat (152319) 1000000))⟩,
    ⟨36, false, ((mkRat (76783) 100000))⟩,
    ⟨36, true, ((mkRat (334671) 1000000))⟩,
    ⟨37, true, ((mkRat (192531) 500000))⟩,
    ⟨89, false, ((mkRat (82659) 125000))⟩,
    ⟨48, true, ((mkRat (316521) 1000000))⟩,
    ⟨78, true, ((mkRat (158433) 500000))⟩,
    ⟨89, true, ((mkRat (309877) 1000000))⟩,
    ⟨134, true, ((mkRat (2081) 6250))⟩,
    ⟨147, true, ((mkRat (143919) 500000))⟩,
    ⟨345, true, ((mkRat (3079) 10000))⟩,
    ⟨347, true, ((mkRat (348619) 1000000))⟩,
    ⟨348, true, ((mkRat (341657) 1000000))⟩,
    ⟨368, true, ((mkRat (281697) 1000000))⟩,
    ⟨457, true, ((mkRat (66857) 200000))⟩,
    ⟨567, true, ((mkRat (128979) 1000000))⟩,
    ⟨359, true, ((mkRat (104987) 1000000))⟩,
    ⟨26, false, ((mkRat (103439) 125000))⟩,
    ⟨467, true, ((mkRat (27751) 250000))⟩,
    ⟨145, true, ((mkRat (7629) 62500))⟩,
    ⟨39, false, ((mkRat (550457) 1000000))⟩,
    ⟨235, true, ((mkRat (99099) 1000000))⟩,
    ⟨578, true, ((mkRat (166221) 1000000))⟩,
    ⟨678, true, ((mkRat (117407) 1000000))⟩,
    ⟨358, false, ((mkRat (44199) 62500))⟩,
    ⟨457, false, ((mkRat (141641) 200000))⟩,
    ⟨45, true, ((mkRat (142117) 1000000))⟩,
    ⟨345, false, ((mkRat (651379) 1000000))⟩,
    ⟨36, true, ((mkRat (214591) 500000))⟩,
    ⟨256, true, ((mkRat (4111) 40000))⟩,
    ⟨356, true, ((mkRat (2454) 15625))⟩,
    ⟨569, true, ((mkRat (24221) 200000))⟩,
    ⟨16, true, ((mkRat (130189) 1000000))⟩,
    ⟨46, true, ((mkRat (139943) 1000000))⟩,
    ⟨368, false, ((mkRat (306173) 500000))⟩,
    ⟨49, false, ((mkRat (419703) 500000))⟩,
    ⟨159, true, ((mkRat (10999) 100000))⟩,
    ⟨489, true, ((mkRat (77919) 500000))⟩,
    ⟨689, true, ((mkRat (124263) 1000000))⟩,
    ⟨89, false, ((mkRat (129927) 200000))⟩,
    ⟨368, false, ((mkRat (304107) 500000))⟩,
    ⟨679, true, ((mkRat (51521) 500000))⟩,
    ⟨48, true, ((mkRat (325943) 1000000))⟩,
    ⟨67, true, ((mkRat (314979) 1000000))⟩,
    ⟨69, true, ((mkRat (61421) 200000))⟩,
    ⟨78, true, ((mkRat (352221) 1000000))⟩,
    ⟨345, true, ((mkRat (21441) 62500))⟩,
    ⟨348, true, ((mkRat (170919) 500000))⟩,
    ⟨357, true, ((mkRat (290987) 1000000))⟩,
    ⟨358, true, ((mkRat (40233) 125000))⟩,
    ⟨367, true, ((mkRat (144521) 500000))⟩,
    ⟨368, true, ((mkRat (310263) 1000000))⟩,
    ⟨459, true, ((mkRat (61421) 200000))⟩,
    ⟨35, true, ((mkRat (138959) 1000000))⟩,
    ⟨45, true, ((mkRat (36503) 250000))⟩,
    ⟨234, true, ((mkRat (78651) 500000))⟩,
    ⟨46, true, ((mkRat (140499) 1000000))⟩,
    ⟨467, true, ((mkRat (114513) 1000000))⟩,
    ⟨489, true, ((mkRat (33921) 200000))⟩,
    ⟨589, true, ((mkRat (157003) 1000000))⟩,
    ⟨135, true, ((mkRat (1299) 12500))⟩,
    ⟨136, true, ((mkRat (166689) 1000000))⟩,
    ⟨245, true, ((mkRat (2953) 25000))⟩,
    ⟨578, true, ((mkRat (93329) 500000))⟩,
    ⟨479, true, ((mkRat (168749) 1000000))⟩,
    ⟨257, true, ((mkRat (149871) 1000000))⟩,
    ⟨158, true, ((mkRat (16091) 100000))⟩,
    ⟨24, true, ((mkRat (89283) 250000))⟩,
    ⟨36, false, ((mkRat (189463) 250000))⟩,
    ⟨48, true, ((mkRat (326499) 1000000))⟩,
    ⟨78, true, ((mkRat (186329) 500000))⟩,
    ⟨89, true, ((mkRat (343003) 1000000))⟩,
    ⟨134, true, ((mkRat (352689) 1000000))⟩,
    ⟨147, true, ((mkRat (300513) 1000000))⟩,
    ⟨347, true, ((mkRat (354749) 1000000))⟩,
    ⟨348, true, ((mkRat (71121) 200000))⟩,
    ⟨13, true, ((mkRat (89283) 250000))⟩,
    ⟨457, true, ((mkRat (21653) 62500))⟩,
    ⟨567, true, ((mkRat (134299) 1000000))⟩,
    ⟨359, true, ((mkRat (26543) 250000))⟩,
    ⟨26, false, ((mkRat (821497) 1000000))⟩,
    ⟨467, true, ((mkRat (115381) 1000000))⟩,
    ⟨145, true, ((mkRat (124867) 1000000))⟩,
    ⟨39, false, ((mkRat (517331) 1000000))⟩,
    ⟨235, true, ((mkRat (25031) 250000))⟩,
    ⟨578, true, ((mkRat (39063) 200000))⟩,
    ⟨678, true, ((mkRat (7749) 62500))⟩,
    ⟨45, true, ((mkRat (146091) 1000000))⟩,
    ⟨345, false, ((mkRat (160823) 250000))⟩,
    ⟨36, true, ((mkRat (107941) 250000))⟩,
    ⟨256, true, ((mkRat (4201) 40000))⟩,
    ⟨356, true, ((mkRat (16643) 100000))⟩,
    ⟨569, true, ((mkRat (63747) 500000))⟩,
    ⟨16, true, ((mkRat (26237) 200000))⟩,
    ⟨46, true, ((mkRat (142277) 1000000))⟩,
    ⟨159, true, ((mkRat (57023) 500000))⟩,
    ⟨689, true, ((mkRat (129523) 1000000))⟩,
    ⟨89, false, ((mkRat (161893) 250000))⟩,
    ⟨368, false, ((mkRat (608161) 1000000))⟩,
    ⟨679, true, ((mkRat (103927) 1000000))⟩,
    ⟨24, true, ((mkRat (357211) 1000000))⟩,
    ⟨48, true, ((mkRat (328277) 1000000))⟩,
    ⟨67, true, ((mkRat (320299) 1000000))⟩,
    ⟨69, true, ((mkRat (156747) 500000))⟩,
    ⟨78, true, ((mkRat (76263) 200000))⟩,
    ⟨345, true, ((mkRat (35243) 100000))⟩,
    ⟨357, true, ((mkRat (73043) 250000))⟩,
    ⟨358, true, ((mkRat (14247) 40000))⟩,
    ⟨367, true, ((mkRat (289927) 1000000))⟩,
    ⟨368, true, ((mkRat (315523) 1000000))⟩,
    ⟨459, true, ((mkRat (156747) 500000))⟩,
    ⟨35, true, ((mkRat (70281) 500000))⟩,
    ⟨45, true, ((mkRat (36703) 250000))⟩,
    ⟨234, true, ((mkRat (1339) 8000))⟩,
    ⟨46, true, ((mkRat (142381) 1000000))⟩,
    ⟨467, true, ((mkRat (23211) 200000))⟩,
    ⟨489, true, ((mkRat (9321) 50000))⟩,
    ⟨589, true, ((mkRat (21319) 125000))⟩,
    ⟨135, true, ((mkRat (105117) 1000000))⟩,
    ⟨136, true, ((mkRat (33579) 200000))⟩,
    ⟨245, true, ((mkRat (2401) 20000))⟩,
    ⟨578, true, ((mkRat (101099) 500000))⟩,
    ⟨479, true, ((mkRat (42523) 250000))⟩,
    ⟨257, true, ((mkRat (3837) 25000))⟩,
    ⟨158, true, ((mkRat (5219) 31250))⟩,
    ⟨24, true, ((mkRat (179931) 500000))⟩,
    ⟨36, false, ((mkRat (75597) 100000))⟩,
    ⟨48, true, ((mkRat (328381) 1000000))⟩,
    ⟨78, true, ((mkRat (194099) 500000))⟩,
    ⟨89, true, ((mkRat (44569) 125000))⟩,
    ⟨134, true, ((mkRat (70779) 200000))⟩,
    ⟨147, true, ((mkRat (60411) 200000))⟩,
    ⟨347, true, ((mkRat (89023) 250000))⟩,
    ⟨348, true, ((mkRat (18621) 50000))⟩,
    ⟨13, true, ((mkRat (179931) 500000))⟩,
    ⟨457, true, ((mkRat (8707) 25000))⟩,
    ⟨567, true, ((mkRat (135207) 1000000))⟩,
    ⟨359, true, ((mkRat (106559) 1000000))⟩,
    ⟨26, false, ((mkRat (820363) 1000000))⟩,
    ⟨467, true, ((mkRat (14531) 125000))⟩,
    ⟨145, true, ((mkRat (25019) 200000))⟩,
    ⟨39, false, ((mkRat (251891) 500000))⟩,
    ⟨235, true, ((mkRat (2531) 25000))⟩,
    ⟨578, true, ((mkRat (203247) 1000000))⟩,
    ⟨678, true, ((mkRat (25141) 200000))⟩,
    ⟨45, true, ((mkRat (146827) 1000000))⟩,
    ⟨345, false, ((mkRat (79971) 125000))⟩,
    ⟨36, true, ((mkRat (216847) 500000))⟩,
    ⟨256, true, ((mkRat (105837) 1000000))⟩,
    ⟨356, true, ((mkRat (6753) 40000))⟩,
    ⟨569, true, ((mkRat (129197) 1000000))⟩,
    ⟨16, true, ((mkRat (8237) 62500))⟩,
    ⟨46, true, ((mkRat (143167) 1000000))⟩,
    ⟨468, true, ((mkRat (94693) 1000000))⟩,
    ⟨159, true, ((mkRat (57877) 500000))⟩,
    ⟨689, true, ((mkRat (130587) 1000000))⟩,
    ⟨89, false, ((mkRat (129509) 200000))⟩,
    ⟨368, false, ((mkRat (12163) 20000))⟩,
    ⟨679, true, ((mkRat (2603) 25000))⟩,
    ⟨24, true, ((mkRat (359877) 1000000))⟩,
    ⟨48, true, ((mkRat (16543) 50000))⟩,
    ⟨67, true, ((mkRat (321207) 1000000))⟩,
    ⟨69, true, ((mkRat (315197) 1000000))⟩,
    ⟨78, true, ((mkRat (389247) 1000000))⟩,
    ⟨345, true, ((mkRat (14193) 40000))⟩,
    ⟨357, true, ((mkRat (292559) 1000000))⟩,
    ⟨358, true, ((mkRat (370111) 1000000))⟩,
    ⟨367, true, ((mkRat (7253) 25000))⟩,
    ⟨368, true, ((mkRat (316587) 1000000))⟩,
    ⟨458, true, ((mkRat (280693) 1000000))⟩,
    ⟨459, true, ((mkRat (315197) 1000000))⟩,
    ⟨35, true, ((mkRat (140859) 1000000))⟩,
    ⟨45, true, ((mkRat (147189) 1000000))⟩,
    ⟨234, true, ((mkRat (42969) 250000))⟩,
    ⟨46, true, ((mkRat (7161) 50000))⟩,
    ⟨467, true, ((mkRat (116549) 1000000))⟩,
    ⟨468, true, ((mkRat (94939) 1000000))⟩,
    ⟨489, true, ((mkRat (38787) 200000))⟩,
    ⟨589, true, ((mkRat (43687) 250000))⟩,
    ⟨135, true, ((mkRat (105557) 1000000))⟩,
    ⟨136, true, ((mkRat (84153) 500000))⟩,
    ⟨245, true, ((mkRat (60133) 500000))⟩,
    ⟨578, true, ((mkRat (103831) 500000))⟩,
    ⟨479, true, ((mkRat (171733) 1000000))⟩,
    ⟨257, true, ((mkRat (31) 200))⟩,
    ⟨158, true, ((mkRat (42453) 250000))⟩,
    ⟨24, true, ((mkRat (72091) 200000))⟩,
    ⟨36, false, ((mkRat (755131) 1000000))⟩,
    ⟨48, true, ((mkRat (331159) 1000000))⟩,
    ⟨78, true, ((mkRat (196831) 500000))⟩,
    ⟨89, true, ((mkRat (90187) 250000))⟩,
    ⟨134, true, ((mkRat (177153) 500000))⟩,
    ⟨147, true, ((mkRat (302549) 1000000))⟩,
    ⟨347, true, ((mkRat (357733) 1000000))⟩,
    ⟨348, true, ((mkRat (75987) 200000))⟩,
    ⟨458, true, ((mkRat (280939) 1000000))⟩,
    ⟨13, true, ((mkRat (72091) 200000))⟩,
    ⟨457, true, ((mkRat (349001) 1000000))⟩,
    ⟨567, true, ((mkRat (135421) 1000000))⟩,
    ⟨359, true, ((mkRat (106683) 1000000))⟩,
    ⟨26, false, ((mkRat (819857) 1000000))⟩,
    ⟨467, true, ((mkRat (58393) 500000))⟩,
    ⟨145, true, ((mkRat (125181) 1000000))⟩,
    ⟨39, false, ((mkRat (249793) 500000))⟩,
    ⟨235, true, ((mkRat (50869) 500000))⟩,
    ⟨678, true, ((mkRat (126311) 1000000))⟩,
    ⟨45, true, ((mkRat (4601) 31250))⟩,
    ⟨345, false, ((mkRat (319337) 500000))⟩,
    ⟨36, true, ((mkRat (434113) 1000000))⟩,
    ⟨256, true, ((mkRat (26523) 250000))⟩,
    ⟨356, true, ((mkRat (21193) 125000))⟩,
    ⟨569, true, ((mkRat (6489) 50000))⟩,
    ⟨16, true, ((mkRat (26389) 200000))⟩,
    ⟨46, true, ((mkRat (8967) 62500))⟩,
    ⟨468, true, ((mkRat (12029) 125000))⟩,
    ⟨159, true, ((mkRat (23291) 200000))⟩,
    ⟨689, true, ((mkRat (4089) 31250))⟩,
    ⟨89, false, ((mkRat (647539) 1000000))⟩,
    ⟨368, false, ((mkRat (608143) 1000000))⟩,
    ⟨679, true, ((mkRat (104357) 1000000))⟩,
    ⟨24, true, ((mkRat (180249) 500000))⟩,
    ⟨48, true, ((mkRat (10397) 31250))⟩,
    ⟨67, true, ((mkRat (321421) 1000000))⟩,
    ⟨69, true, ((mkRat (15789) 50000))⟩,
    ⟨345, true, ((mkRat (44443) 125000))⟩,
    ⟨357, true, ((mkRat (292683) 1000000))⟩,
    ⟨358, true, ((mkRat (374431) 1000000))⟩,
    ⟨367, true, ((mkRat (290357) 1000000))⟩,
    ⟨368, true, ((mkRat (19803) 62500))⟩,
    ⟨458, true, ((mkRat (35279) 125000))⟩,
    ⟨459, true, ((mkRat (15789) 50000))⟩,
    ⟨35, true, ((mkRat (70511) 500000))⟩,
    ⟨45, true, ((mkRat (29491) 200000))⟩,
    ⟨234, true, ((mkRat (4333) 25000))⟩,
    ⟨46, true, ((mkRat (8969) 62500))⟩,
    ⟨467, true, ((mkRat (116889) 1000000))⟩,
    ⟨468, true, ((mkRat (4821) 50000))⟩,
    ⟨489, true, ((mkRat (39269) 200000))⟩,
    ⟨589, true, ((mkRat (17683) 100000))⟩,
    ⟨135, true, ((mkRat (105699) 1000000))⟩,
    ⟨136, true, ((mkRat (16859) 100000))⟩,
    ⟨245, true, ((mkRat (120351) 1000000))⟩,
    ⟨578, true, ((mkRat (105193) 500000))⟩,
    ⟨479, true, ((mkRat (86233) 500000))⟩,
    ⟨257, true, ((mkRat (155431) 1000000))⟩,
    ⟨158, true, ((mkRat (170983) 1000000))⟩,
    ⟨24, true, ((mkRat (180403) 500000))⟩,
    ⟨36, false, ((mkRat (754847) 1000000))⟩,
    ⟨48, true, ((mkRat (83231) 250000))⟩,
    ⟨78, true, ((mkRat (198193) 500000))⟩,
    ⟨89, true, ((mkRat (36283) 100000))⟩,
    ⟨134, true, ((mkRat (35459) 100000))⟩,
    ⟨147, true, ((mkRat (302889) 1000000))⟩,
    ⟨347, true, ((mkRat (179233) 500000))⟩,
    ⟨348, true, ((mkRat (76469) 200000))⟩,
    ⟨458, true, ((mkRat (14121) 50000))⟩,
    ⟨13, true, ((mkRat (180403) 500000))⟩,
    ⟨457, true, ((mkRat (349397) 1000000))⟩,
    ⟨567, true, ((mkRat (67749) 500000))⟩,
    ⟨359, true, ((mkRat (26681) 250000))⟩,
    ⟨26, false, ((mkRat (409843) 500000))⟩,
    ⟨467, true, ((mkRat (23399) 200000))⟩,
    ⟨145, true, ((mkRat (31307) 250000))⟩,
    ⟨39, false, ((mkRat (15547) 31250))⟩,
    ⟨235, true, ((mkRat (50949) 500000))⟩,
    ⟨678, true, ((mkRat (31653) 250000))⟩,
    ⟨45, true, ((mkRat (147487) 1000000))⟩,
    ⟨345, false, ((mkRat (25533) 40000))⟩,
    ⟨36, true, ((mkRat (434361) 1000000))⟩,
    ⟨256, true, ((mkRat (13271) 125000))⟩,
    ⟨356, true, ((mkRat (169767) 1000000))⟩,
    ⟨569, true, ((mkRat (65001) 500000))⟩,
    ⟨16, true, ((mkRat (132017) 1000000))⟩,
    ⟨46, true, ((mkRat (143587) 1000000))⟩,
    ⟨468, true, ((mkRat (24213) 250000))⟩,
    ⟨159, true, ((mkRat (58359) 500000))⟩,
    ⟨689, true, ((mkRat (65469) 500000))⟩,
    ⟨89, false, ((mkRat (40471) 62500))⟩,
    ⟨368, false, ((mkRat (608141) 1000000))⟩,
    ⟨679, true, ((mkRat (104463) 1000000))⟩,
    ⟨24, true, ((mkRat (180419) 500000))⟩,
    ⟨48, true, ((mkRat (333439) 1000000))⟩,
    ⟨67, true, ((mkRat (160749) 500000))⟩,
    ⟨69, true, ((mkRat (158001) 500000))⟩,
    ⟨345, true, ((mkRat (355767) 1000000))⟩,
    ⟨357, true, ((mkRat (73181) 250000))⟩,
    ⟨358, true, ((mkRat (188277) 500000))⟩,
    ⟨367, true, ((mkRat (290463) 1000000))⟩,
    ⟨368, true, ((mkRat (158469) 500000))⟩,
    ⟨458, true, ((mkRat (70713) 250000))⟩,
    ⟨459, true, ((mkRat (158001) 500000))⟩,
    ⟨35, true, ((mkRat (1129) 8000))⟩,
    ⟨45, true, ((mkRat (73781) 500000))⟩,
    ⟨234, true, ((mkRat (34809) 200000))⟩,
    ⟨46, true, ((mkRat (71799) 500000))⟩,
    ⟨467, true, ((mkRat (117029) 1000000))⟩,
    ⟨468, true, ((mkRat (19383) 200000))⟩,
    ⟨489, true, ((mkRat (49389) 250000))⟩,
    ⟨589, true, ((mkRat (89001) 500000))⟩,
    ⟨135, true, ((mkRat (105771) 1000000))⟩,
    ⟨136, true, ((mkRat (84359) 500000))⟩,
    ⟨245, true, ((mkRat (15049) 125000))⟩,
    ⟨578, true, ((mkRat (211747) 1000000))⟩,
    ⟨479, true, ((mkRat (172701) 1000000))⟩,
    ⟨257, true, ((mkRat (38913) 250000))⟩,
    ⟨158, true, ((mkRat (85767) 500000))⟩,
    ⟨24, true, ((mkRat (180477) 500000))⟩,
    ⟨36, false, ((mkRat (754753) 1000000))⟩,
    ⟨48, true, ((mkRat (333513) 1000000))⟩,
    ⟨78, true, ((mkRat (397747) 1000000))⟩,
    ⟨89, true, ((mkRat (182001) 500000))⟩,
    ⟨134, true, ((mkRat (177359) 500000))⟩,
    ⟨147, true, ((mkRat (303029) 1000000))⟩,
    ⟨347, true, ((mkRat (358701) 1000000))⟩,
    ⟨348, true, ((mkRat (95889) 250000))⟩,
    ⟨458, true, ((mkRat (56583) 200000))⟩,
    ⟨13, true, ((mkRat (180477) 500000))⟩,
    ⟨457, true, ((mkRat (349559) 1000000))⟩,
    ⟨567, true, ((mkRat (33883) 250000))⟩,
    ⟨359, true, ((mkRat (106737) 1000000))⟩,
    ⟨26, false, ((mkRat (819629) 1000000))⟩,
    ⟨467, true, ((mkRat (117063) 1000000))⟩,
    ⟨145, true, ((mkRat (1957) 15625))⟩,
    ⟨39, false, ((mkRat (124083) 250000))⟩,
    ⟨235, true, ((mkRat (101979) 1000000))⟩,
    ⟨678, true, ((mkRat (126763) 1000000))⟩,
    ⟨45, true, ((mkRat (36893) 250000))⟩,
    ⟨345, false, ((mkRat (12763) 20000))⟩,
    ⟨36, true, ((mkRat (86893) 200000))⟩,
    ⟨256, true, ((mkRat (53103) 500000))⟩,
    ⟨356, true, ((mkRat (169857) 1000000))⟩,
    ⟨569, true, ((mkRat (65043) 500000))⟩,
    ⟨16, true, ((mkRat (132049) 1000000))⟩,
    ⟨46, true, ((mkRat (143639) 1000000))⟩,
    ⟨468, true, ((mkRat (97127) 1000000))⟩,
    ⟨159, true, ((mkRat (58423) 500000))⟩,
    ⟨689, true, ((mkRat (130977) 1000000))⟩,
    ⟨89, false, ((mkRat (129507) 200000))⟩,
    ⟨368, false, ((mkRat (30407) 50000))⟩,
    ⟨24, true, ((mkRat (90241) 250000))⟩,
    ⟨48, true, ((mkRat (166883) 500000))⟩,
    ⟨69, true, ((mkRat (158043) 500000))⟩,
    ⟨345, true, ((mkRat (355857) 1000000))⟩,
    ⟨357, true, ((mkRat (292737) 1000000))⟩,
    ⟨358, true, ((mkRat (377739) 1000000))⟩,
    ⟨368, true, ((mkRat (316977) 1000000))⟩,
    ⟨458, true, ((mkRat (283127) 1000000))⟩,
    ⟨459, true, ((mkRat (158043) 500000))⟩,
    ⟨35, true, ((mkRat (3529) 25000))⟩,
    ⟨45, true, ((mkRat (147609) 1000000))⟩,
    ⟨234, true, ((mkRat (21807) 125000))⟩,
    ⟨46, true, ((mkRat (35911) 250000))⟩,
    ⟨467, true, ((mkRat (117079) 1000000))⟩,
    ⟨468, true, ((mkRat (48579) 500000))⟩,
    ⟨489, true, ((mkRat (99121) 500000))⟩,
    ⟨589, true, ((mkRat (178581) 1000000))⟩,
    ⟨135, true, ((mkRat (105811) 1000000))⟩,
    ⟨136, true, ((mkRat (168763) 1000000))⟩,
    ⟨245, true, ((mkRat (30103) 250000))⟩,
    ⟨578, true, ((mkRat (26551) 125000))⟩,
    ⟨479, true, ((mkRat (172819) 1000000))⟩,
    ⟨257, true, ((mkRat (155747) 1000000))⟩,
    ⟨158, true, ((mkRat (859) 5000))⟩,
    ⟨24, true, ((mkRat (361021) 1000000))⟩,
    ⟨36, false, ((mkRat (754707) 1000000))⟩,
    ⟨48, true, ((mkRat (166901) 500000))⟩,
    ⟨78, true, ((mkRat (49801) 125000))⟩,
    ⟨89, true, ((mkRat (364581) 1000000))⟩,
    ⟨134, true, ((mkRat (354763) 1000000))⟩,
    ⟨147, true, ((mkRat (303079) 1000000))⟩,
    ⟨347, true, ((mkRat (358819) 1000000))⟩,
    ⟨348, true, ((mkRat (192121) 500000))⟩,
    ⟨458, true, ((mkRat (141579) 500000))⟩,
    ⟨13, true, ((mkRat (361021) 1000000))⟩,
    ⟨457, true, ((mkRat (174813) 500000))⟩,
    ⟨359, true, ((mkRat (106743) 1000000))⟩,
    ⟨26, false, ((mkRat (409801) 500000))⟩,
    ⟨467, true, ((mkRat (14637) 125000))⟩,
    ⟨145, true, ((mkRat (15657) 125000))⟩,
    ⟨39, false, ((mkRat (495753) 1000000))⟩,
    ⟨235, true, ((mkRat (12753) 125000))⟩,
    ⟨678, true, ((mkRat (31709) 250000))⟩,
    ⟨45, true, ((mkRat (73807) 500000))⟩,
    ⟨345, false, ((mkRat (12761) 20000))⟩,
    ⟨36, true, ((mkRat (434513) 1000000))⟩,
    ⟨256, true, ((mkRat (106223) 1000000))⟩,
    ⟨356, true, ((mkRat (1699) 10000))⟩,
    ⟨569, true, ((mkRat (130123) 1000000))⟩,
    ⟨16, true, ((mkRat (26413) 200000))⟩,
    ⟨46, true, ((mkRat (35917) 250000))⟩,
    ⟨468, true, ((mkRat (97277) 1000000))⟩,
    ⟨159, true, ((mkRat (116911) 1000000))⟩,
    ⟨689, true, ((mkRat (26199) 200000))⟩,
    ⟨89, false, ((mkRat (323767) 500000))⟩,
    ⟨24, true, ((mkRat (180513) 500000))⟩,
    ⟨48, true, ((mkRat (66789) 200000))⟩,
    ⟨69, true, ((mkRat (316123) 1000000))⟩,
    ⟨345, true, ((mkRat (3559) 10000))⟩,
    ⟨357, true, ((mkRat (292743) 1000000))⟩,
    ⟨358, true, ((mkRat (94581) 250000))⟩,
    ⟨368, true, ((mkRat (63399) 200000))⟩,
    ⟨458, true, ((mkRat (283277) 1000000))⟩,
    ⟨459, true, ((mkRat (316123) 1000000))⟩,
    ⟨35, true, ((mkRat (17647) 125000))⟩,
    ⟨45, true, ((mkRat (29527) 200000))⟩,
    ⟨234, true, ((mkRat (8733) 50000))⟩,
    ⟨46, true, ((mkRat (143671) 1000000))⟩,
    ⟨468, true, ((mkRat (19459) 200000))⟩,
    ⟨489, true, ((mkRat (99291) 500000))⟩,
    ⟨589, true, ((mkRat (178863) 1000000))⟩,
    ⟨135, true, ((mkRat (105831) 1000000))⟩,
    ⟨136, true, ((mkRat (33757) 200000))⟩,
    ⟨245, true, ((mkRat (6021) 50000))⟩,
    ⟨578, true, ((mkRat (106369) 500000))⟩,
    ⟨479, true, ((mkRat (86443) 500000))⟩,
    ⟨257, true, ((mkRat (155793) 1000000))⟩,
    ⟨158, true, ((mkRat (171933) 1000000))⟩,
    ⟨24, true, ((mkRat (72211) 200000))⟩,
    ⟨36, false, ((mkRat (18867) 25000))⟩,
    ⟨48, true, ((mkRat (166983) 500000))⟩,
    ⟨78, true, ((mkRat (199369) 500000))⟩,
    ⟨89, true, ((mkRat (364863) 1000000))⟩,
    ⟨134, true, ((mkRat (70957) 200000))⟩,
    ⟨347, true, ((mkRat (179443) 500000))⟩,
    ⟨348, true, ((mkRat (192291) 500000))⟩,
    ⟨458, true, ((mkRat (56659) 200000))⟩,
    ⟨13, true, ((mkRat (72211) 200000))⟩,
    ⟨359, true, ((mkRat (21349) 200000))⟩,
    ⟨26, false, ((mkRat (163917) 200000))⟩,
    ⟨467, true, ((mkRat (29279) 250000))⟩,
    ⟨145, true, ((mkRat (6263) 50000))⟩,
    ⟨39, false, ((mkRat (495471) 1000000))⟩,
    ⟨235, true, ((mkRat (102047) 1000000))⟩,
    ⟨678, true, ((mkRat (126873) 1000000))⟩,
    ⟨45, true, ((mkRat (73819) 500000))⟩,
    ⟨345, false, ((mkRat (638001) 1000000))⟩,
    ⟨36, true, ((mkRat (434537) 1000000))⟩,
    ⟨256, true, ((mkRat (106231) 1000000))⟩,
    ⟨356, true, ((mkRat (84961) 500000))⟩,
    ⟨569, true, ((mkRat (130141) 1000000))⟩,
    ⟨16, true, ((mkRat (132073) 1000000))⟩,
    ⟨46, true, ((mkRat (71841) 500000))⟩,
    ⟨468, true, ((mkRat (48677) 500000))⟩,
    ⟨159, true, ((mkRat (7309) 62500))⟩,
    ⟨689, true, ((mkRat (131003) 1000000))⟩,
    ⟨48, true, ((mkRat (83509) 250000))⟩,
    ⟨69, true, ((mkRat (316141) 1000000))⟩,
    ⟨345, true, ((mkRat (177961) 500000))⟩,
    ⟨357, true, ((mkRat (58549) 200000))⟩,
    ⟨368, true, ((mkRat (317003) 1000000))⟩,
    ⟨458, true, ((mkRat (141677) 500000))⟩,
    ⟨459, true, ((mkRat (316141) 1000000))⟩,
    ⟨35, true, ((mkRat (70593) 500000))⟩,
    ⟨45, true, ((mkRat (2307) 15625))⟩,
    ⟨234, true, ((mkRat (174759) 1000000))⟩,
    ⟨46, true, ((mkRat (35921) 250000))⟩,
    ⟨468, true, ((mkRat (97363) 1000000))⟩,
    ⟨489, true, ((mkRat (49687) 250000))⟩,
    ⟨589, true, ((mkRat (44751) 250000))⟩,
    ⟨135, true, ((mkRat (105841) 1000000))⟩,
    ⟨136, true, ((mkRat (168797) 1000000))⟩,
    ⟨245, true, ((mkRat (15053) 125000))⟩,
    ⟨578, true, ((mkRat (212903) 1000000))⟩,
    ⟨479, true, ((mkRat (172919) 1000000))⟩,
    ⟨24, true, ((mkRat (22567) 62500))⟩,
    ⟨36, false, ((mkRat (754667) 1000000))⟩,
    ⟨48, true, ((mkRat (334047) 1000000))⟩,
    ⟨78, true, ((mkRat (398903) 1000000))⟩,
    ⟨89, true, ((mkRat (91251) 250000))⟩,
    ⟨134, true, ((mkRat (354797) 1000000))⟩,
    ⟨347, true, ((mkRat (358919) 1000000))⟩,
    ⟨348, true, ((mkRat (96187) 250000))⟩,
    ⟨458, true, ((mkRat (283363) 1000000))⟩,
    ⟨13, true, ((mkRat (22567) 62500))⟩,
    ⟨359, true, ((mkRat (106747) 1000000))⟩,
    ⟨467, true, ((mkRat (937) 8000))⟩,
    ⟨145, true, ((mkRat (62631) 500000))⟩,
    ⟨39, false, ((mkRat (49533) 100000))⟩,
    ⟨235, true, ((mkRat (51029) 500000))⟩,
    ⟨678, true, ((mkRat (126891) 1000000))⟩,
    ⟨45, true, ((mkRat (147649) 1000000))⟩,
    ⟨345, false, ((mkRat (637977) 1000000))⟩,
    ⟨36, true, ((mkRat (434549) 1000000))⟩,
    ⟨356, true, ((mkRat (42483) 250000))⟩,
    ⟨569, true, ((mkRat (2603) 20000))⟩,
    ⟨46, true, ((mkRat (143689) 1000000))⟩,
    ⟨468, true, ((mkRat (6087) 62500))⟩,
    ⟨689, true, ((mkRat (2047) 15625))⟩,
    ⟨48, true, ((mkRat (334081) 1000000))⟩,
    ⟨345, true, ((mkRat (88983) 250000))⟩,
    ⟨357, true, ((mkRat (292747) 1000000))⟩,
    ⟨368, true, ((mkRat (19813) 62500))⟩,
    ⟨458, true, ((mkRat (4428) 15625))⟩,
    ⟨459, true, ((mkRat (6323) 20000))⟩,
    ⟨45, true, ((mkRat (73827) 500000))⟩,
    ⟨234, true, ((mkRat (174809) 1000000))⟩,
    ⟨46, true, ((mkRat (14369) 100000))⟩,
    ⟨467, true, ((mkRat (14641) 125000))⟩,
    ⟨468, true, ((mkRat (24349) 250000))⟩,
    ⟨489, true, ((mkRat (198831) 1000000))⟩,
    ⟨589, true, ((mkRat (89537) 500000))⟩,
    ⟨135, true, ((mkRat (21169) 200000))⟩,
    ⟨245, true, ((mkRat (60213) 500000))⟩,
    ⟨479, true, ((mkRat (34587) 200000))⟩,
    ⟨24, true, ((mkRat (9027) 25000))⟩,
    ⟨147, true, ((mkRat (37891) 125000))⟩,
    ⟨347, true, ((mkRat (71787) 200000))⟩,
    ⟨348, true, ((mkRat (384831) 1000000))⟩,
    ⟨358, true, ((mkRat (378821) 1000000))⟩,
    ⟨458, true, ((mkRat (70849) 250000))⟩,
    ⟨13, true, ((mkRat (9027) 25000))⟩,
    ⟨467, true, ((mkRat (11713) 100000))⟩,
    ⟨345, false, ((mkRat (127593) 200000))⟩,
    ⟨356, true, ((mkRat (169937) 1000000))⟩,
    ⟨468, true, ((mkRat (97411) 1000000))⟩]
theorem bittt_node_rpmpmmpmpmmmpmStage0Records_eq : bittt_node_rpmpmmpmpmmmpmStage0Records = bittt_node_rpmpmmpmpmmmpmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpmpmmmpmStage0Area0_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area1_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area2_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area3_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area4_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area5_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area6_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area7_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area8_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area9_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area10_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area11_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area12_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area13_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area14_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area15_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area16_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area17_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area18_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area19_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area20_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area21_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area22_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area23_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area24_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area25_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area26_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area27_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area28_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area29_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area30_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area31_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area32_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area33_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area34_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area35_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area36_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area37_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area38_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area39_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area40_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area41_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area42_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (504,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area43_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (516,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area44_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records (528,6) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Area_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.area.check .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpmpmmmpmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 6)] bittt_node_rpmpmmpmpmmmpmStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpmpmmmpmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmpmStage0Area0_checked, bittt_node_rpmpmmpmpmmmpmStage0Area1_checked, bittt_node_rpmpmmpmpmmmpmStage0Area2_checked, bittt_node_rpmpmmpmpmmmpmStage0Area3_checked, bittt_node_rpmpmmpmpmmmpmStage0Area4_checked, bittt_node_rpmpmmpmpmmmpmStage0Area5_checked, bittt_node_rpmpmmpmpmmmpmStage0Area6_checked, bittt_node_rpmpmmpmpmmmpmStage0Area7_checked, bittt_node_rpmpmmpmpmmmpmStage0Area8_checked, bittt_node_rpmpmmpmpmmmpmStage0Area9_checked, bittt_node_rpmpmmpmpmmmpmStage0Area10_checked, bittt_node_rpmpmmpmpmmmpmStage0Area11_checked, bittt_node_rpmpmmpmpmmmpmStage0Area12_checked, bittt_node_rpmpmmpmpmmmpmStage0Area13_checked, bittt_node_rpmpmmpmpmmmpmStage0Area14_checked, bittt_node_rpmpmmpmpmmmpmStage0Area15_checked, bittt_node_rpmpmmpmpmmmpmStage0Area16_checked, bittt_node_rpmpmmpmpmmmpmStage0Area17_checked, bittt_node_rpmpmmpmpmmmpmStage0Area18_checked, bittt_node_rpmpmmpmpmmmpmStage0Area19_checked, bittt_node_rpmpmmpmpmmmpmStage0Area20_checked, bittt_node_rpmpmmpmpmmmpmStage0Area21_checked, bittt_node_rpmpmmpmpmmmpmStage0Area22_checked, bittt_node_rpmpmmpmpmmmpmStage0Area23_checked, bittt_node_rpmpmmpmpmmmpmStage0Area24_checked, bittt_node_rpmpmmpmpmmmpmStage0Area25_checked, bittt_node_rpmpmmpmpmmmpmStage0Area26_checked, bittt_node_rpmpmmpmpmmmpmStage0Area27_checked, bittt_node_rpmpmmpmpmmmpmStage0Area28_checked, bittt_node_rpmpmmpmpmmmpmStage0Area29_checked, bittt_node_rpmpmmpmpmmmpmStage0Area30_checked, bittt_node_rpmpmmpmpmmmpmStage0Area31_checked, bittt_node_rpmpmmpmpmmmpmStage0Area32_checked, bittt_node_rpmpmmpmpmmmpmStage0Area33_checked, bittt_node_rpmpmmpmpmmmpmStage0Area34_checked, bittt_node_rpmpmmpmpmmmpmStage0Area35_checked, bittt_node_rpmpmmpmpmmmpmStage0Area36_checked, bittt_node_rpmpmmpmpmmmpmStage0Area37_checked, bittt_node_rpmpmmpmpmmmpmStage0Area38_checked, bittt_node_rpmpmmpmpmmmpmStage0Area39_checked, bittt_node_rpmpmmpmpmmmpmStage0Area40_checked, bittt_node_rpmpmmpmpmmmpmStage0Area41_checked, bittt_node_rpmpmmpmpmmmpmStage0Area42_checked, bittt_node_rpmpmmpmpmmmpmStage0Area43_checked, bittt_node_rpmpmmpmpmmmpmStage0Area44_checked]

theorem bittt_node_rpmpmmpmpmmmpmStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Factors3_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmStage0.coordinate.factors (24,3)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Factors_checked : bittt_node_rpmpmmpmpmmmpmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmpmStage0Factors0_checked, bittt_node_rpmpmmpmpmmmpmStage0Factors1_checked, bittt_node_rpmpmmpmpmmmpmStage0Factors2_checked, bittt_node_rpmpmmpmpmmmpmStage0Factors3_checked]

def bittt_node_rpmpmmpmpmmmpmStage0CutData1 : List Cut := (bittt_node_rpmpmmpmpmmmpmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpmpmmmpmStage0CutBox1 : Box := [((mkRat (9027) 25000), (mkRat (418517) 500000)), ((mkRat (9027) 25000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (3697) 20000), (mkRat (599747) 1000000)), ((mkRat (11441) 62500), (mkRat (644351) 1000000)), ((mkRat (217793) 1000000), (mkRat (611611) 1000000)), ((mkRat (198921) 500000), (mkRat (225621) 250000)), ((mkRat (739311) 1000000), 1), ((mkRat (244369) 500000), (mkRat (11027) 12500)), ((mkRat (517289) 1000000), (mkRat (441077) 500000)), ((mkRat (740663) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (728967) 1000000))]
theorem bittt_node_rpmpmmpmpmmmpmStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0CutData1 = some bittt_node_rpmpmmpmpmmmpmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage0CutData2 : List Cut := (bittt_node_rpmpmmpmpmmmpmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpmpmmmpmStage0CutBox2 : Box := [((mkRat (9027) 25000), (mkRat (418517) 500000)), ((mkRat (189399) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (3697) 20000), (mkRat (599747) 1000000)), ((mkRat (11441) 62500), (mkRat (589309) 1000000)), ((mkRat (109223) 500000), (mkRat (611611) 1000000)), ((mkRat (198921) 500000), (mkRat (179351) 200000)), ((mkRat (739311) 1000000), 1), ((mkRat (244369) 500000), (mkRat (11027) 12500)), ((mkRat (517289) 1000000), (mkRat (441077) 500000)), ((mkRat (740663) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (727463) 1000000))]
theorem bittt_node_rpmpmmpmpmmmpmStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage0CutBox1 bittt_node_rpmpmmpmpmmmpmStage0CutData2 = some bittt_node_rpmpmmpmpmmmpmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage0CutData3 : List Cut := (bittt_node_rpmpmmpmpmmmpmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpmpmmmpmStage0CutBox3 : Box := [((mkRat (9027) 25000), (mkRat (418517) 500000)), ((mkRat (189399) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (187841) 1000000), (mkRat (570599) 1000000)), ((mkRat (183343) 1000000), (mkRat (589309) 1000000)), ((mkRat (109223) 500000), (mkRat (11999) 20000)), ((mkRat (240983) 500000), (mkRat (179351) 200000)), ((mkRat (739311) 1000000), 1), ((mkRat (244369) 500000), (mkRat (11027) 12500)), ((mkRat (517289) 1000000), (mkRat (441077) 500000)), ((mkRat (740663) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (727463) 1000000))]
theorem bittt_node_rpmpmmpmpmmmpmStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage0CutBox2 bittt_node_rpmpmmpmpmmmpmStage0CutData3 = some bittt_node_rpmpmmpmpmmmpmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage0CutData4 : List Cut := (bittt_node_rpmpmmpmpmmmpmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpmpmmmpmStage0CutBox4 : Box := [((mkRat (189399) 500000), (mkRat (418517) 500000)), ((mkRat (189399) 500000), (mkRat (418517) 500000)), ((mkRat (55553) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (187841) 1000000), (mkRat (570599) 1000000)), ((mkRat (183343) 1000000), (mkRat (589309) 1000000)), ((mkRat (109223) 500000), (mkRat (11999) 20000)), ((mkRat (240983) 500000), (mkRat (179351) 200000)), ((mkRat (184863) 250000), 1), ((mkRat (244369) 500000), (mkRat (11027) 12500)), ((mkRat (517289) 1000000), (mkRat (441077) 500000)), ((mkRat (751473) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (727463) 1000000))]
theorem bittt_node_rpmpmmpmpmmmpmStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage0CutBox3 bittt_node_rpmpmmpmpmmmpmStage0CutData4 = some bittt_node_rpmpmmpmpmmmpmStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage0CutData5 : List Cut := (bittt_node_rpmpmmpmpmmmpmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpmpmmmpmStage0CutBox5 : Box := [((mkRat (189399) 500000), (mkRat (418517) 500000)), ((mkRat (189399) 500000), (mkRat (418517) 500000)), ((mkRat (55553) 500000), (mkRat (91249) 226750)), ((mkRat (55553) 500000), (mkRat (91249) 226750)), ((mkRat (187841) 1000000), (mkRat (570599) 1000000)), ((mkRat (183343) 1000000), (mkRat (589309) 1000000)), ((mkRat (109223) 500000), (mkRat (11999) 20000)), ((mkRat (240983) 500000), (mkRat (179351) 200000)), ((mkRat (184863) 250000), 1), ((mkRat (102981) 200000), (mkRat (878951) 1000000)), ((mkRat (272019) 500000), (mkRat (439693) 500000)), ((mkRat (751473) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (727463) 1000000))]
theorem bittt_node_rpmpmmpmpmmmpmStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage0CutBox4 bittt_node_rpmpmmpmpmmmpmStage0CutData5 = some bittt_node_rpmpmmpmpmmmpmStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage0CutData6 : List Cut := (bittt_node_rpmpmmpmpmmmpmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpmpmmmpmStage0CutBox6 : Box := [((mkRat (379647) 1000000), (mkRat (819413) 1000000)), ((mkRat (77639) 200000), (mkRat (418517) 500000)), ((mkRat (55553) 500000), (mkRat (91249) 226750)), ((mkRat (55553) 500000), (mkRat (91249) 226750)), ((mkRat (187841) 1000000), (mkRat (536253) 1000000)), ((mkRat (183343) 1000000), (mkRat (26221) 50000)), ((mkRat (109223) 500000), (mkRat (11999) 20000)), ((mkRat (240983) 500000), (mkRat (179351) 200000)), ((mkRat (184863) 250000), 1), ((mkRat (102981) 200000), (mkRat (878951) 1000000)), ((mkRat (272019) 500000), (mkRat (439693) 500000)), ((mkRat (751473) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (727463) 1000000))]
theorem bittt_node_rpmpmmpmpmmmpmStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage0CutBox5 bittt_node_rpmpmmpmpmmmpmStage0CutData6 = some bittt_node_rpmpmmpmpmmmpmStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage0CutData7 : List Cut := (bittt_node_rpmpmmpmpmmmpmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpmpmmmpmStage0CutBox7 : Box := [((mkRat (379647) 1000000), (mkRat (819413) 1000000)), ((mkRat (77639) 200000), (mkRat (418517) 500000)), ((mkRat (55553) 500000), (mkRat (91249) 226750)), ((mkRat (55553) 500000), (mkRat (91249) 226750)), ((mkRat (187841) 1000000), (mkRat (536253) 1000000)), ((mkRat (183343) 1000000), (mkRat (26221) 50000)), ((mkRat (235167) 1000000), (mkRat (11999) 20000)), ((mkRat (240983) 500000), (mkRat (891631) 1000000)), ((mkRat (184863) 250000), 1), ((mkRat (102981) 200000), (mkRat (878951) 1000000)), ((mkRat (272019) 500000), (mkRat (439693) 500000)), ((mkRat (751473) 1000000), 1), ((mkRat (90393) 125000), (mkRat (439441) 500000)), ((mkRat (21053) 62500), (mkRat (722103) 1000000))]
theorem bittt_node_rpmpmmpmpmmmpmStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage0CutBox6 bittt_node_rpmpmmpmpmmmpmStage0CutData7 = some bittt_node_rpmpmmpmpmmmpmStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage0CutData8 : List Cut := (bittt_node_rpmpmmpmpmmmpmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpmpmmmpmStage0CutBox8 : Box := [((mkRat (379647) 1000000), (mkRat (819413) 1000000)), ((mkRat (77639) 200000), (mkRat (418517) 500000)), ((mkRat (55553) 500000), (mkRat (91249) 226750)), ((mkRat (55553) 500000), (mkRat (91249) 226750)), ((mkRat (98107) 500000), (mkRat (536253) 1000000)), ((mkRat (4743) 25000), (mkRat (26221) 50000)), ((mkRat (235167) 1000000), (mkRat (117999) 200000)), ((mkRat (100891) 200000), (mkRat (891631) 1000000)), ((mkRat (184863) 250000), 1), ((mkRat (102981) 200000), (mkRat (878951) 1000000)), ((mkRat (272019) 500000), (mkRat (439693) 500000)), ((mkRat (751473) 1000000), 1), ((mkRat (29257) 40000), (mkRat (439441) 500000)), ((mkRat (21053) 62500), (mkRat (722103) 1000000))]
theorem bittt_node_rpmpmmpmpmmmpmStage0Cut8_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage0CutBox7 bittt_node_rpmpmmpmpmmmpmStage0CutData8 = some bittt_node_rpmpmmpmpmmmpmStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage0CutData9 : List Cut := (bittt_node_rpmpmmpmpmmmpmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpmpmmmpmStage0CutBox9 : Box := [((mkRat (77639) 200000), (mkRat (819413) 1000000)), ((mkRat (77639) 200000), (mkRat (819413) 1000000)), ((mkRat (55553) 500000), (mkRat (1561) 4000)), ((mkRat (55553) 500000), (mkRat (1561) 4000)), ((mkRat (98107) 500000), (mkRat (536253) 1000000)), ((mkRat (4743) 25000), (mkRat (26221) 50000)), ((mkRat (235167) 1000000), (mkRat (117999) 200000)), ((mkRat (100891) 200000), (mkRat (891631) 1000000)), ((mkRat (184863) 250000), 1), ((mkRat (102981) 200000), (mkRat (878951) 1000000)), ((mkRat (272019) 500000), (mkRat (439441) 500000)), ((mkRat (751473) 1000000), 1), ((mkRat (29257) 40000), (mkRat (439441) 500000)), ((mkRat (21053) 62500), (mkRat (722103) 1000000))]
theorem bittt_node_rpmpmmpmpmmmpmStage0Cut9_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage0CutBox8 bittt_node_rpmpmmpmpmmmpmStage0CutData9 = some bittt_node_rpmpmmpmpmmmpmStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage0CutData10 : List Cut := (bittt_node_rpmpmmpmpmmmpmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpmpmmmpmStage0CutBox10 : Box := [((mkRat (77639) 200000), (mkRat (819413) 1000000)), ((mkRat (77639) 200000), (mkRat (819413) 1000000)), ((mkRat (22699) 200000), (mkRat (1561) 4000)), ((mkRat (22699) 200000), (mkRat (1561) 4000)), ((mkRat (98107) 500000), (mkRat (536253) 1000000)), ((mkRat (4743) 25000), (mkRat (26221) 50000)), ((mkRat (235167) 1000000), (mkRat (117999) 200000)), ((mkRat (100891) 200000), (mkRat (891631) 1000000)), ((mkRat (751209) 1000000), 1), ((mkRat (102981) 200000), (mkRat (878871) 1000000)), ((mkRat (272019) 500000), (mkRat (439441) 500000)), ((mkRat (151149) 200000), 1), ((mkRat (29257) 40000), (mkRat (439441) 500000)), ((mkRat (21053) 62500), (mkRat (722103) 1000000))]
theorem bittt_node_rpmpmmpmpmmmpmStage0Cut10_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage0CutBox9 bittt_node_rpmpmmpmpmmmpmStage0CutData10 = some bittt_node_rpmpmmpmpmmmpmStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage0CutData11 : List Cut := (bittt_node_rpmpmmpmpmmmpmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmpmpmmmpmStage0CutBox11 : Box := [((mkRat (77639) 200000), (mkRat (811109) 1000000)), ((mkRat (77639) 200000), (mkRat (819413) 1000000)), ((mkRat (22699) 200000), (mkRat (1561) 4000)), ((mkRat (22699) 200000), (mkRat (1561) 4000)), ((mkRat (98107) 500000), (mkRat (536253) 1000000)), ((mkRat (4743) 25000), (mkRat (26221) 50000)), ((mkRat (235167) 1000000), (mkRat (117999) 200000)), ((mkRat (100891) 200000), (mkRat (891631) 1000000)), ((mkRat (751209) 1000000), 1), ((mkRat (259191) 500000), (mkRat (878431) 1000000)), ((mkRat (273797) 500000), (mkRat (219623) 250000)), ((mkRat (151149) 200000), 1), ((mkRat (29257) 40000), (mkRat (439441) 500000)), ((mkRat (21053) 62500), (mkRat (722103) 1000000))]
theorem bittt_node_rpmpmmpmpmmmpmStage0Cut11_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage0CutBox10 bittt_node_rpmpmmpmpmmmpmStage0CutData11 = some bittt_node_rpmpmmpmpmmmpmStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage0CutData12 : List Cut := (bittt_node_rpmpmmpmpmmmpmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmpmpmmmpmStage0CutBox12 : Box := [((mkRat (398683) 1000000), (mkRat (811109) 1000000)), ((mkRat (81157) 200000), (mkRat (819413) 1000000)), ((mkRat (22699) 200000), (mkRat (1561) 4000)), ((mkRat (22699) 200000), (mkRat (1561) 4000)), ((mkRat (98107) 500000), (mkRat (513093) 1000000)), ((mkRat (4743) 25000), (mkRat (125847) 250000)), ((mkRat (235167) 1000000), (mkRat (117999) 200000)), ((mkRat (100891) 200000), (mkRat (878071) 1000000)), ((mkRat (751209) 1000000), 1), ((mkRat (259191) 500000), (mkRat (878431) 1000000)), ((mkRat (273797) 500000), (mkRat (219623) 250000)), ((mkRat (151149) 200000), 1), ((mkRat (29257) 40000), (mkRat (439441) 500000)), ((mkRat (21053) 62500), (mkRat (722103) 1000000))]
theorem bittt_node_rpmpmmpmpmmmpmStage0Cut12_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage0CutBox11 bittt_node_rpmpmmpmpmmmpmStage0CutData12 = some bittt_node_rpmpmmpmpmmmpmStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage0CutData13 : List Cut := (bittt_node_rpmpmmpmpmmmpmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmpmpmmmpmStage0CutBox13 : Box := [((mkRat (398683) 1000000), (mkRat (811109) 1000000)), ((mkRat (81157) 200000), (mkRat (819413) 1000000)), ((mkRat (22699) 200000), (mkRat (1561) 4000)), ((mkRat (22699) 200000), (mkRat (1561) 4000)), ((mkRat (98107) 500000), (mkRat (513093) 1000000)), ((mkRat (194713) 1000000), (mkRat (125847) 250000)), ((mkRat (240717) 1000000), (mkRat (117999) 200000)), ((mkRat (100891) 200000), (mkRat (878071) 1000000)), ((mkRat (751209) 1000000), 1), ((mkRat (259191) 500000), (mkRat (878431) 1000000)), ((mkRat (273797) 500000), (mkRat (219623) 250000)), ((mkRat (151149) 200000), 1), ((mkRat (29257) 40000), (mkRat (439211) 500000)), ((mkRat (339979) 1000000), (mkRat (720187) 1000000))]
theorem bittt_node_rpmpmmpmpmmmpmStage0Cut13_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage0CutBox12 bittt_node_rpmpmmpmpmmmpmStage0CutData13 = some bittt_node_rpmpmmpmpmmmpmStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage0CutData14 : List Cut := (bittt_node_rpmpmmpmpmmmpmStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmpmpmmmpmStage0CutBox14 : Box := [((mkRat (81157) 200000), (mkRat (811109) 1000000)), ((mkRat (81157) 200000), (mkRat (819413) 1000000)), ((mkRat (22699) 200000), (mkRat (1561) 4000)), ((mkRat (22699) 200000), (mkRat (1561) 4000)), ((mkRat (199623) 1000000), (mkRat (513093) 1000000)), ((mkRat (194713) 1000000), (mkRat (125847) 250000)), ((mkRat (240717) 1000000), (mkRat (293311) 500000)), ((mkRat (32531) 62500), (mkRat (878071) 1000000)), ((mkRat (751209) 1000000), 1), ((mkRat (259191) 500000), (mkRat (878431) 1000000)), ((mkRat (273797) 500000), (mkRat (219623) 250000)), ((mkRat (151149) 200000), 1), ((mkRat (146517) 200000), (mkRat (439211) 500000)), ((mkRat (339979) 1000000), (mkRat (720187) 1000000))]
theorem bittt_node_rpmpmmpmpmmmpmStage0Cut14_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage0CutBox13 bittt_node_rpmpmmpmpmmmpmStage0CutData14 = some bittt_node_rpmpmmpmpmmmpmStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage0CutData15 : List Cut := (bittt_node_rpmpmmpmpmmmpmStage0.coordinate.updates.drop 70).take 5
def bittt_node_rpmpmmpmpmmmpmStage0CutBox15 : Box := [((mkRat (81157) 200000), (mkRat (811109) 1000000)), ((mkRat (81157) 200000), (mkRat (811109) 1000000)), ((mkRat (22699) 200000), (mkRat (194303) 500000)), ((mkRat (22699) 200000), (mkRat (194303) 500000)), ((mkRat (199623) 1000000), (mkRat (513093) 1000000)), ((mkRat (194713) 1000000), (mkRat (125847) 250000)), ((mkRat (240717) 1000000), (mkRat (293311) 500000)), ((mkRat (32531) 62500), (mkRat (878071) 1000000)), ((mkRat (751209) 1000000), 1), ((mkRat (259191) 500000), (mkRat (43921) 50000)), ((mkRat (273797) 500000), (mkRat (439211) 500000)), ((mkRat (151149) 200000), 1), ((mkRat (146517) 200000), (mkRat (439211) 500000)), ((mkRat (339979) 1000000), (mkRat (720187) 1000000))]
theorem bittt_node_rpmpmmpmpmmmpmStage0Cut15_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage0CutBox14 bittt_node_rpmpmmpmpmmmpmStage0CutData15 = some bittt_node_rpmpmmpmpmmmpmStage0CutBox15 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0.coordinate.updates = some bittt_node_rpmpmmpmpmmmpmStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmpmpmmmpmStage0CutData1 ++ (bittt_node_rpmpmmpmpmmmpmStage0CutData2 ++ (bittt_node_rpmpmmpmpmmmpmStage0CutData3 ++ (bittt_node_rpmpmmpmpmmmpmStage0CutData4 ++ (bittt_node_rpmpmmpmpmmmpmStage0CutData5 ++ (bittt_node_rpmpmmpmpmmmpmStage0CutData6 ++ (bittt_node_rpmpmmpmpmmmpmStage0CutData7 ++ (bittt_node_rpmpmmpmpmmmpmStage0CutData8 ++ (bittt_node_rpmpmmpmpmmmpmStage0CutData9 ++ (bittt_node_rpmpmmpmpmmmpmStage0CutData10 ++ (bittt_node_rpmpmmpmpmmmpmStage0CutData11 ++ (bittt_node_rpmpmmpmpmmmpmStage0CutData12 ++ (bittt_node_rpmpmmpmpmmmpmStage0CutData13 ++ (bittt_node_rpmpmmpmpmmmpmStage0CutData14 ++ (bittt_node_rpmpmmpmpmmmpmStage0CutData15))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpmpmmmpmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpmpmmmpmStage0CutBox15 = bittt_node_rpmpmmpmpmmmpmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage0Input updates = some bittt_node_rpmpmmpmpmmmpmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpmpmmmpmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmpmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmpmStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmpmStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmpmStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmpmStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmpmStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmpmStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmpmStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmpmStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmpmStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmpmStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmpmStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmpmStage0Cut14_checked (bittt_node_rpmpmmpmpmmmpmStage0Cut15_checked))))))))))))))))

theorem bittt_node_rpmpmmpmpmmmpmStage0Coordinate_checked :
    bittt_node_rpmpmmpmpmmmpmStage0.coordinate.check .bittt bittt_node_rpmpmmpmpmmmpmStage0Input bittt_node_rpmpmmpmpmmmpmStage0Facts6 bittt_node_rpmpmmpmpmmmpmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpmpmmmpmStage0Factors_checked bittt_node_rpmpmmpmpmmmpmStage0Cuts_checked

theorem bittt_node_rpmpmmpmpmmmpmStage0_checked : bittt_node_rpmpmmpmpmmmpmStage0.check .bittt bittt_node_rpmpmmpmpmmmpmStage0Input (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpmpmmmpmStage0Signs_checked bittt_node_rpmpmmpmpmmmpmStage0Area_checked (bittt_node_rpmpmmpmpmmmpmStage0Records_eq ▸ bittt_node_rpmpmmpmpmmmpmStage0Coordinate_checked)

def bittt_node_rpmpmmpmpmmmpmStage1Input : Box := [((mkRat (81157) 200000), (mkRat (811109) 1000000)), ((mkRat (81157) 200000), (mkRat (811109) 1000000)), ((mkRat (22699) 200000), (mkRat (194303) 500000)), ((mkRat (22699) 200000), (mkRat (194303) 500000)), ((mkRat (199623) 1000000), (mkRat (513093) 1000000)), ((mkRat (194713) 1000000), (mkRat (125847) 250000)), ((mkRat (240717) 1000000), (mkRat (293311) 500000)), ((mkRat (32531) 62500), (mkRat (878071) 1000000)), ((mkRat (751209) 1000000), 1), ((mkRat (259191) 500000), (mkRat (43921) 50000)), ((mkRat (273797) 500000), (mkRat (439211) 500000)), ((mkRat (151149) 200000), 1), ((mkRat (146517) 200000), (mkRat (439211) 500000)), ((mkRat (339979) 1000000), (mkRat (720187) 1000000))]

def bittt_node_rpmpmmpmpmmmpmStage1Facts0 : List SFact := (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))

def bittt_node_rpmpmmpmpmmmpmStage1SignData1 : List SignStep := (bittt_node_rpmpmmpmpmmmpmStage1.signs.drop 0).take 8
def bittt_node_rpmpmmpmpmmmpmStage1Facts1 : List SFact := bittt_node_rpmpmmpmpmmmpmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmpmStage1Facts0
theorem bittt_node_rpmpmmpmpmmmpmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts0 bittt_node_rpmpmmpmpmmmpmStage1SignData1 = some bittt_node_rpmpmmpmpmmmpmStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage1SignData2 : List SignStep := (bittt_node_rpmpmmpmpmmmpmStage1.signs.drop 8).take 8
def bittt_node_rpmpmmpmpmmmpmStage1Facts2 : List SFact := bittt_node_rpmpmmpmpmmmpmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmpmStage1Facts1
theorem bittt_node_rpmpmmpmpmmmpmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts1 bittt_node_rpmpmmpmpmmmpmStage1SignData2 = some bittt_node_rpmpmmpmpmmmpmStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage1SignData3 : List SignStep := (bittt_node_rpmpmmpmpmmmpmStage1.signs.drop 16).take 8
def bittt_node_rpmpmmpmpmmmpmStage1Facts3 : List SFact := bittt_node_rpmpmmpmpmmmpmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmpmStage1Facts2
theorem bittt_node_rpmpmmpmpmmmpmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts2 bittt_node_rpmpmmpmpmmmpmStage1SignData3 = some bittt_node_rpmpmmpmpmmmpmStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage1SignData4 : List SignStep := (bittt_node_rpmpmmpmpmmmpmStage1.signs.drop 24).take 8
def bittt_node_rpmpmmpmpmmmpmStage1Facts4 : List SFact := bittt_node_rpmpmmpmpmmmpmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmpmStage1Facts3
theorem bittt_node_rpmpmmpmpmmmpmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts3 bittt_node_rpmpmmpmpmmmpmStage1SignData4 = some bittt_node_rpmpmmpmpmmmpmStage1Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage1SignData5 : List SignStep := (bittt_node_rpmpmmpmpmmmpmStage1.signs.drop 32).take 8
def bittt_node_rpmpmmpmpmmmpmStage1Facts5 : List SFact := bittt_node_rpmpmmpmpmmmpmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmpmStage1Facts4
theorem bittt_node_rpmpmmpmpmmmpmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts4 bittt_node_rpmpmmpmpmmmpmStage1SignData5 = some bittt_node_rpmpmmpmpmmmpmStage1Facts5 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage1SignData6 : List SignStep := (bittt_node_rpmpmmpmpmmmpmStage1.signs.drop 40).take 1
def bittt_node_rpmpmmpmpmmmpmStage1Facts6 : List SFact := bittt_node_rpmpmmpmpmmmpmStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmpmStage1Facts5
theorem bittt_node_rpmpmmpmpmmmpmStage1Signs6_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts5 bittt_node_rpmpmmpmpmmmpmStage1SignData6 = some bittt_node_rpmpmmpmpmmmpmStage1Facts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts0 bittt_node_rpmpmmpmpmmmpmStage1.signs = some bittt_node_rpmpmmpmpmmmpmStage1Facts6 := by
  let chunks := bittt_node_rpmpmmpmpmmmpmStage1SignData1 ++ (bittt_node_rpmpmmpmpmmmpmStage1SignData2 ++ (bittt_node_rpmpmmpmpmmmpmStage1SignData3 ++ (bittt_node_rpmpmmpmpmmmpmStage1SignData4 ++ (bittt_node_rpmpmmpmpmmmpmStage1SignData5 ++ (bittt_node_rpmpmmpmpmmmpmStage1SignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpmpmmmpmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts0 steps = some bittt_node_rpmpmmpmpmmmpmStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmpmmmpmStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmpmStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmpmStage1Signs3_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmpmStage1Signs4_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmpmStage1Signs5_checked (bittt_node_rpmpmmpmpmmmpmStage1Signs6_checked))))))

theorem bittt_node_rpmpmmpmpmmmpmStage1Seeds0_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Seeds1_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Seeds2_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Seeds3_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Seeds4_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Seeds5_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Seeds6_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Seeds7_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Seeds8_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmStage1.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Seeds9_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmStage1.area.seeds (72,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Seeds_checked : bittt_node_rpmpmmpmpmmmpmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmpmStage1Seeds0_checked, bittt_node_rpmpmmpmpmmmpmStage1Seeds1_checked, bittt_node_rpmpmmpmpmmmpmStage1Seeds2_checked, bittt_node_rpmpmmpmpmmmpmStage1Seeds3_checked, bittt_node_rpmpmmpmpmmmpmStage1Seeds4_checked, bittt_node_rpmpmmpmpmmmpmStage1Seeds5_checked, bittt_node_rpmpmmpmpmmmpmStage1Seeds6_checked, bittt_node_rpmpmmpmpmmmpmStage1Seeds7_checked, bittt_node_rpmpmmpmpmmmpmStage1Seeds8_checked, bittt_node_rpmpmmpmpmmmpmStage1Seeds9_checked]

def bittt_node_rpmpmmpmpmmmpmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (81157) 200000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (81157) 200000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (212246344191) 250000000000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (279) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (16870595039) 100000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (35051951771) 100000000000))⟩,
    ⟨128, true, ((mkRat (36421394989) 100000000000))⟩,
    ⟨129, true, ((mkRat (42413700719) 200000000000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (279) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (47368595597) 200000000000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (123795162001) 1000000000000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨259, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (657897809881) 1000000000000))⟩,
    ⟨13, false, ((mkRat (811109) 1000000))⟩,
    ⟨24, false, ((mkRat (811109) 1000000))⟩,
    ⟨34, false, ((mkRat (39484755399) 40000000000))⟩,
    ⟨37, false, ((mkRat (158632306909) 200000000000))⟩,
    ⟨38, false, ((mkRat (93785081897) 100000000000))⟩,
    ⟨47, false, ((mkRat (94116623491) 100000000000))⟩,
    ⟨48, false, ((mkRat (31705948849) 40000000000))⟩,
    ⟨49, false, ((mkRat (167967216679) 200000000000))⟩,
    ⟨78, false, ((mkRat (179034281773) 250000000000))⟩,
    ⟨89, false, ((mkRat (346125769737) 500000000000))⟩,
    ⟨147, false, ((mkRat (116287160697) 200000000000))⟩,
    ⟨345, false, ((mkRat (661232809503) 1000000000000))⟩,
    ⟨348, false, ((mkRat (135622322027) 200000000000))⟩,
    ⟨357, false, ((mkRat (24489135069) 40000000000))⟩,
    ⟨458, false, ((mkRat (615985769049) 1000000000000))⟩,
    ⟨36, false, ((mkRat (801119) 1000000))⟩,
    ⟨39, false, ((mkRat (565851) 1000000))⟩,
    ⟨35, true, ((mkRat (126357) 1000000))⟩,
    ⟨45, true, ((mkRat (32679) 250000))⟩,
    ⟨39, true, ((mkRat (211613) 1000000))⟩,
    ⟨134, true, ((mkRat (292337) 1000000))⟩,
    ⟨249, true, ((mkRat (25593) 125000))⟩,
    ⟨46, true, ((mkRat (137791) 1000000))⟩,
    ⟨267, true, ((mkRat (70139) 500000))⟩,
    ⟨489, true, ((mkRat (39979) 250000))⟩,
    ⟨135, true, ((mkRat (67597) 500000))⟩,
    ⟨159, true, ((mkRat (31103) 250000))⟩,
    ⟨126, true, ((mkRat (26319) 250000))⟩,
    ⟨136, true, ((mkRat (152307) 1000000))⟩,
    ⟨689, true, ((mkRat (4907) 50000))⟩,
    ⟨589, true, ((mkRat (126077) 1000000))⟩,
    ⟨356, true, ((mkRat (125071) 1000000))⟩,
    ⟨567, true, ((mkRat (10387) 100000))⟩,
    ⟨578, true, ((mkRat (140473) 1000000))⟩,
    ⟨245, true, ((mkRat (35381) 250000))⟩,
    ⟨479, true, ((mkRat (20663) 125000))⟩,
    ⟨36, false, ((mkRat (94541) 125000))⟩,
    ⟨36, true, ((mkRat (86107) 250000))⟩,
    ⟨37, true, ((mkRat (397613) 1000000))⟩,
    ⟨89, false, ((mkRat (316619) 500000))⟩,
    ⟨48, true, ((mkRat (323791) 1000000))⟩,
    ⟨67, true, ((mkRat (28987) 100000))⟩,
    ⟨78, true, ((mkRat (326473) 1000000))⟩,
    ⟨89, true, ((mkRat (312077) 1000000))⟩,
    ⟨134, true, ((mkRat (338307) 1000000))⟩,
    ⟨347, true, ((mkRat (43913) 125000))⟩,
    ⟨348, true, ((mkRat (86479) 250000))⟩,
    ⟨368, true, ((mkRat (14207) 50000))⟩,
    ⟨345, true, ((mkRat (337717) 1000000))⟩,
    ⟨356, true, ((mkRat (79507) 500000))⟩,
    ⟨459, true, ((mkRat (284401) 1000000))⟩,
    ⟨567, true, ((mkRat (7357) 50000))⟩,
    ⟨359, true, ((mkRat (22739) 200000))⟩,
    ⟨578, true, ((mkRat (43219) 250000))⟩,
    ⟨467, true, ((mkRat (57211) 500000))⟩,
    ⟨145, true, ((mkRat (123163) 1000000))⟩,
    ⟨39, false, ((mkRat (266387) 500000))⟩,
    ⟨235, true, ((mkRat (1702) 15625))⟩,
    ⟨678, true, ((mkRat (118853) 1000000))⟩,
    ⟨358, false, ((mkRat (682189) 1000000))⟩,
    ⟨457, false, ((mkRat (684643) 1000000))⟩,
    ⟨45, true, ((mkRat (149477) 1000000))⟩,
    ⟨345, false, ((mkRat (632713) 1000000))⟩,
    ⟨36, true, ((mkRat (471417) 1000000))⟩,
    ⟨356, true, ((mkRat (47647) 250000))⟩,
    ⟨569, true, ((mkRat (32449) 250000))⟩,
    ⟨16, true, ((mkRat (5559) 40000))⟩,
    ⟨46, true, ((mkRat (3669) 25000))⟩,
    ⟨368, false, ((mkRat (580689) 1000000))⟩,
    ⟨49, false, ((mkRat (82507) 100000))⟩,
    ⟨689, true, ((mkRat (31709) 250000))⟩,
    ⟨89, false, ((mkRat (124511) 200000))⟩,
    ⟨368, false, ((mkRat (288007) 500000))⟩,
    ⟨679, true, ((mkRat (25979) 250000))⟩,
    ⟨48, true, ((mkRat (8319) 25000))⟩,
    ⟨67, true, ((mkRat (16657) 50000))⟩,
    ⟨69, true, ((mkRat (78949) 250000))⟩,
    ⟨78, true, ((mkRat (89719) 250000))⟩,
    ⟨345, true, ((mkRat (94147) 250000))⟩,
    ⟨357, true, ((mkRat (59939) 200000))⟩,
    ⟨367, true, ((mkRat (72479) 250000))⟩,
    ⟨368, true, ((mkRat (78209) 250000))⟩,
    ⟨459, true, ((mkRat (78949) 250000))⟩,
    ⟨35, true, ((mkRat (919) 6250))⟩,
    ⟨45, true, ((mkRat (153381) 1000000))⟩,
    ⟨46, true, ((mkRat (147333) 1000000))⟩,
    ⟨489, true, ((mkRat (87809) 500000))⟩,
    ⟨135, true, ((mkRat (70867) 500000))⟩,
    ⟨589, true, ((mkRat (82669) 500000))⟩,
    ⟨159, true, ((mkRat (134811) 1000000))⟩,
    ⟨136, true, ((mkRat (35011) 200000))⟩,
    ⟨245, true, ((mkRat (148621) 1000000))⟩,
    ⟨578, true, ((mkRat (202599) 1000000))⟩,
    ⟨479, true, ((mkRat (8597) 50000))⟩,
    ⟨48, true, ((mkRat (333333) 1000000))⟩,
    ⟨78, true, ((mkRat (388599) 1000000))⟩,
    ⟨89, true, ((mkRat (175669) 500000))⟩,
    ⟨134, true, ((mkRat (72211) 200000))⟩,
    ⟨347, true, ((mkRat (17897) 50000))⟩,
    ⟨348, true, ((mkRat (180809) 500000))⟩,
    ⟨567, true, ((mkRat (7877) 50000))⟩,
    ⟨359, true, ((mkRat (114733) 1000000))⟩,
    ⟨467, true, ((mkRat (14851) 125000))⟩,
    ⟨169, true, ((mkRat (108011) 1000000))⟩,
    ⟨39, false, ((mkRat (493513) 1000000))⟩,
    ⟨235, true, ((mkRat (109213) 1000000))⟩,
    ⟨578, true, ((mkRat (10307) 50000))⟩,
    ⟨678, true, ((mkRat (126319) 1000000))⟩,
    ⟨45, true, ((mkRat (153467) 1000000))⟩,
    ⟨345, false, ((mkRat (312143) 500000))⟩,
    ⟨36, true, ((mkRat (471479) 1000000))⟩,
    ⟨356, true, ((mkRat (51141) 250000))⟩,
    ⟨569, true, ((mkRat (137179) 1000000))⟩,
    ⟨16, true, ((mkRat (27919) 200000))⟩,
    ⟨46, true, ((mkRat (29867) 200000))⟩,
    ⟨468, true, ((mkRat (11929) 125000))⟩,
    ⟨689, true, ((mkRat (66319) 500000))⟩,
    ⟨89, false, ((mkRat (154999) 250000))⟩,
    ⟨368, false, ((mkRat (35997) 62500))⟩,
    ⟨679, true, ((mkRat (52459) 500000))⟩,
    ⟨48, true, ((mkRat (337767) 1000000))⟩,
    ⟨67, true, ((mkRat (17177) 50000))⟩,
    ⟨69, true, ((mkRat (323179) 1000000))⟩,
    ⟨78, true, ((mkRat (19607) 50000))⟩,
    ⟨345, true, ((mkRat (97641) 250000))⟩,
    ⟨357, true, ((mkRat (300733) 1000000))⟩,
    ⟨367, true, ((mkRat (145459) 500000))⟩,
    ⟨368, true, ((mkRat (159319) 500000))⟩,
    ⟨458, true, ((mkRat (35179) 125000))⟩,
    ⟨459, true, ((mkRat (323179) 1000000))⟩,
    ⟨35, true, ((mkRat (74363) 500000))⟩,
    ⟨45, true, ((mkRat (77383) 500000))⟩,
    ⟨46, true, ((mkRat (149529) 1000000))⟩,
    ⟨468, true, ((mkRat (19159) 200000))⟩,
    ⟨489, true, ((mkRat (49247) 250000))⟩,
    ⟨135, true, ((mkRat (28411) 200000))⟩,
    ⟨589, true, ((mkRat (181927) 1000000))⟩,
    ⟨136, true, ((mkRat (17627) 100000))⟩,
    ⟨245, true, ((mkRat (75631) 500000))⟩,
    ⟨479, true, ((mkRat (173497) 1000000))⟩,
    ⟨269, true, ((mkRat (124533) 1000000))⟩,
    ⟨48, true, ((mkRat (84581) 250000))⟩,
    ⟨89, true, ((mkRat (367927) 1000000))⟩,
    ⟨134, true, ((mkRat (36227) 100000))⟩,
    ⟨347, true, ((mkRat (359497) 1000000))⟩,
    ⟨348, true, ((mkRat (95747) 250000))⟩,
    ⟨458, true, ((mkRat (56359) 200000))⟩,
    ⟨569, true, ((mkRat (70381) 500000))⟩,
    ⟨567, true, ((mkRat (159571) 1000000))⟩,
    ⟨359, true, ((mkRat (115119) 1000000))⟩,
    ⟨467, true, ((mkRat (749) 6250))⟩,
    ⟨169, true, ((mkRat (54113) 500000))⟩,
    ⟨39, false, ((mkRat (119231) 250000))⟩,
    ⟨689, true, ((mkRat (67113) 500000))⟩,
    ⟨45, true, ((mkRat (154849) 1000000))⟩,
    ⟨345, false, ((mkRat (619583) 1000000))⟩,
    ⟨36, true, ((mkRat (471493) 1000000))⟩,
    ⟨356, true, ((mkRat (12949) 62500))⟩,
    ⟨16, true, ((mkRat (139949) 1000000))⟩,
    ⟨46, true, ((mkRat (37669) 250000))⟩,
    ⟨468, true, ((mkRat (12473) 125000))⟩,
    ⟨89, false, ((mkRat (309981) 500000))⟩,
    ⟨368, false, ((mkRat (28797) 50000))⟩,
    ⟨679, true, ((mkRat (105153) 1000000))⟩,
    ⟨48, true, ((mkRat (17173) 50000))⟩,
    ⟨67, true, ((mkRat (345571) 1000000))⟩,
    ⟨69, true, ((mkRat (163381) 500000))⟩,
    ⟨345, true, ((mkRat (12287) 31250))⟩,
    ⟨357, true, ((mkRat (301119) 1000000))⟩,
    ⟨367, true, ((mkRat (291153) 1000000))⟩,
    ⟨458, true, ((mkRat (35723) 125000))⟩,
    ⟨35, true, ((mkRat (14931) 100000))⟩,
    ⟨45, true, ((mkRat (38907) 250000))⟩,
    ⟨46, true, ((mkRat (150793) 1000000))⟩,
    ⟨468, true, ((mkRat (100383) 1000000))⟩,
    ⟨489, true, ((mkRat (8283) 40000))⟩,
    ⟨689, true, ((mkRat (16933) 125000))⟩,
    ⟨135, true, ((mkRat (71117) 500000))⟩,
    ⟨136, true, ((mkRat (176637) 1000000))⟩,
    ⟨245, true, ((mkRat (75701) 500000))⟩,
    ⟨589, true, ((mkRat (38279) 200000))⟩,
    ⟨479, true, ((mkRat (2744) 15625))⟩,
    ⟨269, true, ((mkRat (125393) 1000000))⟩,
    ⟨48, true, ((mkRat (21511) 62500))⟩,
    ⟨89, true, ((mkRat (75479) 200000))⟩,
    ⟨134, true, ((mkRat (362637) 1000000))⟩,
    ⟨347, true, ((mkRat (22601) 62500))⟩,
    ⟨348, true, ((mkRat (15723) 40000))⟩,
    ⟨368, true, ((mkRat (40183) 125000))⟩,
    ⟨458, true, ((mkRat (286383) 1000000))⟩,
    ⟨569, true, ((mkRat (17693) 125000))⟩,
    ⟨567, true, ((mkRat (160009) 1000000))⟩,
    ⟨359, true, ((mkRat (5757) 50000))⟩,
    ⟨467, true, ((mkRat (7539) 62500))⟩,
    ⟨39, false, ((mkRat (7304) 15625))⟩,
    ⟨689, true, ((mkRat (6929) 50000))⟩,
    ⟨45, true, ((mkRat (31147) 200000))⟩,
    ⟨345, false, ((mkRat (12361) 20000))⟩,
    ⟨36, true, ((mkRat (29469) 62500))⟩,
    ⟨356, true, ((mkRat (103893) 500000))⟩,
    ⟨16, true, ((mkRat (28013) 200000))⟩,
    ⟨46, true, ((mkRat (151183) 1000000))⟩,
    ⟨468, true, ((mkRat (639) 6250))⟩,
    ⟨89, false, ((mkRat (123991) 200000))⟩,
    ⟨368, false, ((mkRat (575937) 1000000))⟩,
    ⟨48, true, ((mkRat (346423) 1000000))⟩,
    ⟨69, true, ((mkRat (40943) 125000))⟩,
    ⟨345, true, ((mkRat (196893) 500000))⟩,
    ⟨357, true, ((mkRat (15057) 50000))⟩,
    ⟨458, true, ((mkRat (3603) 12500))⟩,
    ⟨45, true, ((mkRat (78037) 500000))⟩,
    ⟨46, true, ((mkRat (75617) 500000))⟩,
    ⟨468, true, ((mkRat (102519) 1000000))⟩,
    ⟨489, true, ((mkRat (213153) 1000000))⟩,
    ⟨689, true, ((mkRat (140247) 1000000))⟩,
    ⟨135, true, ((mkRat (142327) 1000000))⟩,
    ⟨136, true, ((mkRat (44249) 250000))⟩,
    ⟨245, true, ((mkRat (37861) 250000))⟩,
    ⟨589, true, ((mkRat (196347) 1000000))⟩,
    ⟨479, true, ((mkRat (22077) 125000))⟩,
    ⟨48, true, ((mkRat (346753) 1000000))⟩,
    ⟨89, true, ((mkRat (382347) 1000000))⟩,
    ⟨134, true, ((mkRat (90749) 250000))⟩,
    ⟨347, true, ((mkRat (45327) 125000))⟩,
    ⟨348, true, ((mkRat (399153) 1000000))⟩,
    ⟨368, true, ((mkRat (326247) 1000000))⟩,
    ⟨458, true, ((mkRat (288519) 1000000))⟩,
    ⟨359, true, ((mkRat (57573) 500000))⟩,
    ⟨467, true, ((mkRat (120939) 1000000))⟩,
    ⟨39, false, ((mkRat (57813) 125000))⟩,
    ⟨689, true, ((mkRat (142227) 1000000))⟩,
    ⟨45, true, ((mkRat (39031) 250000))⟩,
    ⟨345, false, ((mkRat (308567) 500000))⟩,
    ⟨36, true, ((mkRat (471509) 1000000))⟩,
    ⟨356, true, ((mkRat (207949) 1000000))⟩,
    ⟨16, true, ((mkRat (28027) 200000))⟩,
    ⟨46, true, ((mkRat (75733) 500000))⟩,
    ⟨468, true, ((mkRat (103629) 1000000))⟩,
    ⟨89, false, ((mkRat (619953) 1000000))⟩,
    ⟨48, true, ((mkRat (69619) 200000))⟩,
    ⟨345, true, ((mkRat (393949) 1000000))⟩,
    ⟨357, true, ((mkRat (150573) 500000))⟩,
    ⟨368, true, ((mkRat (328227) 1000000))⟩,
    ⟨458, true, ((mkRat (289629) 1000000))⟩,
    ⟨45, true, ((mkRat (78163) 500000))⟩,
    ⟨46, true, ((mkRat (151497) 1000000))⟩,
    ⟨468, true, ((mkRat (103797) 1000000))⟩,
    ⟨689, true, ((mkRat (28607) 200000))⟩,
    ⟨489, true, ((mkRat (216431) 1000000))⟩,
    ⟨135, true, ((mkRat (142379) 1000000))⟩,
    ⟨136, true, ((mkRat (44293) 250000))⟩,
    ⟨245, true, ((mkRat (30297) 200000))⟩,
    ⟨589, true, ((mkRat (99479) 500000))⟩,
    ⟨479, true, ((mkRat (177219) 1000000))⟩,
    ⟨48, true, ((mkRat (174147) 500000))⟩,
    ⟨89, true, ((mkRat (192479) 500000))⟩,
    ⟨134, true, ((mkRat (90793) 250000))⟩,
    ⟨347, true, ((mkRat (363219) 1000000))⟩,
    ⟨348, true, ((mkRat (402431) 1000000))⟩,
    ⟨368, true, ((mkRat (65807) 200000))⟩,
    ⟨458, true, ((mkRat (289797) 1000000))⟩,
    ⟨359, true, ((mkRat (7197) 62500))⟩,
    ⟨467, true, ((mkRat (15141) 125000))⟩,
    ⟨39, false, ((mkRat (459893) 1000000))⟩,
    ⟨689, true, ((mkRat (3607) 25000))⟩,
    ⟨45, true, ((mkRat (31271) 200000))⟩,
    ⟨345, false, ((mkRat (616641) 1000000))⟩,
    ⟨36, true, ((mkRat (471511) 1000000))⟩,
    ⟨356, true, ((mkRat (208011) 1000000))⟩,
    ⟨16, true, ((mkRat (140173) 1000000))⟩,
    ⟨46, true, ((mkRat (75811) 500000))⟩,
    ⟨468, true, ((mkRat (104399) 1000000))⟩,
    ⟨48, true, ((mkRat (349021) 1000000))⟩,
    ⟨345, true, ((mkRat (394011) 1000000))⟩,
    ⟨357, true, ((mkRat (9411) 31250))⟩,
    ⟨368, true, ((mkRat (8257) 25000))⟩,
    ⟨458, true, ((mkRat (290399) 1000000))⟩,
    ⟨45, true, ((mkRat (31293) 200000))⟩,
    ⟨46, true, ((mkRat (151639) 1000000))⟩,
    ⟨468, true, ((mkRat (10449) 100000))⟩,
    ⟨689, true, ((mkRat (144791) 1000000))⟩,
    ⟨489, true, ((mkRat (218187) 1000000))⟩,
    ⟨135, true, ((mkRat (17801) 125000))⟩,
    ⟨136, true, ((mkRat (177277) 1000000))⟩,
    ⟨245, true, ((mkRat (30301) 200000))⟩,
    ⟨589, true, ((mkRat (200333) 1000000))⟩,
    ⟨479, true, ((mkRat (22193) 125000))⟩,
    ⟨48, true, ((mkRat (349129) 1000000))⟩,
    ⟨89, true, ((mkRat (386333) 1000000))⟩,
    ⟨134, true, ((mkRat (363277) 1000000))⟩,
    ⟨347, true, ((mkRat (45443) 125000))⟩,
    ⟨348, true, ((mkRat (404187) 1000000))⟩,
    ⟨368, true, ((mkRat (330791) 1000000))⟩,
    ⟨458, true, ((mkRat (29049) 100000))⟩,
    ⟨359, true, ((mkRat (23031) 200000))⟩,
    ⟨467, true, ((mkRat (121231) 1000000))⟩,
    ⟨39, false, ((mkRat (229259) 500000))⟩,
    ⟨689, true, ((mkRat (72743) 500000))⟩,
    ⟨45, true, ((mkRat (156481) 1000000))⟩,
    ⟨345, false, ((mkRat (308189) 500000))⟩,
    ⟨36, true, ((mkRat (471513) 1000000))⟩,
    ⟨356, true, ((mkRat (104021) 500000))⟩,
    ⟨16, true, ((mkRat (140193) 1000000))⟩,
    ⟨46, true, ((mkRat (75853) 500000))⟩,
    ⟨468, true, ((mkRat (104813) 1000000))⟩,
    ⟨48, true, ((mkRat (349519) 1000000))⟩,
    ⟨345, true, ((mkRat (197021) 500000))⟩,
    ⟨357, true, ((mkRat (60231) 200000))⟩,
    ⟨368, true, ((mkRat (165743) 500000))⟩,
    ⟨458, true, ((mkRat (290813) 1000000))⟩,
    ⟨45, true, ((mkRat (156539) 1000000))⟩,
    ⟨46, true, ((mkRat (75857) 500000))⟩,
    ⟨468, true, ((mkRat (52431) 500000))⟩,
    ⟨689, true, ((mkRat (36443) 250000))⟩,
    ⟨489, true, ((mkRat (219121) 1000000))⟩,
    ⟨135, true, ((mkRat (17803) 125000))⟩,
    ⟨136, true, ((mkRat (177333) 1000000))⟩,
    ⟨245, true, ((mkRat (151517) 1000000))⟩,
    ⟨589, true, ((mkRat (201059) 1000000))⟩,
    ⟨479, true, ((mkRat (88859) 500000))⟩,
    ⟨48, true, ((mkRat (43697) 125000))⟩,
    ⟨89, true, ((mkRat (387059) 1000000))⟩,
    ⟨134, true, ((mkRat (363333) 1000000))⟩,
    ⟨347, true, ((mkRat (181859) 500000))⟩,
    ⟨348, true, ((mkRat (405121) 1000000))⟩,
    ⟨368, true, ((mkRat (82943) 250000))⟩,
    ⟨458, true, ((mkRat (145431) 500000))⟩,
    ⟨359, true, ((mkRat (115157) 1000000))⟩,
    ⟨467, true, ((mkRat (24257) 200000))⟩,
    ⟨39, false, ((mkRat (7153) 15625))⟩,
    ⟨689, true, ((mkRat (146147) 1000000))⟩,
    ⟨45, true, ((mkRat (39137) 250000))⟩,
    ⟨345, false, ((mkRat (616237) 1000000))⟩,
    ⟨36, true, ((mkRat (235757) 500000))⟩,
    ⟨356, true, ((mkRat (104029) 500000))⟩,
    ⟨46, true, ((mkRat (151751) 1000000))⟩,
    ⟨468, true, ((mkRat (52517) 500000))⟩,
    ⟨48, true, ((mkRat (69957) 200000))⟩,
    ⟨345, true, ((mkRat (197029) 500000))⟩,
    ⟨357, true, ((mkRat (301157) 1000000))⟩,
    ⟨368, true, ((mkRat (332147) 1000000))⟩,
    ⟨458, true, ((mkRat (145517) 500000))⟩,
    ⟨45, true, ((mkRat (156579) 1000000))⟩,
    ⟨46, true, ((mkRat (30351) 200000))⟩,
    ⟨468, true, ((mkRat (5253) 50000))⟩,
    ⟨689, true, ((mkRat (73151) 500000))⟩,
    ⟨489, true, ((mkRat (6863) 31250))⟩,
    ⟨135, true, ((mkRat (4451) 31250))⟩,
    ⟨245, true, ((mkRat (151523) 1000000))⟩,
    ⟨589, true, ((mkRat (201443) 1000000))⟩,
    ⟨479, true, ((mkRat (177811) 1000000))⟩,
    ⟨48, true, ((mkRat (69963) 200000))⟩,
    ⟨89, true, ((mkRat (387443) 1000000))⟩,
    ⟨347, true, ((mkRat (363811) 1000000))⟩,
    ⟨348, true, ((mkRat (25351) 62500))⟩,
    ⟨368, true, ((mkRat (166151) 500000))⟩,
    ⟨458, true, ((mkRat (14553) 50000))⟩,
    ⟨359, true, ((mkRat (57579) 500000))⟩,
    ⟨467, true, ((mkRat (60657) 500000))⟩,
    ⟨39, false, ((mkRat (7147) 15625))⟩,
    ⟨689, true, ((mkRat (73251) 500000))⟩,
    ⟨45, true, ((mkRat (19573) 125000))⟩,
    ⟨345, false, ((mkRat (616163) 1000000))⟩,
    ⟨356, true, ((mkRat (208067) 1000000))⟩,
    ⟨46, true, ((mkRat (75887) 500000))⟩,
    ⟨468, true, ((mkRat (1643) 15625))⟩,
    ⟨48, true, ((mkRat (174963) 500000))⟩,
    ⟨345, true, ((mkRat (394067) 1000000))⟩,
    ⟨357, true, ((mkRat (150579) 500000))⟩,
    ⟨368, true, ((mkRat (166251) 500000))⟩,
    ⟨458, true, ((mkRat (18197) 62500))⟩,
    ⟨45, true, ((mkRat (783) 5000))⟩,
    ⟨46, true, ((mkRat (151777) 1000000))⟩,
    ⟨467, true, ((mkRat (60661) 500000))⟩,
    ⟨468, true, ((mkRat (52583) 500000))⟩,
    ⟨689, true, ((mkRat (18323) 125000))⟩,
    ⟨489, true, ((mkRat (109939) 500000))⟩,
    ⟨135, true, ((mkRat (35609) 250000))⟩,
    ⟨589, true, ((mkRat (201647) 1000000))⟩,
    ⟨479, true, ((mkRat (8893) 50000))⟩,
    ⟨147, true, ((mkRat (153661) 500000))⟩,
    ⟨347, true, ((mkRat (18193) 50000))⟩,
    ⟨348, true, ((mkRat (202939) 500000))⟩,
    ⟨368, true, ((mkRat (41573) 125000))⟩,
    ⟨458, true, ((mkRat (145583) 500000))⟩,
    ⟨467, true, ((mkRat (12133) 100000))⟩,
    ⟨345, false, ((mkRat (154031) 250000))⟩,
    ⟨356, true, ((mkRat (208071) 1000000))⟩,
    ⟨468, true, ((mkRat (52607) 500000))⟩]
theorem bittt_node_rpmpmmpmpmmmpmStage1Records_eq : bittt_node_rpmpmmpmpmmmpmStage1Records = bittt_node_rpmpmmpmpmmmpmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpmpmmmpmStage1Area0_checked :
    bittt_node_rpmpmmpmpmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Area1_checked :
    bittt_node_rpmpmmpmpmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Area2_checked :
    bittt_node_rpmpmmpmpmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Area3_checked :
    bittt_node_rpmpmmpmpmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Area4_checked :
    bittt_node_rpmpmmpmpmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Area5_checked :
    bittt_node_rpmpmmpmpmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Area6_checked :
    bittt_node_rpmpmmpmpmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Area7_checked :
    bittt_node_rpmpmmpmpmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Area8_checked :
    bittt_node_rpmpmmpmpmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Area9_checked :
    bittt_node_rpmpmmpmpmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Area10_checked :
    bittt_node_rpmpmmpmpmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Area11_checked :
    bittt_node_rpmpmmpmpmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Area12_checked :
    bittt_node_rpmpmmpmpmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Area13_checked :
    bittt_node_rpmpmmpmpmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Area14_checked :
    bittt_node_rpmpmmpmpmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Area15_checked :
    bittt_node_rpmpmmpmpmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Area16_checked :
    bittt_node_rpmpmmpmpmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Area17_checked :
    bittt_node_rpmpmmpmpmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Area18_checked :
    bittt_node_rpmpmmpmpmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Area19_checked :
    bittt_node_rpmpmmpmpmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Area20_checked :
    bittt_node_rpmpmmpmpmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Area21_checked :
    bittt_node_rpmpmmpmpmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Area22_checked :
    bittt_node_rpmpmmpmpmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Area23_checked :
    bittt_node_rpmpmmpmpmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Area24_checked :
    bittt_node_rpmpmmpmpmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Area25_checked :
    bittt_node_rpmpmmpmpmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Area26_checked :
    bittt_node_rpmpmmpmpmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Area27_checked :
    bittt_node_rpmpmmpmpmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Area28_checked :
    bittt_node_rpmpmmpmpmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Area29_checked :
    bittt_node_rpmpmmpmpmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Area30_checked :
    bittt_node_rpmpmmpmpmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Area31_checked :
    bittt_node_rpmpmmpmpmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records (372,2) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Area_checked :
    bittt_node_rpmpmmpmpmmmpmStage1.area.check .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpmpmmmpmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 2)] bittt_node_rpmpmmpmpmmmpmStage1Records_eq (by decide +kernel) bittt_node_rpmpmmpmpmmmpmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmpmStage1Area0_checked, bittt_node_rpmpmmpmpmmmpmStage1Area1_checked, bittt_node_rpmpmmpmpmmmpmStage1Area2_checked, bittt_node_rpmpmmpmpmmmpmStage1Area3_checked, bittt_node_rpmpmmpmpmmmpmStage1Area4_checked, bittt_node_rpmpmmpmpmmmpmStage1Area5_checked, bittt_node_rpmpmmpmpmmmpmStage1Area6_checked, bittt_node_rpmpmmpmpmmmpmStage1Area7_checked, bittt_node_rpmpmmpmpmmmpmStage1Area8_checked, bittt_node_rpmpmmpmpmmmpmStage1Area9_checked, bittt_node_rpmpmmpmpmmmpmStage1Area10_checked, bittt_node_rpmpmmpmpmmmpmStage1Area11_checked, bittt_node_rpmpmmpmpmmmpmStage1Area12_checked, bittt_node_rpmpmmpmpmmmpmStage1Area13_checked, bittt_node_rpmpmmpmpmmmpmStage1Area14_checked, bittt_node_rpmpmmpmpmmmpmStage1Area15_checked, bittt_node_rpmpmmpmpmmmpmStage1Area16_checked, bittt_node_rpmpmmpmpmmmpmStage1Area17_checked, bittt_node_rpmpmmpmpmmmpmStage1Area18_checked, bittt_node_rpmpmmpmpmmmpmStage1Area19_checked, bittt_node_rpmpmmpmpmmmpmStage1Area20_checked, bittt_node_rpmpmmpmpmmmpmStage1Area21_checked, bittt_node_rpmpmmpmpmmmpmStage1Area22_checked, bittt_node_rpmpmmpmpmmmpmStage1Area23_checked, bittt_node_rpmpmmpmpmmmpmStage1Area24_checked, bittt_node_rpmpmmpmpmmmpmStage1Area25_checked, bittt_node_rpmpmmpmpmmmpmStage1Area26_checked, bittt_node_rpmpmmpmpmmmpmStage1Area27_checked, bittt_node_rpmpmmpmpmmmpmStage1Area28_checked, bittt_node_rpmpmmpmpmmmpmStage1Area29_checked, bittt_node_rpmpmmpmpmmmpmStage1Area30_checked, bittt_node_rpmpmmpmpmmmpmStage1Area31_checked]

theorem bittt_node_rpmpmmpmpmmmpmStage1Factors0_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Factors1_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Factors2_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Factors_checked : bittt_node_rpmpmmpmpmmmpmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmpmStage1Factors0_checked, bittt_node_rpmpmmpmpmmmpmStage1Factors1_checked, bittt_node_rpmpmmpmpmmmpmStage1Factors2_checked]

def bittt_node_rpmpmmpmpmmmpmStage1CutData1 : List Cut := (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpmpmmmpmStage1CutBox1 : Box := [((mkRat (81157) 200000), (mkRat (811109) 1000000)), ((mkRat (81157) 200000), (mkRat (811109) 1000000)), ((mkRat (114657) 1000000), (mkRat (194303) 500000)), ((mkRat (114657) 1000000), (mkRat (194303) 500000)), ((mkRat (199623) 1000000), (mkRat (513093) 1000000)), ((mkRat (194713) 1000000), (mkRat (125847) 250000)), ((mkRat (240717) 1000000), (mkRat (293311) 500000)), ((mkRat (32531) 62500), (mkRat (878071) 1000000)), ((mkRat (752833) 1000000), 1), ((mkRat (259191) 500000), (mkRat (43921) 50000)), ((mkRat (273797) 500000), (mkRat (175647) 200000)), ((mkRat (151357) 200000), 1), ((mkRat (146517) 200000), (mkRat (439211) 500000)), ((mkRat (339979) 1000000), (mkRat (720187) 1000000))]
theorem bittt_node_rpmpmmpmpmmmpmStage1Cut1_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1CutData1 = some bittt_node_rpmpmmpmpmmmpmStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage1CutData2 : List Cut := (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpmpmmmpmStage1CutBox2 : Box := [((mkRat (205183) 500000), (mkRat (15977) 20000)), ((mkRat (81157) 200000), (mkRat (811109) 1000000)), ((mkRat (114657) 1000000), (mkRat (194303) 500000)), ((mkRat (114657) 1000000), (mkRat (194303) 500000)), ((mkRat (199623) 1000000), (mkRat (513093) 1000000)), ((mkRat (194713) 1000000), (mkRat (125847) 250000)), ((mkRat (240717) 1000000), (mkRat (293311) 500000)), ((mkRat (32531) 62500), (mkRat (878071) 1000000)), ((mkRat (752833) 1000000), 1), ((mkRat (262819) 500000), (mkRat (175641) 200000)), ((mkRat (286549) 500000), (mkRat (175647) 200000)), ((mkRat (151357) 200000), 1), ((mkRat (146517) 200000), (mkRat (439211) 500000)), ((mkRat (339979) 1000000), (mkRat (720187) 1000000))]
theorem bittt_node_rpmpmmpmpmmmpmStage1Cut2_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage1CutBox1 bittt_node_rpmpmmpmpmmmpmStage1CutData2 = some bittt_node_rpmpmmpmpmmmpmStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage1CutData3 : List Cut := (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpmpmmmpmStage1CutBox3 : Box := [((mkRat (205183) 500000), (mkRat (15977) 20000)), ((mkRat (417899) 1000000), (mkRat (811109) 1000000)), ((mkRat (114657) 1000000), (mkRat (194303) 500000)), ((mkRat (114657) 1000000), (mkRat (194303) 500000)), ((mkRat (199623) 1000000), (mkRat (496991) 1000000)), ((mkRat (194713) 1000000), (mkRat (487587) 1000000)), ((mkRat (240717) 1000000), (mkRat (293311) 500000)), ((mkRat (32531) 62500), (mkRat (86221) 100000)), ((mkRat (752833) 1000000), 1), ((mkRat (262819) 500000), (mkRat (175641) 200000)), ((mkRat (286549) 500000), (mkRat (175647) 200000)), ((mkRat (151357) 200000), 1), ((mkRat (146517) 200000), (mkRat (878201) 1000000)), ((mkRat (339979) 1000000), (mkRat (720187) 1000000))]
theorem bittt_node_rpmpmmpmpmmmpmStage1Cut3_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage1CutBox2 bittt_node_rpmpmmpmpmmmpmStage1CutData3 = some bittt_node_rpmpmmpmpmmmpmStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage1CutData4 : List Cut := (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpmpmmmpmStage1CutBox4 : Box := [((mkRat (205183) 500000), (mkRat (15977) 20000)), ((mkRat (417899) 1000000), (mkRat (811109) 1000000)), ((mkRat (114657) 1000000), (mkRat (194303) 500000)), ((mkRat (114657) 1000000), (mkRat (194303) 500000)), ((mkRat (6451) 31250), (mkRat (496991) 1000000)), ((mkRat (197929) 1000000), (mkRat (487587) 1000000)), ((mkRat (122341) 500000), (mkRat (293311) 500000)), ((mkRat (32531) 62500), (mkRat (86221) 100000)), ((mkRat (752833) 1000000), 1), ((mkRat (262819) 500000), (mkRat (175641) 200000)), ((mkRat (286549) 500000), (mkRat (175647) 200000)), ((mkRat (151357) 200000), 1), ((mkRat (146517) 200000), (mkRat (878201) 1000000)), ((mkRat (683) 2000), (mkRat (712043) 1000000))]
theorem bittt_node_rpmpmmpmpmmmpmStage1Cut4_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage1CutBox3 bittt_node_rpmpmmpmpmmmpmStage1CutData4 = some bittt_node_rpmpmmpmpmmmpmStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage1CutData5 : List Cut := (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpmpmmmpmStage1CutBox5 : Box := [((mkRat (417899) 1000000), (mkRat (15977) 20000)), ((mkRat (417899) 1000000), (mkRat (15977) 20000)), ((mkRat (114657) 1000000), (mkRat (194303) 500000)), ((mkRat (114657) 1000000), (mkRat (194303) 500000)), ((mkRat (6451) 31250), (mkRat (496991) 1000000)), ((mkRat (197929) 1000000), (mkRat (487587) 1000000)), ((mkRat (122341) 500000), (mkRat (113401) 200000)), ((mkRat (53157) 100000), (mkRat (86221) 100000)), ((mkRat (752833) 1000000), 1), ((mkRat (262819) 500000), (mkRat (175641) 200000)), ((mkRat (286549) 500000), (mkRat (175647) 200000)), ((mkRat (151357) 200000), 1), ((mkRat (146631) 200000), (mkRat (878201) 1000000)), ((mkRat (683) 2000), (mkRat (712043) 1000000))]
theorem bittt_node_rpmpmmpmpmmmpmStage1Cut5_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage1CutBox4 bittt_node_rpmpmmpmpmmmpmStage1CutData5 = some bittt_node_rpmpmmpmpmmmpmStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage1CutData6 : List Cut := (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpmpmmmpmStage1CutBox6 : Box := [((mkRat (417899) 1000000), (mkRat (15977) 20000)), ((mkRat (417899) 1000000), (mkRat (15977) 20000)), ((mkRat (116417) 1000000), (mkRat (96951) 250000)), ((mkRat (114657) 1000000), (mkRat (96951) 250000)), ((mkRat (6451) 31250), (mkRat (496991) 1000000)), ((mkRat (197929) 1000000), (mkRat (487587) 1000000)), ((mkRat (122341) 500000), (mkRat (113401) 200000)), ((mkRat (53157) 100000), (mkRat (86221) 100000)), ((mkRat (752833) 1000000), 1), ((mkRat (262819) 500000), (mkRat (175641) 200000)), ((mkRat (286549) 500000), (mkRat (878201) 1000000)), ((mkRat (380359) 500000), 1), ((mkRat (146631) 200000), (mkRat (878201) 1000000)), ((mkRat (683) 2000), (mkRat (712043) 1000000))]
theorem bittt_node_rpmpmmpmpmmmpmStage1Cut6_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage1CutBox5 bittt_node_rpmpmmpmpmmmpmStage1CutData6 = some bittt_node_rpmpmmpmpmmmpmStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage1CutData7 : List Cut := (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpmpmmmpmStage1CutBox7 : Box := [((mkRat (417899) 1000000), (mkRat (15977) 20000)), ((mkRat (417899) 1000000), (mkRat (15977) 20000)), ((mkRat (116417) 1000000), (mkRat (96951) 250000)), ((mkRat (116417) 1000000), (mkRat (96951) 250000)), ((mkRat (6451) 31250), (mkRat (496991) 1000000)), ((mkRat (197929) 1000000), (mkRat (487587) 1000000)), ((mkRat (122341) 500000), (mkRat (113401) 200000)), ((mkRat (53157) 100000), (mkRat (86221) 100000)), ((mkRat (188567) 250000), 1), ((mkRat (528217) 1000000), (mkRat (175641) 200000)), ((mkRat (575771) 1000000), (mkRat (877919) 1000000)), ((mkRat (380359) 500000), 1), ((mkRat (146631) 200000), (mkRat (878201) 1000000)), ((mkRat (683) 2000), (mkRat (712043) 1000000))]
theorem bittt_node_rpmpmmpmpmmmpmStage1Cut7_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage1CutBox6 bittt_node_rpmpmmpmpmmmpmStage1CutData7 = some bittt_node_rpmpmmpmpmmmpmStage1CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage1CutData8 : List Cut := (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpmpmmmpmStage1CutBox8 : Box := [((mkRat (211941) 500000), (mkRat (796859) 1000000)), ((mkRat (53741) 125000), (mkRat (15977) 20000)), ((mkRat (116417) 1000000), (mkRat (96951) 250000)), ((mkRat (116417) 1000000), (mkRat (96951) 250000)), ((mkRat (6451) 31250), (mkRat (483719) 1000000)), ((mkRat (197929) 1000000), (mkRat (487587) 1000000)), ((mkRat (122341) 500000), (mkRat (113401) 200000)), ((mkRat (53157) 100000), (mkRat (86221) 100000)), ((mkRat (188567) 250000), 1), ((mkRat (528217) 1000000), (mkRat (877873) 1000000)), ((mkRat (575771) 1000000), (mkRat (877919) 1000000)), ((mkRat (380359) 500000), 1), ((mkRat (146631) 200000), (mkRat (878201) 1000000)), ((mkRat (683) 2000), (mkRat (712043) 1000000))]
theorem bittt_node_rpmpmmpmpmmmpmStage1Cut8_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage1CutBox7 bittt_node_rpmpmmpmpmmmpmStage1CutData8 = some bittt_node_rpmpmmpmpmmmpmStage1CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage1CutData9 : List Cut := (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpmpmmmpmStage1CutBox9 : Box := [((mkRat (211941) 500000), (mkRat (796859) 1000000)), ((mkRat (53741) 125000), (mkRat (15977) 20000)), ((mkRat (116417) 1000000), (mkRat (96951) 250000)), ((mkRat (116417) 1000000), (mkRat (96951) 250000)), ((mkRat (6451) 31250), (mkRat (483719) 1000000)), ((mkRat (197929) 1000000), (mkRat (18981) 40000)), ((mkRat (122341) 500000), (mkRat (113401) 200000)), ((mkRat (53157) 100000), (mkRat (430917) 500000)), ((mkRat (188567) 250000), 1), ((mkRat (528217) 1000000), (mkRat (877873) 1000000)), ((mkRat (575771) 1000000), (mkRat (877919) 1000000)), ((mkRat (380359) 500000), 1), ((mkRat (146631) 200000), (mkRat (438933) 500000)), ((mkRat (85951) 250000), (mkRat (355629) 500000))]
theorem bittt_node_rpmpmmpmpmmmpmStage1Cut9_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage1CutBox8 bittt_node_rpmpmmpmpmmmpmStage1CutData9 = some bittt_node_rpmpmmpmpmmmpmStage1CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage1CutData10 : List Cut := (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpmpmmmpmStage1CutBox10 : Box := [((mkRat (211941) 500000), (mkRat (796859) 1000000)), ((mkRat (53741) 125000), (mkRat (15977) 20000)), ((mkRat (116417) 1000000), (mkRat (96951) 250000)), ((mkRat (116417) 1000000), (mkRat (96951) 250000)), ((mkRat (13083) 62500), (mkRat (483719) 1000000)), ((mkRat (5051) 25000), (mkRat (18981) 40000)), ((mkRat (3873) 15625), (mkRat (113401) 200000)), ((mkRat (542743) 1000000), (mkRat (430917) 500000)), ((mkRat (188567) 250000), 1), ((mkRat (528217) 1000000), (mkRat (877873) 1000000)), ((mkRat (575771) 1000000), (mkRat (877919) 1000000)), ((mkRat (380359) 500000), 1), ((mkRat (91753) 125000), (mkRat (438933) 500000)), ((mkRat (85951) 250000), (mkRat (355629) 500000))]
theorem bittt_node_rpmpmmpmpmmmpmStage1Cut10_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage1CutBox9 bittt_node_rpmpmmpmpmmmpmStage1CutData10 = some bittt_node_rpmpmmpmpmmmpmStage1CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage1CutData11 : List Cut := (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmpmpmmmpmStage1CutBox11 : Box := [((mkRat (53741) 125000), (mkRat (796859) 1000000)), ((mkRat (53741) 125000), (mkRat (796859) 1000000)), ((mkRat (116417) 1000000), (mkRat (48323) 125000)), ((mkRat (116417) 1000000), (mkRat (48323) 125000)), ((mkRat (13083) 62500), (mkRat (483719) 1000000)), ((mkRat (5051) 25000), (mkRat (18981) 40000)), ((mkRat (3873) 15625), (mkRat (564693) 1000000)), ((mkRat (542743) 1000000), (mkRat (430917) 500000)), ((mkRat (188567) 250000), 1), ((mkRat (528217) 1000000), (mkRat (877873) 1000000)), ((mkRat (575771) 1000000), (mkRat (877919) 1000000)), ((mkRat (380359) 500000), 1), ((mkRat (91753) 125000), (mkRat (438933) 500000)), ((mkRat (85951) 250000), (mkRat (355629) 500000))]
theorem bittt_node_rpmpmmpmpmmmpmStage1Cut11_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage1CutBox10 bittt_node_rpmpmmpmpmmmpmStage1CutData11 = some bittt_node_rpmpmmpmpmmmpmStage1CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage1CutData12 : List Cut := (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmpmpmmmpmStage1CutBox12 : Box := [((mkRat (53741) 125000), (mkRat (796859) 1000000)), ((mkRat (53741) 125000), (mkRat (796859) 1000000)), ((mkRat (29177) 250000), (mkRat (48323) 125000)), ((mkRat (29177) 250000), (mkRat (48323) 125000)), ((mkRat (13083) 62500), (mkRat (483719) 1000000)), ((mkRat (5051) 25000), (mkRat (18981) 40000)), ((mkRat (3873) 15625), (mkRat (564693) 1000000)), ((mkRat (542743) 1000000), (mkRat (430917) 500000)), ((mkRat (755493) 1000000), 1), ((mkRat (528217) 1000000), (mkRat (877873) 1000000)), ((mkRat (575771) 1000000), (mkRat (438933) 500000)), ((mkRat (761197) 1000000), 1), ((mkRat (91753) 125000), (mkRat (438933) 500000)), ((mkRat (85951) 250000), (mkRat (355629) 500000))]
theorem bittt_node_rpmpmmpmpmmmpmStage1Cut12_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage1CutBox11 bittt_node_rpmpmmpmpmmmpmStage1CutData12 = some bittt_node_rpmpmmpmpmmmpmStage1CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage1CutData13 : List Cut := (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmpmpmmmpmStage1CutBox13 : Box := [((mkRat (53741) 125000), (mkRat (159211) 200000)), ((mkRat (53741) 125000), (mkRat (796859) 1000000)), ((mkRat (29177) 250000), (mkRat (48323) 125000)), ((mkRat (29177) 250000), (mkRat (48323) 125000)), ((mkRat (13083) 62500), (mkRat (483719) 1000000)), ((mkRat (5051) 25000), (mkRat (18981) 40000)), ((mkRat (3873) 15625), (mkRat (564693) 1000000)), ((mkRat (542743) 1000000), (mkRat (430917) 500000)), ((mkRat (755493) 1000000), 1), ((mkRat (132161) 250000), (mkRat (877811) 1000000)), ((mkRat (288107) 500000), (mkRat (877819) 1000000)), ((mkRat (761197) 1000000), 1), ((mkRat (91753) 125000), (mkRat (438933) 500000)), ((mkRat (85951) 250000), (mkRat (355629) 500000))]
theorem bittt_node_rpmpmmpmpmmmpmStage1Cut13_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage1CutBox12 bittt_node_rpmpmmpmpmmmpmStage1CutData13 = some bittt_node_rpmpmmpmpmmmpmStage1CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage1CutData14 : List Cut := (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmpmpmmmpmStage1CutBox14 : Box := [((mkRat (432313) 1000000), (mkRat (159211) 200000)), ((mkRat (437087) 1000000), (mkRat (796859) 1000000)), ((mkRat (29177) 250000), (mkRat (48323) 125000)), ((mkRat (29177) 250000), (mkRat (48323) 125000)), ((mkRat (13083) 62500), (mkRat (477789) 1000000)), ((mkRat (5051) 25000), (mkRat (47023) 100000)), ((mkRat (3873) 15625), (mkRat (564693) 1000000)), ((mkRat (542743) 1000000), (mkRat (861763) 1000000)), ((mkRat (755493) 1000000), 1), ((mkRat (132161) 250000), (mkRat (877811) 1000000)), ((mkRat (288107) 500000), (mkRat (877819) 1000000)), ((mkRat (761197) 1000000), 1), ((mkRat (91753) 125000), (mkRat (438933) 500000)), ((mkRat (85951) 250000), (mkRat (355629) 500000))]
theorem bittt_node_rpmpmmpmpmmmpmStage1Cut14_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage1CutBox13 bittt_node_rpmpmmpmpmmmpmStage1CutData14 = some bittt_node_rpmpmmpmpmmmpmStage1CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage1CutData15 : List Cut := (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.updates.drop 70).take 5
def bittt_node_rpmpmmpmpmmmpmStage1CutBox15 : Box := [((mkRat (432313) 1000000), (mkRat (159211) 200000)), ((mkRat (437087) 1000000), (mkRat (796859) 1000000)), ((mkRat (29177) 250000), (mkRat (48323) 125000)), ((mkRat (29177) 250000), (mkRat (48323) 125000)), ((mkRat (13083) 62500), (mkRat (477789) 1000000)), ((mkRat (5051) 25000), (mkRat (47023) 100000)), ((mkRat (2493) 10000), (mkRat (564693) 1000000)), ((mkRat (542743) 1000000), (mkRat (861763) 1000000)), ((mkRat (755493) 1000000), 1), ((mkRat (132161) 250000), (mkRat (877811) 1000000)), ((mkRat (288107) 500000), (mkRat (877819) 1000000)), ((mkRat (761197) 1000000), 1), ((mkRat (91753) 125000), (mkRat (438841) 500000)), ((mkRat (172093) 500000), (mkRat (71111) 100000))]
theorem bittt_node_rpmpmmpmpmmmpmStage1Cut15_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage1CutBox14 bittt_node_rpmpmmpmpmmmpmStage1CutData15 = some bittt_node_rpmpmmpmpmmmpmStage1CutBox15 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage1CutData16 : List Cut := (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.updates.drop 75).take 5
def bittt_node_rpmpmmpmpmmmpmStage1CutBox16 : Box := [((mkRat (432313) 1000000), (mkRat (159211) 200000)), ((mkRat (437087) 1000000), (mkRat (796859) 1000000)), ((mkRat (29177) 250000), (mkRat (48323) 125000)), ((mkRat (29177) 250000), (mkRat (48323) 125000)), ((mkRat (210351) 1000000), (mkRat (477789) 1000000)), ((mkRat (203659) 1000000), (mkRat (47023) 100000)), ((mkRat (2493) 10000), (mkRat (563631) 1000000)), ((mkRat (34333) 62500), (mkRat (861763) 1000000)), ((mkRat (755493) 1000000), 1), ((mkRat (132161) 250000), (mkRat (877811) 1000000)), ((mkRat (288107) 500000), (mkRat (877819) 1000000)), ((mkRat (761197) 1000000), 1), ((mkRat (734169) 1000000), (mkRat (438841) 500000)), ((mkRat (172093) 500000), (mkRat (71111) 100000))]
theorem bittt_node_rpmpmmpmpmmmpmStage1Cut16_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage1CutBox15 bittt_node_rpmpmmpmpmmmpmStage1CutData16 = some bittt_node_rpmpmmpmpmmmpmStage1CutBox16 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmStage1CutData17 : List Cut := (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.updates.drop 80).take 5
def bittt_node_rpmpmmpmpmmmpmStage1CutBox17 : Box := [((mkRat (437087) 1000000), (mkRat (159211) 200000)), ((mkRat (437087) 1000000), (mkRat (159211) 200000)), ((mkRat (29177) 250000), (mkRat (193191) 500000)), ((mkRat (29177) 250000), (mkRat (193191) 500000)), ((mkRat (210351) 1000000), (mkRat (477789) 1000000)), ((mkRat (203659) 1000000), (mkRat (47023) 100000)), ((mkRat (2493) 10000), (mkRat (563631) 1000000)), ((mkRat (34333) 62500), (mkRat (861763) 1000000)), ((mkRat (755493) 1000000), 1), ((mkRat (132161) 250000), (mkRat (877811) 1000000)), ((mkRat (288107) 500000), (mkRat (877809) 1000000)), ((mkRat (761197) 1000000), 1), ((mkRat (734169) 1000000), (mkRat (438841) 500000)), ((mkRat (172093) 500000), (mkRat (71111) 100000))]
theorem bittt_node_rpmpmmpmpmmmpmStage1Cut17_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage1CutBox16 bittt_node_rpmpmmpmpmmmpmStage1CutData17 = some bittt_node_rpmpmmpmpmmmpmStage1CutBox17 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1.coordinate.updates = some bittt_node_rpmpmmpmpmmmpmStage1.coordinate.final := by
  let chunks := bittt_node_rpmpmmpmpmmmpmStage1CutData1 ++ (bittt_node_rpmpmmpmpmmmpmStage1CutData2 ++ (bittt_node_rpmpmmpmpmmmpmStage1CutData3 ++ (bittt_node_rpmpmmpmpmmmpmStage1CutData4 ++ (bittt_node_rpmpmmpmpmmmpmStage1CutData5 ++ (bittt_node_rpmpmmpmpmmmpmStage1CutData6 ++ (bittt_node_rpmpmmpmpmmmpmStage1CutData7 ++ (bittt_node_rpmpmmpmpmmmpmStage1CutData8 ++ (bittt_node_rpmpmmpmpmmmpmStage1CutData9 ++ (bittt_node_rpmpmmpmpmmmpmStage1CutData10 ++ (bittt_node_rpmpmmpmpmmmpmStage1CutData11 ++ (bittt_node_rpmpmmpmpmmmpmStage1CutData12 ++ (bittt_node_rpmpmmpmpmmmpmStage1CutData13 ++ (bittt_node_rpmpmmpmpmmmpmStage1CutData14 ++ (bittt_node_rpmpmmpmpmmmpmStage1CutData15 ++ (bittt_node_rpmpmmpmpmmmpmStage1CutData16 ++ (bittt_node_rpmpmmpmpmmmpmStage1CutData17))))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpmpmmmpmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpmpmmmpmStage1CutBox17 = bittt_node_rpmpmmpmpmmmpmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage1Input updates = some bittt_node_rpmpmmpmpmmmpmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpmpmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpmpmmmpmStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmpmStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmpmStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmpmStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmpmStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmpmStage1Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmpmStage1Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmpmStage1Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmpmStage1Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmpmStage1Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmpmStage1Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmpmStage1Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmpmStage1Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmpmStage1Cut14_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmpmStage1Cut15_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmpmStage1Cut16_checked (bittt_node_rpmpmmpmpmmmpmStage1Cut17_checked))))))))))))))))))

theorem bittt_node_rpmpmmpmpmmmpmStage1Coordinate_checked :
    bittt_node_rpmpmmpmpmmmpmStage1.coordinate.check .bittt bittt_node_rpmpmmpmpmmmpmStage1Input bittt_node_rpmpmmpmpmmmpmStage1Facts6 bittt_node_rpmpmmpmpmmmpmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpmpmmmpmStage1Factors_checked bittt_node_rpmpmmpmpmmmpmStage1Cuts_checked

theorem bittt_node_rpmpmmpmpmmmpmStage1_checked : bittt_node_rpmpmmpmpmmmpmStage1.check .bittt bittt_node_rpmpmmpmpmmmpmStage1Input (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpmpmmmpmStage1Signs_checked bittt_node_rpmpmmpmpmmmpmStage1Area_checked (bittt_node_rpmpmmpmpmmmpmStage1Records_eq ▸ bittt_node_rpmpmmpmpmmmpmStage1Coordinate_checked)

def bittt_node_rpmpmmpmpmmmpmEndInput : Box := [((mkRat (437087) 1000000), (mkRat (159211) 200000)), ((mkRat (437087) 1000000), (mkRat (159211) 200000)), ((mkRat (29177) 250000), (mkRat (193191) 500000)), ((mkRat (29177) 250000), (mkRat (193191) 500000)), ((mkRat (210351) 1000000), (mkRat (477789) 1000000)), ((mkRat (203659) 1000000), (mkRat (47023) 100000)), ((mkRat (2493) 10000), (mkRat (563631) 1000000)), ((mkRat (34333) 62500), (mkRat (861763) 1000000)), ((mkRat (755493) 1000000), 1), ((mkRat (132161) 250000), (mkRat (877811) 1000000)), ((mkRat (288107) 500000), (mkRat (877809) 1000000)), ((mkRat (761197) 1000000), 1), ((mkRat (734169) 1000000), (mkRat (438841) 500000)), ((mkRat (172093) 500000), (mkRat (71111) 100000))]

def bittt_node_rpmpmmpmpmmmpmEndFacts0 : List SFact := (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))

def bittt_node_rpmpmmpmpmmmpmEndSignData1 : List SignStep := (bittt_node_rpmpmmpmpmmmpmEnd.signs.drop 0).take 8
def bittt_node_rpmpmmpmpmmmpmEndFacts1 : List SFact := bittt_node_rpmpmmpmpmmmpmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmpmEndFacts0
theorem bittt_node_rpmpmmpmpmmmpmEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts0 bittt_node_rpmpmmpmpmmmpmEndSignData1 = some bittt_node_rpmpmmpmpmmmpmEndFacts1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmEndSignData2 : List SignStep := (bittt_node_rpmpmmpmpmmmpmEnd.signs.drop 8).take 8
def bittt_node_rpmpmmpmpmmmpmEndFacts2 : List SFact := bittt_node_rpmpmmpmpmmmpmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmpmEndFacts1
theorem bittt_node_rpmpmmpmpmmmpmEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts1 bittt_node_rpmpmmpmpmmmpmEndSignData2 = some bittt_node_rpmpmmpmpmmmpmEndFacts2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmEndSignData3 : List SignStep := (bittt_node_rpmpmmpmpmmmpmEnd.signs.drop 16).take 8
def bittt_node_rpmpmmpmpmmmpmEndFacts3 : List SFact := bittt_node_rpmpmmpmpmmmpmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmpmEndFacts2
theorem bittt_node_rpmpmmpmpmmmpmEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts2 bittt_node_rpmpmmpmpmmmpmEndSignData3 = some bittt_node_rpmpmmpmpmmmpmEndFacts3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmEndSignData4 : List SignStep := (bittt_node_rpmpmmpmpmmmpmEnd.signs.drop 24).take 8
def bittt_node_rpmpmmpmpmmmpmEndFacts4 : List SFact := bittt_node_rpmpmmpmpmmmpmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmpmEndFacts3
theorem bittt_node_rpmpmmpmpmmmpmEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts3 bittt_node_rpmpmmpmpmmmpmEndSignData4 = some bittt_node_rpmpmmpmpmmmpmEndFacts4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmEndSignData5 : List SignStep := (bittt_node_rpmpmmpmpmmmpmEnd.signs.drop 32).take 8
def bittt_node_rpmpmmpmpmmmpmEndFacts5 : List SFact := bittt_node_rpmpmmpmpmmmpmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmpmEndFacts4
theorem bittt_node_rpmpmmpmpmmmpmEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts4 bittt_node_rpmpmmpmpmmmpmEndSignData5 = some bittt_node_rpmpmmpmpmmmpmEndFacts5 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpmEndSignData6 : List SignStep := (bittt_node_rpmpmmpmpmmmpmEnd.signs.drop 40).take 1
def bittt_node_rpmpmmpmpmmmpmEndFacts6 : List SFact := bittt_node_rpmpmmpmpmmmpmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmpmEndFacts5
theorem bittt_node_rpmpmmpmpmmmpmEndSigns6_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts5 bittt_node_rpmpmmpmpmmmpmEndSignData6 = some bittt_node_rpmpmmpmpmmmpmEndFacts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndSigns_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts0 bittt_node_rpmpmmpmpmmmpmEnd.signs = some bittt_node_rpmpmmpmpmmmpmEndFacts6 := by
  let chunks := bittt_node_rpmpmmpmpmmmpmEndSignData1 ++ (bittt_node_rpmpmmpmpmmmpmEndSignData2 ++ (bittt_node_rpmpmmpmpmmmpmEndSignData3 ++ (bittt_node_rpmpmmpmpmmmpmEndSignData4 ++ (bittt_node_rpmpmmpmpmmmpmEndSignData5 ++ (bittt_node_rpmpmmpmpmmmpmEndSignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpmpmmmpmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts0 steps = some bittt_node_rpmpmmpmpmmmpmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmpmmmpmEndSigns1_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmpmEndSigns2_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmpmEndSigns3_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmpmEndSigns4_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmpmEndSigns5_checked (bittt_node_rpmpmmpmpmmmpmEndSigns6_checked))))))

theorem bittt_node_rpmpmmpmpmmmpmEndSeeds0_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndSeeds1_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndSeeds2_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndSeeds3_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndSeeds4_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndSeeds5_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndSeeds6_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndSeeds7_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndSeeds8_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmEnd.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndSeeds9_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpmEnd.area.seeds (72,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndSeeds_checked : bittt_node_rpmpmmpmpmmmpmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmpmEndSeeds0_checked, bittt_node_rpmpmmpmpmmmpmEndSeeds1_checked, bittt_node_rpmpmmpmpmmmpmEndSeeds2_checked, bittt_node_rpmpmmpmpmmmpmEndSeeds3_checked, bittt_node_rpmpmmpmpmmmpmEndSeeds4_checked, bittt_node_rpmpmmpmpmmmpmEndSeeds5_checked, bittt_node_rpmpmmpmpmmmpmEndSeeds6_checked, bittt_node_rpmpmmpmpmmmpmEndSeeds7_checked, bittt_node_rpmpmmpmpmmmpmEndSeeds8_checked, bittt_node_rpmpmmpmpmmmpmEndSeeds9_checked]

def bittt_node_rpmpmmpmpmmmpmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (437087) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (1089657891) 10000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (437087) 1000000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (212677237519) 250000000000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (279) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (36409539031) 200000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (7404690867) 20000000000))⟩,
    ⟨128, true, ((mkRat (98379979047) 250000000000))⟩,
    ⟨129, true, ((mkRat (449452653) 2000000000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (279) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (62939279121) 250000000000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (8697402447) 62500000000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨259, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (25348142521) 40000000000))⟩,
    ⟨13, false, ((mkRat (159211) 200000))⟩,
    ⟨24, false, ((mkRat (159211) 200000))⟩,
    ⟨34, false, ((mkRat (61648702671) 62500000000))⟩,
    ⟨37, false, ((mkRat (197409730739) 250000000000))⟩,
    ⟨38, false, ((mkRat (116593902061) 125000000000))⟩,
    ⟨47, false, ((mkRat (58643938503) 62500000000))⟩,
    ⟨48, false, ((mkRat (197242805131) 250000000000))⟩,
    ⟨49, false, ((mkRat (104689092539) 125000000000))⟩,
    ⟨78, false, ((mkRat (86923490773) 125000000000))⟩,
    ⟨89, false, ((mkRat (169839302049) 250000000000))⟩,
    ⟨137, false, ((mkRat (761103) 1000000))⟩,
    ⟨147, false, ((mkRat (138056891411) 250000000000))⟩,
    ⟨345, false, ((mkRat (322970302099) 500000000000))⟩,
    ⟨348, false, ((mkRat (168068606123) 250000000000))⟩,
    ⟨357, false, ((mkRat (601004222847) 1000000000000))⟩,
    ⟨458, false, ((mkRat (606095931441) 1000000000000))⟩,
    ⟨39, false, ((mkRat (35047) 62500))⟩,
    ⟨35, true, ((mkRat (130127) 1000000))⟩,
    ⟨45, true, ((mkRat (133197) 1000000))⟩,
    ⟨39, true, ((mkRat (213689) 1000000))⟩,
    ⟨134, true, ((mkRat (293723) 1000000))⟩,
    ⟨249, true, ((mkRat (109171) 500000))⟩,
    ⟨46, true, ((mkRat (70829) 500000))⟩,
    ⟨267, true, ((mkRat (147081) 1000000))⟩,
    ⟨479, true, ((mkRat (65261) 500000))⟩,
    ⟨489, true, ((mkRat (16137) 100000))⟩,
    ⟨135, true, ((mkRat (14071) 100000))⟩,
    ⟨159, true, ((mkRat (129543) 1000000))⟩,
    ⟨126, true, ((mkRat (22759) 200000))⟩,
    ⟨136, true, ((mkRat (38523) 250000))⟩,
    ⟨689, true, ((mkRat (98577) 1000000))⟩,
    ⟨356, true, ((mkRat (62827) 500000))⟩,
    ⟨567, true, ((mkRat (111979) 1000000))⟩,
    ⟨578, true, ((mkRat (15303) 100000))⟩,
    ⟨589, true, ((mkRat (32919) 250000))⟩,
    ⟨169, true, ((mkRat (93161) 1000000))⟩,
    ⟨245, true, ((mkRat (36141) 250000))⟩,
    ⟨479, true, ((mkRat (2597) 15625))⟩,
    ⟨36, false, ((mkRat (375861) 500000))⟩,
    ⟨36, true, ((mkRat (348781) 1000000))⟩,
    ⟨37, true, ((mkRat (399689) 1000000))⟩,
    ⟨89, false, ((mkRat (626063) 1000000))⟩,
    ⟨48, true, ((mkRat (163829) 500000))⟩,
    ⟨67, true, ((mkRat (297979) 1000000))⟩,
    ⟨78, true, ((mkRat (33903) 100000))⟩,
    ⟨89, true, ((mkRat (79419) 250000))⟩,
    ⟨134, true, ((mkRat (85023) 250000))⟩,
    ⟨149, true, ((mkRat (279161) 1000000))⟩,
    ⟨347, true, ((mkRat (22013) 62500))⟩,
    ⟨348, true, ((mkRat (34737) 100000))⟩,
    ⟨368, true, ((mkRat (284577) 1000000))⟩,
    ⟨345, true, ((mkRat (17631) 50000))⟩,
    ⟨356, true, ((mkRat (172113) 1000000))⟩,
    ⟨459, true, ((mkRat (297073) 1000000))⟩,
    ⟨567, true, ((mkRat (150961) 1000000))⟩,
    ⟨359, true, ((mkRat (114917) 1000000))⟩,
    ⟨578, true, ((mkRat (180953) 1000000))⟩,
    ⟨467, true, ((mkRat (23203) 200000))⟩,
    ⟨145, true, ((mkRat (123569) 1000000))⟩,
    ⟨39, false, ((mkRat (130519) 250000))⟩,
    ⟨235, true, ((mkRat (27657) 250000))⟩,
    ⟨678, true, ((mkRat (120319) 1000000))⟩,
    ⟨358, false, ((mkRat (26833) 40000))⟩,
    ⟨457, false, ((mkRat (168723) 250000))⟩,
    ⟨45, true, ((mkRat (37941) 250000))⟩,
    ⟨345, false, ((mkRat (156979) 250000))⟩,
    ⟨36, true, ((mkRat (483501) 1000000))⟩,
    ⟨356, true, ((mkRat (99843) 500000))⟩,
    ⟨569, true, ((mkRat (33761) 250000))⟩,
    ⟨16, true, ((mkRat (71981) 500000))⟩,
    ⟨46, true, ((mkRat (5939) 40000))⟩,
    ⟨368, false, ((mkRat (57249) 100000))⟩,
    ⟨49, false, ((mkRat (822619) 1000000))⟩,
    ⟨689, true, ((mkRat (31967) 250000))⟩,
    ⟨89, false, ((mkRat (153649) 250000))⟩,
    ⟨368, false, ((mkRat (566571) 1000000))⟩,
    ⟨679, true, ((mkRat (104233) 1000000))⟩,
    ⟨48, true, ((mkRat (13379) 40000))⟩,
    ⟨67, true, ((mkRat (336961) 1000000))⟩,
    ⟨69, true, ((mkRat (80261) 250000))⟩,
    ⟨78, true, ((mkRat (366953) 1000000))⟩,
    ⟨345, true, ((mkRat (192843) 500000))⟩,
    ⟨357, true, ((mkRat (300917) 1000000))⟩,
    ⟨367, true, ((mkRat (290233) 1000000))⟩,
    ⟨368, true, ((mkRat (78467) 250000))⟩,
    ⟨459, true, ((mkRat (80261) 250000))⟩,
    ⟨35, true, ((mkRat (29793) 200000))⟩,
    ⟨45, true, ((mkRat (155627) 1000000))⟩,
    ⟨46, true, ((mkRat (149047) 1000000))⟩,
    ⟨489, true, ((mkRat (90107) 500000))⟩,
    ⟨135, true, ((mkRat (147899) 1000000))⟩,
    ⟨589, true, ((mkRat (171069) 1000000))⟩,
    ⟨159, true, ((mkRat (139597) 1000000))⟩,
    ⟨136, true, ((mkRat (177971) 1000000))⟩,
    ⟨245, true, ((mkRat (3801) 25000))⟩,
    ⟨578, true, ((mkRat (104721) 500000))⟩,
    ⟨479, true, ((mkRat (6921) 40000))⟩,
    ⟨48, true, ((mkRat (335047) 1000000))⟩,
    ⟨78, true, ((mkRat (197721) 500000))⟩,
    ⟨89, true, ((mkRat (357069) 1000000))⟩,
    ⟨134, true, ((mkRat (363971) 1000000))⟩,
    ⟨347, true, ((mkRat (14361) 40000))⟩,
    ⟨348, true, ((mkRat (183107) 500000))⟩,
    ⟨567, true, ((mkRat (161367) 1000000))⟩,
    ⟨359, true, ((mkRat (2321) 20000))⟩,
    ⟨467, true, ((mkRat (119683) 1000000))⟩,
    ⟨169, true, ((mkRat (109009) 1000000))⟩,
    ⟨39, false, ((mkRat (482683) 1000000))⟩,
    ⟨235, true, ((mkRat (27737) 250000))⟩,
    ⟨678, true, ((mkRat (15899) 125000))⟩,
    ⟨45, true, ((mkRat (77857) 500000))⟩,
    ⟨345, false, ((mkRat (77297) 125000))⟩,
    ⟨36, true, ((mkRat (483749) 1000000))⟩,
    ⟨356, true, ((mkRat (106857) 500000))⟩,
    ⟨569, true, ((mkRat (141503) 1000000))⟩,
    ⟨16, true, ((mkRat (36187) 250000))⟩,
    ⟨46, true, ((mkRat (151359) 1000000))⟩,
    ⟨468, true, ((mkRat (24259) 250000))⟩,
    ⟨689, true, ((mkRat (133779) 1000000))⟩,
    ⟨89, false, ((mkRat (611273) 1000000))⟩,
    ⟨368, false, ((mkRat (566563) 1000000))⟩,
    ⟨679, true, ((mkRat (105279) 1000000))⟩,
    ⟨48, true, ((mkRat (68279) 200000))⟩,
    ⟨67, true, ((mkRat (347367) 1000000))⟩,
    ⟨69, true, ((mkRat (327503) 1000000))⟩,
    ⟨345, true, ((mkRat (199857) 500000))⟩,
    ⟨357, true, ((mkRat (6041) 20000))⟩,
    ⟨367, true, ((mkRat (291279) 1000000))⟩,
    ⟨368, true, ((mkRat (319779) 1000000))⟩,
    ⟨458, true, ((mkRat (70759) 250000))⟩,
    ⟨35, true, ((mkRat (150647) 1000000))⟩,
    ⟨45, true, ((mkRat (78763) 500000))⟩,
    ⟨46, true, ((mkRat (9477) 62500))⟩,
    ⟨468, true, ((mkRat (97643) 1000000))⟩,
    ⟨489, true, ((mkRat (12657) 62500))⟩,
    ⟨135, true, ((mkRat (14837) 100000))⟩,
    ⟨136, true, ((mkRat (89659) 500000))⟩,
    ⟨245, true, ((mkRat (154867) 1000000))⟩,
    ⟨589, true, ((mkRat (23499) 125000))⟩,
    ⟨479, true, ((mkRat (174903) 1000000))⟩,
    ⟨269, true, ((mkRat (2087) 15625))⟩,
    ⟨48, true, ((mkRat (13691) 40000))⟩,
    ⟨89, true, ((mkRat (46749) 125000))⟩,
    ⟨134, true, ((mkRat (182659) 500000))⟩,
    ⟨347, true, ((mkRat (360903) 1000000))⟩,
    ⟨348, true, ((mkRat (12141) 31250))⟩,
    ⟨458, true, ((mkRat (283643) 1000000))⟩,
    ⟨569, true, ((mkRat (72339) 500000))⟩,
    ⟨567, true, ((mkRat (163573) 1000000))⟩,
    ⟨359, true, ((mkRat (116479) 1000000))⟩,
    ⟨467, true, ((mkRat (120913) 1000000))⟩,
    ⟨169, true, ((mkRat (5463) 50000))⟩,
    ⟨39, false, ((mkRat (2911) 6250))⟩,
    ⟨689, true, ((mkRat (137489) 1000000))⟩,
    ⟨45, true, ((mkRat (7883) 50000))⟩,
    ⟨345, false, ((mkRat (612983) 1000000))⟩,
    ⟨36, true, ((mkRat (483833) 1000000))⟩,
    ⟨356, true, ((mkRat (216579) 1000000))⟩,
    ⟨16, true, ((mkRat (145203) 1000000))⟩,
    ⟨46, true, ((mkRat (76493) 500000))⟩,
    ⟨468, true, ((mkRat (101977) 1000000))⟩,
    ⟨89, false, ((mkRat (152817) 250000))⟩,
    ⟨368, false, ((mkRat (566561) 1000000))⟩,
    ⟨679, true, ((mkRat (105567) 1000000))⟩,
    ⟨48, true, ((mkRat (347963) 1000000))⟩,
    ⟨67, true, ((mkRat (349573) 1000000))⟩,
    ⟨69, true, ((mkRat (165339) 500000))⟩,
    ⟨345, true, ((mkRat (402579) 1000000))⟩,
    ⟨357, true, ((mkRat (302479) 1000000))⟩,
    ⟨367, true, ((mkRat (291567) 1000000))⟩,
    ⟨458, true, ((mkRat (287977) 1000000))⟩,
    ⟨35, true, ((mkRat (37869) 250000))⟩,
    ⟨45, true, ((mkRat (158527) 1000000))⟩,
    ⟨46, true, ((mkRat (76559) 500000))⟩,
    ⟨468, true, ((mkRat (51317) 500000))⟩,
    ⟨489, true, ((mkRat (213249) 1000000))⟩,
    ⟨689, true, ((mkRat (4397) 31250))⟩,
    ⟨135, true, ((mkRat (148599) 1000000))⟩,
    ⟨136, true, ((mkRat (179783) 1000000))⟩,
    ⟨245, true, ((mkRat (6201) 40000))⟩,
    ⟨589, true, ((mkRat (198039) 1000000))⟩,
    ⟨479, true, ((mkRat (177127) 1000000))⟩,
    ⟨269, true, ((mkRat (67189) 500000))⟩,
    ⟨48, true, ((mkRat (21797) 62500))⟩,
    ⟨89, true, ((mkRat (384039) 1000000))⟩,
    ⟨134, true, ((mkRat (365783) 1000000))⟩,
    ⟨347, true, ((mkRat (363127) 1000000))⟩,
    ⟨348, true, ((mkRat (399249) 1000000))⟩,
    ⟨368, true, ((mkRat (20419) 62500))⟩,
    ⟨458, true, ((mkRat (144317) 500000))⟩,
    ⟨569, true, ((mkRat (909) 6250))⟩,
    ⟨567, true, ((mkRat (41023) 250000))⟩,
    ⟨359, true, ((mkRat (116503) 1000000))⟩,
    ⟨467, true, ((mkRat (60901) 500000))⟩,
    ⟨169, true, ((mkRat (109369) 1000000))⟩,
    ⟨39, false, ((mkRat (455713) 1000000))⟩,
    ⟨689, true, ((mkRat (28757) 200000))⟩,
    ⟨45, true, ((mkRat (158647) 1000000))⟩,
    ⟨345, false, ((mkRat (611347) 1000000))⟩,
    ⟨36, true, ((mkRat (483893) 1000000))⟩,
    ⟨356, true, ((mkRat (108643) 500000))⟩,
    ⟨16, true, ((mkRat (145343) 1000000))⟩,
    ⟨46, true, ((mkRat (76773) 500000))⟩,
    ⟨468, true, ((mkRat (52321) 500000))⟩,
    ⟨89, false, ((mkRat (611267) 1000000))⟩,
    ⟨368, false, ((mkRat (566559) 1000000))⟩,
    ⟨679, true, ((mkRat (26477) 250000))⟩,
    ⟨48, true, ((mkRat (87797) 250000))⟩,
    ⟨67, true, ((mkRat (87523) 250000))⟩,
    ⟨69, true, ((mkRat (4143) 12500))⟩,
    ⟨345, true, ((mkRat (201643) 500000))⟩,
    ⟨357, true, ((mkRat (302503) 1000000))⟩,
    ⟨367, true, ((mkRat (72977) 250000))⟩,
    ⟨458, true, ((mkRat (145321) 500000))⟩,
    ⟨35, true, ((mkRat (18987) 125000))⟩,
    ⟨45, true, ((mkRat (79509) 500000))⟩,
    ⟨46, true, ((mkRat (76801) 500000))⟩,
    ⟨468, true, ((mkRat (26237) 250000))⟩,
    ⟨489, true, ((mkRat (220001) 1000000))⟩,
    ⟨689, true, ((mkRat (146011) 1000000))⟩,
    ⟨135, true, ((mkRat (18589) 125000))⟩,
    ⟨136, true, ((mkRat (180181) 1000000))⟩,
    ⟨245, true, ((mkRat (155079) 1000000))⟩,
    ⟨589, true, ((mkRat (203427) 1000000))⟩,
    ⟨479, true, ((mkRat (178197) 1000000))⟩,
    ⟨269, true, ((mkRat (134573) 1000000))⟩,
    ⟨48, true, ((mkRat (7031) 20000))⟩,
    ⟨89, true, ((mkRat (389427) 1000000))⟩,
    ⟨134, true, ((mkRat (366181) 1000000))⟩,
    ⟨347, true, ((mkRat (364197) 1000000))⟩,
    ⟨348, true, ((mkRat (406001) 1000000))⟩,
    ⟨368, true, ((mkRat (332011) 1000000))⟩,
    ⟨458, true, ((mkRat (72737) 250000))⟩,
    ⟨569, true, ((mkRat (72829) 500000))⟩,
    ⟨567, true, ((mkRat (32853) 200000))⟩,
    ⟨359, true, ((mkRat (116511) 1000000))⟩,
    ⟨467, true, ((mkRat (122147) 1000000))⟩,
    ⟨169, true, ((mkRat (13679) 125000))⟩,
    ⟨39, false, ((mkRat (18013) 40000))⟩,
    ⟨689, true, ((mkRat (9243) 62500))⟩,
    ⟨45, true, ((mkRat (159073) 1000000))⟩,
    ⟨345, false, ((mkRat (610319) 1000000))⟩,
    ⟨36, true, ((mkRat (120979) 250000))⟩,
    ⟨356, true, ((mkRat (54371) 250000))⟩,
    ⟨16, true, ((mkRat (145431) 1000000))⟩,
    ⟨46, true, ((mkRat (153869) 1000000))⟩,
    ⟨468, true, ((mkRat (531) 5000))⟩,
    ⟨89, false, ((mkRat (305633) 500000))⟩,
    ⟨368, false, ((mkRat (283279) 500000))⟩,
    ⟨38, true, ((mkRat (174029) 250000))⟩,
    ⟨48, true, ((mkRat (353069) 1000000))⟩,
    ⟨69, true, ((mkRat (165829) 500000))⟩,
    ⟨345, true, ((mkRat (100871) 250000))⟩,
    ⟨357, true, ((mkRat (302511) 1000000))⟩,
    ⟨458, true, ((mkRat (1461) 5000))⟩,
    ⟨45, true, ((mkRat (19913) 125000))⟩,
    ⟨39, true, ((mkRat (106991) 500000))⟩,
    ⟨46, true, ((mkRat (30781) 200000))⟩,
    ⟨468, true, ((mkRat (106391) 1000000))⟩,
    ⟨489, true, ((mkRat (111873) 500000))⟩,
    ⟨689, true, ((mkRat (37229) 250000))⟩,
    ⟨135, true, ((mkRat (148777) 1000000))⟩,
    ⟨136, true, ((mkRat (180381) 1000000))⟩,
    ⟨245, true, ((mkRat (77563) 500000))⟩,
    ⟨589, true, ((mkRat (41269) 200000))⟩,
    ⟨479, true, ((mkRat (17887) 100000))⟩,
    ⟨269, true, ((mkRat (134629) 1000000))⟩,
    ⟨37, true, ((mkRat (199991) 500000))⟩,
    ⟨38, true, ((mkRat (696409) 1000000))⟩,
    ⟨48, true, ((mkRat (22081) 62500))⟩,
    ⟨89, true, ((mkRat (78469) 200000))⟩,
    ⟨134, true, ((mkRat (366381) 1000000))⟩,
    ⟨347, true, ((mkRat (36487) 100000))⟩,
    ⟨348, true, ((mkRat (204873) 500000))⟩,
    ⟨368, true, ((mkRat (83729) 250000))⟩,
    ⟨458, true, ((mkRat (292391) 1000000))⟩,
    ⟨569, true, ((mkRat (72871) 500000))⟩,
    ⟨359, true, ((mkRat (4663) 40000))⟩,
    ⟨467, true, ((mkRat (30591) 250000))⟩,
    ⟨169, true, ((mkRat (54733) 500000))⟩,
    ⟨39, false, ((mkRat (447407) 1000000))⟩,
    ⟨689, true, ((mkRat (37537) 250000))⟩,
    ⟨45, true, ((mkRat (159339) 1000000))⟩,
    ⟨345, false, ((mkRat (152437) 250000))⟩,
    ⟨36, true, ((mkRat (48411) 100000))⟩,
    ⟨356, true, ((mkRat (108781) 500000))⟩,
    ⟨16, true, ((mkRat (3637) 25000))⟩,
    ⟨46, true, ((mkRat (77027) 500000))⟩,
    ⟨468, true, ((mkRat (107091) 1000000))⟩,
    ⟨39, true, ((mkRat (107011) 500000))⟩,
    ⟨89, false, ((mkRat (122253) 200000))⟩,
    ⟨37, true, ((mkRat (200011) 500000))⟩,
    ⟨38, true, ((mkRat (699367) 1000000))⟩,
    ⟨48, true, ((mkRat (70829) 200000))⟩,
    ⟨69, true, ((mkRat (165871) 500000))⟩,
    ⟨345, true, ((mkRat (201781) 500000))⟩,
    ⟨357, true, ((mkRat (12103) 40000))⟩,
    ⟨458, true, ((mkRat (293091) 1000000))⟩,
    ⟨45, true, ((mkRat (39867) 250000))⟩,
    ⟨39, true, ((mkRat (214431) 1000000))⟩,
    ⟨46, true, ((mkRat (77037) 500000))⟩,
    ⟨468, true, ((mkRat (53599) 500000))⟩,
    ⟨489, true, ((mkRat (56453) 250000))⟩,
    ⟨135, true, ((mkRat (74407) 500000))⟩,
    ⟨136, true, ((mkRat (180537) 1000000))⟩,
    ⟨245, true, ((mkRat (155149) 1000000))⟩,
    ⟨589, true, ((mkRat (103961) 500000))⟩,
    ⟨479, true, ((mkRat (44811) 250000))⟩,
    ⟨269, true, ((mkRat (2693) 20000))⟩,
    ⟨37, true, ((mkRat (400431) 1000000))⟩,
    ⟨38, true, ((mkRat (10934) 15625))⟩,
    ⟨48, true, ((mkRat (11071) 31250))⟩,
    ⟨89, true, ((mkRat (196961) 500000))⟩,
    ⟨134, true, ((mkRat (366537) 1000000))⟩,
    ⟨347, true, ((mkRat (91311) 250000))⟩,
    ⟨348, true, ((mkRat (102953) 250000))⟩,
    ⟨458, true, ((mkRat (146599) 500000))⟩,
    ⟨569, true, ((mkRat (72891) 500000))⟩,
    ⟨359, true, ((mkRat (58333) 500000))⟩,
    ⟨467, true, ((mkRat (30621) 250000))⟩,
    ⟨169, true, ((mkRat (10949) 100000))⟩,
    ⟨39, false, ((mkRat (44583) 100000))⟩,
    ⟨45, true, ((mkRat (159487) 1000000))⟩,
    ⟨345, false, ((mkRat (609433) 1000000))⟩,
    ⟨36, true, ((mkRat (60549) 125000))⟩,
    ⟨356, true, ((mkRat (21761) 100000))⟩,
    ⟨16, true, ((mkRat (145507) 1000000))⟩,
    ⟨46, true, ((mkRat (38539) 250000))⟩,
    ⟨468, true, ((mkRat (21517) 200000))⟩,
    ⟨39, true, ((mkRat (26811) 125000))⟩,
    ⟨37, true, ((mkRat (50061) 125000))⟩,
    ⟨38, true, ((mkRat (70141) 100000))⟩,
    ⟨48, true, ((mkRat (354741) 1000000))⟩,
    ⟨69, true, ((mkRat (165891) 500000))⟩,
    ⟨345, true, ((mkRat (40361) 100000))⟩,
    ⟨357, true, ((mkRat (151333) 500000))⟩,
    ⟨458, true, ((mkRat (58717) 200000))⟩,
    ⟨35, true, ((mkRat (15239) 100000))⟩,
    ⟨45, true, ((mkRat (159559) 1000000))⟩,
    ⟨39, true, ((mkRat (107357) 500000))⟩,
    ⟨46, true, ((mkRat (154167) 1000000))⟩,
    ⟨467, true, ((mkRat (122519) 1000000))⟩,
    ⟨468, true, ((mkRat (26911) 250000))⟩,
    ⟨489, true, ((mkRat (11347) 50000))⟩,
    ⟨135, true, ((mkRat (29767) 200000))⟩,
    ⟨136, true, ((mkRat (45163) 250000))⟩,
    ⟨245, true, ((mkRat (155167) 1000000))⟩,
    ⟨589, true, ((mkRat (104391) 500000))⟩,
    ⟨479, true, ((mkRat (3589) 20000))⟩,
    ⟨269, true, ((mkRat (6733) 50000))⟩,
    ⟨37, true, ((mkRat (200357) 500000))⟩,
    ⟨38, true, ((mkRat (175409) 250000))⟩,
    ⟨48, true, ((mkRat (354811) 1000000))⟩,
    ⟨89, true, ((mkRat (197391) 500000))⟩,
    ⟨134, true, ((mkRat (91663) 250000))⟩,
    ⟨147, true, ((mkRat (308519) 1000000))⟩,
    ⟨347, true, ((mkRat (7309) 20000))⟩,
    ⟨348, true, ((mkRat (20647) 50000))⟩,
    ⟨458, true, ((mkRat (73411) 250000))⟩,
    ⟨569, true, ((mkRat (72903) 500000))⟩,
    ⟨457, true, ((mkRat (387241) 1000000))⟩,
    ⟨359, true, ((mkRat (29181) 250000))⟩,
    ⟨467, true, ((mkRat (122551) 1000000))⟩,
    ⟨169, true, ((mkRat (109507) 1000000))⟩,
    ⟨39, false, ((mkRat (44497) 100000))⟩,
    ⟨45, true, ((mkRat (159569) 1000000))⟩,
    ⟨345, false, ((mkRat (304631) 500000))⟩,
    ⟨36, true, ((mkRat (484569) 1000000))⟩,
    ⟨356, true, ((mkRat (217647) 1000000))⟩,
    ⟨16, true, ((mkRat (72761) 500000))⟩,
    ⟨46, true, ((mkRat (38553) 250000))⟩,
    ⟨468, true, ((mkRat (21571) 200000))⟩,
    ⟨39, true, ((mkRat (42949) 200000))⟩,
    ⟨37, true, ((mkRat (80149) 200000))⟩,
    ⟨38, true, ((mkRat (702527) 1000000))⟩,
    ⟨48, true, ((mkRat (355067) 1000000))⟩,
    ⟨69, true, ((mkRat (165903) 500000))⟩,
    ⟨345, true, ((mkRat (403647) 1000000))⟩,
    ⟨357, true, ((mkRat (75681) 250000))⟩,
    ⟨458, true, ((mkRat (58771) 200000))⟩,
    ⟨35, true, ((mkRat (152469) 1000000))⟩,
    ⟨45, true, ((mkRat (19951) 125000))⟩,
    ⟨39, true, ((mkRat (214869) 1000000))⟩,
    ⟨46, true, ((mkRat (77109) 500000))⟩,
    ⟨467, true, ((mkRat (12257) 100000))⟩,
    ⟨468, true, ((mkRat (107887) 1000000))⟩,
    ⟨489, true, ((mkRat (113779) 500000))⟩,
    ⟨135, true, ((mkRat (74423) 500000))⟩,
    ⟨136, true, ((mkRat (36143) 200000))⟩,
    ⟨245, true, ((mkRat (155181) 1000000))⟩,
    ⟨589, true, ((mkRat (41851) 200000))⟩,
    ⟨479, true, ((mkRat (89781) 500000))⟩,
    ⟨257, true, ((mkRat (194391) 1000000))⟩,
    ⟨269, true, ((mkRat (67333) 500000))⟩,
    ⟨37, true, ((mkRat (400869) 1000000))⟩,
    ⟨38, true, ((mkRat (702651) 1000000))⟩,
    ⟨48, true, ((mkRat (71021) 200000))⟩,
    ⟨89, true, ((mkRat (79051) 200000))⟩,
    ⟨134, true, ((mkRat (73343) 200000))⟩,
    ⟨147, true, ((mkRat (30857) 100000))⟩,
    ⟨347, true, ((mkRat (182781) 500000))⟩,
    ⟨348, true, ((mkRat (206779) 500000))⟩,
    ⟨458, true, ((mkRat (293887) 1000000))⟩,
    ⟨569, true, ((mkRat (145823) 1000000))⟩,
    ⟨457, true, ((mkRat (77459) 200000))⟩,
    ⟨359, true, ((mkRat (29189) 250000))⟩,
    ⟨467, true, ((mkRat (122587) 1000000))⟩,
    ⟨169, true, ((mkRat (27379) 250000))⟩,
    ⟨39, false, ((mkRat (444497) 1000000))⟩,
    ⟨45, true, ((mkRat (79807) 500000))⟩,
    ⟨345, false, ((mkRat (38073) 62500))⟩,
    ⟨36, true, ((mkRat (96933) 200000))⟩,
    ⟨256, true, ((mkRat (60273) 500000))⟩,
    ⟨356, true, ((mkRat (217671) 1000000))⟩,
    ⟨46, true, ((mkRat (154243) 1000000))⟩,
    ⟨468, true, ((mkRat (108003) 1000000))⟩,
    ⟨39, true, ((mkRat (107443) 500000))⟩,
    ⟨26, true, ((mkRat (153273) 500000))⟩,
    ⟨38, true, ((mkRat (703141) 1000000))⟩,
    ⟨48, true, ((mkRat (177623) 500000))⟩,
    ⟨69, true, ((mkRat (331823) 1000000))⟩,
    ⟨345, true, ((mkRat (403671) 1000000))⟩,
    ⟨357, true, ((mkRat (75689) 250000))⟩,
    ⟨45, true, ((mkRat (31927) 200000))⟩,
    ⟨139, true, ((mkRat (1211) 10000))⟩,
    ⟨39, true, ((mkRat (214953) 1000000))⟩,
    ⟨46, true, ((mkRat (77123) 500000))⟩,
    ⟨489, true, ((mkRat (227899) 1000000))⟩,
    ⟨245, true, ((mkRat (38797) 250000))⟩,
    ⟨589, true, ((mkRat (52379) 250000))⟩,
    ⟨479, true, ((mkRat (22453) 125000))⟩,
    ⟨257, true, ((mkRat (19441) 100000))⟩,
    ⟨269, true, ((mkRat (134671) 1000000))⟩,
    ⟨189, true, ((mkRat (256703) 1000000))⟩,
    ⟨38, true, ((mkRat (87901) 125000))⟩,
    ⟨138, true, ((mkRat (470803) 1000000))⟩,
    ⟨347, true, ((mkRat (45703) 125000))⟩,
    ⟨348, true, ((mkRat (413899) 1000000))⟩,
    ⟨569, true, ((mkRat (18229) 125000))⟩,
    ⟨359, true, ((mkRat (58387) 500000))⟩,
    ⟨467, true, ((mkRat (7663) 62500))⟩,
    ⟨135, false, ((mkRat (115943) 250000))⟩,
    ⟨345, false, ((mkRat (152279) 250000))⟩,
    ⟨256, true, ((mkRat (120551) 1000000))⟩,
    ⟨459, false, ((mkRat (262073) 500000))⟩,
    ⟨569, false, ((mkRat (169073) 500000))⟩]
theorem bittt_node_rpmpmmpmpmmmpmEndRecords_eq : bittt_node_rpmpmmpmpmmmpmEndRecords = bittt_node_rpmpmmpmpmmmpmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpmpmmmpmEndArea0_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea1_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea2_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea3_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea4_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea5_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea6_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea7_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea8_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea9_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea10_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea11_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea12_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea13_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea14_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea15_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea16_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea17_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea18_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea19_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea20_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea21_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea22_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea23_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea24_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea25_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea26_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea27_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea28_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea29_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea30_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea31_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea32_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea33_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea34_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea35_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 bittt_node_rpmpmmpmpmmmpmEndRecords (420,10) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpmEndArea_checked :
    bittt_node_rpmpmmpmpmmmpmEnd.area.check .bittt bittt_node_rpmpmmpmpmmmpmEndInput bittt_node_rpmpmmpmpmmmpmEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpmpmmmpmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 10)] bittt_node_rpmpmmpmpmmmpmEndRecords_eq (by decide +kernel) bittt_node_rpmpmmpmpmmmpmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmpmEndArea0_checked, bittt_node_rpmpmmpmpmmmpmEndArea1_checked, bittt_node_rpmpmmpmpmmmpmEndArea2_checked, bittt_node_rpmpmmpmpmmmpmEndArea3_checked, bittt_node_rpmpmmpmpmmmpmEndArea4_checked, bittt_node_rpmpmmpmpmmmpmEndArea5_checked, bittt_node_rpmpmmpmpmmmpmEndArea6_checked, bittt_node_rpmpmmpmpmmmpmEndArea7_checked, bittt_node_rpmpmmpmpmmmpmEndArea8_checked, bittt_node_rpmpmmpmpmmmpmEndArea9_checked, bittt_node_rpmpmmpmpmmmpmEndArea10_checked, bittt_node_rpmpmmpmpmmmpmEndArea11_checked, bittt_node_rpmpmmpmpmmmpmEndArea12_checked, bittt_node_rpmpmmpmpmmmpmEndArea13_checked, bittt_node_rpmpmmpmpmmmpmEndArea14_checked, bittt_node_rpmpmmpmpmmmpmEndArea15_checked, bittt_node_rpmpmmpmpmmmpmEndArea16_checked, bittt_node_rpmpmmpmpmmmpmEndArea17_checked, bittt_node_rpmpmmpmpmmmpmEndArea18_checked, bittt_node_rpmpmmpmpmmmpmEndArea19_checked, bittt_node_rpmpmmpmpmmmpmEndArea20_checked, bittt_node_rpmpmmpmpmmmpmEndArea21_checked, bittt_node_rpmpmmpmpmmmpmEndArea22_checked, bittt_node_rpmpmmpmpmmmpmEndArea23_checked, bittt_node_rpmpmmpmpmmmpmEndArea24_checked, bittt_node_rpmpmmpmpmmmpmEndArea25_checked, bittt_node_rpmpmmpmpmmmpmEndArea26_checked, bittt_node_rpmpmmpmpmmmpmEndArea27_checked, bittt_node_rpmpmmpmpmmmpmEndArea28_checked, bittt_node_rpmpmmpmpmmmpmEndArea29_checked, bittt_node_rpmpmmpmpmmmpmEndArea30_checked, bittt_node_rpmpmmpmpmmmpmEndArea31_checked, bittt_node_rpmpmmpmpmmmpmEndArea32_checked, bittt_node_rpmpmmpmpmmmpmEndArea33_checked, bittt_node_rpmpmmpmpmmmpmEndArea34_checked, bittt_node_rpmpmmpmpmmmpmEndArea35_checked]

theorem bittt_node_rpmpmmpmpmmmpmEnd_checked : bittt_node_rpmpmmpmpmmmpmEnd.check .bittt bittt_node_rpmpmmpmpmmmpmEndInput (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  apply WeightedLeaf.check_of_parts bittt_node_rpmpmmpmpmmmpmEndSigns_checked bittt_node_rpmpmmpmpmmmpmEndArea_checked
  rw [← bittt_node_rpmpmmpmpmmmpmEndRecords_eq]
  decide +kernel

def bittt_node_rpmpmmpmpmmmpm : Branch :=
  .refine bittt_node_rpmpmmpmpmmmpmStage0 (.refine bittt_node_rpmpmmpmpmmmpmStage1 (.weighted bittt_node_rpmpmmpmpmmmpmEnd))

theorem bittt_node_rpmpmmpmpmmmpm_checked : bittt_node_rpmpmmpmpmmmpm.check .bittt [((mkRat (353477) 1000000), 1), ((mkRat (353477) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (3697) 20000), (mkRat (599747) 1000000)), ((mkRat (11441) 62500), (mkRat (644351) 1000000)), ((mkRat (217793) 1000000), (mkRat (611611) 1000000)), ((mkRat (198921) 500000), (mkRat (225621) 250000)), ((mkRat (739311) 1000000), 1), ((mkRat (243617) 500000), (mkRat (11027) 12500)), ((mkRat (501789) 1000000), (mkRat (441077) 500000)), ((mkRat (740663) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (728967) 1000000))] (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  change bittt_node_rpmpmmpmpmmmpmStage0.check .bittt bittt_node_rpmpmmpmpmmmpmStage0Input (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) && (bittt_node_rpmpmmpmpmmmpmStage1.check .bittt bittt_node_rpmpmmpmpmmmpmStage1Input (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) && (bittt_node_rpmpmmpmpmmmpmEnd.check .bittt bittt_node_rpmpmmpmpmmmpmEndInput (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))) = true
  rw [bittt_node_rpmpmmpmpmmmpmStage0_checked, bittt_node_rpmpmmpmpmmmpmStage1_checked, bittt_node_rpmpmmpmpmmmpmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
