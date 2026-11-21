module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmmpppp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmppppStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (4534341167) 113375000000)),
    .box (0, 3, 9) true ((mkRat (1529819173) 113375000000)),
    .box (0, 4, 5) false ((mkRat (18058139043) 226750000000)),
    .box (0, 4, 9) false ((mkRat (-4344731661) 56687500000)),
    .support ⟨(0, 1, 5), [], 7, ((1, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 4, 5), [], 7, ((4, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 4, ((0, 4, 6), false)⟩ 8 4 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨6, 8, 5, .triangle (0, 1, 2), 2, false⟩,
    .plucker ⟨2, 0, 6, 7, 8⟩ ((2, 6, 7), false),
    .plucker ⟨5, 0, 6, 7, 8⟩ ((5, 6, 7), false),
    .plucker ⟨6, 2, 3, 5, 9⟩ ((2, 6, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 7) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 8) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 7) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (5631180741) 22675000000))),
    (.cost (0, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 7) true .box, ((mkRat (11027) 12500))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962204893) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (70251672811) 100000000000)))], #[⟨.relation (.fan (0, 2, 7) 6), [47, 25, 16], ⟨areaIndex (0, 2, 6), false, ((mkRat (4351) 6250))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [48, 28, 6], ⟨areaIndex (0, 4, 5), false, ((mkRat (619351) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [49, 6, 14], ⟨areaIndex (3, 5, 7), false, ((mkRat (9081) 20000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [49, 32, 16], ⟨areaIndex (0, 3, 6), false, ((mkRat (12801) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 7⟩), [1, 14, 3, 6, 49], ⟨areaIndex (0, 2, 5), true, ((mkRat (13693) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [5, 14, 6, 11, 49], ⟨areaIndex (0, 4, 5), true, ((mkRat (62203) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [49, 55, 6, 11, 5], ⟨areaIndex (0, 5, 7), false, ((mkRat (291459) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [50, 55, 6, 12, 5], ⟨areaIndex (0, 5, 8), false, ((mkRat (35039) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [9, 16, 7, 17, 49], ⟨areaIndex (0, 6, 8), true, ((mkRat (13693) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 5, 6, 7⟩), [24, 3, 25, 58, 54], ⟨areaIndex (2, 5, 7), true, ((mkRat (21469) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 5, 6, 8⟩), [24, 4, 26, 58, 54], ⟨areaIndex (2, 5, 8), true, ((mkRat (21469) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [30, 8, 34, 5, 50], ⟨areaIndex (3, 4, 7), true, ((mkRat (35279) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 5, 6⟩), [63, 16, 3, 42, 60], ⟨areaIndex (2, 6, 7), true, ((mkRat (15981) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [34, 11, 40, 8, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (61219) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 5, 6⟩), [64, 62, 4, 43, 61], ⟨areaIndex (2, 6, 8), true, ((mkRat (1361) 12500))⟩⟩,
    ⟨.relation (.six 0 3 2 5 6 7), [24, 8, 42, 1, 66, 6, 57], ⟨areaIndex (2, 5, 7), true, ((mkRat (2077) 15625))⟩⟩,
    ⟨.relation (.six 0 3 2 5 6 8), [24, 9, 43, 1, 68, 6, 57], ⟨areaIndex (2, 5, 8), true, ((mkRat (32543) 250000))⟩⟩,
    ⟨.relation (.six 0 7 2 5 6 8), [24, 67, 43, 3, 70, 16, 60], ⟨areaIndex (2, 6, 8), true, ((mkRat (9439) 62500))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [36, 67, 43, 11, 37, 16, 60], ⟨areaIndex (4, 6, 8), true, ((mkRat (103667) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 7 8), [8, 71, 34, 2, 67, 22, 50], ⟨areaIndex (2, 6, 7), true, ((mkRat (147727) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 5 7), [6, 39, 14, 29, 8, 36, 56], ⟨areaIndex (0, 4, 6), true, ((mkRat (218341) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 7 8), [8, 72, 34, 74, 67, 29, 50], ⟨areaIndex (4, 6, 7), true, ((mkRat (26927) 250000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 5), [5, 42, 28, 16, 6, 75, 55], ⟨areaIndex (3, 6, 7), true, ((mkRat (183907) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [73, 47, 16], ⟨areaIndex (0, 2, 6), false, ((mkRat (641433) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [65, 5, 49], ⟨areaIndex (0, 4, 7), true, ((mkRat (1839) 6250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [30, 5, 50], ⟨areaIndex (0, 4, 8), true, ((mkRat (38713) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [36, 72, 43], ⟨areaIndex (4, 5, 8), true, ((mkRat (289667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [77, 24, 13, 58, 10, 23, 33], ⟨areaIndex (3, 5, 9), true, ((mkRat (119967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, false⟩, [48, 28, 59, 6, 49, 78], ⟨areaIndex (0, 5, 7), false, ((mkRat (19539) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, false⟩, [48, 28, 59, 6, 50, 79], ⟨areaIndex (0, 5, 8), false, ((mkRat (117323) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [48, 28, 59, 6, 8, 65], ⟨areaIndex (3, 5, 7), true, ((mkRat (221791) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [49, 84, 14, 6, 5, 78], ⟨areaIndex (0, 4, 5), true, ((mkRat (158091) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 8, true⟩, [49, 76, 16, 7, 9, 67], ⟨areaIndex (0, 6, 8), true, ((mkRat (119487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 7, true⟩, [49, 76, 16, 7, 82, 84], ⟨areaIndex (5, 6, 7), false, ((mkRat (243527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 7), 6, 4, 8, true⟩, [82, 42, 16, 13, 79, 80, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (142219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 2, 7, false⟩, [83, 43, 86, 13, 3, 69, 27], ⟨areaIndex (2, 6, 7), true, ((mkRat (196413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 3, 7, false⟩, [83, 43, 86, 13, 8, 84, 34], ⟨areaIndex (3, 6, 7), true, ((mkRat (214513) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [47, 89, 16], ⟨areaIndex (0, 2, 6), false, ((mkRat (592747) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [49, 90, 16], ⟨areaIndex (0, 3, 6), false, ((mkRat (518537) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [81, 6, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (305967) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [36, 88, 43], ⟨areaIndex (4, 5, 8), true, ((mkRat (328219) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [34, 93, 35, 8, 50], ⟨areaIndex (3, 7, 9), true, ((mkRat (96649) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [34, 78, 40, 8, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (64201) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 5 6 7), [24, 8, 42, 1, 89, 6, 92], ⟨areaIndex (2, 5, 7), true, ((mkRat (1411) 8000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [36, 96, 43, 78, 94, 16, 82], ⟨areaIndex (4, 6, 8), true, ((mkRat (28591) 200000))⟩⟩,
    ⟨.relation (.six 5 6 4 7 8 9), [40, 44, 45, 36, 41, 43, 87], ⟨areaIndex (4, 8, 9), true, ((mkRat (53273) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 95, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (282649) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 35, 99], ⟨areaIndex (3, 4, 8), true, ((mkRat (146273) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [36, 98, 43], ⟨areaIndex (4, 5, 8), true, ((mkRat (65791) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [91, 24, 13, 58, 93, 23, 33], ⟨areaIndex (3, 5, 9), true, ((mkRat (126413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [48, 28, 85, 6, 8, 100], ⟨areaIndex (3, 5, 7), true, ((mkRat (22183) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 8, true⟩, [49, 90, 16, 7, 9, 96], ⟨areaIndex (0, 6, 8), true, ((mkRat (121501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 7, true⟩, [49, 90, 16, 7, 82, 104], ⟨areaIndex (5, 6, 7), false, ((mkRat (243523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 7), 6, 4, 8, true⟩, [82, 42, 16, 13, 79, 102, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (149699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 2, 7, false⟩, [83, 43, 105, 13, 3, 97, 27], ⟨areaIndex (2, 6, 7), true, ((mkRat (205549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 3, 7, false⟩, [83, 43, 105, 13, 8, 104, 34], ⟨areaIndex (3, 6, 7), true, ((mkRat (53741) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [47, 108, 16], ⟨areaIndex (0, 2, 6), false, ((mkRat (583611) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [49, 109, 16], ⟨areaIndex (0, 3, 6), false, ((mkRat (259043) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [103, 6, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (312413) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [36, 107, 43], ⟨areaIndex (4, 5, 8), true, ((mkRat (335699) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [101, 8, 34, 5, 50], ⟨areaIndex (3, 4, 7), true, ((mkRat (146001) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 5 6 7), [24, 8, 42, 1, 108, 6, 111], ⟨areaIndex (2, 5, 7), true, ((mkRat (178169) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 4 7 8 9), [40, 44, 45, 36, 41, 43, 106], ⟨areaIndex (4, 8, 9), true, ((mkRat (26637) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [114, 5, 49], ⟨areaIndex (0, 4, 7), true, ((mkRat (30401) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [101, 5, 50], ⟨areaIndex (0, 4, 8), true, ((mkRat (84199) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 35, 116], ⟨areaIndex (3, 4, 8), true, ((mkRat (73137) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [110, 24, 13, 58, 112, 23, 33], ⟨areaIndex (3, 5, 9), true, ((mkRat (31991) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, false⟩, [48, 28, 85, 6, 49, 117], ⟨areaIndex (0, 5, 7), false, ((mkRat (487559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, false⟩, [48, 28, 85, 6, 50, 118], ⟨areaIndex (0, 5, 8), false, ((mkRat (117069) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [48, 28, 85, 6, 8, 114], ⟨areaIndex (3, 5, 7), true, ((mkRat (55677) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [49, 123, 14, 6, 5, 117], ⟨areaIndex (0, 4, 5), true, ((mkRat (158641) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 7, true⟩, [49, 109, 16, 7, 121, 123], ⟨areaIndex (5, 6, 7), false, ((mkRat (242921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 7), 6, 4, 8, true⟩, [121, 42, 16, 13, 118, 113, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (6147) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 2, 7, false⟩, [122, 43, 105, 13, 3, 115, 27], ⟨areaIndex (2, 6, 7), true, ((mkRat (41233) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 3, 7, false⟩, [122, 43, 105, 13, 8, 123, 34], ⟨areaIndex (3, 6, 7), true, ((mkRat (21541) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [47, 127, 16], ⟨areaIndex (0, 2, 6), false, ((mkRat (116599) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [49, 128, 16], ⟨areaIndex (0, 3, 6), false, ((mkRat (12941) 25000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [120, 6, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (78491) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [36, 126, 43], ⟨areaIndex (4, 5, 8), true, ((mkRat (13587) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [34, 117, 40, 8, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (129671) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 5 6 7), [24, 8, 42, 1, 127, 6, 130], ⟨areaIndex (2, 5, 7), true, ((mkRat (178433) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 4 7 8 9), [40, 44, 45, 36, 41, 43, 125], ⟨areaIndex (4, 8, 9), true, ((mkRat (26703) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [119, 5, 50], ⟨areaIndex (0, 4, 8), true, ((mkRat (421) 2500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 35, 135], ⟨areaIndex (3, 4, 8), true, ((mkRat (73203) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [129, 24, 13, 58, 131, 23, 33], ⟨areaIndex (3, 5, 9), true, ((mkRat (16031) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 8, true⟩, [49, 128, 16, 7, 9, 133], ⟨areaIndex (0, 6, 8), true, ((mkRat (12193) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 7), 6, 4, 8, true⟩, [121, 42, 16, 13, 136, 132, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (77217) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 2, 7, false⟩, [122, 43, 139, 13, 3, 134, 27], ⟨areaIndex (2, 6, 7), true, ((mkRat (206283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 3, 7, false⟩, [122, 43, 139, 13, 8, 123, 34], ⟨areaIndex (3, 6, 7), true, ((mkRat (107753) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [47, 141, 16], ⟨areaIndex (0, 2, 6), false, ((mkRat (582877) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [49, 142, 16], ⟨areaIndex (0, 3, 6), false, ((mkRat (64693) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [138, 6, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (39281) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [36, 140, 43], ⟨areaIndex (4, 5, 8), true, ((mkRat (170217) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [137, 8, 34, 5, 50], ⟨areaIndex (3, 4, 7), true, ((mkRat (146097) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [137, 0, 19, 5, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (63659) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 5 6 7), [24, 8, 42, 1, 141, 6, 144], ⟨areaIndex (2, 5, 7), true, ((mkRat (178487) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [148, 58, 5, 18, 0, 21, 46], ⟨areaIndex (2, 4, 5), true, ((mkRat (20107) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [147, 5, 49], ⟨areaIndex (0, 4, 7), true, ((mkRat (152101) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [137, 5, 50], ⟨areaIndex (0, 4, 8), true, ((mkRat (21083) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [143, 24, 13, 58, 145, 23, 33], ⟨areaIndex (3, 5, 9), true, ((mkRat (1283) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, false⟩, [48, 28, 124, 6, 49, 151], ⟨areaIndex (0, 5, 7), false, ((mkRat (487541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, false⟩, [48, 28, 124, 6, 50, 152], ⟨areaIndex (0, 5, 8), false, ((mkRat (14633) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [48, 28, 124, 6, 8, 147], ⟨areaIndex (3, 5, 7), true, ((mkRat (111363) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [49, 156, 14, 6, 5, 151], ⟨areaIndex (0, 4, 5), true, ((mkRat (39663) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 7, true⟩, [49, 142, 16, 7, 154, 156], ⟨areaIndex (5, 6, 7), false, ((mkRat (242909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 7), 6, 4, 8, true⟩, [154, 42, 16, 13, 152, 146, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (154631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 2, 7, false⟩, [155, 43, 139, 13, 3, 149, 27], ⟨areaIndex (2, 6, 7), true, ((mkRat (206299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 3, 7, false⟩, [155, 43, 139, 13, 8, 156, 34], ⟨areaIndex (3, 6, 7), true, ((mkRat (43103) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [150, 58, 157], ⟨areaIndex (0, 2, 4), true, ((mkRat (527383) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [47, 160, 16], ⟨areaIndex (0, 2, 6), false, ((mkRat (582861) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [49, 161, 16], ⟨areaIndex (0, 3, 6), false, ((mkRat (103507) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [153, 6, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (3143) 10000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [36, 159, 43], ⟨areaIndex (4, 5, 8), true, ((mkRat (340631) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [34, 151, 40, 8, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (4053) 31250))⟩⟩,
    ⟨.relation (.six 0 3 2 5 6 7), [24, 8, 42, 1, 160, 6, 164], ⟨areaIndex (2, 5, 7), true, ((mkRat (178493) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 4 7 8 9), [40, 44, 45, 36, 41, 43, 158], ⟨areaIndex (4, 8, 9), true, ((mkRat (106817) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 35, 169], ⟨areaIndex (3, 4, 8), true, ((mkRat (292817) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [162], ⟨areaIndex (0, 1, 3), true, ((mkRat (527383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [163, 24, 13, 58, 165, 23, 33], ⟨areaIndex (3, 5, 9), true, ((mkRat (12831) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [48, 28, 157, 6, 167, 34, 40], ⟨areaIndex (5, 7, 8), true, ((mkRat (103327) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 8, true⟩, [49, 161, 16, 7, 9, 167], ⟨areaIndex (0, 6, 8), true, ((mkRat (60969) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 7), 6, 4, 8, true⟩, [154, 42, 16, 13, 152, 166, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (154669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 2, 7, false⟩, [155, 43, 174, 13, 3, 168, 27], ⟨areaIndex (2, 6, 7), true, ((mkRat (206301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 3, 7, false⟩, [155, 43, 174, 13, 8, 156, 34], ⟨areaIndex (3, 6, 7), true, ((mkRat (53879) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [47, 176, 16], ⟨areaIndex (0, 2, 6), false, ((mkRat (582859) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [49, 177, 16], ⟨areaIndex (0, 3, 6), false, ((mkRat (258767) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [172, 6, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (31431) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [36, 175, 43], ⟨areaIndex (4, 5, 8), true, ((mkRat (340669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [8, 0, 151, 171, 48], ⟨areaIndex (0, 1, 7), true, ((mkRat (45387) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [6, 182, 171, 14, 49], ⟨areaIndex (0, 1, 5), true, ((mkRat (101837) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [34, 180, 35, 8, 50], ⟨areaIndex (3, 7, 9), true, ((mkRat (6091) 62500))⟩⟩,
    ⟨.relation (.six 0 3 2 5 6 7), [24, 8, 42, 1, 176, 6, 179], ⟨areaIndex (2, 5, 7), true, ((mkRat (89247) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [18, 58, 183], ⟨areaIndex (0, 1, 2), true, ((mkRat (203109) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [170, 5, 50], ⟨areaIndex (0, 4, 8), true, ((mkRat (168669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [178, 24, 13, 58, 180, 23, 33], ⟨areaIndex (3, 5, 9), true, ((mkRat (128311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, false⟩, [48, 28, 157, 6, 50, 187], ⟨areaIndex (0, 5, 8), false, ((mkRat (585319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 7), 6, 4, 8, true⟩, [154, 42, 16, 13, 187, 181, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (154677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 2, 7, false⟩, [189, 43, 174, 13, 3, 185, 27], ⟨areaIndex (2, 6, 7), true, ((mkRat (103151) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 3, 7, false⟩, [189, 43, 174, 13, 8, 156, 34], ⟨areaIndex (3, 6, 7), true, ((mkRat (215517) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [47, 191, 16], ⟨areaIndex (0, 2, 6), false, ((mkRat (291429) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [49, 192, 16], ⟨areaIndex (0, 3, 6), false, ((mkRat (517533) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [188, 6, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (314311) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [36, 190, 43], ⟨areaIndex (4, 5, 8), true, ((mkRat (340677) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [24, 193, 13], ⟨areaIndex (0, 2, 5), false, ((mkRat (198429) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [193, 24, 13, 58, 195, 23, 33], ⟨areaIndex (3, 5, 9), true, ((mkRat (16039) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 7), 6, 4, 8, true⟩, [154, 42, 16, 13, 187, 196, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (154679) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [198, 6, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (39289) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [36, 199, 43], ⟨areaIndex (4, 5, 8), true, ((mkRat (340679) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 7) true, [((mkRat (-347) 500), []), (1, [1, 9])]⟩,
    ⟨.endpoint 4 (0, 2, 8) true, [((mkRat (-347) 500), []), (1, [1, 11])]⟩,
    ⟨.endpoint 186 (0, 1, 2) false, [((mkRat (-203109) 500000), []), (1, [0, 1])]⟩,
    ⟨.endpoint 8 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 9 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 171 (0, 1, 3) false, [((mkRat (-527383) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 170 (3, 4, 8) false, [((mkRat (-1292817) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 40 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 19 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 183 (0, 1, 5) false, [((mkRat (-101837) 500000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 18 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 197 (0, 2, 5) true, [((mkRat (198429) 500000), []), (-1, [1, 5])]⟩,
    ⟨.endpoint 156 (3, 5, 7) false, [((mkRat (-111363) 500000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 201 (4, 5, 8) true, [((mkRat (-340679) 1000000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 193 (0, 2, 6) true, [((mkRat (291429) 500000), []), (-1, [1, 7])]⟩,
    ⟨.endpoint 192 (3, 6, 7) false, [((mkRat (-215517) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 184 (3, 7, 9) true, [((mkRat (-6091) 62500), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 35 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 36 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 6 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 14 (0, 5, 7) true, [((mkRat (-279) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 16 (0, 6, 7) true, [((mkRat (-93) 1000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 7 (0, 3, 6) true, [((mkRat (-279) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 200 (0, 3, 9) true, [((mkRat (-39289) 125000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 38 (4, 5, 9) true, [((mkRat (-279) 1000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (2, 3, 4, 5) [6] false), [((mkRat (551) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 3]), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.pentagon ⟨⟨(0, 5, 7, 8, 4), true, ((mkRat (2641) 5000), (mkRat (1607) 5000), (mkRat (3049) 10000)), ⟨.record 14, (mkRat (279) 1000)⟩, ⟨.record 173, (mkRat (103327) 1000000)⟩, ⟨.record 40, (mkRat (93) 1000)⟩, ⟨.record 157, (mkRat (39663) 125000)⟩, ⟨.record 189, (mkRat (585319) 1000000)⟩, ⟨.record 187, (mkRat (168669) 1000000)⟩, ⟨.record 53, (mkRat (70251672811) 100000000000)⟩⟩, true, ⟨.record 55, (mkRat (619351) 1000000)⟩⟩, [((mkRat (5331481) 4000000), [3, 5]), ((mkRat (-619351) 1000000), [3, 11]), ((mkRat (-5331481) 4000000), [4]), ((mkRat (5331481) 4000000), [4, 11]), ((mkRat (-5331481) 4000000), [5, 10]), ((mkRat (619351) 1000000), [10])]⟩,
    ⟨.endpoint 1 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 34 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 20 (1, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [0, 8]), (1, [0, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 45 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 41 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (1, 5, 9, 4) [6] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 13]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.endpoint 194 (0, 3, 6) true, [((mkRat (517533) 1000000), []), (1, [2, 6]), (-1, [7])]⟩],
    [⟨0, 1, true, ((mkRat (157341) 200000))⟩,
    ⟨0, 9, true, ((mkRat (347) 500))⟩,
    ⟨1, 11, true, ((mkRat (347) 500))⟩,
    ⟨2, 0, true, ((mkRat (203109) 500000))⟩,
    ⟨3, 2, false, ((mkRat (311863) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (75011) 100000))⟩,
    ⟨4, 11, true, ((mkRat (146359) 200000))⟩,
    ⟨5, 0, true, ((mkRat (527383) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (415841) 1000000))⟩,
    ⟨7, 10, true, ((mkRat (465163) 1000000))⟩,
    ⟨7, 11, true, ((mkRat (39791) 50000))⟩,
    ⟨8, 0, false, ((mkRat (488709) 500000))⟩,
    ⟨9, 4, true, ((mkRat (208379) 1000000))⟩,
    ⟨10, 4, false, ((mkRat (79253) 100000))⟩,
    ⟨11, 5, false, ((mkRat (63057) 125000))⟩,
    ⟨12, 4, false, ((mkRat (750007) 1000000))⟩,
    ⟨13, 10, true, ((mkRat (118923) 250000))⟩,
    ⟨14, 7, false, ((mkRat (370443) 500000))⟩,
    ⟨15, 6, false, ((mkRat (90863) 125000))⟩,
    ⟨16, 12, false, ((mkRat (876507) 1000000))⟩,
    ⟨17, 12, false, ((mkRat (865177) 1000000))⟩,
    ⟨18, 6, true, ((mkRat (57763) 250000))⟩,
    ⟨19, 5, true, ((mkRat (112379) 1000000))⟩,
    ⟨20, 4, true, ((mkRat (393129) 1000000))⟩,
    ⟨21, 6, true, ((mkRat (154689) 500000))⟩,
    ⟨22, 7, true, ((mkRat (76943) 250000))⟩,
    ⟨23, 13, true, ((mkRat (176717) 500000))⟩,
    ⟨24, 12, true, ((mkRat (456387) 1000000))⟩,
    ⟨25, 0, true, ((mkRat (157341) 200000))⟩,
    ⟨25, 1, false, ((mkRat (488709) 500000))⟩,
    ⟨26, 4, false, ((mkRat (181857) 250000))⟩,
    ⟨27, 5, false, ((mkRat (18587) 40000))⟩,
    ⟨28, 2, true, ((mkRat (23787) 250000))⟩,
    ⟨3, 9, true, ((mkRat (375703) 500000))⟩,
    ⟨29, 3, true, ((mkRat (23787) 250000))⟩,
    ⟨30, 10, false, ((mkRat (110229) 125000))⟩,
    ⟨7, 9, false, ((mkRat (881783) 1000000))⟩,
    ⟨7, 11, true, ((mkRat (399089) 500000))⟩,
    ⟨31, 11, true, ((mkRat (32049) 40000))⟩,
    ⟨8, 0, false, ((mkRat (486433) 500000))⟩,
    ⟨13, 10, true, ((mkRat (478959) 1000000))⟩,
    ⟨15, 6, false, ((mkRat (726027) 1000000))⟩,
    ⟨32, 8, true, ((mkRat (614117) 1000000))⟩,
    ⟨33, 13, false, ((mkRat (425013) 500000))⟩,
    ⟨17, 12, false, ((mkRat (863491) 1000000))⟩,
    ⟨19, 5, true, ((mkRat (26081) 200000))⟩,
    ⟨20, 4, true, ((mkRat (50903) 125000))⟩,
    ⟨21, 6, true, ((mkRat (63963) 200000))⟩,
    ⟨22, 7, true, ((mkRat (309429) 1000000))⟩,
    ⟨23, 13, true, ((mkRat (44717) 125000))⟩,
    ⟨24, 12, true, ((mkRat (29363) 62500))⟩,
    ⟨25, 1, false, ((mkRat (486433) 500000))⟩,
    ⟨34, 3, false, ((mkRat (401003) 1000000))⟩,
    ⟨35, 12, true, ((mkRat (470291) 1000000))⟩,
    ⟨26, 4, false, ((mkRat (710269) 1000000))⟩,
    ⟨28, 2, true, ((mkRat (95593) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (787041) 1000000))⟩,
    ⟨3, 2, false, ((mkRat (152889) 500000))⟩,
    ⟨3, 9, true, ((mkRat (150541) 200000))⟩,
    ⟨29, 3, true, ((mkRat (95593) 1000000))⟩,
    ⟨30, 10, false, ((mkRat (220427) 250000))⟩,
    ⟨7, 9, false, ((mkRat (881697) 1000000))⟩,
    ⟨7, 11, true, ((mkRat (20111) 25000))⟩,
    ⟨31, 11, true, ((mkRat (80821) 100000))⟩,
    ⟨8, 0, false, ((mkRat (38661) 40000))⟩,
    ⟨13, 10, true, ((mkRat (1523) 3125))⟩,
    ⟨14, 7, false, ((mkRat (740569) 1000000))⟩,
    ⟨15, 6, false, ((mkRat (362921) 500000))⟩,
    ⟨32, 8, true, ((mkRat (156397) 250000))⟩,
    ⟨33, 13, false, ((mkRat (848157) 1000000))⟩,
    ⟨17, 12, false, ((mkRat (215721) 250000))⟩,
    ⟨19, 5, true, ((mkRat (131927) 1000000))⟩,
    ⟨20, 4, true, ((mkRat (410041) 1000000))⟩,
    ⟨21, 6, true, ((mkRat (162513) 500000))⟩,
    ⟨22, 7, true, ((mkRat (31007) 100000))⟩,
    ⟨36, 7, false, ((mkRat (18487) 25000))⟩,
    ⟨23, 13, true, ((mkRat (89817) 250000))⟩,
    ⟨24, 12, true, ((mkRat (471997) 1000000))⟩,
    ⟨25, 0, true, ((mkRat (787041) 1000000))⟩,
    ⟨25, 1, false, ((mkRat (38661) 40000))⟩,
    ⟨34, 3, false, ((mkRat (100177) 250000))⟩,
    ⟨35, 12, true, ((mkRat (473961) 1000000))⟩,
    ⟨26, 4, false, ((mkRat (702413) 1000000))⟩],
    [((mkRat (787041) 1000000), (mkRat (38661) 40000)), ((mkRat (787041) 1000000), (mkRat (38661) 40000)), ((mkRat (95593) 1000000), (mkRat (152889) 500000)), ((mkRat (95593) 1000000), (mkRat (100177) 250000)), ((mkRat (410041) 1000000), (mkRat (702413) 1000000)), ((mkRat (131927) 1000000), (mkRat (18587) 40000)), ((mkRat (162513) 500000), (mkRat (362921) 500000)), ((mkRat (31007) 100000), (mkRat (18487) 25000)), ((mkRat (156397) 250000), 1), ((mkRat (150541) 200000), (mkRat (881697) 1000000)), ((mkRat (1523) 3125), (mkRat (220427) 250000)), ((mkRat (80821) 100000), 1), ((mkRat (473961) 1000000), (mkRat (215721) 250000)), ((mkRat (89817) 250000), (mkRat (848157) 1000000))]⟩⟩

def bittt_node_rpmpmmppppEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-22030871231) 250000000000)),
    .box (0, 3, 9) true ((mkRat (-11927132031) 125000000000)),
    .box (0, 4, 5) false ((mkRat (-2238420101) 10000000000)),
    .box (0, 4, 6) false ((mkRat (-179440301) 6250000000)),
    .box (0, 4, 9) false ((mkRat (-33524426211) 250000000000)),
    .box (0, 5, 8) true ((mkRat (7830842829) 100000000000)),
    .box (1, 5, 7) true ((mkRat (-8188069507) 50000000000)),
    .box (1, 5, 8) true ((mkRat (-26675820381) 200000000000)),
    .box (1, 6, 7) true ((mkRat (658145449) 50000000000)),
    .box (1, 6, 8) true ((mkRat (425902503) 100000000000)),
    .box (1, 8, 9) false ((mkRat (3945982599) 50000000000)),
    .box (2, 5, 7) false ((mkRat (2264650807) 200000000000)),
    .box (2, 5, 8) false ((mkRat (14171414559) 200000000000)),
    .box (2, 6, 7) false ((mkRat (14665294229) 200000000000)),
    .box (3, 4, 5) true ((mkRat (12932115693) 200000000000)),
    .box (3, 5, 8) false ((mkRat (-22859358699) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-1830949921) 40000000000)),
    .box (4, 6, 7) true ((mkRat (2181827493) 100000000000)),
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨6, 8, 5, .triangle (0, 1, 2), 2, false⟩,
    .capacity ⟨(0, 3, 7), [5, 6], 9, ((0, 7, 9), true)⟩ true ((mkRat (205473791579) 250000000000)),
    .capacity ⟨(1, 4, 7), [], 9, ((1, 7, 9), false)⟩ false ((mkRat (3542464217) 15625000000)),
    .capacity ⟨(2, 3, 7), [], 9, ((2, 7, 9), true)⟩ true ((mkRat (237134086857) 1000000000000)),
    .capacity ⟨(2, 3, 9), [], 6, ((2, 6, 9), false)⟩ true ((mkRat (276355642803) 1000000000000)),
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (136481041279) 200000000000)),
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨5, 0, 6, 7, 8⟩ ((5, 6, 7), false),
    .plucker ⟨6, 0, 1, 2, 9⟩ ((1, 6, 9), true),
    .plucker ⟨7, 0, 1, 5, 9⟩ ((5, 7, 9), true),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 1, 5, 9⟩ ((0, 8, 9), false),
    .plucker ⟨8, 0, 5, 6, 9⟩ ((6, 8, 9), false)],
   .cluster 0 3 8 9 5 6⟩

def bittt_node_rpmpmmppppStage0Input : Box := [((mkRat (163579) 500000), 1), ((mkRat (163579) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (180509) 1000000), (mkRat (159443) 200000)), ((mkRat (21957) 200000), (mkRat (646457) 1000000)), ((mkRat (103303) 500000), (mkRat (26263) 31250)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (406399) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (420671) 1000000), (mkRat (441077) 500000)), ((mkRat (5336) 15625), (mkRat (427447) 500000))]

def bittt_node_rpmpmmppppStage0Facts0 : List SFact := (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))

def bittt_node_rpmpmmppppStage0SignData1 : List SignStep := (bittt_node_rpmpmmppppStage0.signs.drop 0).take 8
def bittt_node_rpmpmmppppStage0Facts1 : List SFact := bittt_node_rpmpmmppppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppppStage0Facts0
theorem bittt_node_rpmpmmppppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts0 bittt_node_rpmpmmppppStage0SignData1 = some bittt_node_rpmpmmppppStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmppppStage0SignData2 : List SignStep := (bittt_node_rpmpmmppppStage0.signs.drop 8).take 8
def bittt_node_rpmpmmppppStage0Facts2 : List SFact := bittt_node_rpmpmmppppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppppStage0Facts1
theorem bittt_node_rpmpmmppppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts1 bittt_node_rpmpmmppppStage0SignData2 = some bittt_node_rpmpmmppppStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmppppStage0SignData3 : List SignStep := (bittt_node_rpmpmmppppStage0.signs.drop 16).take 8
def bittt_node_rpmpmmppppStage0Facts3 : List SFact := bittt_node_rpmpmmppppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppppStage0Facts2
theorem bittt_node_rpmpmmppppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts2 bittt_node_rpmpmmppppStage0SignData3 = some bittt_node_rpmpmmppppStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmppppStage0SignData4 : List SignStep := (bittt_node_rpmpmmppppStage0.signs.drop 24).take 8
def bittt_node_rpmpmmppppStage0Facts4 : List SFact := bittt_node_rpmpmmppppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppppStage0Facts3
theorem bittt_node_rpmpmmppppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts3 bittt_node_rpmpmmppppStage0SignData4 = some bittt_node_rpmpmmppppStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmppppStage0SignData5 : List SignStep := (bittt_node_rpmpmmppppStage0.signs.drop 32).take 3
def bittt_node_rpmpmmppppStage0Facts5 : List SFact := bittt_node_rpmpmmppppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppppStage0Facts4
theorem bittt_node_rpmpmmppppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts4 bittt_node_rpmpmmppppStage0SignData5 = some bittt_node_rpmpmmppppStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmppppStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts0 bittt_node_rpmpmmppppStage0.signs = some bittt_node_rpmpmmppppStage0Facts5 := by
  let chunks := bittt_node_rpmpmmppppStage0SignData1 ++ (bittt_node_rpmpmmppppStage0SignData2 ++ (bittt_node_rpmpmmppppStage0SignData3 ++ (bittt_node_rpmpmmppppStage0SignData4 ++ (bittt_node_rpmpmmppppStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmppppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts0 steps = some bittt_node_rpmpmmppppStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmppppStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmppppStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmppppStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmppppStage0Signs4_checked (bittt_node_rpmpmmppppStage0Signs5_checked)))))

theorem bittt_node_rpmpmmppppStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmppppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppppStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmppppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppppStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmppppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppppStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmppppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppppStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmppppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppppStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmppppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppppStage0Seeds6_checked :
    (listSlice bittt_node_rpmpmmppppStage0.area.seeds (48,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppppStage0Seeds_checked : bittt_node_rpmpmmppppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmppppStage0Seeds0_checked, bittt_node_rpmpmmppppStage0Seeds1_checked, bittt_node_rpmpmmppppStage0Seeds2_checked, bittt_node_rpmpmmppppStage0Seeds3_checked, bittt_node_rpmpmmppppStage0Seeds4_checked, bittt_node_rpmpmmppppStage0Seeds5_checked, bittt_node_rpmpmmppppStage0Seeds6_checked]

def bittt_node_rpmpmmppppStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨27, true, ((mkRat (347) 500))⟩,
    ⟨28, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (279) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (5631180741) 22675000000))⟩,
    ⟨48, true, ((mkRat (93) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨27, false, ((mkRat (11027) 12500))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (962204893) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨458, false, ((mkRat (70251672811) 100000000000))⟩,
    ⟨26, false, ((mkRat (4351) 6250))⟩,
    ⟨45, false, ((mkRat (619351) 1000000))⟩,
    ⟨357, false, ((mkRat (9081) 20000))⟩,
    ⟨36, false, ((mkRat (12801) 20000))⟩,
    ⟨25, true, ((mkRat (13693) 125000))⟩,
    ⟨45, true, ((mkRat (62203) 200000))⟩,
    ⟨57, false, ((mkRat (291459) 500000))⟩,
    ⟨58, false, ((mkRat (35039) 50000))⟩,
    ⟨68, true, ((mkRat (13693) 125000))⟩,
    ⟨257, true, ((mkRat (21469) 200000))⟩,
    ⟨258, true, ((mkRat (21469) 200000))⟩,
    ⟨347, true, ((mkRat (35279) 125000))⟩,
    ⟨267, true, ((mkRat (15981) 125000))⟩,
    ⟨78, true, ((mkRat (61219) 500000))⟩,
    ⟨268, true, ((mkRat (1361) 12500))⟩,
    ⟨257, true, ((mkRat (2077) 15625))⟩,
    ⟨258, true, ((mkRat (32543) 250000))⟩,
    ⟨268, true, ((mkRat (9439) 62500))⟩,
    ⟨468, true, ((mkRat (103667) 1000000))⟩,
    ⟨267, true, ((mkRat (147727) 1000000))⟩,
    ⟨46, true, ((mkRat (218341) 1000000))⟩,
    ⟨467, true, ((mkRat (26927) 250000))⟩,
    ⟨367, true, ((mkRat (183907) 1000000))⟩,
    ⟨26, false, ((mkRat (641433) 1000000))⟩,
    ⟨47, true, ((mkRat (1839) 6250))⟩,
    ⟨48, true, ((mkRat (38713) 250000))⟩,
    ⟨458, true, ((mkRat (289667) 1000000))⟩,
    ⟨359, true, ((mkRat (119967) 1000000))⟩,
    ⟨57, false, ((mkRat (19539) 40000))⟩,
    ⟨58, false, ((mkRat (117323) 200000))⟩,
    ⟨357, true, ((mkRat (221791) 1000000))⟩,
    ⟨45, true, ((mkRat (158091) 500000))⟩,
    ⟨68, true, ((mkRat (119487) 1000000))⟩,
    ⟨567, false, ((mkRat (243527) 1000000))⟩,
    ⟨468, true, ((mkRat (142219) 1000000))⟩,
    ⟨267, true, ((mkRat (196413) 1000000))⟩,
    ⟨367, true, ((mkRat (214513) 1000000))⟩,
    ⟨26, false, ((mkRat (592747) 1000000))⟩,
    ⟨36, false, ((mkRat (518537) 1000000))⟩,
    ⟨39, true, ((mkRat (305967) 1000000))⟩,
    ⟨458, true, ((mkRat (328219) 1000000))⟩,
    ⟨379, true, ((mkRat (96649) 1000000))⟩,
    ⟨78, true, ((mkRat (64201) 500000))⟩,
    ⟨257, true, ((mkRat (1411) 8000))⟩,
    ⟨468, true, ((mkRat (28591) 200000))⟩,
    ⟨489, true, ((mkRat (53273) 500000))⟩,
    ⟨347, true, ((mkRat (282649) 1000000))⟩,
    ⟨348, true, ((mkRat (146273) 500000))⟩,
    ⟨458, true, ((mkRat (65791) 200000))⟩,
    ⟨359, true, ((mkRat (126413) 1000000))⟩,
    ⟨357, true, ((mkRat (22183) 100000))⟩,
    ⟨68, true, ((mkRat (121501) 1000000))⟩,
    ⟨567, false, ((mkRat (243523) 1000000))⟩,
    ⟨468, true, ((mkRat (149699) 1000000))⟩,
    ⟨267, true, ((mkRat (205549) 1000000))⟩,
    ⟨367, true, ((mkRat (53741) 250000))⟩,
    ⟨26, false, ((mkRat (583611) 1000000))⟩,
    ⟨36, false, ((mkRat (259043) 500000))⟩,
    ⟨39, true, ((mkRat (312413) 1000000))⟩,
    ⟨458, true, ((mkRat (335699) 1000000))⟩,
    ⟨347, true, ((mkRat (146001) 500000))⟩,
    ⟨257, true, ((mkRat (178169) 1000000))⟩,
    ⟨489, true, ((mkRat (26637) 250000))⟩,
    ⟨47, true, ((mkRat (30401) 100000))⟩,
    ⟨48, true, ((mkRat (84199) 500000))⟩,
    ⟨348, true, ((mkRat (73137) 250000))⟩,
    ⟨359, true, ((mkRat (31991) 250000))⟩,
    ⟨57, false, ((mkRat (487559) 1000000))⟩,
    ⟨58, false, ((mkRat (117069) 200000))⟩,
    ⟨357, true, ((mkRat (55677) 250000))⟩,
    ⟨45, true, ((mkRat (158641) 500000))⟩,
    ⟨567, false, ((mkRat (242921) 1000000))⟩,
    ⟨468, true, ((mkRat (6147) 40000))⟩,
    ⟨267, true, ((mkRat (41233) 200000))⟩,
    ⟨367, true, ((mkRat (21541) 100000))⟩,
    ⟨26, false, ((mkRat (116599) 200000))⟩,
    ⟨36, false, ((mkRat (12941) 25000))⟩,
    ⟨39, true, ((mkRat (78491) 250000))⟩,
    ⟨458, true, ((mkRat (13587) 40000))⟩,
    ⟨78, true, ((mkRat (129671) 1000000))⟩,
    ⟨257, true, ((mkRat (178433) 1000000))⟩,
    ⟨489, true, ((mkRat (26703) 250000))⟩,
    ⟨48, true, ((mkRat (421) 2500))⟩,
    ⟨348, true, ((mkRat (73203) 250000))⟩,
    ⟨359, true, ((mkRat (16031) 125000))⟩,
    ⟨68, true, ((mkRat (12193) 100000))⟩,
    ⟨468, true, ((mkRat (77217) 500000))⟩,
    ⟨267, true, ((mkRat (206283) 1000000))⟩,
    ⟨367, true, ((mkRat (107753) 500000))⟩,
    ⟨26, false, ((mkRat (582877) 1000000))⟩,
    ⟨36, false, ((mkRat (64693) 125000))⟩,
    ⟨39, true, ((mkRat (39281) 125000))⟩,
    ⟨458, true, ((mkRat (170217) 500000))⟩,
    ⟨347, true, ((mkRat (146097) 500000))⟩,
    ⟨134, true, ((mkRat (63659) 500000))⟩,
    ⟨257, true, ((mkRat (178487) 1000000))⟩,
    ⟨245, true, ((mkRat (20107) 200000))⟩,
    ⟨47, true, ((mkRat (152101) 500000))⟩,
    ⟨48, true, ((mkRat (21083) 125000))⟩,
    ⟨359, true, ((mkRat (1283) 10000))⟩,
    ⟨57, false, ((mkRat (487541) 1000000))⟩,
    ⟨58, false, ((mkRat (14633) 25000))⟩,
    ⟨357, true, ((mkRat (111363) 500000))⟩,
    ⟨45, true, ((mkRat (39663) 125000))⟩,
    ⟨567, false, ((mkRat (242909) 1000000))⟩,
    ⟨468, true, ((mkRat (154631) 1000000))⟩,
    ⟨267, true, ((mkRat (206299) 1000000))⟩,
    ⟨367, true, ((mkRat (43103) 200000))⟩,
    ⟨24, true, ((mkRat (527383) 1000000))⟩,
    ⟨26, false, ((mkRat (582861) 1000000))⟩,
    ⟨36, false, ((mkRat (103507) 200000))⟩,
    ⟨39, true, ((mkRat (3143) 10000))⟩,
    ⟨458, true, ((mkRat (340631) 1000000))⟩,
    ⟨78, true, ((mkRat (4053) 31250))⟩,
    ⟨257, true, ((mkRat (178493) 1000000))⟩,
    ⟨489, true, ((mkRat (106817) 1000000))⟩,
    ⟨348, true, ((mkRat (292817) 1000000))⟩,
    ⟨13, true, ((mkRat (527383) 1000000))⟩,
    ⟨359, true, ((mkRat (12831) 100000))⟩,
    ⟨578, true, ((mkRat (103327) 1000000))⟩,
    ⟨68, true, ((mkRat (60969) 500000))⟩,
    ⟨468, true, ((mkRat (154669) 1000000))⟩,
    ⟨267, true, ((mkRat (206301) 1000000))⟩,
    ⟨367, true, ((mkRat (53879) 250000))⟩,
    ⟨26, false, ((mkRat (582859) 1000000))⟩,
    ⟨36, false, ((mkRat (258767) 500000))⟩,
    ⟨39, true, ((mkRat (31431) 100000))⟩,
    ⟨458, true, ((mkRat (340669) 1000000))⟩,
    ⟨17, true, ((mkRat (45387) 200000))⟩,
    ⟨15, true, ((mkRat (101837) 500000))⟩,
    ⟨379, true, ((mkRat (6091) 62500))⟩,
    ⟨257, true, ((mkRat (89247) 500000))⟩,
    ⟨12, true, ((mkRat (203109) 500000))⟩,
    ⟨48, true, ((mkRat (168669) 1000000))⟩,
    ⟨359, true, ((mkRat (128311) 1000000))⟩,
    ⟨58, false, ((mkRat (585319) 1000000))⟩,
    ⟨468, true, ((mkRat (154677) 1000000))⟩,
    ⟨267, true, ((mkRat (103151) 500000))⟩,
    ⟨367, true, ((mkRat (215517) 1000000))⟩,
    ⟨26, false, ((mkRat (291429) 500000))⟩,
    ⟨36, false, ((mkRat (517533) 1000000))⟩,
    ⟨39, true, ((mkRat (314311) 1000000))⟩,
    ⟨458, true, ((mkRat (340677) 1000000))⟩,
    ⟨25, false, ((mkRat (198429) 500000))⟩,
    ⟨359, true, ((mkRat (16039) 125000))⟩,
    ⟨468, true, ((mkRat (154679) 1000000))⟩,
    ⟨39, true, ((mkRat (39289) 125000))⟩,
    ⟨458, true, ((mkRat (340679) 1000000))⟩]
theorem bittt_node_rpmpmmppppStage0Records_eq : bittt_node_rpmpmmppppStage0Records = bittt_node_rpmpmmppppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmppppStage0Area0_checked :
    bittt_node_rpmpmmppppStage0.area.checkSlice .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts5 bittt_node_rpmpmmppppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppppStage0Area1_checked :
    bittt_node_rpmpmmppppStage0.area.checkSlice .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts5 bittt_node_rpmpmmppppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppppStage0Area2_checked :
    bittt_node_rpmpmmppppStage0.area.checkSlice .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts5 bittt_node_rpmpmmppppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppppStage0Area3_checked :
    bittt_node_rpmpmmppppStage0.area.checkSlice .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts5 bittt_node_rpmpmmppppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppppStage0Area4_checked :
    bittt_node_rpmpmmppppStage0.area.checkSlice .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts5 bittt_node_rpmpmmppppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppppStage0Area5_checked :
    bittt_node_rpmpmmppppStage0.area.checkSlice .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts5 bittt_node_rpmpmmppppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppppStage0Area6_checked :
    bittt_node_rpmpmmppppStage0.area.checkSlice .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts5 bittt_node_rpmpmmppppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppppStage0Area7_checked :
    bittt_node_rpmpmmppppStage0.area.checkSlice .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts5 bittt_node_rpmpmmppppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppppStage0Area8_checked :
    bittt_node_rpmpmmppppStage0.area.checkSlice .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts5 bittt_node_rpmpmmppppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppppStage0Area9_checked :
    bittt_node_rpmpmmppppStage0.area.checkSlice .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts5 bittt_node_rpmpmmppppStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppppStage0Area10_checked :
    bittt_node_rpmpmmppppStage0.area.checkSlice .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts5 bittt_node_rpmpmmppppStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppppStage0Area11_checked :
    bittt_node_rpmpmmppppStage0.area.checkSlice .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts5 bittt_node_rpmpmmppppStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppppStage0Area12_checked :
    bittt_node_rpmpmmppppStage0.area.checkSlice .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts5 bittt_node_rpmpmmppppStage0Records (144,4) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppppStage0Area_checked :
    bittt_node_rpmpmmppppStage0.area.check .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmppppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 4)] bittt_node_rpmpmmppppStage0Records_eq (by decide +kernel) bittt_node_rpmpmmppppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmppppStage0Area0_checked, bittt_node_rpmpmmppppStage0Area1_checked, bittt_node_rpmpmmppppStage0Area2_checked, bittt_node_rpmpmmppppStage0Area3_checked, bittt_node_rpmpmmppppStage0Area4_checked, bittt_node_rpmpmmppppStage0Area5_checked, bittt_node_rpmpmmppppStage0Area6_checked, bittt_node_rpmpmmppppStage0Area7_checked, bittt_node_rpmpmmppppStage0Area8_checked, bittt_node_rpmpmmppppStage0Area9_checked, bittt_node_rpmpmmppppStage0Area10_checked, bittt_node_rpmpmmppppStage0Area11_checked, bittt_node_rpmpmmppppStage0Area12_checked]

theorem bittt_node_rpmpmmppppStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmppppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts5 bittt_node_rpmpmmppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppppStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmppppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts5 bittt_node_rpmpmmppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppppStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmppppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts5 bittt_node_rpmpmmppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppppStage0Factors3_checked :
    (listSlice bittt_node_rpmpmmppppStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts5 bittt_node_rpmpmmppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppppStage0Factors4_checked :
    (listSlice bittt_node_rpmpmmppppStage0.coordinate.factors (32,5)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts5 bittt_node_rpmpmmppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppppStage0Factors_checked : bittt_node_rpmpmmppppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts5 bittt_node_rpmpmmppppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmppppStage0Factors0_checked, bittt_node_rpmpmmppppStage0Factors1_checked, bittt_node_rpmpmmppppStage0Factors2_checked, bittt_node_rpmpmmppppStage0Factors3_checked, bittt_node_rpmpmmppppStage0Factors4_checked]

def bittt_node_rpmpmmppppStage0CutData1 : List Cut := (bittt_node_rpmpmmppppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmppppStage0CutBox1 : Box := [((mkRat (203109) 500000), 1), ((mkRat (157341) 200000), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (180509) 1000000), (mkRat (159443) 200000)), ((mkRat (21957) 200000), (mkRat (646457) 1000000)), ((mkRat (103303) 500000), (mkRat (26263) 31250)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (347) 500), (mkRat (11027) 12500)), ((mkRat (406399) 1000000), (mkRat (441077) 500000)), ((mkRat (347) 500), 1), ((mkRat (420671) 1000000), (mkRat (441077) 500000)), ((mkRat (5336) 15625), (mkRat (427447) 500000))]
theorem bittt_node_rpmpmmppppStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0CutData1 = some bittt_node_rpmpmmppppStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmppppStage0CutData2 : List Cut := (bittt_node_rpmpmmppppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmppppStage0CutBox2 : Box := [((mkRat (527383) 1000000), 1), ((mkRat (157341) 200000), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (180509) 1000000), (mkRat (159443) 200000)), ((mkRat (21957) 200000), (mkRat (646457) 1000000)), ((mkRat (103303) 500000), (mkRat (26263) 31250)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (465163) 1000000), (mkRat (441077) 500000)), ((mkRat (146359) 200000), 1), ((mkRat (420671) 1000000), (mkRat (441077) 500000)), ((mkRat (5336) 15625), (mkRat (427447) 500000))]
theorem bittt_node_rpmpmmppppStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppppStage0CutBox1 bittt_node_rpmpmmppppStage0CutData2 = some bittt_node_rpmpmmppppStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmppppStage0CutData3 : List Cut := (bittt_node_rpmpmmppppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmppppStage0CutBox3 : Box := [((mkRat (527383) 1000000), (mkRat (488709) 500000)), ((mkRat (157341) 200000), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (208379) 1000000), (mkRat (79253) 100000)), ((mkRat (21957) 200000), (mkRat (63057) 125000)), ((mkRat (103303) 500000), (mkRat (26263) 31250)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (465163) 1000000), (mkRat (441077) 500000)), ((mkRat (39791) 50000), 1), ((mkRat (420671) 1000000), (mkRat (441077) 500000)), ((mkRat (5336) 15625), (mkRat (427447) 500000))]
theorem bittt_node_rpmpmmppppStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppppStage0CutBox2 bittt_node_rpmpmmppppStage0CutData3 = some bittt_node_rpmpmmppppStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmppppStage0CutData4 : List Cut := (bittt_node_rpmpmmppppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmppppStage0CutBox4 : Box := [((mkRat (527383) 1000000), (mkRat (488709) 500000)), ((mkRat (157341) 200000), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (208379) 1000000), (mkRat (750007) 1000000)), ((mkRat (21957) 200000), (mkRat (63057) 125000)), ((mkRat (103303) 500000), (mkRat (90863) 125000)), ((mkRat (298207) 1000000), (mkRat (370443) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (118923) 250000), (mkRat (441077) 500000)), ((mkRat (39791) 50000), 1), ((mkRat (420671) 1000000), (mkRat (876507) 1000000)), ((mkRat (5336) 15625), (mkRat (427447) 500000))]
theorem bittt_node_rpmpmmppppStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppppStage0CutBox3 bittt_node_rpmpmmppppStage0CutData4 = some bittt_node_rpmpmmppppStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmppppStage0CutData5 : List Cut := (bittt_node_rpmpmmppppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmppppStage0CutBox5 : Box := [((mkRat (527383) 1000000), (mkRat (488709) 500000)), ((mkRat (157341) 200000), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (393129) 1000000), (mkRat (750007) 1000000)), ((mkRat (112379) 1000000), (mkRat (63057) 125000)), ((mkRat (154689) 500000), (mkRat (90863) 125000)), ((mkRat (298207) 1000000), (mkRat (370443) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (118923) 250000), (mkRat (441077) 500000)), ((mkRat (39791) 50000), 1), ((mkRat (420671) 1000000), (mkRat (865177) 1000000)), ((mkRat (5336) 15625), (mkRat (427447) 500000))]
theorem bittt_node_rpmpmmppppStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppppStage0CutBox4 bittt_node_rpmpmmppppStage0CutData5 = some bittt_node_rpmpmmppppStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmppppStage0CutData6 : List Cut := (bittt_node_rpmpmmppppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmppppStage0CutBox6 : Box := [((mkRat (157341) 200000), (mkRat (488709) 500000)), ((mkRat (157341) 200000), (mkRat (488709) 500000)), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (393129) 1000000), (mkRat (750007) 1000000)), ((mkRat (112379) 1000000), (mkRat (63057) 125000)), ((mkRat (154689) 500000), (mkRat (90863) 125000)), ((mkRat (76943) 250000), (mkRat (370443) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (118923) 250000), (mkRat (441077) 500000)), ((mkRat (39791) 50000), 1), ((mkRat (456387) 1000000), (mkRat (865177) 1000000)), ((mkRat (176717) 500000), (mkRat (427447) 500000))]
theorem bittt_node_rpmpmmppppStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppppStage0CutBox5 bittt_node_rpmpmmppppStage0CutData6 = some bittt_node_rpmpmmppppStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmppppStage0CutData7 : List Cut := (bittt_node_rpmpmmppppStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmppppStage0CutBox7 : Box := [((mkRat (157341) 200000), (mkRat (488709) 500000)), ((mkRat (157341) 200000), (mkRat (488709) 500000)), ((mkRat (23787) 250000), (mkRat (311863) 1000000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (393129) 1000000), (mkRat (181857) 250000)), ((mkRat (112379) 1000000), (mkRat (18587) 40000)), ((mkRat (154689) 500000), (mkRat (90863) 125000)), ((mkRat (76943) 250000), (mkRat (370443) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (375703) 500000), (mkRat (11027) 12500)), ((mkRat (118923) 250000), (mkRat (441077) 500000)), ((mkRat (39791) 50000), 1), ((mkRat (456387) 1000000), (mkRat (865177) 1000000)), ((mkRat (176717) 500000), (mkRat (427447) 500000))]
theorem bittt_node_rpmpmmppppStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppppStage0CutBox6 bittt_node_rpmpmmppppStage0CutData7 = some bittt_node_rpmpmmppppStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmppppStage0CutData8 : List Cut := (bittt_node_rpmpmmppppStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmppppStage0CutBox8 : Box := [((mkRat (157341) 200000), (mkRat (486433) 500000)), ((mkRat (157341) 200000), (mkRat (488709) 500000)), ((mkRat (23787) 250000), (mkRat (311863) 1000000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (393129) 1000000), (mkRat (181857) 250000)), ((mkRat (112379) 1000000), (mkRat (18587) 40000)), ((mkRat (154689) 500000), (mkRat (90863) 125000)), ((mkRat (76943) 250000), (mkRat (370443) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (375703) 500000), (mkRat (881783) 1000000)), ((mkRat (118923) 250000), (mkRat (110229) 125000)), ((mkRat (32049) 40000), 1), ((mkRat (456387) 1000000), (mkRat (865177) 1000000)), ((mkRat (176717) 500000), (mkRat (427447) 500000))]
theorem bittt_node_rpmpmmppppStage0Cut8_checked : fastRefineBox (bittt_node_rpmpmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppppStage0CutBox7 bittt_node_rpmpmmppppStage0CutData8 = some bittt_node_rpmpmmppppStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmppppStage0CutData9 : List Cut := (bittt_node_rpmpmmppppStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmppppStage0CutBox9 : Box := [((mkRat (157341) 200000), (mkRat (486433) 500000)), ((mkRat (157341) 200000), (mkRat (488709) 500000)), ((mkRat (23787) 250000), (mkRat (311863) 1000000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (393129) 1000000), (mkRat (181857) 250000)), ((mkRat (112379) 1000000), (mkRat (18587) 40000)), ((mkRat (154689) 500000), (mkRat (726027) 1000000)), ((mkRat (76943) 250000), (mkRat (370443) 500000)), ((mkRat (614117) 1000000), 1), ((mkRat (375703) 500000), (mkRat (881783) 1000000)), ((mkRat (478959) 1000000), (mkRat (110229) 125000)), ((mkRat (32049) 40000), 1), ((mkRat (456387) 1000000), (mkRat (863491) 1000000)), ((mkRat (176717) 500000), (mkRat (425013) 500000))]
theorem bittt_node_rpmpmmppppStage0Cut9_checked : fastRefineBox (bittt_node_rpmpmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppppStage0CutBox8 bittt_node_rpmpmmppppStage0CutData9 = some bittt_node_rpmpmmppppStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmppppStage0CutData10 : List Cut := (bittt_node_rpmpmmppppStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmppppStage0CutBox10 : Box := [((mkRat (157341) 200000), (mkRat (486433) 500000)), ((mkRat (157341) 200000), (mkRat (488709) 500000)), ((mkRat (23787) 250000), (mkRat (311863) 1000000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (50903) 125000), (mkRat (181857) 250000)), ((mkRat (26081) 200000), (mkRat (18587) 40000)), ((mkRat (63963) 200000), (mkRat (726027) 1000000)), ((mkRat (309429) 1000000), (mkRat (370443) 500000)), ((mkRat (614117) 1000000), 1), ((mkRat (375703) 500000), (mkRat (881783) 1000000)), ((mkRat (478959) 1000000), (mkRat (110229) 125000)), ((mkRat (32049) 40000), 1), ((mkRat (456387) 1000000), (mkRat (863491) 1000000)), ((mkRat (44717) 125000), (mkRat (425013) 500000))]
theorem bittt_node_rpmpmmppppStage0Cut10_checked : fastRefineBox (bittt_node_rpmpmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppppStage0CutBox9 bittt_node_rpmpmmppppStage0CutData10 = some bittt_node_rpmpmmppppStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmppppStage0CutData11 : List Cut := (bittt_node_rpmpmmppppStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmppppStage0CutBox11 : Box := [((mkRat (157341) 200000), (mkRat (486433) 500000)), ((mkRat (157341) 200000), (mkRat (486433) 500000)), ((mkRat (23787) 250000), (mkRat (311863) 1000000)), ((mkRat (23787) 250000), (mkRat (401003) 1000000)), ((mkRat (50903) 125000), (mkRat (710269) 1000000)), ((mkRat (26081) 200000), (mkRat (18587) 40000)), ((mkRat (63963) 200000), (mkRat (726027) 1000000)), ((mkRat (309429) 1000000), (mkRat (370443) 500000)), ((mkRat (614117) 1000000), 1), ((mkRat (375703) 500000), (mkRat (881783) 1000000)), ((mkRat (478959) 1000000), (mkRat (110229) 125000)), ((mkRat (32049) 40000), 1), ((mkRat (470291) 1000000), (mkRat (863491) 1000000)), ((mkRat (44717) 125000), (mkRat (425013) 500000))]
theorem bittt_node_rpmpmmppppStage0Cut11_checked : fastRefineBox (bittt_node_rpmpmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppppStage0CutBox10 bittt_node_rpmpmmppppStage0CutData11 = some bittt_node_rpmpmmppppStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmppppStage0CutData12 : List Cut := (bittt_node_rpmpmmppppStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmppppStage0CutBox12 : Box := [((mkRat (157341) 200000), (mkRat (486433) 500000)), ((mkRat (787041) 1000000), (mkRat (486433) 500000)), ((mkRat (95593) 1000000), (mkRat (152889) 500000)), ((mkRat (95593) 1000000), (mkRat (401003) 1000000)), ((mkRat (50903) 125000), (mkRat (710269) 1000000)), ((mkRat (26081) 200000), (mkRat (18587) 40000)), ((mkRat (63963) 200000), (mkRat (726027) 1000000)), ((mkRat (309429) 1000000), (mkRat (370443) 500000)), ((mkRat (614117) 1000000), 1), ((mkRat (150541) 200000), (mkRat (881783) 1000000)), ((mkRat (478959) 1000000), (mkRat (110229) 125000)), ((mkRat (32049) 40000), 1), ((mkRat (470291) 1000000), (mkRat (863491) 1000000)), ((mkRat (44717) 125000), (mkRat (425013) 500000))]
theorem bittt_node_rpmpmmppppStage0Cut12_checked : fastRefineBox (bittt_node_rpmpmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppppStage0CutBox11 bittt_node_rpmpmmppppStage0CutData12 = some bittt_node_rpmpmmppppStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmppppStage0CutData13 : List Cut := (bittt_node_rpmpmmppppStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmppppStage0CutBox13 : Box := [((mkRat (157341) 200000), (mkRat (38661) 40000)), ((mkRat (787041) 1000000), (mkRat (486433) 500000)), ((mkRat (95593) 1000000), (mkRat (152889) 500000)), ((mkRat (95593) 1000000), (mkRat (401003) 1000000)), ((mkRat (50903) 125000), (mkRat (710269) 1000000)), ((mkRat (26081) 200000), (mkRat (18587) 40000)), ((mkRat (63963) 200000), (mkRat (726027) 1000000)), ((mkRat (309429) 1000000), (mkRat (370443) 500000)), ((mkRat (614117) 1000000), 1), ((mkRat (150541) 200000), (mkRat (881697) 1000000)), ((mkRat (478959) 1000000), (mkRat (220427) 250000)), ((mkRat (80821) 100000), 1), ((mkRat (470291) 1000000), (mkRat (863491) 1000000)), ((mkRat (44717) 125000), (mkRat (425013) 500000))]
theorem bittt_node_rpmpmmppppStage0Cut13_checked : fastRefineBox (bittt_node_rpmpmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppppStage0CutBox12 bittt_node_rpmpmmppppStage0CutData13 = some bittt_node_rpmpmmppppStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmppppStage0CutData14 : List Cut := (bittt_node_rpmpmmppppStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmppppStage0CutBox14 : Box := [((mkRat (157341) 200000), (mkRat (38661) 40000)), ((mkRat (787041) 1000000), (mkRat (486433) 500000)), ((mkRat (95593) 1000000), (mkRat (152889) 500000)), ((mkRat (95593) 1000000), (mkRat (401003) 1000000)), ((mkRat (50903) 125000), (mkRat (710269) 1000000)), ((mkRat (26081) 200000), (mkRat (18587) 40000)), ((mkRat (63963) 200000), (mkRat (362921) 500000)), ((mkRat (309429) 1000000), (mkRat (740569) 1000000)), ((mkRat (156397) 250000), 1), ((mkRat (150541) 200000), (mkRat (881697) 1000000)), ((mkRat (1523) 3125), (mkRat (220427) 250000)), ((mkRat (80821) 100000), 1), ((mkRat (470291) 1000000), (mkRat (863491) 1000000)), ((mkRat (44717) 125000), (mkRat (848157) 1000000))]
theorem bittt_node_rpmpmmppppStage0Cut14_checked : fastRefineBox (bittt_node_rpmpmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppppStage0CutBox13 bittt_node_rpmpmmppppStage0CutData14 = some bittt_node_rpmpmmppppStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmppppStage0CutData15 : List Cut := (bittt_node_rpmpmmppppStage0.coordinate.updates.drop 70).take 5
def bittt_node_rpmpmmppppStage0CutBox15 : Box := [((mkRat (157341) 200000), (mkRat (38661) 40000)), ((mkRat (787041) 1000000), (mkRat (486433) 500000)), ((mkRat (95593) 1000000), (mkRat (152889) 500000)), ((mkRat (95593) 1000000), (mkRat (401003) 1000000)), ((mkRat (410041) 1000000), (mkRat (710269) 1000000)), ((mkRat (131927) 1000000), (mkRat (18587) 40000)), ((mkRat (162513) 500000), (mkRat (362921) 500000)), ((mkRat (31007) 100000), (mkRat (740569) 1000000)), ((mkRat (156397) 250000), 1), ((mkRat (150541) 200000), (mkRat (881697) 1000000)), ((mkRat (1523) 3125), (mkRat (220427) 250000)), ((mkRat (80821) 100000), 1), ((mkRat (470291) 1000000), (mkRat (215721) 250000)), ((mkRat (44717) 125000), (mkRat (848157) 1000000))]
theorem bittt_node_rpmpmmppppStage0Cut15_checked : fastRefineBox (bittt_node_rpmpmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppppStage0CutBox14 bittt_node_rpmpmmppppStage0CutData15 = some bittt_node_rpmpmmppppStage0CutBox15 := by
  decide +kernel

def bittt_node_rpmpmmppppStage0CutData16 : List Cut := (bittt_node_rpmpmmppppStage0.coordinate.updates.drop 75).take 5
def bittt_node_rpmpmmppppStage0CutBox16 : Box := [((mkRat (787041) 1000000), (mkRat (38661) 40000)), ((mkRat (787041) 1000000), (mkRat (38661) 40000)), ((mkRat (95593) 1000000), (mkRat (152889) 500000)), ((mkRat (95593) 1000000), (mkRat (401003) 1000000)), ((mkRat (410041) 1000000), (mkRat (710269) 1000000)), ((mkRat (131927) 1000000), (mkRat (18587) 40000)), ((mkRat (162513) 500000), (mkRat (362921) 500000)), ((mkRat (31007) 100000), (mkRat (18487) 25000)), ((mkRat (156397) 250000), 1), ((mkRat (150541) 200000), (mkRat (881697) 1000000)), ((mkRat (1523) 3125), (mkRat (220427) 250000)), ((mkRat (80821) 100000), 1), ((mkRat (471997) 1000000), (mkRat (215721) 250000)), ((mkRat (89817) 250000), (mkRat (848157) 1000000))]
theorem bittt_node_rpmpmmppppStage0Cut16_checked : fastRefineBox (bittt_node_rpmpmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppppStage0CutBox15 bittt_node_rpmpmmppppStage0CutData16 = some bittt_node_rpmpmmppppStage0CutBox16 := by
  decide +kernel

def bittt_node_rpmpmmppppStage0CutData17 : List Cut := (bittt_node_rpmpmmppppStage0.coordinate.updates.drop 80).take 3
def bittt_node_rpmpmmppppStage0CutBox17 : Box := [((mkRat (787041) 1000000), (mkRat (38661) 40000)), ((mkRat (787041) 1000000), (mkRat (38661) 40000)), ((mkRat (95593) 1000000), (mkRat (152889) 500000)), ((mkRat (95593) 1000000), (mkRat (100177) 250000)), ((mkRat (410041) 1000000), (mkRat (702413) 1000000)), ((mkRat (131927) 1000000), (mkRat (18587) 40000)), ((mkRat (162513) 500000), (mkRat (362921) 500000)), ((mkRat (31007) 100000), (mkRat (18487) 25000)), ((mkRat (156397) 250000), 1), ((mkRat (150541) 200000), (mkRat (881697) 1000000)), ((mkRat (1523) 3125), (mkRat (220427) 250000)), ((mkRat (80821) 100000), 1), ((mkRat (473961) 1000000), (mkRat (215721) 250000)), ((mkRat (89817) 250000), (mkRat (848157) 1000000))]
theorem bittt_node_rpmpmmppppStage0Cut17_checked : fastRefineBox (bittt_node_rpmpmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppppStage0CutBox16 bittt_node_rpmpmmppppStage0CutData17 = some bittt_node_rpmpmmppppStage0CutBox17 := by
  decide +kernel

theorem bittt_node_rpmpmmppppStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0.coordinate.updates = some bittt_node_rpmpmmppppStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmppppStage0CutData1 ++ (bittt_node_rpmpmmppppStage0CutData2 ++ (bittt_node_rpmpmmppppStage0CutData3 ++ (bittt_node_rpmpmmppppStage0CutData4 ++ (bittt_node_rpmpmmppppStage0CutData5 ++ (bittt_node_rpmpmmppppStage0CutData6 ++ (bittt_node_rpmpmmppppStage0CutData7 ++ (bittt_node_rpmpmmppppStage0CutData8 ++ (bittt_node_rpmpmmppppStage0CutData9 ++ (bittt_node_rpmpmmppppStage0CutData10 ++ (bittt_node_rpmpmmppppStage0CutData11 ++ (bittt_node_rpmpmmppppStage0CutData12 ++ (bittt_node_rpmpmmppppStage0CutData13 ++ (bittt_node_rpmpmmppppStage0CutData14 ++ (bittt_node_rpmpmmppppStage0CutData15 ++ (bittt_node_rpmpmmppppStage0CutData16 ++ (bittt_node_rpmpmmppppStage0CutData17))))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmppppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmppppStage0CutBox17 = bittt_node_rpmpmmppppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppppStage0Input updates = some bittt_node_rpmpmmppppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmppppStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmppppStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmppppStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmppppStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmppppStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmppppStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmppppStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmppppStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmppppStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmppppStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmppppStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmppppStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmppppStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmppppStage0Cut14_checked (fastRefineBox_compose bittt_node_rpmpmmppppStage0Cut15_checked (fastRefineBox_compose bittt_node_rpmpmmppppStage0Cut16_checked (bittt_node_rpmpmmppppStage0Cut17_checked))))))))))))))))))

theorem bittt_node_rpmpmmppppStage0Coordinate_checked :
    bittt_node_rpmpmmppppStage0.coordinate.check .bittt bittt_node_rpmpmmppppStage0Input bittt_node_rpmpmmppppStage0Facts5 bittt_node_rpmpmmppppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmppppStage0Factors_checked bittt_node_rpmpmmppppStage0Cuts_checked

theorem bittt_node_rpmpmmppppStage0_checked : bittt_node_rpmpmmppppStage0.check .bittt bittt_node_rpmpmmppppStage0Input (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmppppStage0Signs_checked bittt_node_rpmpmmppppStage0Area_checked (bittt_node_rpmpmmppppStage0Records_eq ▸ bittt_node_rpmpmmppppStage0Coordinate_checked)

def bittt_node_rpmpmmppppEndInput : Box := [((mkRat (787041) 1000000), (mkRat (38661) 40000)), ((mkRat (787041) 1000000), (mkRat (38661) 40000)), ((mkRat (95593) 1000000), (mkRat (152889) 500000)), ((mkRat (95593) 1000000), (mkRat (100177) 250000)), ((mkRat (410041) 1000000), (mkRat (702413) 1000000)), ((mkRat (131927) 1000000), (mkRat (18587) 40000)), ((mkRat (162513) 500000), (mkRat (362921) 500000)), ((mkRat (31007) 100000), (mkRat (18487) 25000)), ((mkRat (156397) 250000), 1), ((mkRat (150541) 200000), (mkRat (881697) 1000000)), ((mkRat (1523) 3125), (mkRat (220427) 250000)), ((mkRat (80821) 100000), 1), ((mkRat (473961) 1000000), (mkRat (215721) 250000)), ((mkRat (89817) 250000), (mkRat (848157) 1000000))]

def bittt_node_rpmpmmppppEndFacts0 : List SFact := (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))

def bittt_node_rpmpmmppppEndSignData1 : List SignStep := (bittt_node_rpmpmmppppEnd.signs.drop 0).take 8
def bittt_node_rpmpmmppppEndFacts1 : List SFact := bittt_node_rpmpmmppppEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppppEndFacts0
theorem bittt_node_rpmpmmppppEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmpmmppppEndInput bittt_node_rpmpmmppppEndFacts0 bittt_node_rpmpmmppppEndSignData1 = some bittt_node_rpmpmmppppEndFacts1 := by
  decide +kernel

def bittt_node_rpmpmmppppEndSignData2 : List SignStep := (bittt_node_rpmpmmppppEnd.signs.drop 8).take 8
def bittt_node_rpmpmmppppEndFacts2 : List SFact := bittt_node_rpmpmmppppEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppppEndFacts1
theorem bittt_node_rpmpmmppppEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmpmmppppEndInput bittt_node_rpmpmmppppEndFacts1 bittt_node_rpmpmmppppEndSignData2 = some bittt_node_rpmpmmppppEndFacts2 := by
  decide +kernel

def bittt_node_rpmpmmppppEndSignData3 : List SignStep := (bittt_node_rpmpmmppppEnd.signs.drop 16).take 8
def bittt_node_rpmpmmppppEndFacts3 : List SFact := bittt_node_rpmpmmppppEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppppEndFacts2
theorem bittt_node_rpmpmmppppEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmpmmppppEndInput bittt_node_rpmpmmppppEndFacts2 bittt_node_rpmpmmppppEndSignData3 = some bittt_node_rpmpmmppppEndFacts3 := by
  decide +kernel

def bittt_node_rpmpmmppppEndSignData4 : List SignStep := (bittt_node_rpmpmmppppEnd.signs.drop 24).take 8
def bittt_node_rpmpmmppppEndFacts4 : List SFact := bittt_node_rpmpmmppppEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppppEndFacts3
theorem bittt_node_rpmpmmppppEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmpmmppppEndInput bittt_node_rpmpmmppppEndFacts3 bittt_node_rpmpmmppppEndSignData4 = some bittt_node_rpmpmmppppEndFacts4 := by
  decide +kernel

def bittt_node_rpmpmmppppEndSignData5 : List SignStep := (bittt_node_rpmpmmppppEnd.signs.drop 32).take 8
def bittt_node_rpmpmmppppEndFacts5 : List SFact := bittt_node_rpmpmmppppEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppppEndFacts4
theorem bittt_node_rpmpmmppppEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmpmmppppEndInput bittt_node_rpmpmmppppEndFacts4 bittt_node_rpmpmmppppEndSignData5 = some bittt_node_rpmpmmppppEndFacts5 := by
  decide +kernel

def bittt_node_rpmpmmppppEndSignData6 : List SignStep := (bittt_node_rpmpmmppppEnd.signs.drop 40).take 6
def bittt_node_rpmpmmppppEndFacts6 : List SFact := bittt_node_rpmpmmppppEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppppEndFacts5
theorem bittt_node_rpmpmmppppEndSigns6_checked :
    replaySigns .bittt bittt_node_rpmpmmppppEndInput bittt_node_rpmpmmppppEndFacts5 bittt_node_rpmpmmppppEndSignData6 = some bittt_node_rpmpmmppppEndFacts6 := by
  decide +kernel

theorem bittt_node_rpmpmmppppEndSigns_checked :
    replaySigns .bittt bittt_node_rpmpmmppppEndInput bittt_node_rpmpmmppppEndFacts0 bittt_node_rpmpmmppppEnd.signs = some bittt_node_rpmpmmppppEndFacts6 := by
  let chunks := bittt_node_rpmpmmppppEndSignData1 ++ (bittt_node_rpmpmmppppEndSignData2 ++ (bittt_node_rpmpmmppppEndSignData3 ++ (bittt_node_rpmpmmppppEndSignData4 ++ (bittt_node_rpmpmmppppEndSignData5 ++ (bittt_node_rpmpmmppppEndSignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmppppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmppppEndInput bittt_node_rpmpmmppppEndFacts0 steps = some bittt_node_rpmpmmppppEndFacts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmppppEndSigns1_checked (replaySigns_compose bittt_node_rpmpmmppppEndSigns2_checked (replaySigns_compose bittt_node_rpmpmmppppEndSigns3_checked (replaySigns_compose bittt_node_rpmpmmppppEndSigns4_checked (replaySigns_compose bittt_node_rpmpmmppppEndSigns5_checked (bittt_node_rpmpmmppppEndSigns6_checked))))))

theorem bittt_node_rpmpmmppppEnd_checked : bittt_node_rpmpmmppppEnd.check .bittt bittt_node_rpmpmmppppEndInput (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rpmpmmppppEndSigns_checked
  decide +kernel

def bittt_node_rpmpmmpppp : Branch :=
  .refine bittt_node_rpmpmmppppStage0 (.geometry bittt_node_rpmpmmppppEnd)

theorem bittt_node_rpmpmmpppp_checked : bittt_node_rpmpmmpppp.check .bittt [((mkRat (163579) 500000), 1), ((mkRat (163579) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (180509) 1000000), (mkRat (159443) 200000)), ((mkRat (21957) 200000), (mkRat (646457) 1000000)), ((mkRat (103303) 500000), (mkRat (26263) 31250)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (406399) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (420671) 1000000), (mkRat (441077) 500000)), ((mkRat (5336) 15625), (mkRat (427447) 500000))] (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  change bittt_node_rpmpmmppppStage0.check .bittt bittt_node_rpmpmmppppStage0Input (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) && (bittt_node_rpmpmmppppEnd.check .bittt bittt_node_rpmpmmppppEndInput (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))) = true
  rw [bittt_node_rpmpmmppppStage0_checked, bittt_node_rpmpmmppppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
