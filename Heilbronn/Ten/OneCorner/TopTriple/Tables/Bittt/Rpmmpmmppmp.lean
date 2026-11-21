module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmmpmmppmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmmpmmppmpStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-12042409837) 113375000000)),
    .box (0, 3, 9) true ((mkRat (731747399) 56687500000)),
    .box (0, 4, 9) false ((mkRat (-2291292917) 226750000000)),
    .support ⟨(0, 1, 5), [], 7, ((1, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 6), [], 8, ((1, 6, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 4, 5), [], 7, ((4, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 2, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨2, 0, 4, 6, 8⟩ ((2, 6, 8), false),
    .plucker ⟨2, 0, 4, 6, 9⟩ ((2, 6, 9), false),
    .plucker ⟨5, 0, 4, 6, 8⟩ ((5, 6, 8), false),
    .plucker ⟨5, 0, 4, 6, 9⟩ ((5, 6, 9), false)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (120409) 250000))),
    (.floor (0, 1, 3) false, ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 8) false, ((mkRat (139010629) 500000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 8) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 7) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 8) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 5, 8) true .box, ((mkRat (36614414141) 50000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (66356153) 113375000))),
    (.cap (1, 2, 4) true .box, ((mkRat (66356153) 113375000))),
    (.cap (1, 3, 4) true .box, ((mkRat (124226149) 226750000))),
    (.cap (1, 3, 8) true .box, ((mkRat (418087277) 500000000))),
    (.cap (1, 5, 8) true .box, ((mkRat (19302852751) 25000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (96157317857) 226750000000)))], #[⟨.relation (.plucker ⟨0, 2, 3, 5, 8⟩), [4, 16, 6, 8, 51], ⟨areaIndex (0, 2, 5), true, ((mkRat (9399) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [7, 19, 9, 14, 51], ⟨areaIndex (0, 4, 6), true, ((mkRat (53953) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [29, 7, 33, 4, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [34, 2, 25, 7, 55], ⟨areaIndex (0, 4, 8), true, ((mkRat (189623) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 4⟩), [30, 62, 34, 6, 51], ⟨areaIndex (2, 4, 8), true, ((mkRat (54859) 250000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [21, 8, 24, 4, 22, 7, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (129833) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 5 6), [24, 19, 40, 3, 26, 62, 52], ⟨areaIndex (1, 4, 6), true, ((mkRat (94823) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 5), [61, 16, 64, 11, 27, 62, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (71413) 500000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [64, 19, 40, 6, 32, 62, 52], ⟨areaIndex (2, 4, 6), true, ((mkRat (32177) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [66, 19, 40, 11, 36, 62, 52], ⟨areaIndex (3, 4, 6), true, ((mkRat (65179) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [13, 23, 40, 0, 60, 22, 54], ⟨areaIndex (0, 5, 6), true, ((mkRat (138009) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [34, 59, 62, 27, 11, 64, 49], ⟨areaIndex (2, 5, 8), true, ((mkRat (13513) 100000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [34, 5, 62, 28, 11, 67, 49], ⟨areaIndex (2, 6, 8), true, ((mkRat (186411) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 40, 61, 69, 7, 32, 47], ⟨areaIndex (3, 5, 6), true, ((mkRat (12993) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [34, 69, 62, 72, 11, 40, 49], ⟨areaIndex (5, 6, 8), true, ((mkRat (123827) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [32, 59, 69], ⟨areaIndex (0, 2, 6), true, ((mkRat (324999) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [71, 48, 19], ⟨areaIndex (0, 2, 6), false, ((mkRat (720589) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [72, 8, 69], ⟨areaIndex (0, 3, 6), true, ((mkRat (334953) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [40, 60, 69], ⟨areaIndex (0, 4, 5), true, ((mkRat (67783) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [69, 19, 73], ⟨areaIndex (0, 5, 8), true, ((mkRat (88709) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 5, 6)), [40, 65, 26], ⟨areaIndex (1, 4, 5), true, ((mkRat (280823) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [47, 64, 77, 59, 10, 29, 33], ⟨areaIndex (3, 5, 7), true, ((mkRat (134631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [47, 67, 60, 74, 11, 30, 34], ⟨areaIndex (3, 6, 8), true, ((mkRat (230803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [47, 67, 60, 74, 12, 31, 35], ⟨areaIndex (3, 6, 9), true, ((mkRat (116939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [75, 32, 69, 59, 7, 61, 68], ⟨areaIndex (3, 4, 5), true, ((mkRat (218291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 8, false⟩, [75, 32, 69, 59, 11, 30, 81], ⟨areaIndex (3, 5, 8), true, ((mkRat (9427) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [75, 32, 69, 59, 12, 31, 82], ⟨areaIndex (3, 5, 9), true, ((mkRat (120127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, false⟩, [49, 83, 77, 8, 44, 45], ⟨areaIndex (0, 1, 5), false, ((mkRat (144749) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [49, 83, 77, 8, 49], ⟨areaIndex (0, 4, 5), false, ((mkRat (34003) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, false⟩, [49, 83, 77, 8, 51, 62], ⟨areaIndex (0, 5, 8), false, ((mkRat (642647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [49, 83, 77, 8, 45, 55], ⟨areaIndex (1, 4, 5), false, ((mkRat (464437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [49, 83, 77, 8, 20, 37, 41], ⟨areaIndex (5, 7, 8), true, ((mkRat (33489) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 2, false⟩, [51, 84, 78, 8, 4, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (25329) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [51, 81, 19, 76, 7, 62], ⟨areaIndex (0, 4, 6), true, ((mkRat (9183) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 8, false⟩, [87, 40, 69, 92, 6, 63, 70], ⟨areaIndex (2, 6, 8), true, ((mkRat (45733) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 8, false⟩, [87, 40, 69, 92, 11, 34, 84], ⟨areaIndex (3, 6, 8), true, ((mkRat (13801) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 7, 8, false⟩, [87, 40, 69, 92, 20, 41, 90], ⟨areaIndex (6, 7, 8), true, ((mkRat (31821) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 1, 4, true⟩, [88, 73, 19, 69, 2, 79, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (6009) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 1, false⟩, [89, 40, 26, 96, 45, 86], ⟨areaIndex (0, 1, 6), false, ((mkRat (257239) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [89, 40, 26, 96, 1, 7, 8], ⟨areaIndex (0, 3, 6), true, ((mkRat (362537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 1, 8, false⟩, [89, 40, 26, 96, 25, 57], ⟨areaIndex (1, 6, 8), false, ((mkRat (27767) 62500))⟩⟩,
    ⟨.support (.pentagon ⟨(8, 4, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (833) 1000), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 2, 4) true [5, 6]), ((mkRat (347) 500))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 4, 8) false .box), ((mkRat (394577) 500000))⟩, ⟨.seed (.cost (2, 3, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (3, 4, 8), areaIndex (2, 3, 8), areaIndex (2, 4, 8), (mkRat (2076481) 1000000)⟩, [34, 58], ⟨areaIndex (2, 4, 8), true, ((mkRat (222021) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 6), [48, 93, 19], ⟨areaIndex (0, 2, 6), false, ((mkRat (135667) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [80, 8, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (320631) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [94, 98, 19], ⟨areaIndex (0, 3, 8), true, ((mkRat (731557) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [51, 94, 19], ⟨areaIndex (0, 3, 6), false, ((mkRat (148431) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [85, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (306127) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [40, 92, 69], ⟨areaIndex (0, 4, 5), true, ((mkRat (377937) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [18, 19, 95], ⟨areaIndex (0, 7, 8), true, ((mkRat (78321) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 5) 6), [40, 96, 26], ⟨areaIndex (1, 4, 5), true, ((mkRat (15309) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [7, 19, 98, 62, 51], ⟨areaIndex (0, 4, 6), true, ((mkRat (152361) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [40, 4, 32, 7, 67, 8, 104], ⟨areaIndex (2, 4, 5), true, ((mkRat (165999) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 5 6 8), [32, 103, 73, 4, 93, 8, 104], ⟨areaIndex (2, 5, 8), true, ((mkRat (169803) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [110, 19, 40, 6, 32, 62, 88], ⟨areaIndex (2, 4, 6), true, ((mkRat (75947) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [83, 19, 40, 103, 72, 62, 88], ⟨areaIndex (3, 4, 6), true, ((mkRat (84063) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [106, 23, 40, 0, 109, 22, 54], ⟨areaIndex (0, 5, 6), true, ((mkRat (80397) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 40, 61, 114, 7, 32, 47], ⟨areaIndex (3, 5, 6), true, ((mkRat (10681) 100000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [34, 114, 62, 115, 103, 40, 49], ⟨areaIndex (5, 6, 8), true, ((mkRat (134311) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [99, 97, 19], ⟨areaIndex (0, 1, 8), false, ((mkRat (3463) 4000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [40, 109, 114], ⟨areaIndex (0, 4, 5), true, ((mkRat (81231) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [114, 19, 116], ⟨areaIndex (0, 5, 8), true, ((mkRat (77621) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [112, 23, 96], ⟨areaIndex (1, 2, 4), true, ((mkRat (182537) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [47, 110, 118, 91, 102, 29, 33], ⟨areaIndex (3, 5, 7), true, ((mkRat (149631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [47, 110, 118, 91, 103, 30, 34], ⟨areaIndex (3, 5, 8), true, ((mkRat (54461) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [47, 110, 118, 91, 105, 31, 35], ⟨areaIndex (3, 5, 9), true, ((mkRat (64189) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [101, 32, 114, 91, 7, 61, 113], ⟨areaIndex (3, 4, 5), true, ((mkRat (45949) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, false⟩, [49, 124, 118, 8, 44, 45], ⟨areaIndex (0, 1, 5), false, ((mkRat (712191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [49, 124, 118, 8, 49], ⟨areaIndex (0, 4, 5), false, ((mkRat (334303) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, false⟩, [49, 124, 118, 8, 51, 62], ⟨areaIndex (0, 5, 8), false, ((mkRat (157881) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [49, 124, 118, 8, 45, 55], ⟨areaIndex (1, 4, 5), false, ((mkRat (115689) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 8, false⟩, [49, 124, 118, 8, 117, 56, 25], ⟨areaIndex (1, 5, 8), false, ((mkRat (190923) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [49, 124, 118, 8, 107, 37, 41], ⟨areaIndex (5, 7, 8), true, ((mkRat (2881) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [51, 122, 119, 8, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (4791) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 2, false⟩, [51, 122, 119, 8, 4, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (10453) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [51, 122, 119, 8, 49, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (469) 1000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [51, 94, 19, 98, 127, 122], ⟨areaIndex (5, 6, 8), false, ((mkRat (155833) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 8, false⟩, [126, 40, 114, 109, 6, 100, 111], ⟨areaIndex (2, 6, 8), true, ((mkRat (127637) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 8, false⟩, [126, 40, 114, 109, 103, 34, 122], ⟨areaIndex (3, 6, 8), true, ((mkRat (152003) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 7, 8, false⟩, [126, 40, 114, 109, 107, 41, 130], ⟨areaIndex (6, 7, 8), true, ((mkRat (135273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 1, 4, true⟩, [127, 116, 19, 114, 2, 108, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (124393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 1, false⟩, [128, 40, 26, 138, 45, 125], ⟨areaIndex (0, 1, 6), false, ((mkRat (63351) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [128, 40, 26, 138, 1, 7, 8], ⟨areaIndex (0, 3, 6), true, ((mkRat (90879) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 1, 8, false⟩, [128, 40, 26, 138, 25, 129], ⟨areaIndex (1, 6, 8), false, ((mkRat (109511) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [120, 53], ⟨areaIndex (1, 3, 4), true, ((mkRat (199501) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 132, 131], ⟨areaIndex (0, 1, 2), true, ((mkRat (252077) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [32, 132, 114], ⟨areaIndex (0, 2, 6), true, ((mkRat (89581) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 6), [135, 144, 19], ⟨areaIndex (0, 2, 8), true, ((mkRat (353299) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 6), [48, 135, 19], ⟨areaIndex (0, 2, 6), false, ((mkRat (325863) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [121, 8, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (335631) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [136, 140, 19], ⟨areaIndex (0, 3, 8), true, ((mkRat (380261) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [51, 136, 19], ⟨areaIndex (0, 3, 6), false, ((mkRat (282869) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [123, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (157189) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [18, 19, 137], ⟨areaIndex (0, 7, 8), true, ((mkRat (321273) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 5) 6), [40, 138, 26], ⟨areaIndex (1, 4, 5), true, ((mkRat (310393) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [7, 19, 140, 62, 51], ⟨areaIndex (0, 4, 6), true, ((mkRat (152553) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [34, 1, 142, 148, 49], ⟨areaIndex (1, 3, 8), true, ((mkRat (348363) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [29, 148, 37, 4, 50], ⟨areaIndex (2, 3, 8), true, ((mkRat (96093) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [27, 118, 110, 8, 133], ⟨areaIndex (0, 2, 5), true, ((mkRat (56727) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 4⟩), [155, 62, 34, 145, 51], ⟨areaIndex (2, 4, 8), true, ((mkRat (13981) 62500))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [40, 4, 32, 7, 112, 8, 149], ⟨areaIndex (2, 4, 5), true, ((mkRat (178023) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 5 6 8), [32, 148, 116, 4, 135, 8, 149], ⟨areaIndex (2, 5, 8), true, ((mkRat (94531) 500000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [158, 19, 40, 145, 32, 62, 127], ⟨areaIndex (2, 4, 6), true, ((mkRat (39549) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [124, 19, 40, 148, 115, 62, 127], ⟨areaIndex (3, 4, 6), true, ((mkRat (1779) 10000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [118, 23, 40, 143, 153, 22, 54], ⟨areaIndex (0, 5, 6), true, ((mkRat (84443) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 40, 61, 162, 7, 32, 47], ⟨areaIndex (3, 5, 6), true, ((mkRat (107827) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [34, 162, 62, 163, 148, 40, 49], ⟨areaIndex (5, 6, 8), true, ((mkRat (279) 2000))⟩⟩,
    ⟨.relation (.six 5 6 1 3 4 8), [34, 26, 25, 163, 154, 40, 134], ⟨areaIndex (1, 3, 4), true, ((mkRat (109689) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [141, 139, 19], ⟨areaIndex (0, 1, 8), false, ((mkRat (212963) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [158, 156, 118], ⟨areaIndex (0, 2, 4), true, ((mkRat (21801) 31250))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [32, 156, 162], ⟨areaIndex (0, 2, 6), true, ((mkRat (18767) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [135, 168, 19], ⟨areaIndex (0, 2, 8), true, ((mkRat (361807) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [163, 8, 162], ⟨areaIndex (0, 3, 6), true, ((mkRat (369713) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [136, 170, 19], ⟨areaIndex (0, 3, 8), true, ((mkRat (766719) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [40, 153, 162], ⟨areaIndex (0, 4, 5), true, ((mkRat (414439) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [162, 19, 164], ⟨areaIndex (0, 5, 8), true, ((mkRat (200693) 500000))⟩⟩,
    ⟨.relation (.contact 0), [167], ⟨areaIndex (0, 1, 3), true, ((mkRat (21801) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [47, 158, 172, 156, 147, 29, 33], ⟨areaIndex (3, 5, 7), true, ((mkRat (9831) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [47, 158, 172, 156, 171, 155, 34], ⟨areaIndex (3, 5, 8), true, ((mkRat (236231) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [47, 158, 172, 156, 150, 31, 35], ⟨areaIndex (3, 5, 9), true, ((mkRat (13241) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [146, 32, 162, 156, 7, 61, 161], ⟨areaIndex (3, 4, 5), true, ((mkRat (236481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, false⟩, [49, 178, 172, 8, 44, 45], ⟨areaIndex (0, 1, 5), false, ((mkRat (705397) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [49, 178, 172, 8, 49], ⟨areaIndex (0, 4, 5), false, ((mkRat (66187) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, false⟩, [49, 178, 172, 8, 51, 62], ⟨areaIndex (0, 5, 8), false, ((mkRat (312491) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [49, 178, 172, 8, 45, 55], ⟨areaIndex (1, 4, 5), false, ((mkRat (57721) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 8, false⟩, [49, 178, 172, 8, 166, 56, 25], ⟨areaIndex (1, 5, 8), false, ((mkRat (756661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [49, 178, 172, 8, 151, 37, 41], ⟨areaIndex (5, 7, 8), true, ((mkRat (147453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [51, 176, 173, 8, 174, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (19857) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [51, 176, 173, 8, 49, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (113831) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 2, true⟩, [51, 136, 19, 170, 46, 48], ⟨areaIndex (0, 2, 6), false, ((mkRat (125301) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [51, 136, 19, 170, 7, 62], ⟨areaIndex (0, 4, 6), true, ((mkRat (76887) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [51, 136, 19, 170, 181, 176], ⟨areaIndex (5, 6, 8), false, ((mkRat (60357) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 8, false⟩, [180, 40, 162, 188, 169, 157, 159], ⟨areaIndex (2, 6, 8), true, ((mkRat (273009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 8, false⟩, [180, 40, 162, 188, 171, 34, 176], ⟨areaIndex (3, 6, 8), true, ((mkRat (321683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 7, 8, false⟩, [180, 40, 162, 188, 151, 41, 184], ⟨areaIndex (6, 7, 8), true, ((mkRat (68863) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 1, 4, true⟩, [181, 164, 19, 162, 2, 152, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (125349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 1, false⟩, [182, 40, 26, 193, 45, 179], ⟨areaIndex (0, 1, 6), false, ((mkRat (502311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 1, 8, false⟩, [182, 40, 26, 193, 25, 183], ⟨areaIndex (1, 6, 8), false, ((mkRat (433149) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 156, 185], ⟨areaIndex (0, 1, 2), true, ((mkRat (262083) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 6), [190, 168, 19], ⟨areaIndex (0, 2, 8), true, ((mkRat (741349) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [175, 8, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (5364) 15625))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [191, 170, 19], ⟨areaIndex (0, 3, 8), true, ((mkRat (196099) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [51, 191, 19], ⟨areaIndex (0, 3, 6), false, ((mkRat (548061) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [177, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (31841) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [40, 188, 162], ⟨areaIndex (0, 4, 5), true, ((mkRat (20783) 50000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [18, 19, 192], ⟨areaIndex (0, 7, 8), true, ((mkRat (161863) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 5) 6), [40, 193, 26], ⟨areaIndex (1, 4, 5), true, ((mkRat (311349) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [34, 174, 165, 199, 49], ⟨areaIndex (1, 3, 8), true, ((mkRat (369917) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [29, 199, 37, 4, 50], ⟨areaIndex (2, 3, 8), true, ((mkRat (4939) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [27, 202, 158, 8, 186], ⟨areaIndex (0, 2, 5), true, ((mkRat (121259) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 4⟩), [206, 62, 34, 197, 51], ⟨areaIndex (2, 4, 8), true, ((mkRat (29287) 125000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [40, 4, 32, 7, 160, 8, 200], ⟨areaIndex (2, 4, 5), true, ((mkRat (92417) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 5 6 8), [32, 199, 164, 4, 190, 8, 200], ⟨areaIndex (2, 5, 8), true, ((mkRat (203101) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [209, 19, 40, 197, 32, 62, 181], ⟨areaIndex (2, 4, 6), true, ((mkRat (41509) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [178, 19, 40, 199, 163, 62, 181], ⟨areaIndex (3, 4, 6), true, ((mkRat (92313) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [202, 23, 40, 196, 188, 22, 54], ⟨areaIndex (0, 5, 6), true, ((mkRat (173771) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 40, 61, 213, 7, 32, 47], ⟨areaIndex (3, 5, 6), true, ((mkRat (54221) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [34, 213, 62, 214, 199, 40, 49], ⟨areaIndex (5, 6, 8), true, ((mkRat (2238) 15625))⟩⟩,
    ⟨.relation (.six 5 6 1 3 4 8), [34, 26, 25, 214, 205, 40, 189], ⟨areaIndex (1, 3, 4), true, ((mkRat (14587) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [195, 194, 19], ⟨areaIndex (0, 1, 8), false, ((mkRat (42123) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [209, 207, 202], ⟨areaIndex (0, 2, 4), true, ((mkRat (721753) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [32, 207, 213], ⟨areaIndex (0, 2, 6), true, ((mkRat (38803) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [190, 219, 19], ⟨areaIndex (0, 2, 8), true, ((mkRat (754039) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [214, 8, 213], ⟨areaIndex (0, 3, 6), true, ((mkRat (375213) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [191, 221, 19], ⟨areaIndex (0, 3, 8), true, ((mkRat (98737) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [40, 188, 213], ⟨areaIndex (0, 4, 5), true, ((mkRat (84109) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [213, 19, 215], ⟨areaIndex (0, 5, 8), true, ((mkRat (410003) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [218], ⟨areaIndex (0, 1, 3), true, ((mkRat (721753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [47, 209, 223, 207, 198, 29, 33], ⟨areaIndex (3, 5, 7), true, ((mkRat (161817) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [47, 209, 223, 207, 222, 206, 34], ⟨areaIndex (3, 5, 8), true, ((mkRat (1987) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [47, 209, 223, 207, 201, 31, 35], ⟨areaIndex (3, 5, 9), true, ((mkRat (134663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [187, 32, 213, 207, 7, 61, 212], ⟨areaIndex (3, 4, 5), true, ((mkRat (242889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, false⟩, [49, 229, 223, 8, 44, 45], ⟨areaIndex (0, 1, 5), false, ((mkRat (698933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [49, 229, 223, 8, 49], ⟨areaIndex (0, 4, 5), false, ((mkRat (327731) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, false⟩, [49, 229, 223, 8, 51, 62], ⟨areaIndex (0, 5, 8), false, ((mkRat (618759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [49, 229, 223, 8, 45, 55], ⟨areaIndex (1, 4, 5), false, ((mkRat (115207) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 8, false⟩, [49, 229, 223, 8, 217, 56, 25], ⟨areaIndex (1, 5, 8), false, ((mkRat (752037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [49, 229, 223, 8, 203, 37, 41], ⟨areaIndex (5, 7, 8), true, ((mkRat (149529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [51, 227, 224, 8, 225, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (334229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [51, 227, 224, 8, 49, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (446451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 2, true⟩, [51, 191, 19, 221, 46, 48], ⟨areaIndex (0, 2, 6), false, ((mkRat (608143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [51, 191, 19, 221, 7, 62], ⟨areaIndex (0, 4, 6), true, ((mkRat (154857) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [51, 191, 19, 221, 232, 227], ⟨areaIndex (5, 6, 8), false, ((mkRat (73461) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 8, false⟩, [231, 40, 213, 239, 220, 208, 210], ⟨areaIndex (2, 6, 8), true, ((mkRat (14477) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 8, false⟩, [231, 40, 213, 239, 222, 34, 227], ⟨areaIndex (3, 6, 8), true, ((mkRat (333327) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [231, 40, 213, 239, 201, 35, 228], ⟨areaIndex (3, 6, 9), true, ((mkRat (5393) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 7, 8, false⟩, [231, 40, 213, 239, 203, 41, 235], ⟨areaIndex (6, 7, 8), true, ((mkRat (139091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 1, 4, true⟩, [232, 215, 19, 213, 2, 204, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (62909) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 1, false⟩, [233, 40, 26, 245, 45, 230], ⟨areaIndex (0, 1, 6), false, ((mkRat (249021) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 1, 8, false⟩, [233, 40, 26, 245, 25, 234], ⟨areaIndex (1, 6, 8), false, ((mkRat (429731) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 207, 236], ⟨areaIndex (0, 1, 2), true, ((mkRat (68561) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 6), [241, 219, 19], ⟨areaIndex (0, 2, 8), true, ((mkRat (77057) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [226, 8, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (347817) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [242, 221, 19], ⟨areaIndex (0, 3, 8), true, ((mkRat (40077) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [51, 242, 19], ⟨areaIndex (0, 3, 6), false, ((mkRat (536417) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [228, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (320663) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [40, 239, 213], ⟨areaIndex (0, 4, 5), true, ((mkRat (105407) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [18, 19, 244], ⟨areaIndex (0, 7, 8), true, ((mkRat (325091) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 5) 6), [40, 245, 26], ⟨areaIndex (1, 4, 5), true, ((mkRat (155909) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [34, 225, 216, 251, 49], ⟨areaIndex (1, 3, 8), true, ((mkRat (391831) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [29, 251, 37, 4, 50], ⟨areaIndex (2, 3, 8), true, ((mkRat (10071) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [27, 254, 209, 8, 237], ⟨areaIndex (0, 2, 5), true, ((mkRat (126331) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 4⟩), [258, 62, 34, 249, 51], ⟨areaIndex (2, 4, 8), true, ((mkRat (30393) 125000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [40, 4, 32, 7, 211, 8, 252], ⟨areaIndex (2, 4, 5), true, ((mkRat (38041) 200000))⟩⟩,
    ⟨.relation (.six 0 3 2 5 6 8), [32, 251, 215, 4, 241, 8, 252], ⟨areaIndex (2, 5, 8), true, ((mkRat (42799) 200000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [261, 19, 40, 249, 32, 62, 232], ⟨areaIndex (2, 4, 6), true, ((mkRat (34581) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [229, 19, 40, 251, 214, 62, 232], ⟨areaIndex (3, 4, 6), true, ((mkRat (190211) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [254, 23, 40, 248, 239, 22, 54], ⟨areaIndex (0, 5, 6), true, ((mkRat (44689) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 40, 61, 265, 7, 32, 47], ⟨areaIndex (3, 5, 6), true, ((mkRat (109069) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [34, 265, 62, 266, 251, 40, 49], ⟨areaIndex (5, 6, 8), true, ((mkRat (36591) 250000))⟩⟩,
    ⟨.relation (.six 5 6 1 3 4 8), [34, 26, 25, 266, 257, 40, 240], ⟨areaIndex (1, 3, 4), true, ((mkRat (123417) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [247, 246, 19], ⟨areaIndex (0, 1, 8), false, ((mkRat (834773) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [261, 259, 254], ⟨areaIndex (0, 2, 4), true, ((mkRat (184541) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [32, 259, 265], ⟨areaIndex (0, 2, 6), true, ((mkRat (398087) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [241, 271, 19], ⟨areaIndex (0, 2, 8), true, ((mkRat (780627) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [266, 8, 265], ⟨areaIndex (0, 3, 6), true, ((mkRat (15233) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [242, 273, 19], ⟨areaIndex (0, 3, 8), true, ((mkRat (50447) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [51, 273, 19], ⟨areaIndex (3, 6, 8), false, ((mkRat (488919) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [40, 239, 265], ⟨areaIndex (0, 4, 5), true, ((mkRat (426613) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [265, 19, 267], ⟨areaIndex (0, 5, 8), true, ((mkRat (10453) 25000))⟩⟩,
    ⟨.relation (.contact 0), [270], ⟨areaIndex (0, 1, 3), true, ((mkRat (184541) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [47, 261, 276, 259, 250, 29, 33], ⟨areaIndex (3, 5, 7), true, ((mkRat (32993) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [47, 261, 276, 259, 274, 258, 34], ⟨areaIndex (3, 5, 8), true, ((mkRat (128801) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [238, 32, 265, 259, 7, 61, 264], ⟨areaIndex (3, 4, 5), true, ((mkRat (248077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [238, 32, 265, 259, 253, 31, 243], ⟨areaIndex (3, 5, 9), true, ((mkRat (136503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, false⟩, [49, 281, 276, 8, 44, 45], ⟨areaIndex (0, 1, 5), false, ((mkRat (693699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [49, 281, 276, 8, 49], ⟨areaIndex (0, 4, 5), false, ((mkRat (325137) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [49, 281, 276, 8, 45, 55], ⟨areaIndex (1, 4, 5), false, ((mkRat (460067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 8, false⟩, [49, 281, 276, 8, 269, 56, 25], ⟨areaIndex (1, 5, 8), false, ((mkRat (748657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [49, 281, 276, 8, 255, 37, 41], ⟨areaIndex (5, 7, 8), true, ((mkRat (75539) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 6, 8, false⟩, [252, 266, 265, 8, 19, 275], ⟨areaIndex (5, 6, 8), false, ((mkRat (285833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [51, 280, 277, 8, 278, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (347441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 8, false⟩, [51, 280, 277, 8, 51], ⟨areaIndex (0, 5, 8), false, ((mkRat (306071) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [51, 280, 277, 8, 49, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (438093) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 2, true⟩, [51, 242, 19, 273, 46, 48], ⟨areaIndex (0, 2, 6), false, ((mkRat (596049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [51, 242, 19, 273, 7, 62], ⟨areaIndex (0, 4, 6), true, ((mkRat (155963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 8, false⟩, [284, 40, 265, 293, 272, 260, 262], ⟨areaIndex (2, 6, 8), true, ((mkRat (60609) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 8, false⟩, [284, 40, 265, 293, 274, 34, 280], ⟨areaIndex (3, 6, 8), true, ((mkRat (171039) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [284, 40, 265, 293, 253, 35, 282], ⟨areaIndex (3, 6, 9), true, ((mkRat (135993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 7, 8, false⟩, [284, 40, 265, 293, 255, 41, 287], ⟨areaIndex (6, 7, 8), true, ((mkRat (70061) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 1, 4, true⟩, [290, 267, 19, 265, 2, 256, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (31561) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 1, false⟩, [285, 40, 26, 298, 45, 283], ⟨areaIndex (0, 1, 6), false, ((mkRat (7728) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 1, 8, false⟩, [285, 40, 26, 298, 25, 286], ⟨areaIndex (1, 6, 8), false, ((mkRat (26699) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 259, 289], ⟨areaIndex (0, 1, 2), true, ((mkRat (141693) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 6), [294, 271, 19], ⟨areaIndex (0, 2, 8), true, ((mkRat (198533) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [279, 8, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (70193) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [295, 273, 19], ⟨areaIndex (0, 3, 8), true, ((mkRat (815903) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [51, 295, 19], ⟨areaIndex (0, 3, 6), false, ((mkRat (263833) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [282, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (322503) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [40, 293, 265], ⟨areaIndex (0, 4, 5), true, ((mkRat (427719) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [18, 19, 297], ⟨areaIndex (0, 7, 8), true, ((mkRat (163061) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 5) 6), [40, 298, 26], ⟨areaIndex (1, 4, 5), true, ((mkRat (78061) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [34, 278, 268, 304, 49], ⟨areaIndex (1, 3, 8), true, ((mkRat (205447) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [29, 304, 37, 4, 50], ⟨areaIndex (2, 3, 8), true, ((mkRat (12791) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [27, 307, 261, 8, 291], ⟨areaIndex (0, 2, 5), true, ((mkRat (5247) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 4⟩), [311, 62, 34, 302, 51], ⟨areaIndex (2, 4, 8), true, ((mkRat (250291) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [40, 4, 32, 7, 263, 8, 305], ⟨areaIndex (2, 4, 5), true, ((mkRat (19457) 100000))⟩⟩,
    ⟨.relation (.six 0 3 2 5 6 8), [32, 304, 267, 4, 294, 8, 305], ⟨areaIndex (2, 5, 8), true, ((mkRat (6969) 31250))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [314, 19, 40, 302, 32, 62, 290], ⟨areaIndex (2, 4, 6), true, ((mkRat (179017) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [281, 19, 40, 304, 266, 62, 290], ⟨areaIndex (3, 4, 6), true, ((mkRat (195431) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [307, 23, 40, 301, 293, 22, 54], ⟨areaIndex (0, 5, 6), true, ((mkRat (36561) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 40, 61, 318, 7, 32, 47], ⟨areaIndex (3, 5, 6), true, ((mkRat (54789) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [34, 318, 62, 319, 304, 40, 49], ⟨areaIndex (5, 6, 8), true, ((mkRat (37237) 250000))⟩⟩,
    ⟨.relation (.six 5 6 1 3 4 8), [34, 26, 25, 319, 310, 40, 288], ⟨areaIndex (1, 3, 4), true, ((mkRat (6503) 25000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [300, 299, 19], ⟨areaIndex (0, 1, 8), false, ((mkRat (103597) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [314, 312, 307], ⟨areaIndex (0, 2, 4), true, ((mkRat (94183) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [32, 312, 318], ⟨areaIndex (0, 2, 6), true, ((mkRat (20349) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [294, 324, 19], ⟨areaIndex (0, 2, 8), true, ((mkRat (32121) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [319, 8, 318], ⟨areaIndex (0, 3, 6), true, ((mkRat (385383) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [295, 326, 19], ⟨areaIndex (0, 3, 8), true, ((mkRat (820461) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [51, 326, 19], ⟨areaIndex (3, 6, 8), false, ((mkRat (484361) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [40, 293, 318], ⟨areaIndex (0, 4, 5), true, ((mkRat (53971) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [318, 19, 320], ⟨areaIndex (0, 5, 8), true, ((mkRat (424753) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [323], ⟨areaIndex (0, 1, 3), true, ((mkRat (94183) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [47, 314, 329, 312, 303, 29, 33], ⟨areaIndex (3, 5, 7), true, ((mkRat (16759) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [292, 32, 318, 312, 7, 61, 317], ⟨areaIndex (3, 4, 5), true, ((mkRat (252231) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 8, false⟩, [292, 32, 318, 312, 327, 311, 295], ⟨areaIndex (3, 5, 8), true, ((mkRat (267139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [292, 32, 318, 312, 306, 31, 296], ⟨areaIndex (3, 5, 9), true, ((mkRat (13827) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, false⟩, [49, 333, 329, 8, 44, 45], ⟨areaIndex (0, 1, 5), false, ((mkRat (689509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [49, 333, 329, 8, 49], ⟨areaIndex (0, 4, 5), false, ((mkRat (16153) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [49, 333, 329, 8, 45, 55], ⟨areaIndex (1, 4, 5), false, ((mkRat (229729) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 8, false⟩, [49, 333, 329, 8, 322, 56, 25], ⟨areaIndex (1, 5, 8), false, ((mkRat (5977) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [49, 333, 329, 8, 308, 37, 41], ⟨areaIndex (5, 7, 8), true, ((mkRat (152313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [51, 334, 330, 8, 331, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (359277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 8, false⟩, [51, 334, 330, 8, 51], ⟨areaIndex (0, 5, 8), false, ((mkRat (120521) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 8, true⟩, [51, 334, 330, 8, 51], ⟨areaIndex (3, 5, 8), false, ((mkRat (444991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 6, 8, false⟩, [51, 334, 330, 8, 19, 328], ⟨areaIndex (5, 6, 8), false, ((mkRat (34671) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 2, true⟩, [51, 295, 19, 326, 46, 48], ⟨areaIndex (0, 2, 6), false, ((mkRat (586959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [51, 295, 19, 326, 7, 62], ⟨areaIndex (0, 4, 6), true, ((mkRat (7843) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 8, false⟩, [337, 40, 318, 346, 325, 313, 315], ⟨areaIndex (2, 6, 8), true, ((mkRat (78553) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 8, false⟩, [337, 40, 318, 346, 327, 34, 334], ⟨areaIndex (3, 6, 8), true, ((mkRat (350137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [337, 40, 318, 346, 306, 35, 335], ⟨areaIndex (3, 6, 9), true, ((mkRat (2141) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 7, 8, false⟩, [337, 40, 318, 346, 308, 41, 340], ⟨areaIndex (6, 7, 8), true, ((mkRat (70477) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 1, 4, true⟩, [342, 320, 19, 318, 2, 309, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (25367) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 1, false⟩, [338, 40, 26, 351, 45, 336], ⟨areaIndex (0, 1, 6), false, ((mkRat (245917) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 1, 8, false⟩, [338, 40, 26, 351, 25, 339], ⟨areaIndex (1, 6, 8), false, ((mkRat (212923) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 312, 341], ⟨areaIndex (0, 1, 2), true, ((mkRat (145863) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 6), [347, 324, 19], ⟨areaIndex (0, 2, 8), true, ((mkRat (50887) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [332, 8, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (35359) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [348, 326, 19], ⟨areaIndex (0, 3, 8), true, ((mkRat (20713) 25000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [51, 348, 19], ⟨areaIndex (0, 3, 6), false, ((mkRat (519607) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [335, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (32427) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [40, 346, 318], ⟨areaIndex (0, 4, 5), true, ((mkRat (86533) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [18, 19, 350], ⟨areaIndex (0, 7, 8), true, ((mkRat (163477) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 5) 6), [40, 351, 26], ⟨areaIndex (1, 4, 5), true, ((mkRat (62567) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [34, 331, 321, 357, 49], ⟨areaIndex (1, 3, 8), true, ((mkRat (85889) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [29, 357, 37, 4, 50], ⟨areaIndex (2, 3, 8), true, ((mkRat (25937) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 8⟩), [27, 330, 315, 8, 343], ⟨areaIndex (0, 2, 5), true, ((mkRat (135377) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 4⟩), [364, 62, 34, 355, 51], ⟨areaIndex (2, 4, 8), true, ((mkRat (4006) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 7⟩), [364, 361, 37, 355, 51], ⟨areaIndex (2, 7, 8), true, ((mkRat (113883) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [40, 4, 32, 7, 316, 8, 358], ⟨areaIndex (2, 4, 5), true, ((mkRat (99341) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 5 6 8), [32, 357, 320, 4, 347, 8, 358], ⟨areaIndex (2, 5, 8), true, ((mkRat (115593) 500000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [368, 19, 40, 355, 32, 62, 342], ⟨areaIndex (2, 4, 6), true, ((mkRat (185581) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [333, 19, 40, 357, 319, 62, 342], ⟨areaIndex (3, 4, 6), true, ((mkRat (201273) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [360, 23, 40, 354, 346, 22, 54], ⟨areaIndex (0, 5, 6), true, ((mkRat (186383) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 8), [4, 320, 364, 372, 357, 32, 48], ⟨areaIndex (3, 5, 6), true, ((mkRat (110241) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [34, 372, 62, 373, 357, 40, 49], ⟨areaIndex (5, 6, 8), true, ((mkRat (30253) 200000))⟩⟩,
    ⟨.relation (.six 5 6 1 3 4 8), [34, 26, 25, 373, 363, 40, 344], ⟨areaIndex (1, 3, 4), true, ((mkRat (274501) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [353, 352, 19], ⟨areaIndex (0, 1, 8), false, ((mkRat (20617) 25000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [368, 365, 360], ⟨areaIndex (0, 2, 4), true, ((mkRat (191681) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [32, 365, 372], ⟨areaIndex (0, 2, 6), true, ((mkRat (10369) 25000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [347, 378, 19], ⟨areaIndex (0, 2, 8), true, ((mkRat (205493) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [373, 8, 372], ⟨areaIndex (0, 3, 6), true, ((mkRat (48703) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [348, 380, 19], ⟨areaIndex (0, 3, 8), true, ((mkRat (832761) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [51, 380, 19], ⟨areaIndex (3, 6, 8), false, ((mkRat (12003) 25000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [40, 346, 372], ⟨areaIndex (0, 4, 5), true, ((mkRat (436243) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [372, 19, 374], ⟨areaIndex (0, 5, 8), true, ((mkRat (53831) 125000))⟩⟩,
    ⟨.relation (.contact 0), [377], ⟨areaIndex (0, 1, 3), true, ((mkRat (191681) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [47, 368, 383, 365, 356, 29, 33], ⟨areaIndex (3, 5, 7), true, ((mkRat (84977) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [345, 32, 372, 365, 7, 61, 371], ⟨areaIndex (3, 4, 5), true, ((mkRat (64009) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 8, false⟩, [345, 32, 372, 365, 381, 364, 348], ⟨areaIndex (3, 5, 8), true, ((mkRat (276083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [345, 32, 372, 365, 359, 31, 349], ⟨areaIndex (3, 5, 9), true, ((mkRat (139797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 7, 8, false⟩, [345, 32, 372, 365, 361, 367, 350], ⟨areaIndex (5, 7, 8), true, ((mkRat (76943) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, false⟩, [49, 387, 383, 8, 44, 45], ⟨areaIndex (0, 1, 5), false, ((mkRat (685671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [49, 387, 383, 8, 49], ⟨areaIndex (0, 4, 5), false, ((mkRat (128463) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [49, 387, 383, 8, 45, 55], ⟨areaIndex (1, 4, 5), false, ((mkRat (458899) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 8, false⟩, [49, 387, 383, 8, 376, 56, 25], ⟨areaIndex (1, 5, 8), false, ((mkRat (746039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [51, 388, 384, 8, 385, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (184911) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 8, false⟩, [51, 388, 384, 8, 51], ⟨areaIndex (0, 5, 8), false, ((mkRat (593661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 8, true⟩, [51, 388, 384, 8, 51], ⟨areaIndex (3, 5, 8), false, ((mkRat (54887) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 6, 8, false⟩, [51, 388, 384, 8, 19, 382], ⟨areaIndex (5, 6, 8), false, ((mkRat (26939) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 2, true⟩, [51, 348, 19, 380, 46, 48], ⟨areaIndex (0, 2, 6), false, ((mkRat (144647) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [51, 348, 19, 380, 7, 62], ⟨areaIndex (0, 4, 6), true, ((mkRat (2464) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 8, false⟩, [392, 40, 372, 400, 379, 366, 369], ⟨areaIndex (2, 6, 8), true, ((mkRat (81009) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 8, false⟩, [392, 40, 372, 400, 381, 34, 388], ⟨areaIndex (3, 6, 8), true, ((mkRat (35753) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [392, 40, 372, 400, 359, 35, 389], ⟨areaIndex (3, 6, 9), true, ((mkRat (68987) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 7, 8, false⟩, [392, 40, 372, 400, 361, 41, 390], ⟨areaIndex (6, 7, 8), true, ((mkRat (70911) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 1, 4, true⟩, [396, 374, 19, 372, 2, 362, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (63719) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 1, false⟩, [393, 40, 26, 405, 45, 391], ⟨areaIndex (0, 1, 6), false, ((mkRat (489311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 1, 8, false⟩, [393, 40, 26, 405, 25, 394], ⟨areaIndex (1, 6, 8), false, ((mkRat (424809) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 365, 395], ⟨areaIndex (0, 1, 2), true, ((mkRat (598199) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 6), [401, 378, 19], ⟨areaIndex (0, 2, 8), true, ((mkRat (207949) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [386, 8, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (177977) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [402, 380, 19], ⟨areaIndex (0, 3, 8), true, ((mkRat (420077) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [51, 402, 19], ⟨areaIndex (0, 3, 6), false, ((mkRat (256107) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [389, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (325797) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [40, 400, 372], ⟨areaIndex (0, 4, 5), true, ((mkRat (437079) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [18, 19, 404], ⟨areaIndex (0, 7, 8), true, ((mkRat (163911) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [34, 385, 375, 411, 49], ⟨areaIndex (1, 3, 8), true, ((mkRat (448417) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [29, 411, 37, 4, 50], ⟨areaIndex (2, 3, 8), true, ((mkRat (52529) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 8⟩), [27, 384, 369, 8, 397], ⟨areaIndex (0, 2, 5), true, ((mkRat (5607) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 4⟩), [417, 62, 34, 409, 51], ⟨areaIndex (2, 4, 8), true, ((mkRat (16359) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 7⟩), [417, 415, 37, 409, 51], ⟨areaIndex (2, 7, 8), true, ((mkRat (116123) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 4 5 6), [40, 385, 26, 7, 405, 8, 412], ⟨areaIndex (1, 4, 5), true, ((mkRat (314509) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [40, 4, 32, 7, 370, 8, 412], ⟨areaIndex (2, 4, 5), true, ((mkRat (101371) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 5 6 8), [32, 411, 374, 4, 401, 8, 412], ⟨areaIndex (2, 5, 8), true, ((mkRat (5971) 25000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [422, 19, 40, 409, 32, 62, 396], ⟨areaIndex (2, 4, 6), true, ((mkRat (191771) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [387, 19, 40, 411, 373, 62, 396], ⟨areaIndex (3, 4, 6), true, ((mkRat (25867) 125000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [414, 23, 40, 408, 400, 22, 54], ⟨areaIndex (0, 5, 6), true, ((mkRat (189561) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 8), [4, 374, 417, 426, 411, 32, 48], ⟨areaIndex (3, 5, 6), true, ((mkRat (28029) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [34, 426, 62, 427, 411, 40, 49], ⟨areaIndex (5, 6, 8), true, ((mkRat (15361) 100000))⟩⟩,
    ⟨.relation (.six 5 6 1 3 4 8), [34, 26, 25, 427, 416, 40, 398], ⟨areaIndex (1, 3, 4), true, ((mkRat (289827) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [407, 406, 19], ⟨areaIndex (0, 1, 8), false, ((mkRat (2566) 3125))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [422, 418, 414], ⟨areaIndex (0, 2, 4), true, ((mkRat (194999) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [32, 418, 426], ⟨areaIndex (0, 2, 6), true, ((mkRat (26421) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [401, 432, 19], ⟨areaIndex (0, 2, 8), true, ((mkRat (209943) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [427, 8, 426], ⟨areaIndex (0, 3, 6), true, ((mkRat (394677) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [402, 434, 19], ⟨areaIndex (0, 3, 8), true, ((mkRat (845207) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [51, 434, 19], ⟨areaIndex (3, 6, 8), false, ((mkRat (475067) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [40, 400, 426], ⟨areaIndex (0, 4, 5), true, ((mkRat (440257) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [426, 19, 428], ⟨areaIndex (0, 5, 8), true, ((mkRat (436171) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [431], ⟨areaIndex (0, 1, 3), true, ((mkRat (194999) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [47, 422, 437, 418, 410, 29, 33], ⟨areaIndex (3, 5, 7), true, ((mkRat (5387) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [399, 32, 426, 418, 7, 61, 425], ⟨areaIndex (3, 4, 5), true, ((mkRat (259919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 8, false⟩, [399, 32, 426, 418, 435, 417, 402], ⟨areaIndex (3, 5, 8), true, ((mkRat (285193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [399, 32, 426, 418, 413, 31, 403], ⟨areaIndex (3, 5, 9), true, ((mkRat (70657) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 7, 8, false⟩, [399, 32, 426, 418, 415, 420, 404], ⟨areaIndex (5, 7, 8), true, ((mkRat (19547) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, false⟩, [49, 441, 437, 8, 44, 45], ⟨areaIndex (0, 1, 5), false, ((mkRat (340877) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [49, 441, 437, 8, 49], ⟨areaIndex (0, 4, 5), false, ((mkRat (19951) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [49, 441, 437, 8, 45, 55], ⟨areaIndex (1, 4, 5), false, ((mkRat (45833) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 8, false⟩, [49, 441, 437, 8, 430, 56, 25], ⟨areaIndex (1, 5, 8), false, ((mkRat (745061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [51, 442, 438, 8, 439, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (380233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 8, false⟩, [51, 442, 438, 8, 51], ⟨areaIndex (0, 5, 8), false, ((mkRat (584551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 8, true⟩, [51, 442, 438, 8, 51], ⟨areaIndex (3, 5, 8), false, ((mkRat (433573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 6, 8, false⟩, [51, 442, 438, 8, 19, 436], ⟨areaIndex (5, 6, 8), false, ((mkRat (130449) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 2, true⟩, [51, 402, 19, 434, 46, 48], ⟨areaIndex (0, 2, 6), false, ((mkRat (570909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [51, 402, 19, 434, 7, 62], ⟨areaIndex (0, 4, 6), true, ((mkRat (158691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 8, false⟩, [446, 40, 426, 454, 433, 419, 423], ⟨areaIndex (2, 6, 8), true, ((mkRat (333177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 8, false⟩, [446, 40, 426, 454, 435, 34, 442], ⟨areaIndex (3, 6, 8), true, ((mkRat (181509) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 7, 8, false⟩, [446, 40, 426, 454, 415, 41, 444], ⟨areaIndex (6, 7, 8), true, ((mkRat (142959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 1, 4, true⟩, [450, 428, 19, 426, 2, 421, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (128241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 1, false⟩, [447, 40, 26, 458, 45, 445], ⟨areaIndex (0, 1, 6), false, ((mkRat (24337) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 1, 8, false⟩, [447, 40, 26, 458, 25, 448], ⟨areaIndex (1, 6, 8), false, ((mkRat (423829) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 418, 449], ⟨areaIndex (0, 1, 2), true, ((mkRat (19169) 31250))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 6), [455, 432, 19], ⟨areaIndex (0, 2, 8), true, ((mkRat (848913) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [440, 8, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (22399) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [456, 434, 19], ⟨areaIndex (0, 3, 8), true, ((mkRat (170139) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [51, 456, 19], ⟨areaIndex (0, 3, 6), false, ((mkRat (253363) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [443, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (163657) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [40, 454, 426], ⟨areaIndex (0, 4, 5), true, ((mkRat (110313) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [18, 19, 457], ⟨areaIndex (0, 7, 8), true, ((mkRat (328959) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [34, 439, 429, 464, 49], ⟨areaIndex (1, 3, 8), true, ((mkRat (234111) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [29, 464, 37, 4, 50], ⟨areaIndex (2, 3, 8), true, ((mkRat (21249) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 8⟩), [27, 438, 423, 8, 451], ⟨areaIndex (0, 2, 5), true, ((mkRat (144787) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 4⟩), [470, 62, 34, 462, 51], ⟨areaIndex (2, 4, 8), true, ((mkRat (133469) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 7⟩), [470, 468, 37, 462, 51], ⟨areaIndex (2, 7, 8), true, ((mkRat (59153) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 4 5 6), [40, 439, 26, 7, 458, 8, 465], ⟨areaIndex (1, 4, 5), true, ((mkRat (320499) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [40, 4, 32, 7, 424, 8, 465], ⟨areaIndex (2, 4, 5), true, ((mkRat (206073) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 5 6 8), [32, 464, 428, 4, 455, 8, 465], ⟨areaIndex (2, 5, 8), true, ((mkRat (245469) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [475, 19, 40, 462, 32, 62, 450], ⟨areaIndex (2, 4, 6), true, ((mkRat (49503) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [441, 19, 40, 464, 427, 62, 450], ⟨areaIndex (3, 4, 6), true, ((mkRat (26633) 125000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [467, 23, 40, 461, 454, 22, 54], ⟨areaIndex (0, 5, 6), true, ((mkRat (192799) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 8), [4, 428, 470, 479, 464, 32, 48], ⟨areaIndex (3, 5, 6), true, ((mkRat (28471) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [34, 479, 62, 480, 464, 40, 49], ⟨areaIndex (5, 6, 8), true, ((mkRat (19481) 125000))⟩⟩,
    ⟨.relation (.six 5 6 1 3 4 8), [34, 26, 25, 480, 469, 40, 452], ⟨areaIndex (1, 3, 4), true, ((mkRat (6139) 20000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [482, 49, 439], ⟨areaIndex (0, 1, 4), true, ((mkRat (19119) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 8)), [469, 51, 439], ⟨areaIndex (0, 1, 8), true, ((mkRat (142737) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [460, 459, 19], ⟨areaIndex (0, 1, 8), false, ((mkRat (817569) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [475, 471, 467], ⟨areaIndex (0, 2, 4), true, ((mkRat (49507) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [32, 471, 479], ⟨areaIndex (0, 2, 6), true, ((mkRat (215293) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [455, 487, 19], ⟨areaIndex (0, 2, 8), true, ((mkRat (856763) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [480, 8, 479], ⟨areaIndex (0, 3, 6), true, ((mkRat (399683) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [456, 489, 19], ⟨areaIndex (0, 3, 8), true, ((mkRat (855701) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [51, 489, 19], ⟨areaIndex (3, 6, 8), false, ((mkRat (470061) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [40, 454, 479], ⟨areaIndex (0, 4, 5), true, ((mkRat (44449) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [479, 19, 481], ⟨areaIndex (0, 5, 8), true, ((mkRat (441647) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [486], ⟨areaIndex (0, 1, 3), true, ((mkRat (49507) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [47, 475, 492, 471, 463, 29, 33], ⟨areaIndex (3, 5, 7), true, ((mkRat (87309) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [47, 477, 454, 487, 466, 31, 35], ⟨areaIndex (3, 6, 9), true, ((mkRat (34849) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 7, 8, false⟩, [47, 477, 454, 487, 468, 473, 41], ⟨areaIndex (6, 7, 8), true, ((mkRat (71869) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [453, 32, 479, 471, 7, 61, 478], ⟨areaIndex (3, 4, 5), true, ((mkRat (131967) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 8, false⟩, [453, 32, 479, 471, 490, 470, 456], ⟨areaIndex (3, 5, 8), true, ((mkRat (293449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [453, 32, 479, 471, 466, 31, 496], ⟨areaIndex (3, 5, 9), true, ((mkRat (28587) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 7, 8, false⟩, [453, 32, 479, 471, 468, 473, 497], ⟨areaIndex (5, 7, 8), true, ((mkRat (15907) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [49, 498, 492, 8, 49], ⟨areaIndex (0, 4, 5), false, ((mkRat (634417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [49, 498, 492, 8, 45, 55], ⟨areaIndex (1, 4, 5), false, ((mkRat (457741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 8, false⟩, [49, 498, 492, 8, 485, 56, 25], ⟨areaIndex (1, 5, 8), false, ((mkRat (372027) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, false⟩, [51, 499, 493, 8, 44, 485], ⟨areaIndex (0, 1, 5), false, ((mkRat (677573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [51, 499, 493, 8, 494, 484], ⟨areaIndex (0, 1, 5), true, ((mkRat (97737) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 8, false⟩, [51, 499, 493, 8, 51], ⟨areaIndex (0, 5, 8), false, ((mkRat (115259) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 8, true⟩, [51, 499, 493, 8, 51], ⟨areaIndex (3, 5, 8), false, ((mkRat (428097) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 6, 8, false⟩, [51, 499, 493, 8, 19, 491], ⟨areaIndex (5, 6, 8), false, ((mkRat (25303) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 2, true⟩, [51, 456, 19, 489, 46, 48], ⟨areaIndex (0, 2, 6), false, ((mkRat (565209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [51, 456, 19, 489, 7, 62], ⟨areaIndex (0, 4, 6), true, ((mkRat (159677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 8, false⟩, [502, 40, 479, 511, 488, 472, 476], ⟨areaIndex (2, 6, 8), true, ((mkRat (341603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 8, false⟩, [502, 40, 479, 511, 490, 34, 499], ⟨areaIndex (3, 6, 8), true, ((mkRat (45897) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [502, 40, 479, 511, 466, 35, 500], ⟨areaIndex (3, 6, 9), true, ((mkRat (34979) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 7, 8, false⟩, [502, 40, 479, 511, 468, 41, 501], ⟨areaIndex (6, 7, 8), true, ((mkRat (72109) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 1, 4, true⟩, [507, 481, 19, 479, 483, 474, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (65207) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 1, false⟩, [503, 40, 26, 516, 45, 505], ⟨areaIndex (0, 1, 6), false, ((mkRat (484007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 1, 8, false⟩, [503, 40, 26, 516, 25, 504], ⟨areaIndex (1, 6, 8), false, ((mkRat (211409) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 471, 506], ⟨areaIndex (0, 1, 2), true, ((mkRat (125747) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 6), [512, 487, 19], ⟨areaIndex (0, 2, 8), true, ((mkRat (865189) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [495, 8, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (180309) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [513, 489, 19], ⟨areaIndex (0, 3, 8), true, ((mkRat (859859) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [51, 513, 19], ⟨areaIndex (0, 3, 6), false, ((mkRat (62821) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [40, 511, 479], ⟨areaIndex (0, 4, 5), true, ((mkRat (111369) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [18, 19, 515], ⟨areaIndex (0, 7, 8), true, ((mkRat (165109) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [477, 23, 516], ⟨areaIndex (1, 2, 4), true, ((mkRat (210713) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [34, 494, 482, 522, 49], ⟨areaIndex (1, 3, 8), true, ((mkRat (489163) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [29, 522, 37, 4, 50], ⟨areaIndex (2, 3, 8), true, ((mkRat (26819) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 6, 8, 9⟩), [39, 489, 514, 522, 491], ⟨areaIndex (0, 3, 9), true, ((mkRat (335017) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 5, 8⟩), [528, 498, 27, 34, 508], ⟨areaIndex (2, 3, 4), true, ((mkRat (31687) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [34, 483, 25, 7, 55], ⟨areaIndex (0, 4, 8), true, ((mkRat (38189) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 8⟩), [27, 493, 476, 8, 508], ⟨areaIndex (0, 2, 5), true, ((mkRat (149269) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 4⟩), [528, 531, 34, 520, 51], ⟨areaIndex (2, 4, 8), true, ((mkRat (54401) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 7⟩), [528, 525, 37, 520, 51], ⟨areaIndex (2, 7, 8), true, ((mkRat (120371) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 8), [526, 522, 533, 494, 25, 4, 49], ⟨areaIndex (1, 2, 8), true, ((mkRat (591591) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 4 5 6), [40, 494, 26, 7, 516, 8, 523], ⟨areaIndex (1, 4, 5), true, ((mkRat (65159) 200000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [40, 4, 32, 7, 477, 8, 523], ⟨areaIndex (2, 4, 5), true, ((mkRat (208933) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [537, 19, 40, 520, 32, 531, 507], ⟨areaIndex (2, 4, 6), true, ((mkRat (204151) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [498, 19, 40, 522, 480, 531, 507], ⟨areaIndex (3, 4, 6), true, ((mkRat (109543) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [524, 23, 40, 519, 511, 22, 54], ⟨areaIndex (0, 5, 6), true, ((mkRat (98031) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 8), [4, 481, 528, 540, 522, 32, 48], ⟨areaIndex (3, 5, 6), true, ((mkRat (115493) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [34, 540, 531, 541, 522, 40, 49], ⟨areaIndex (5, 6, 8), true, ((mkRat (19761) 125000))⟩⟩,
    ⟨.relation (.six 5 6 1 3 4 8), [34, 26, 25, 541, 527, 40, 509], ⟨areaIndex (1, 3, 4), true, ((mkRat (324783) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [543, 49, 494], ⟨areaIndex (0, 1, 4), true, ((mkRat (15693) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 8)), [527, 51, 494], ⟨areaIndex (0, 1, 8), true, ((mkRat (318531) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [518, 517, 19], ⟨areaIndex (0, 1, 8), false, ((mkRat (32553) 40000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [537, 532, 524], ⟨areaIndex (0, 2, 4), true, ((mkRat (401839) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [32, 510, 540], ⟨areaIndex (0, 2, 5), false, ((mkRat (276147) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [32, 532, 540], ⟨areaIndex (0, 2, 6), true, ((mkRat (438331) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [512, 549, 19], ⟨areaIndex (0, 2, 8), true, ((mkRat (436467) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [541, 8, 540], ⟨areaIndex (0, 3, 6), true, ((mkRat (80911) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [513, 551, 19], ⟨areaIndex (0, 3, 8), true, ((mkRat (864731) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [40, 511, 540], ⟨areaIndex (0, 4, 5), true, ((mkRat (448739) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [540, 19, 542], ⟨areaIndex (0, 5, 8), true, ((mkRat (8943) 20000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [538, 23, 516], ⟨areaIndex (1, 2, 4), true, ((mkRat (85513) 200000))⟩⟩,
    ⟨.relation (.contact 0), [547], ⟨areaIndex (0, 1, 3), true, ((mkRat (401839) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [47, 538, 511, 549, 529, 31, 35], ⟨areaIndex (3, 6, 9), true, ((mkRat (17801) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 7, 8, false⟩, [47, 538, 511, 549, 525, 534, 41], ⟨areaIndex (6, 7, 8), true, ((mkRat (72899) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [510, 32, 540, 532, 7, 530, 539], ⟨areaIndex (3, 4, 5), true, ((mkRat (268173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 8, false⟩, [510, 32, 540, 532, 552, 528, 513], ⟨areaIndex (3, 5, 8), true, ((mkRat (150273) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [510, 32, 540, 532, 529, 31, 557], ⟨areaIndex (3, 5, 9), true, ((mkRat (14587) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 7, 8, false⟩, [510, 32, 540, 532, 525, 534, 558], ⟨areaIndex (5, 7, 8), true, ((mkRat (80807) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [49, 559, 553, 8, 45, 55], ⟨areaIndex (1, 4, 5), false, ((mkRat (457119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, false⟩, [51, 560, 554, 8, 44, 546], ⟨areaIndex (0, 1, 5), false, ((mkRat (8373) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [51, 560, 554, 8, 556, 545], ⟨areaIndex (0, 1, 5), true, ((mkRat (404041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 8, false⟩, [51, 560, 554, 8, 51], ⟨areaIndex (0, 5, 8), false, ((mkRat (284599) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 1, true⟩, [51, 513, 19, 551, 556, 545], ⟨areaIndex (0, 1, 6), true, ((mkRat (52871) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 2, true⟩, [51, 513, 19, 551, 46, 48], ⟨areaIndex (0, 2, 6), false, ((mkRat (56089) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [51, 513, 19, 551, 7, 531], ⟨areaIndex (0, 4, 6), true, ((mkRat (20149) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 1, 4, true⟩, [566, 542, 19, 540, 544, 536, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (70037) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 1, false⟩, [563, 40, 26, 570, 45, 564], ⟨areaIndex (0, 1, 6), false, ((mkRat (479157) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 550 (0, 2, 8) true, [((mkRat (-436467) 500000), []), (1, [1, 11])]⟩,
    ⟨.endpoint 521 (0, 3, 7) true, [((mkRat (-180309) 500000), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 552 (0, 3, 8) true, [((mkRat (-864731) 1000000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 556 (0, 1, 3) false, [((mkRat (-401839) 500000), []), (1, [0])]⟩,
    ⟨.endpoint 544 (0, 1, 4) false, [((mkRat (-15693) 125000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 535 (1, 2, 8) true, [((mkRat (-591591) 1000000), []), (-1, [0, 1]), (1, [0, 10]), (1, [1, 11])]⟩,
    ⟨.endpoint 555 (1, 2, 4) true, [((mkRat (-85513) 200000), []), (-1, [0, 1]), (1, [0, 3]), (1, [1])]⟩,
    ⟨.endpoint 37 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 33 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 34 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 41 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 25 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 565 (0, 1, 5) false, [((mkRat (-404041) 1000000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 22 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 532 (0, 2, 5) true, [((mkRat (-149269) 1000000), []), (1, [1, 5])]⟩,
    ⟨.endpoint 548 (0, 2, 5) true, [((mkRat (276147) 1000000), []), (-1, [1, 5])]⟩,
    ⟨.endpoint 27 (2, 3, 5) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 562 (5, 7, 8) true, [((mkRat (-80807) 500000), []), (1, [4, 9]), (-1, [4, 11]), (-1, [5, 8]), (1, [5, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 539 (3, 4, 6) true, [((mkRat (390457) 500000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 570 (1, 4, 6) false, [((mkRat (-70037) 500000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 549 (0, 2, 6) true, [((mkRat (-438331) 1000000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 568 (0, 2, 6) true, [((mkRat (56089) 100000), []), (-1, [1, 7])]⟩,
    ⟨.endpoint 567 (0, 1, 6) false, [((mkRat (-52871) 250000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 571 (0, 1, 6) false, [((mkRat (479157) 1000000), []), (-1, [0, 6])]⟩,
    ⟨.endpoint 38 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 43 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 35 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 42 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 39 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 40 (4, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [3, 7]), (1, [4]), (-1, [4, 7]), (1, [5, 6]), (-1, [6])]⟩,
    ⟨.endpoint 8 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 553 (0, 4, 5) false, [((mkRat (-448739) 1000000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 569 (0, 4, 6) false, [((mkRat (-20149) 125000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 19 (0, 6, 8) true, [((mkRat (-93) 1000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 551 (0, 3, 6) true, [((mkRat (-80911) 200000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 537 (2, 4, 5) true, [((mkRat (-208933) 1000000), []), (1, [1]), (-1, [1, 5]), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 560 (3, 5, 8) false, [((mkRat (-150273) 500000), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 554 (0, 5, 8) true, [((mkRat (-8943) 20000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 561 (3, 5, 9) false, [((mkRat (-14587) 100000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.endpoint 538 (2, 4, 6) true, [((mkRat (-204151) 1000000), []), (1, [1]), (-1, [1, 7]), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (1, 5, 9, 4) [6] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 13]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 29 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 534 (2, 7, 8) true, [((mkRat (-120371) 1000000), []), (1, [1, 9]), (-1, [1, 11]), (1, [8, 11]), (-1, [9, 10])]⟩],
    [⟨0, 1, true, ((mkRat (436467) 500000))⟩,
    ⟨0, 11, true, ((mkRat (436467) 500000))⟩,
    ⟨1, 9, true, ((mkRat (52091) 125000))⟩,
    ⟨2, 2, false, ((mkRat (337661) 1000000))⟩,
    ⟨2, 11, true, ((mkRat (901987) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (401839) 500000))⟩,
    ⟨4, 3, true, ((mkRat (15693) 125000))⟩,
    ⟨5, 10, true, ((mkRat (19673) 40000))⟩,
    ⟨6, 0, false, ((mkRat (239481) 250000))⟩,
    ⟨6, 3, true, ((mkRat (28773) 100000))⟩,
    ⟨7, 8, true, ((mkRat (309619) 500000))⟩,
    ⟨8, 8, true, ((mkRat (687877) 1000000))⟩,
    ⟨8, 9, true, ((mkRat (96941) 200000))⟩,
    ⟨9, 10, true, ((mkRat (595337) 1000000))⟩,
    ⟨10, 9, false, ((mkRat (843547) 1000000))⟩,
    ⟨11, 0, false, ((mkRat (89099) 100000))⟩,
    ⟨11, 10, true, ((mkRat (617793) 1000000))⟩,
    ⟨12, 4, true, ((mkRat (226737) 500000))⟩,
    ⟨13, 4, false, ((mkRat (755621) 1000000))⟩,
    ⟨13, 5, false, ((mkRat (7879) 20000))⟩,
    ⟨14, 5, true, ((mkRat (149269) 1000000))⟩,
    ⟨15, 5, false, ((mkRat (39543) 125000))⟩,
    ⟨16, 2, true, ((mkRat (31471) 250000))⟩,
    ⟨16, 4, false, ((mkRat (22643) 31250))⟩,
    ⟨17, 8, true, ((mkRat (354117) 500000))⟩,
    ⟨18, 6, false, ((mkRat (636621) 1000000))⟩,
    ⟨19, 7, false, ((mkRat (766177) 1000000))⟩,
    ⟨20, 7, true, ((mkRat (438331) 1000000))⟩,
    ⟨21, 7, false, ((mkRat (128507) 200000))⟩,
    ⟨22, 6, true, ((mkRat (118679) 500000))⟩,
    ⟨23, 6, false, ((mkRat (298103) 500000))⟩,
    ⟨24, 12, false, ((mkRat (870413) 1000000))⟩,
    ⟨25, 13, false, ((mkRat (843547) 1000000))⟩,
    ⟨26, 12, true, ((mkRat (65201) 125000))⟩,
    ⟨26, 13, true, ((mkRat (103871) 250000))⟩,
    ⟨27, 13, false, ((mkRat (40903) 50000))⟩,
    ⟨28, 12, false, ((mkRat (213641) 250000))⟩,
    ⟨29, 6, false, ((mkRat (26553) 50000))⟩,
    ⟨30, 5, true, ((mkRat (30017) 200000))⟩,
    ⟨31, 4, true, ((mkRat (245961) 500000))⟩,
    ⟨32, 6, true, ((mkRat (17957) 62500))⟩,
    ⟨33, 6, true, ((mkRat (363797) 1000000))⟩,
    ⟨34, 7, true, ((mkRat (450351) 1000000))⟩,
    ⟨35, 4, false, ((mkRat (35069) 50000))⟩,
    ⟨36, 4, false, ((mkRat (327239) 500000))⟩,
    ⟨37, 4, true, ((mkRat (539871) 1000000))⟩,
    ⟨38, 13, true, ((mkRat (450553) 1000000))⟩,
    ⟨39, 6, false, ((mkRat (526729) 1000000))⟩,
    ⟨40, 0, true, ((mkRat (436467) 500000))⟩,
    ⟨40, 1, false, ((mkRat (89099) 100000))⟩,
    ⟨41, 2, false, ((mkRat (239047) 1000000))⟩,
    ⟨41, 3, false, ((mkRat (379941) 1000000))⟩,
    ⟨42, 12, true, ((mkRat (538613) 1000000))⟩,
    ⟨43, 8, true, ((mkRat (205621) 250000))⟩,
    ⟨0, 11, true, ((mkRat (489867) 500000))⟩,
    ⟨2, 2, false, ((mkRat (54739) 250000))⟩,
    ⟨44, 8, false, ((mkRat (985627) 1000000))⟩,
    ⟨44, 9, true, ((mkRat (644969) 1000000))⟩,
    ⟨45, 10, false, ((mkRat (107979) 125000))⟩,
    ⟨6, 3, true, ((mkRat (360107) 1000000))⟩,
    ⟨7, 10, false, ((mkRat (853313) 1000000))⟩,
    ⟨9, 10, true, ((mkRat (339643) 500000))⟩,
    ⟨10, 9, false, ((mkRat (405719) 500000))⟩],
    [((mkRat (436467) 500000), (mkRat (89099) 100000)), ((mkRat (436467) 500000), (mkRat (89099) 100000)), ((mkRat (31471) 250000), (mkRat (54739) 250000)), ((mkRat (360107) 1000000), (mkRat (379941) 1000000)), ((mkRat (539871) 1000000), (mkRat (327239) 500000)), ((mkRat (30017) 200000), (mkRat (39543) 125000)), ((mkRat (363797) 1000000), (mkRat (526729) 1000000)), ((mkRat (450351) 1000000), (mkRat (128507) 200000)), ((mkRat (205621) 250000), (mkRat (985627) 1000000)), ((mkRat (644969) 1000000), (mkRat (405719) 500000)), ((mkRat (339643) 500000), (mkRat (853313) 1000000)), ((mkRat (489867) 500000), 1), ((mkRat (538613) 1000000), (mkRat (213641) 250000)), ((mkRat (450553) 1000000), (mkRat (40903) 50000))]⟩⟩

def bittt_node_rpmmpmmppmpEnd : CoordinateLeaf := ⟨bittt_node_rpmmpmmppmpStage0, 11⟩

def bittt_node_rpmmpmmppmpStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (565707) 1000000)), ((mkRat (127763) 1000000), (mkRat (166231) 250000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (365007) 1000000), (mkRat (441077) 500000)), ((mkRat (342089) 1000000), (mkRat (881917) 1000000))]

def bittt_node_rpmmpmmppmpStage0Facts0 : List SFact := (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))

def bittt_node_rpmmpmmppmpStage0SignData1 : List SignStep := (bittt_node_rpmmpmmppmpStage0.signs.drop 0).take 8
def bittt_node_rpmmpmmppmpStage0Facts1 : List SFact := bittt_node_rpmmpmmppmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmpStage0Facts0
theorem bittt_node_rpmmpmmppmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts0 bittt_node_rpmmpmmppmpStage0SignData1 = some bittt_node_rpmmpmmppmpStage0Facts1 := by
  decide +kernel

def bittt_node_rpmmpmmppmpStage0SignData2 : List SignStep := (bittt_node_rpmmpmmppmpStage0.signs.drop 8).take 8
def bittt_node_rpmmpmmppmpStage0Facts2 : List SFact := bittt_node_rpmmpmmppmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmpStage0Facts1
theorem bittt_node_rpmmpmmppmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts1 bittt_node_rpmmpmmppmpStage0SignData2 = some bittt_node_rpmmpmmppmpStage0Facts2 := by
  decide +kernel

def bittt_node_rpmmpmmppmpStage0SignData3 : List SignStep := (bittt_node_rpmmpmmppmpStage0.signs.drop 16).take 8
def bittt_node_rpmmpmmppmpStage0Facts3 : List SFact := bittt_node_rpmmpmmppmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmpStage0Facts2
theorem bittt_node_rpmmpmmppmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts2 bittt_node_rpmmpmmppmpStage0SignData3 = some bittt_node_rpmmpmmppmpStage0Facts3 := by
  decide +kernel

def bittt_node_rpmmpmmppmpStage0SignData4 : List SignStep := (bittt_node_rpmmpmmppmpStage0.signs.drop 24).take 8
def bittt_node_rpmmpmmppmpStage0Facts4 : List SFact := bittt_node_rpmmpmmppmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmpStage0Facts3
theorem bittt_node_rpmmpmmppmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts3 bittt_node_rpmmpmmppmpStage0SignData4 = some bittt_node_rpmmpmmppmpStage0Facts4 := by
  decide +kernel

def bittt_node_rpmmpmmppmpStage0SignData5 : List SignStep := (bittt_node_rpmmpmmppmpStage0.signs.drop 32).take 2
def bittt_node_rpmmpmmppmpStage0Facts5 : List SFact := bittt_node_rpmmpmmppmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmpStage0Facts4
theorem bittt_node_rpmmpmmppmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts4 bittt_node_rpmmpmmppmpStage0SignData5 = some bittt_node_rpmmpmmppmpStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts0 bittt_node_rpmmpmmppmpStage0.signs = some bittt_node_rpmmpmmppmpStage0Facts5 := by
  let chunks := bittt_node_rpmmpmmppmpStage0SignData1 ++ (bittt_node_rpmmpmmppmpStage0SignData2 ++ (bittt_node_rpmmpmmppmpStage0SignData3 ++ (bittt_node_rpmmpmmppmpStage0SignData4 ++ (bittt_node_rpmmpmmppmpStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmmpmmppmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts0 steps = some bittt_node_rpmmpmmppmpStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmmpmmppmpStage0Signs1_checked (replaySigns_compose bittt_node_rpmmpmmppmpStage0Signs2_checked (replaySigns_compose bittt_node_rpmmpmmppmpStage0Signs3_checked (replaySigns_compose bittt_node_rpmmpmmppmpStage0Signs4_checked (bittt_node_rpmmpmmppmpStage0Signs5_checked)))))

theorem bittt_node_rpmmpmmppmpStage0Seeds0_checked :
    (listSlice bittt_node_rpmmpmmppmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Seeds1_checked :
    (listSlice bittt_node_rpmmpmmppmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Seeds2_checked :
    (listSlice bittt_node_rpmmpmmppmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Seeds3_checked :
    (listSlice bittt_node_rpmmpmmppmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Seeds4_checked :
    (listSlice bittt_node_rpmmpmmppmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Seeds5_checked :
    (listSlice bittt_node_rpmmpmmppmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Seeds6_checked :
    (listSlice bittt_node_rpmmpmmppmpStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Seeds7_checked :
    (listSlice bittt_node_rpmmpmmppmpStage0.area.seeds (56,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Seeds_checked : bittt_node_rpmmpmmppmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmpStage0Seeds0_checked, bittt_node_rpmmpmmppmpStage0Seeds1_checked, bittt_node_rpmmpmmppmpStage0Seeds2_checked, bittt_node_rpmmpmmppmpStage0Seeds3_checked, bittt_node_rpmmpmmppmpStage0Seeds4_checked, bittt_node_rpmmpmmppmpStage0Seeds5_checked, bittt_node_rpmmpmmppmpStage0Seeds6_checked, bittt_node_rpmmpmmppmpStage0Seeds7_checked]

def bittt_node_rpmmpmmppmpStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (120409) 250000))⟩,
    ⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨18, true, ((mkRat (139010629) 500000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨28, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (279) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (279) 1000))⟩,
    ⟨48, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨28, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨58, false, ((mkRat (36614414141) 50000000000))⟩,
    ⟨123, false, ((mkRat (66356153) 113375000))⟩,
    ⟨124, false, ((mkRat (66356153) 113375000))⟩,
    ⟨134, false, ((mkRat (124226149) 226750000))⟩,
    ⟨138, false, ((mkRat (418087277) 500000000))⟩,
    ⟨158, false, ((mkRat (19302852751) 25000000000))⟩,
    ⟨238, false, ((mkRat (96157317857) 226750000000))⟩,
    ⟨25, true, ((mkRat (9399) 100000))⟩,
    ⟨46, true, ((mkRat (53953) 500000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨48, true, ((mkRat (189623) 1000000))⟩,
    ⟨248, true, ((mkRat (54859) 250000))⟩,
    ⟨245, true, ((mkRat (129833) 1000000))⟩,
    ⟨146, true, ((mkRat (94823) 1000000))⟩,
    ⟨345, true, ((mkRat (71413) 500000))⟩,
    ⟨246, true, ((mkRat (32177) 250000))⟩,
    ⟨346, true, ((mkRat (65179) 500000))⟩,
    ⟨56, true, ((mkRat (138009) 1000000))⟩,
    ⟨258, true, ((mkRat (13513) 100000))⟩,
    ⟨268, true, ((mkRat (186411) 1000000))⟩,
    ⟨356, true, ((mkRat (12993) 125000))⟩,
    ⟨568, true, ((mkRat (123827) 1000000))⟩,
    ⟨26, true, ((mkRat (324999) 1000000))⟩,
    ⟨26, false, ((mkRat (720589) 1000000))⟩,
    ⟨36, true, ((mkRat (334953) 1000000))⟩,
    ⟨45, true, ((mkRat (67783) 200000))⟩,
    ⟨58, true, ((mkRat (88709) 250000))⟩,
    ⟨145, true, ((mkRat (280823) 1000000))⟩,
    ⟨357, true, ((mkRat (134631) 1000000))⟩,
    ⟨368, true, ((mkRat (230803) 1000000))⟩,
    ⟨369, true, ((mkRat (116939) 1000000))⟩,
    ⟨345, true, ((mkRat (218291) 1000000))⟩,
    ⟨358, true, ((mkRat (9427) 50000))⟩,
    ⟨359, true, ((mkRat (120127) 1000000))⟩,
    ⟨15, false, ((mkRat (144749) 200000))⟩,
    ⟨45, false, ((mkRat (34003) 50000))⟩,
    ⟨58, false, ((mkRat (642647) 1000000))⟩,
    ⟨145, false, ((mkRat (464437) 1000000))⟩,
    ⟨578, true, ((mkRat (33489) 250000))⟩,
    ⟨25, true, ((mkRat (25329) 250000))⟩,
    ⟨46, true, ((mkRat (9183) 62500))⟩,
    ⟨268, true, ((mkRat (45733) 200000))⟩,
    ⟨368, true, ((mkRat (13801) 50000))⟩,
    ⟨678, true, ((mkRat (31821) 250000))⟩,
    ⟨146, true, ((mkRat (6009) 50000))⟩,
    ⟨16, false, ((mkRat (257239) 500000))⟩,
    ⟨36, true, ((mkRat (362537) 1000000))⟩,
    ⟨168, false, ((mkRat (27767) 62500))⟩,
    ⟨248, true, ((mkRat (222021) 1000000))⟩,
    ⟨26, false, ((mkRat (135667) 200000))⟩,
    ⟨37, true, ((mkRat (320631) 1000000))⟩,
    ⟨38, true, ((mkRat (731557) 1000000))⟩,
    ⟨36, false, ((mkRat (148431) 250000))⟩,
    ⟨39, true, ((mkRat (306127) 1000000))⟩,
    ⟨45, true, ((mkRat (377937) 1000000))⟩,
    ⟨78, true, ((mkRat (78321) 250000))⟩,
    ⟨145, true, ((mkRat (15309) 50000))⟩,
    ⟨46, true, ((mkRat (152361) 1000000))⟩,
    ⟨245, true, ((mkRat (165999) 1000000))⟩,
    ⟨258, true, ((mkRat (169803) 1000000))⟩,
    ⟨246, true, ((mkRat (75947) 500000))⟩,
    ⟨346, true, ((mkRat (84063) 500000))⟩,
    ⟨56, true, ((mkRat (80397) 500000))⟩,
    ⟨356, true, ((mkRat (10681) 100000))⟩,
    ⟨568, true, ((mkRat (134311) 1000000))⟩,
    ⟨18, false, ((mkRat (3463) 4000))⟩,
    ⟨45, true, ((mkRat (81231) 200000))⟩,
    ⟨58, true, ((mkRat (77621) 200000))⟩,
    ⟨124, true, ((mkRat (182537) 500000))⟩,
    ⟨357, true, ((mkRat (149631) 1000000))⟩,
    ⟨358, true, ((mkRat (54461) 250000))⟩,
    ⟨359, true, ((mkRat (64189) 500000))⟩,
    ⟨345, true, ((mkRat (45949) 200000))⟩,
    ⟨15, false, ((mkRat (712191) 1000000))⟩,
    ⟨45, false, ((mkRat (334303) 500000))⟩,
    ⟨58, false, ((mkRat (157881) 250000))⟩,
    ⟨145, false, ((mkRat (115689) 250000))⟩,
    ⟨158, false, ((mkRat (190923) 250000))⟩,
    ⟨578, true, ((mkRat (2881) 20000))⟩,
    ⟨15, true, ((mkRat (4791) 15625))⟩,
    ⟨25, true, ((mkRat (10453) 100000))⟩,
    ⟨345, false, ((mkRat (469) 1000))⟩,
    ⟨568, false, ((mkRat (155833) 500000))⟩,
    ⟨268, true, ((mkRat (127637) 500000))⟩,
    ⟨368, true, ((mkRat (152003) 500000))⟩,
    ⟨678, true, ((mkRat (135273) 1000000))⟩,
    ⟨146, true, ((mkRat (124393) 1000000))⟩,
    ⟨16, false, ((mkRat (63351) 125000))⟩,
    ⟨36, true, ((mkRat (90879) 250000))⟩,
    ⟨168, false, ((mkRat (109511) 250000))⟩,
    ⟨134, true, ((mkRat (199501) 1000000))⟩,
    ⟨12, true, ((mkRat (252077) 500000))⟩,
    ⟨26, true, ((mkRat (89581) 250000))⟩,
    ⟨28, true, ((mkRat (353299) 500000))⟩,
    ⟨26, false, ((mkRat (325863) 500000))⟩,
    ⟨37, true, ((mkRat (335631) 1000000))⟩,
    ⟨38, true, ((mkRat (380261) 500000))⟩,
    ⟨36, false, ((mkRat (282869) 500000))⟩,
    ⟨39, true, ((mkRat (157189) 500000))⟩,
    ⟨78, true, ((mkRat (321273) 1000000))⟩,
    ⟨145, true, ((mkRat (310393) 1000000))⟩,
    ⟨46, true, ((mkRat (152553) 1000000))⟩,
    ⟨138, true, ((mkRat (348363) 1000000))⟩,
    ⟨238, true, ((mkRat (96093) 1000000))⟩,
    ⟨25, true, ((mkRat (56727) 500000))⟩,
    ⟨248, true, ((mkRat (13981) 62500))⟩,
    ⟨245, true, ((mkRat (178023) 1000000))⟩,
    ⟨258, true, ((mkRat (94531) 500000))⟩,
    ⟨246, true, ((mkRat (39549) 250000))⟩,
    ⟨346, true, ((mkRat (1779) 10000))⟩,
    ⟨56, true, ((mkRat (84443) 500000))⟩,
    ⟨356, true, ((mkRat (107827) 1000000))⟩,
    ⟨568, true, ((mkRat (279) 2000))⟩,
    ⟨134, true, ((mkRat (109689) 500000))⟩,
    ⟨18, false, ((mkRat (212963) 250000))⟩,
    ⟨24, true, ((mkRat (21801) 31250))⟩,
    ⟨26, true, ((mkRat (18767) 50000))⟩,
    ⟨28, true, ((mkRat (361807) 500000))⟩,
    ⟨36, true, ((mkRat (369713) 1000000))⟩,
    ⟨38, true, ((mkRat (766719) 1000000))⟩,
    ⟨45, true, ((mkRat (414439) 1000000))⟩,
    ⟨58, true, ((mkRat (200693) 500000))⟩,
    ⟨13, true, ((mkRat (21801) 31250))⟩,
    ⟨357, true, ((mkRat (9831) 62500))⟩,
    ⟨358, true, ((mkRat (236231) 1000000))⟩,
    ⟨359, true, ((mkRat (13241) 100000))⟩,
    ⟨345, true, ((mkRat (236481) 1000000))⟩,
    ⟨15, false, ((mkRat (705397) 1000000))⟩,
    ⟨45, false, ((mkRat (66187) 100000))⟩,
    ⟨58, false, ((mkRat (312491) 500000))⟩,
    ⟨145, false, ((mkRat (57721) 125000))⟩,
    ⟨158, false, ((mkRat (756661) 1000000))⟩,
    ⟨578, true, ((mkRat (147453) 1000000))⟩,
    ⟨15, true, ((mkRat (19857) 62500))⟩,
    ⟨345, false, ((mkRat (113831) 250000))⟩,
    ⟨26, false, ((mkRat (125301) 200000))⟩,
    ⟨46, true, ((mkRat (76887) 500000))⟩,
    ⟨568, false, ((mkRat (60357) 200000))⟩,
    ⟨268, true, ((mkRat (273009) 1000000))⟩,
    ⟨368, true, ((mkRat (321683) 1000000))⟩,
    ⟨678, true, ((mkRat (68863) 500000))⟩,
    ⟨146, true, ((mkRat (125349) 1000000))⟩,
    ⟨16, false, ((mkRat (502311) 1000000))⟩,
    ⟨168, false, ((mkRat (433149) 1000000))⟩,
    ⟨12, true, ((mkRat (262083) 500000))⟩,
    ⟨28, true, ((mkRat (741349) 1000000))⟩,
    ⟨37, true, ((mkRat (5364) 15625))⟩,
    ⟨38, true, ((mkRat (196099) 250000))⟩,
    ⟨36, false, ((mkRat (548061) 1000000))⟩,
    ⟨39, true, ((mkRat (31841) 100000))⟩,
    ⟨45, true, ((mkRat (20783) 50000))⟩,
    ⟨78, true, ((mkRat (161863) 500000))⟩,
    ⟨145, true, ((mkRat (311349) 1000000))⟩,
    ⟨138, true, ((mkRat (369917) 1000000))⟩,
    ⟨238, true, ((mkRat (4939) 50000))⟩,
    ⟨25, true, ((mkRat (121259) 1000000))⟩,
    ⟨248, true, ((mkRat (29287) 125000))⟩,
    ⟨245, true, ((mkRat (92417) 500000))⟩,
    ⟨258, true, ((mkRat (203101) 1000000))⟩,
    ⟨246, true, ((mkRat (41509) 250000))⟩,
    ⟨346, true, ((mkRat (92313) 500000))⟩,
    ⟨56, true, ((mkRat (173771) 1000000))⟩,
    ⟨356, true, ((mkRat (54221) 500000))⟩,
    ⟨568, true, ((mkRat (2238) 15625))⟩,
    ⟨134, true, ((mkRat (14587) 62500))⟩,
    ⟨18, false, ((mkRat (42123) 50000))⟩,
    ⟨24, true, ((mkRat (721753) 1000000))⟩,
    ⟨26, true, ((mkRat (38803) 100000))⟩,
    ⟨28, true, ((mkRat (754039) 1000000))⟩,
    ⟨36, true, ((mkRat (375213) 1000000))⟩,
    ⟨38, true, ((mkRat (98737) 125000))⟩,
    ⟨45, true, ((mkRat (84109) 200000))⟩,
    ⟨58, true, ((mkRat (410003) 1000000))⟩,
    ⟨13, true, ((mkRat (721753) 1000000))⟩,
    ⟨357, true, ((mkRat (161817) 1000000))⟩,
    ⟨358, true, ((mkRat (1987) 8000))⟩,
    ⟨359, true, ((mkRat (134663) 1000000))⟩,
    ⟨345, true, ((mkRat (242889) 1000000))⟩,
    ⟨15, false, ((mkRat (698933) 1000000))⟩,
    ⟨45, false, ((mkRat (327731) 500000))⟩,
    ⟨58, false, ((mkRat (618759) 1000000))⟩,
    ⟨145, false, ((mkRat (115207) 250000))⟩,
    ⟨158, false, ((mkRat (752037) 1000000))⟩,
    ⟨578, true, ((mkRat (149529) 1000000))⟩,
    ⟨15, true, ((mkRat (334229) 1000000))⟩,
    ⟨345, false, ((mkRat (446451) 1000000))⟩,
    ⟨26, false, ((mkRat (608143) 1000000))⟩,
    ⟨46, true, ((mkRat (154857) 1000000))⟩,
    ⟨568, false, ((mkRat (73461) 250000))⟩,
    ⟨268, true, ((mkRat (14477) 50000))⟩,
    ⟨368, true, ((mkRat (333327) 1000000))⟩,
    ⟨369, true, ((mkRat (5393) 40000))⟩,
    ⟨678, true, ((mkRat (139091) 1000000))⟩,
    ⟨146, true, ((mkRat (62909) 500000))⟩,
    ⟨16, false, ((mkRat (249021) 500000))⟩,
    ⟨168, false, ((mkRat (429731) 1000000))⟩,
    ⟨12, true, ((mkRat (68561) 125000))⟩,
    ⟨28, true, ((mkRat (77057) 100000))⟩,
    ⟨37, true, ((mkRat (347817) 1000000))⟩,
    ⟨38, true, ((mkRat (40077) 50000))⟩,
    ⟨36, false, ((mkRat (536417) 1000000))⟩,
    ⟨39, true, ((mkRat (320663) 1000000))⟩,
    ⟨45, true, ((mkRat (105407) 250000))⟩,
    ⟨78, true, ((mkRat (325091) 1000000))⟩,
    ⟨145, true, ((mkRat (155909) 500000))⟩,
    ⟨138, true, ((mkRat (391831) 1000000))⟩,
    ⟨238, true, ((mkRat (10071) 100000))⟩,
    ⟨25, true, ((mkRat (126331) 1000000))⟩,
    ⟨248, true, ((mkRat (30393) 125000))⟩,
    ⟨245, true, ((mkRat (38041) 200000))⟩,
    ⟨258, true, ((mkRat (42799) 200000))⟩,
    ⟨246, true, ((mkRat (34581) 200000))⟩,
    ⟨346, true, ((mkRat (190211) 1000000))⟩,
    ⟨56, true, ((mkRat (44689) 250000))⟩,
    ⟨356, true, ((mkRat (109069) 1000000))⟩,
    ⟨568, true, ((mkRat (36591) 250000))⟩,
    ⟨134, true, ((mkRat (123417) 500000))⟩,
    ⟨18, false, ((mkRat (834773) 1000000))⟩,
    ⟨24, true, ((mkRat (184541) 250000))⟩,
    ⟨26, true, ((mkRat (398087) 1000000))⟩,
    ⟨28, true, ((mkRat (780627) 1000000))⟩,
    ⟨36, true, ((mkRat (15233) 40000))⟩,
    ⟨38, true, ((mkRat (50447) 62500))⟩,
    ⟨368, false, ((mkRat (488919) 1000000))⟩,
    ⟨45, true, ((mkRat (426613) 1000000))⟩,
    ⟨58, true, ((mkRat (10453) 25000))⟩,
    ⟨13, true, ((mkRat (184541) 250000))⟩,
    ⟨357, true, ((mkRat (32993) 200000))⟩,
    ⟨358, true, ((mkRat (128801) 500000))⟩,
    ⟨345, true, ((mkRat (248077) 1000000))⟩,
    ⟨359, true, ((mkRat (136503) 1000000))⟩,
    ⟨15, false, ((mkRat (693699) 1000000))⟩,
    ⟨45, false, ((mkRat (325137) 500000))⟩,
    ⟨145, false, ((mkRat (460067) 1000000))⟩,
    ⟨158, false, ((mkRat (748657) 1000000))⟩,
    ⟨578, true, ((mkRat (75539) 500000))⟩,
    ⟨568, false, ((mkRat (285833) 1000000))⟩,
    ⟨15, true, ((mkRat (347441) 1000000))⟩,
    ⟨58, false, ((mkRat (306071) 500000))⟩,
    ⟨345, false, ((mkRat (438093) 1000000))⟩,
    ⟨26, false, ((mkRat (596049) 1000000))⟩,
    ⟨46, true, ((mkRat (155963) 1000000))⟩,
    ⟨268, true, ((mkRat (60609) 200000))⟩,
    ⟨368, true, ((mkRat (171039) 500000))⟩,
    ⟨369, true, ((mkRat (135993) 1000000))⟩,
    ⟨678, true, ((mkRat (70061) 500000))⟩,
    ⟨146, true, ((mkRat (31561) 250000))⟩,
    ⟨16, false, ((mkRat (7728) 15625))⟩,
    ⟨168, false, ((mkRat (26699) 62500))⟩,
    ⟨12, true, ((mkRat (141693) 250000))⟩,
    ⟨28, true, ((mkRat (198533) 250000))⟩,
    ⟨37, true, ((mkRat (70193) 200000))⟩,
    ⟨38, true, ((mkRat (815903) 1000000))⟩,
    ⟨36, false, ((mkRat (263833) 500000))⟩,
    ⟨39, true, ((mkRat (322503) 1000000))⟩,
    ⟨45, true, ((mkRat (427719) 1000000))⟩,
    ⟨78, true, ((mkRat (163061) 500000))⟩,
    ⟨145, true, ((mkRat (78061) 250000))⟩,
    ⟨138, true, ((mkRat (205447) 500000))⟩,
    ⟨238, true, ((mkRat (12791) 125000))⟩,
    ⟨25, true, ((mkRat (5247) 40000))⟩,
    ⟨248, true, ((mkRat (250291) 1000000))⟩,
    ⟨245, true, ((mkRat (19457) 100000))⟩,
    ⟨258, true, ((mkRat (6969) 31250))⟩,
    ⟨246, true, ((mkRat (179017) 1000000))⟩,
    ⟨346, true, ((mkRat (195431) 1000000))⟩,
    ⟨56, true, ((mkRat (36561) 200000))⟩,
    ⟨356, true, ((mkRat (54789) 500000))⟩,
    ⟨568, true, ((mkRat (37237) 250000))⟩,
    ⟨134, true, ((mkRat (6503) 25000))⟩,
    ⟨18, false, ((mkRat (103597) 125000))⟩,
    ⟨24, true, ((mkRat (94183) 125000))⟩,
    ⟨26, true, ((mkRat (20349) 50000))⟩,
    ⟨28, true, ((mkRat (32121) 40000))⟩,
    ⟨36, true, ((mkRat (385383) 1000000))⟩,
    ⟨38, true, ((mkRat (820461) 1000000))⟩,
    ⟨368, false, ((mkRat (484361) 1000000))⟩,
    ⟨45, true, ((mkRat (53971) 125000))⟩,
    ⟨58, true, ((mkRat (424753) 1000000))⟩,
    ⟨13, true, ((mkRat (94183) 125000))⟩,
    ⟨357, true, ((mkRat (16759) 100000))⟩,
    ⟨345, true, ((mkRat (252231) 1000000))⟩,
    ⟨358, true, ((mkRat (267139) 1000000))⟩,
    ⟨359, true, ((mkRat (13827) 100000))⟩,
    ⟨15, false, ((mkRat (689509) 1000000))⟩,
    ⟨45, false, ((mkRat (16153) 25000))⟩,
    ⟨145, false, ((mkRat (229729) 500000))⟩,
    ⟨158, false, ((mkRat (5977) 8000))⟩,
    ⟨578, true, ((mkRat (152313) 1000000))⟩,
    ⟨15, true, ((mkRat (359277) 1000000))⟩,
    ⟨58, false, ((mkRat (120521) 200000))⟩,
    ⟨358, false, ((mkRat (444991) 1000000))⟩,
    ⟨568, false, ((mkRat (34671) 125000))⟩,
    ⟨26, false, ((mkRat (586959) 1000000))⟩,
    ⟨46, true, ((mkRat (7843) 50000))⟩,
    ⟨268, true, ((mkRat (78553) 250000))⟩,
    ⟨368, true, ((mkRat (350137) 1000000))⟩,
    ⟨369, true, ((mkRat (2141) 15625))⟩,
    ⟨678, true, ((mkRat (70477) 500000))⟩,
    ⟨146, true, ((mkRat (25367) 200000))⟩,
    ⟨16, false, ((mkRat (245917) 500000))⟩,
    ⟨168, false, ((mkRat (212923) 500000))⟩,
    ⟨12, true, ((mkRat (145863) 250000))⟩,
    ⟨28, true, ((mkRat (50887) 62500))⟩,
    ⟨37, true, ((mkRat (35359) 100000))⟩,
    ⟨38, true, ((mkRat (20713) 25000))⟩,
    ⟨36, false, ((mkRat (519607) 1000000))⟩,
    ⟨39, true, ((mkRat (32427) 100000))⟩,
    ⟨45, true, ((mkRat (86533) 200000))⟩,
    ⟨78, true, ((mkRat (163477) 500000))⟩,
    ⟨145, true, ((mkRat (62567) 200000))⟩,
    ⟨138, true, ((mkRat (85889) 200000))⟩,
    ⟨238, true, ((mkRat (25937) 250000))⟩,
    ⟨25, true, ((mkRat (135377) 1000000))⟩,
    ⟨248, true, ((mkRat (4006) 15625))⟩,
    ⟨278, true, ((mkRat (113883) 1000000))⟩,
    ⟨245, true, ((mkRat (99341) 500000))⟩,
    ⟨258, true, ((mkRat (115593) 500000))⟩,
    ⟨246, true, ((mkRat (185581) 1000000))⟩,
    ⟨346, true, ((mkRat (201273) 1000000))⟩,
    ⟨56, true, ((mkRat (186383) 1000000))⟩,
    ⟨356, true, ((mkRat (110241) 1000000))⟩,
    ⟨568, true, ((mkRat (30253) 200000))⟩,
    ⟨134, true, ((mkRat (274501) 1000000))⟩,
    ⟨18, false, ((mkRat (20617) 25000))⟩,
    ⟨24, true, ((mkRat (191681) 250000))⟩,
    ⟨26, true, ((mkRat (10369) 25000))⟩,
    ⟨28, true, ((mkRat (205493) 250000))⟩,
    ⟨36, true, ((mkRat (48703) 125000))⟩,
    ⟨38, true, ((mkRat (832761) 1000000))⟩,
    ⟨368, false, ((mkRat (12003) 25000))⟩,
    ⟨45, true, ((mkRat (436243) 1000000))⟩,
    ⟨58, true, ((mkRat (53831) 125000))⟩,
    ⟨13, true, ((mkRat (191681) 250000))⟩,
    ⟨357, true, ((mkRat (84977) 500000))⟩,
    ⟨345, true, ((mkRat (64009) 250000))⟩,
    ⟨358, true, ((mkRat (276083) 1000000))⟩,
    ⟨359, true, ((mkRat (139797) 1000000))⟩,
    ⟨578, true, ((mkRat (76943) 500000))⟩,
    ⟨15, false, ((mkRat (685671) 1000000))⟩,
    ⟨45, false, ((mkRat (128463) 200000))⟩,
    ⟨145, false, ((mkRat (458899) 1000000))⟩,
    ⟨158, false, ((mkRat (746039) 1000000))⟩,
    ⟨15, true, ((mkRat (184911) 500000))⟩,
    ⟨58, false, ((mkRat (593661) 1000000))⟩,
    ⟨358, false, ((mkRat (54887) 125000))⟩,
    ⟨568, false, ((mkRat (26939) 100000))⟩,
    ⟨26, false, ((mkRat (144647) 250000))⟩,
    ⟨46, true, ((mkRat (2464) 15625))⟩,
    ⟨268, true, ((mkRat (81009) 250000))⟩,
    ⟨368, true, ((mkRat (35753) 100000))⟩,
    ⟨369, true, ((mkRat (68987) 500000))⟩,
    ⟨678, true, ((mkRat (70911) 500000))⟩,
    ⟨146, true, ((mkRat (63719) 500000))⟩,
    ⟨16, false, ((mkRat (489311) 1000000))⟩,
    ⟨168, false, ((mkRat (424809) 1000000))⟩,
    ⟨12, true, ((mkRat (598199) 1000000))⟩,
    ⟨28, true, ((mkRat (207949) 250000))⟩,
    ⟨37, true, ((mkRat (177977) 500000))⟩,
    ⟨38, true, ((mkRat (420077) 500000))⟩,
    ⟨36, false, ((mkRat (256107) 500000))⟩,
    ⟨39, true, ((mkRat (325797) 1000000))⟩,
    ⟨45, true, ((mkRat (437079) 1000000))⟩,
    ⟨78, true, ((mkRat (163911) 500000))⟩,
    ⟨138, true, ((mkRat (448417) 1000000))⟩,
    ⟨238, true, ((mkRat (52529) 500000))⟩,
    ⟨25, true, ((mkRat (5607) 40000))⟩,
    ⟨248, true, ((mkRat (16359) 62500))⟩,
    ⟨278, true, ((mkRat (116123) 1000000))⟩,
    ⟨145, true, ((mkRat (314509) 1000000))⟩,
    ⟨245, true, ((mkRat (101371) 500000))⟩,
    ⟨258, true, ((mkRat (5971) 25000))⟩,
    ⟨246, true, ((mkRat (191771) 1000000))⟩,
    ⟨346, true, ((mkRat (25867) 125000))⟩,
    ⟨56, true, ((mkRat (189561) 1000000))⟩,
    ⟨356, true, ((mkRat (28029) 250000))⟩,
    ⟨568, true, ((mkRat (15361) 100000))⟩,
    ⟨134, true, ((mkRat (289827) 1000000))⟩,
    ⟨18, false, ((mkRat (2566) 3125))⟩,
    ⟨24, true, ((mkRat (194999) 250000))⟩,
    ⟨26, true, ((mkRat (26421) 62500))⟩,
    ⟨28, true, ((mkRat (209943) 250000))⟩,
    ⟨36, true, ((mkRat (394677) 1000000))⟩,
    ⟨38, true, ((mkRat (845207) 1000000))⟩,
    ⟨368, false, ((mkRat (475067) 1000000))⟩,
    ⟨45, true, ((mkRat (440257) 1000000))⟩,
    ⟨58, true, ((mkRat (436171) 1000000))⟩,
    ⟨13, true, ((mkRat (194999) 250000))⟩,
    ⟨357, true, ((mkRat (5387) 31250))⟩,
    ⟨345, true, ((mkRat (259919) 1000000))⟩,
    ⟨358, true, ((mkRat (285193) 1000000))⟩,
    ⟨359, true, ((mkRat (70657) 500000))⟩,
    ⟨578, true, ((mkRat (19547) 125000))⟩,
    ⟨15, false, ((mkRat (340877) 500000))⟩,
    ⟨45, false, ((mkRat (19951) 31250))⟩,
    ⟨145, false, ((mkRat (45833) 100000))⟩,
    ⟨158, false, ((mkRat (745061) 1000000))⟩,
    ⟨15, true, ((mkRat (380233) 1000000))⟩,
    ⟨58, false, ((mkRat (584551) 1000000))⟩,
    ⟨358, false, ((mkRat (433573) 1000000))⟩,
    ⟨568, false, ((mkRat (130449) 500000))⟩,
    ⟨26, false, ((mkRat (570909) 1000000))⟩,
    ⟨46, true, ((mkRat (158691) 1000000))⟩,
    ⟨268, true, ((mkRat (333177) 1000000))⟩,
    ⟨368, true, ((mkRat (181509) 500000))⟩,
    ⟨678, true, ((mkRat (142959) 1000000))⟩,
    ⟨146, true, ((mkRat (128241) 1000000))⟩,
    ⟨16, false, ((mkRat (24337) 50000))⟩,
    ⟨168, false, ((mkRat (423829) 1000000))⟩,
    ⟨12, true, ((mkRat (19169) 31250))⟩,
    ⟨28, true, ((mkRat (848913) 1000000))⟩,
    ⟨37, true, ((mkRat (22399) 62500))⟩,
    ⟨38, true, ((mkRat (170139) 200000))⟩,
    ⟨36, false, ((mkRat (253363) 500000))⟩,
    ⟨39, true, ((mkRat (163657) 500000))⟩,
    ⟨45, true, ((mkRat (110313) 250000))⟩,
    ⟨78, true, ((mkRat (328959) 1000000))⟩,
    ⟨138, true, ((mkRat (234111) 500000))⟩,
    ⟨238, true, ((mkRat (21249) 200000))⟩,
    ⟨25, true, ((mkRat (144787) 1000000))⟩,
    ⟨248, true, ((mkRat (133469) 500000))⟩,
    ⟨278, true, ((mkRat (59153) 500000))⟩,
    ⟨145, true, ((mkRat (320499) 1000000))⟩,
    ⟨245, true, ((mkRat (206073) 1000000))⟩,
    ⟨258, true, ((mkRat (245469) 1000000))⟩,
    ⟨246, true, ((mkRat (49503) 250000))⟩,
    ⟨346, true, ((mkRat (26633) 125000))⟩,
    ⟨56, true, ((mkRat (192799) 1000000))⟩,
    ⟨356, true, ((mkRat (28471) 250000))⟩,
    ⟨568, true, ((mkRat (19481) 125000))⟩,
    ⟨134, true, ((mkRat (6139) 20000))⟩,
    ⟨14, true, ((mkRat (19119) 200000))⟩,
    ⟨18, true, ((mkRat (142737) 500000))⟩,
    ⟨18, false, ((mkRat (817569) 1000000))⟩,
    ⟨24, true, ((mkRat (49507) 62500))⟩,
    ⟨26, true, ((mkRat (215293) 500000))⟩,
    ⟨28, true, ((mkRat (856763) 1000000))⟩,
    ⟨36, true, ((mkRat (399683) 1000000))⟩,
    ⟨38, true, ((mkRat (855701) 1000000))⟩,
    ⟨368, false, ((mkRat (470061) 1000000))⟩,
    ⟨45, true, ((mkRat (44449) 100000))⟩,
    ⟨58, true, ((mkRat (441647) 1000000))⟩,
    ⟨13, true, ((mkRat (49507) 62500))⟩,
    ⟨357, true, ((mkRat (87309) 500000))⟩,
    ⟨369, true, ((mkRat (34849) 250000))⟩,
    ⟨678, true, ((mkRat (71869) 500000))⟩,
    ⟨345, true, ((mkRat (131967) 500000))⟩,
    ⟨358, true, ((mkRat (293449) 1000000))⟩,
    ⟨359, true, ((mkRat (28587) 200000))⟩,
    ⟨578, true, ((mkRat (15907) 100000))⟩,
    ⟨45, false, ((mkRat (634417) 1000000))⟩,
    ⟨145, false, ((mkRat (457741) 1000000))⟩,
    ⟨158, false, ((mkRat (372027) 500000))⟩,
    ⟨15, false, ((mkRat (677573) 1000000))⟩,
    ⟨15, true, ((mkRat (97737) 250000))⟩,
    ⟨58, false, ((mkRat (115259) 200000))⟩,
    ⟨358, false, ((mkRat (428097) 1000000))⟩,
    ⟨568, false, ((mkRat (25303) 100000))⟩,
    ⟨26, false, ((mkRat (565209) 1000000))⟩,
    ⟨46, true, ((mkRat (159677) 1000000))⟩,
    ⟨268, true, ((mkRat (341603) 1000000))⟩,
    ⟨368, true, ((mkRat (45897) 125000))⟩,
    ⟨369, true, ((mkRat (34979) 250000))⟩,
    ⟨678, true, ((mkRat (72109) 500000))⟩,
    ⟨146, true, ((mkRat (65207) 500000))⟩,
    ⟨16, false, ((mkRat (484007) 1000000))⟩,
    ⟨168, false, ((mkRat (211409) 500000))⟩,
    ⟨12, true, ((mkRat (125747) 200000))⟩,
    ⟨28, true, ((mkRat (865189) 1000000))⟩,
    ⟨37, true, ((mkRat (180309) 500000))⟩,
    ⟨38, true, ((mkRat (859859) 1000000))⟩,
    ⟨36, false, ((mkRat (62821) 125000))⟩,
    ⟨45, true, ((mkRat (111369) 250000))⟩,
    ⟨78, true, ((mkRat (165109) 500000))⟩,
    ⟨124, true, ((mkRat (210713) 500000))⟩,
    ⟨138, true, ((mkRat (489163) 1000000))⟩,
    ⟨238, true, ((mkRat (26819) 250000))⟩,
    ⟨39, true, ((mkRat (335017) 1000000))⟩,
    ⟨234, true, ((mkRat (31687) 250000))⟩,
    ⟨48, true, ((mkRat (38189) 200000))⟩,
    ⟨25, true, ((mkRat (149269) 1000000))⟩,
    ⟨248, true, ((mkRat (54401) 200000))⟩,
    ⟨278, true, ((mkRat (120371) 1000000))⟩,
    ⟨128, true, ((mkRat (591591) 1000000))⟩,
    ⟨145, true, ((mkRat (65159) 200000))⟩,
    ⟨245, true, ((mkRat (208933) 1000000))⟩,
    ⟨246, true, ((mkRat (204151) 1000000))⟩,
    ⟨346, true, ((mkRat (109543) 500000))⟩,
    ⟨56, true, ((mkRat (98031) 500000))⟩,
    ⟨356, true, ((mkRat (115493) 1000000))⟩,
    ⟨568, true, ((mkRat (19761) 125000))⟩,
    ⟨134, true, ((mkRat (324783) 1000000))⟩,
    ⟨14, true, ((mkRat (15693) 125000))⟩,
    ⟨18, true, ((mkRat (318531) 1000000))⟩,
    ⟨18, false, ((mkRat (32553) 40000))⟩,
    ⟨24, true, ((mkRat (401839) 500000))⟩,
    ⟨25, false, ((mkRat (276147) 1000000))⟩,
    ⟨26, true, ((mkRat (438331) 1000000))⟩,
    ⟨28, true, ((mkRat (436467) 500000))⟩,
    ⟨36, true, ((mkRat (80911) 200000))⟩,
    ⟨38, true, ((mkRat (864731) 1000000))⟩,
    ⟨45, true, ((mkRat (448739) 1000000))⟩,
    ⟨58, true, ((mkRat (8943) 20000))⟩,
    ⟨124, true, ((mkRat (85513) 200000))⟩,
    ⟨13, true, ((mkRat (401839) 500000))⟩,
    ⟨369, true, ((mkRat (17801) 125000))⟩,
    ⟨678, true, ((mkRat (72899) 500000))⟩,
    ⟨345, true, ((mkRat (268173) 1000000))⟩,
    ⟨358, true, ((mkRat (150273) 500000))⟩,
    ⟨359, true, ((mkRat (14587) 100000))⟩,
    ⟨578, true, ((mkRat (80807) 500000))⟩,
    ⟨145, false, ((mkRat (457119) 1000000))⟩,
    ⟨15, false, ((mkRat (8373) 12500))⟩,
    ⟨15, true, ((mkRat (404041) 1000000))⟩,
    ⟨58, false, ((mkRat (284599) 500000))⟩,
    ⟨16, true, ((mkRat (52871) 250000))⟩,
    ⟨26, false, ((mkRat (56089) 100000))⟩,
    ⟨46, true, ((mkRat (20149) 125000))⟩,
    ⟨146, true, ((mkRat (70037) 500000))⟩,
    ⟨16, false, ((mkRat (479157) 1000000))⟩]
theorem bittt_node_rpmmpmmppmpStage0Records_eq : bittt_node_rpmmpmmppmpStage0Records = bittt_node_rpmmpmmppmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmmppmpStage0Area0_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area1_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area2_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area3_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area4_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area5_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area6_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area7_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area8_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area9_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area10_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area11_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area12_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area13_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area14_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area15_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area16_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area17_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area18_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area19_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area20_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area21_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area22_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area23_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area24_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area25_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area26_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area27_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area28_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area29_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area30_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area31_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area32_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area33_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area34_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area35_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area36_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area37_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area38_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area39_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area40_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area41_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area42_checked :
    bittt_node_rpmmpmmppmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records (504,9) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Area_checked :
    bittt_node_rpmmpmmppmpStage0.area.check .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmmppmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 9)] bittt_node_rpmmpmmppmpStage0Records_eq (by decide +kernel) bittt_node_rpmmpmmppmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmpStage0Area0_checked, bittt_node_rpmmpmmppmpStage0Area1_checked, bittt_node_rpmmpmmppmpStage0Area2_checked, bittt_node_rpmmpmmppmpStage0Area3_checked, bittt_node_rpmmpmmppmpStage0Area4_checked, bittt_node_rpmmpmmppmpStage0Area5_checked, bittt_node_rpmmpmmppmpStage0Area6_checked, bittt_node_rpmmpmmppmpStage0Area7_checked, bittt_node_rpmmpmmppmpStage0Area8_checked, bittt_node_rpmmpmmppmpStage0Area9_checked, bittt_node_rpmmpmmppmpStage0Area10_checked, bittt_node_rpmmpmmppmpStage0Area11_checked, bittt_node_rpmmpmmppmpStage0Area12_checked, bittt_node_rpmmpmmppmpStage0Area13_checked, bittt_node_rpmmpmmppmpStage0Area14_checked, bittt_node_rpmmpmmppmpStage0Area15_checked, bittt_node_rpmmpmmppmpStage0Area16_checked, bittt_node_rpmmpmmppmpStage0Area17_checked, bittt_node_rpmmpmmppmpStage0Area18_checked, bittt_node_rpmmpmmppmpStage0Area19_checked, bittt_node_rpmmpmmppmpStage0Area20_checked, bittt_node_rpmmpmmppmpStage0Area21_checked, bittt_node_rpmmpmmppmpStage0Area22_checked, bittt_node_rpmmpmmppmpStage0Area23_checked, bittt_node_rpmmpmmppmpStage0Area24_checked, bittt_node_rpmmpmmppmpStage0Area25_checked, bittt_node_rpmmpmmppmpStage0Area26_checked, bittt_node_rpmmpmmppmpStage0Area27_checked, bittt_node_rpmmpmmppmpStage0Area28_checked, bittt_node_rpmmpmmppmpStage0Area29_checked, bittt_node_rpmmpmmppmpStage0Area30_checked, bittt_node_rpmmpmmppmpStage0Area31_checked, bittt_node_rpmmpmmppmpStage0Area32_checked, bittt_node_rpmmpmmppmpStage0Area33_checked, bittt_node_rpmmpmmppmpStage0Area34_checked, bittt_node_rpmmpmmppmpStage0Area35_checked, bittt_node_rpmmpmmppmpStage0Area36_checked, bittt_node_rpmmpmmppmpStage0Area37_checked, bittt_node_rpmmpmmppmpStage0Area38_checked, bittt_node_rpmmpmmppmpStage0Area39_checked, bittt_node_rpmmpmmppmpStage0Area40_checked, bittt_node_rpmmpmmppmpStage0Area41_checked, bittt_node_rpmmpmmppmpStage0Area42_checked]

theorem bittt_node_rpmmpmmppmpStage0Factors0_checked :
    (listSlice bittt_node_rpmmpmmppmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Factors1_checked :
    (listSlice bittt_node_rpmmpmmppmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Factors2_checked :
    (listSlice bittt_node_rpmmpmmppmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Factors3_checked :
    (listSlice bittt_node_rpmmpmmppmpStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Factors4_checked :
    (listSlice bittt_node_rpmmpmmppmpStage0.coordinate.factors (32,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Factors5_checked :
    (listSlice bittt_node_rpmmpmmppmpStage0.coordinate.factors (40,6)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Factors_checked : bittt_node_rpmmpmmppmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmpStage0Factors0_checked, bittt_node_rpmmpmmppmpStage0Factors1_checked, bittt_node_rpmmpmmppmpStage0Factors2_checked, bittt_node_rpmmpmmppmpStage0Factors3_checked, bittt_node_rpmmpmmppmpStage0Factors4_checked, bittt_node_rpmmpmmppmpStage0Factors5_checked]

def bittt_node_rpmmpmmppmpStage0CutData1 : List Cut := (bittt_node_rpmmpmmppmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmmpmmppmpStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (436467) 500000), 1), ((mkRat (93) 1000), (mkRat (337661) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (565707) 1000000)), ((mkRat (127763) 1000000), (mkRat (166231) 250000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (52091) 125000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (901987) 1000000), 1), ((mkRat (365007) 1000000), (mkRat (441077) 500000)), ((mkRat (342089) 1000000), (mkRat (881917) 1000000))]
theorem bittt_node_rpmmpmmppmpStage0Cut1_checked : fastRefineBox (bittt_node_rpmmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0CutData1 = some bittt_node_rpmmpmmppmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmmpmmppmpStage0CutData2 : List Cut := (bittt_node_rpmmpmmppmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmmpmmppmpStage0CutBox2 : Box := [((mkRat (401839) 500000), (mkRat (239481) 250000)), ((mkRat (436467) 500000), 1), ((mkRat (93) 1000), (mkRat (337661) 1000000)), ((mkRat (28773) 100000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (565707) 1000000)), ((mkRat (127763) 1000000), (mkRat (166231) 250000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (52091) 125000), (mkRat (11027) 12500)), ((mkRat (19673) 40000), (mkRat (441077) 500000)), ((mkRat (901987) 1000000), 1), ((mkRat (365007) 1000000), (mkRat (441077) 500000)), ((mkRat (342089) 1000000), (mkRat (881917) 1000000))]
theorem bittt_node_rpmmpmmppmpStage0Cut2_checked : fastRefineBox (bittt_node_rpmmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmpStage0CutBox1 bittt_node_rpmmpmmppmpStage0CutData2 = some bittt_node_rpmmpmmppmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmmpmmppmpStage0CutData3 : List Cut := (bittt_node_rpmmpmmppmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmmpmmppmpStage0CutBox3 : Box := [((mkRat (401839) 500000), (mkRat (239481) 250000)), ((mkRat (436467) 500000), 1), ((mkRat (93) 1000), (mkRat (337661) 1000000)), ((mkRat (28773) 100000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (565707) 1000000)), ((mkRat (127763) 1000000), (mkRat (166231) 250000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (687877) 1000000), 1), ((mkRat (96941) 200000), (mkRat (843547) 1000000)), ((mkRat (595337) 1000000), (mkRat (441077) 500000)), ((mkRat (901987) 1000000), 1), ((mkRat (365007) 1000000), (mkRat (441077) 500000)), ((mkRat (342089) 1000000), (mkRat (881917) 1000000))]
theorem bittt_node_rpmmpmmppmpStage0Cut3_checked : fastRefineBox (bittt_node_rpmmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmpStage0CutBox2 bittt_node_rpmmpmmppmpStage0CutData3 = some bittt_node_rpmmpmmppmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmmpmmppmpStage0CutData4 : List Cut := (bittt_node_rpmmpmmppmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmmpmmppmpStage0CutBox4 : Box := [((mkRat (401839) 500000), (mkRat (89099) 100000)), ((mkRat (436467) 500000), 1), ((mkRat (93) 1000), (mkRat (337661) 1000000)), ((mkRat (28773) 100000), (mkRat (91249) 226750)), ((mkRat (226737) 500000), (mkRat (755621) 1000000)), ((mkRat (6237) 50000), (mkRat (7879) 20000)), ((mkRat (127763) 1000000), (mkRat (166231) 250000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (687877) 1000000), 1), ((mkRat (96941) 200000), (mkRat (843547) 1000000)), ((mkRat (617793) 1000000), (mkRat (441077) 500000)), ((mkRat (901987) 1000000), 1), ((mkRat (365007) 1000000), (mkRat (441077) 500000)), ((mkRat (342089) 1000000), (mkRat (881917) 1000000))]
theorem bittt_node_rpmmpmmppmpStage0Cut4_checked : fastRefineBox (bittt_node_rpmmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmpStage0CutBox3 bittt_node_rpmmpmmppmpStage0CutData4 = some bittt_node_rpmmpmmppmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmmpmmppmpStage0CutData5 : List Cut := (bittt_node_rpmmpmmppmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmmpmmppmpStage0CutBox5 : Box := [((mkRat (401839) 500000), (mkRat (89099) 100000)), ((mkRat (436467) 500000), 1), ((mkRat (31471) 250000), (mkRat (337661) 1000000)), ((mkRat (28773) 100000), (mkRat (91249) 226750)), ((mkRat (226737) 500000), (mkRat (22643) 31250)), ((mkRat (149269) 1000000), (mkRat (39543) 125000)), ((mkRat (127763) 1000000), (mkRat (166231) 250000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (354117) 500000), 1), ((mkRat (96941) 200000), (mkRat (843547) 1000000)), ((mkRat (617793) 1000000), (mkRat (441077) 500000)), ((mkRat (901987) 1000000), 1), ((mkRat (365007) 1000000), (mkRat (441077) 500000)), ((mkRat (342089) 1000000), (mkRat (881917) 1000000))]
theorem bittt_node_rpmmpmmppmpStage0Cut5_checked : fastRefineBox (bittt_node_rpmmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmpStage0CutBox4 bittt_node_rpmmpmmppmpStage0CutData5 = some bittt_node_rpmmpmmppmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmmpmmppmpStage0CutData6 : List Cut := (bittt_node_rpmmpmmppmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmmpmmppmpStage0CutBox6 : Box := [((mkRat (401839) 500000), (mkRat (89099) 100000)), ((mkRat (436467) 500000), 1), ((mkRat (31471) 250000), (mkRat (337661) 1000000)), ((mkRat (28773) 100000), (mkRat (91249) 226750)), ((mkRat (226737) 500000), (mkRat (22643) 31250)), ((mkRat (149269) 1000000), (mkRat (39543) 125000)), ((mkRat (118679) 500000), (mkRat (636621) 1000000)), ((mkRat (438331) 1000000), (mkRat (128507) 200000)), ((mkRat (354117) 500000), 1), ((mkRat (96941) 200000), (mkRat (843547) 1000000)), ((mkRat (617793) 1000000), (mkRat (441077) 500000)), ((mkRat (901987) 1000000), 1), ((mkRat (365007) 1000000), (mkRat (441077) 500000)), ((mkRat (342089) 1000000), (mkRat (881917) 1000000))]
theorem bittt_node_rpmmpmmppmpStage0Cut6_checked : fastRefineBox (bittt_node_rpmmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmpStage0CutBox5 bittt_node_rpmmpmmppmpStage0CutData6 = some bittt_node_rpmmpmmppmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmmpmmppmpStage0CutData7 : List Cut := (bittt_node_rpmmpmmppmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmmpmmppmpStage0CutBox7 : Box := [((mkRat (401839) 500000), (mkRat (89099) 100000)), ((mkRat (436467) 500000), 1), ((mkRat (31471) 250000), (mkRat (337661) 1000000)), ((mkRat (28773) 100000), (mkRat (91249) 226750)), ((mkRat (226737) 500000), (mkRat (22643) 31250)), ((mkRat (149269) 1000000), (mkRat (39543) 125000)), ((mkRat (118679) 500000), (mkRat (298103) 500000)), ((mkRat (438331) 1000000), (mkRat (128507) 200000)), ((mkRat (354117) 500000), 1), ((mkRat (96941) 200000), (mkRat (843547) 1000000)), ((mkRat (617793) 1000000), (mkRat (441077) 500000)), ((mkRat (901987) 1000000), 1), ((mkRat (65201) 125000), (mkRat (870413) 1000000)), ((mkRat (103871) 250000), (mkRat (843547) 1000000))]
theorem bittt_node_rpmmpmmppmpStage0Cut7_checked : fastRefineBox (bittt_node_rpmmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmpStage0CutBox6 bittt_node_rpmmpmmppmpStage0CutData7 = some bittt_node_rpmmpmmppmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmmpmmppmpStage0CutData8 : List Cut := (bittt_node_rpmmpmmppmpStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmmpmmppmpStage0CutBox8 : Box := [((mkRat (401839) 500000), (mkRat (89099) 100000)), ((mkRat (436467) 500000), 1), ((mkRat (31471) 250000), (mkRat (337661) 1000000)), ((mkRat (28773) 100000), (mkRat (91249) 226750)), ((mkRat (245961) 500000), (mkRat (22643) 31250)), ((mkRat (30017) 200000), (mkRat (39543) 125000)), ((mkRat (118679) 500000), (mkRat (26553) 50000)), ((mkRat (438331) 1000000), (mkRat (128507) 200000)), ((mkRat (354117) 500000), 1), ((mkRat (96941) 200000), (mkRat (843547) 1000000)), ((mkRat (617793) 1000000), (mkRat (441077) 500000)), ((mkRat (901987) 1000000), 1), ((mkRat (65201) 125000), (mkRat (213641) 250000)), ((mkRat (103871) 250000), (mkRat (40903) 50000))]
theorem bittt_node_rpmmpmmppmpStage0Cut8_checked : fastRefineBox (bittt_node_rpmmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmpStage0CutBox7 bittt_node_rpmmpmmppmpStage0CutData8 = some bittt_node_rpmmpmmppmpStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmmpmmppmpStage0CutData9 : List Cut := (bittt_node_rpmmpmmppmpStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmmpmmppmpStage0CutBox9 : Box := [((mkRat (401839) 500000), (mkRat (89099) 100000)), ((mkRat (436467) 500000), 1), ((mkRat (31471) 250000), (mkRat (337661) 1000000)), ((mkRat (28773) 100000), (mkRat (91249) 226750)), ((mkRat (245961) 500000), (mkRat (327239) 500000)), ((mkRat (30017) 200000), (mkRat (39543) 125000)), ((mkRat (363797) 1000000), (mkRat (26553) 50000)), ((mkRat (450351) 1000000), (mkRat (128507) 200000)), ((mkRat (354117) 500000), 1), ((mkRat (96941) 200000), (mkRat (843547) 1000000)), ((mkRat (617793) 1000000), (mkRat (441077) 500000)), ((mkRat (901987) 1000000), 1), ((mkRat (65201) 125000), (mkRat (213641) 250000)), ((mkRat (103871) 250000), (mkRat (40903) 50000))]
theorem bittt_node_rpmmpmmppmpStage0Cut9_checked : fastRefineBox (bittt_node_rpmmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmpStage0CutBox8 bittt_node_rpmmpmmppmpStage0CutData9 = some bittt_node_rpmmpmmppmpStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmmpmmppmpStage0CutData10 : List Cut := (bittt_node_rpmmpmmppmpStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmmpmmppmpStage0CutBox10 : Box := [((mkRat (436467) 500000), (mkRat (89099) 100000)), ((mkRat (436467) 500000), (mkRat (89099) 100000)), ((mkRat (31471) 250000), (mkRat (337661) 1000000)), ((mkRat (28773) 100000), (mkRat (91249) 226750)), ((mkRat (539871) 1000000), (mkRat (327239) 500000)), ((mkRat (30017) 200000), (mkRat (39543) 125000)), ((mkRat (363797) 1000000), (mkRat (526729) 1000000)), ((mkRat (450351) 1000000), (mkRat (128507) 200000)), ((mkRat (354117) 500000), 1), ((mkRat (96941) 200000), (mkRat (843547) 1000000)), ((mkRat (617793) 1000000), (mkRat (441077) 500000)), ((mkRat (901987) 1000000), 1), ((mkRat (65201) 125000), (mkRat (213641) 250000)), ((mkRat (450553) 1000000), (mkRat (40903) 50000))]
theorem bittt_node_rpmmpmmppmpStage0Cut10_checked : fastRefineBox (bittt_node_rpmmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmpStage0CutBox9 bittt_node_rpmmpmmppmpStage0CutData10 = some bittt_node_rpmmpmmppmpStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmmpmmppmpStage0CutData11 : List Cut := (bittt_node_rpmmpmmppmpStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmmpmmppmpStage0CutBox11 : Box := [((mkRat (436467) 500000), (mkRat (89099) 100000)), ((mkRat (436467) 500000), (mkRat (89099) 100000)), ((mkRat (31471) 250000), (mkRat (239047) 1000000)), ((mkRat (28773) 100000), (mkRat (379941) 1000000)), ((mkRat (539871) 1000000), (mkRat (327239) 500000)), ((mkRat (30017) 200000), (mkRat (39543) 125000)), ((mkRat (363797) 1000000), (mkRat (526729) 1000000)), ((mkRat (450351) 1000000), (mkRat (128507) 200000)), ((mkRat (205621) 250000), 1), ((mkRat (96941) 200000), (mkRat (843547) 1000000)), ((mkRat (617793) 1000000), (mkRat (441077) 500000)), ((mkRat (489867) 500000), 1), ((mkRat (538613) 1000000), (mkRat (213641) 250000)), ((mkRat (450553) 1000000), (mkRat (40903) 50000))]
theorem bittt_node_rpmmpmmppmpStage0Cut11_checked : fastRefineBox (bittt_node_rpmmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmpStage0CutBox10 bittt_node_rpmmpmmppmpStage0CutData11 = some bittt_node_rpmmpmmppmpStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmmpmmppmpStage0CutData12 : List Cut := (bittt_node_rpmmpmmppmpStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmmpmmppmpStage0CutBox12 : Box := [((mkRat (436467) 500000), (mkRat (89099) 100000)), ((mkRat (436467) 500000), (mkRat (89099) 100000)), ((mkRat (31471) 250000), (mkRat (54739) 250000)), ((mkRat (360107) 1000000), (mkRat (379941) 1000000)), ((mkRat (539871) 1000000), (mkRat (327239) 500000)), ((mkRat (30017) 200000), (mkRat (39543) 125000)), ((mkRat (363797) 1000000), (mkRat (526729) 1000000)), ((mkRat (450351) 1000000), (mkRat (128507) 200000)), ((mkRat (205621) 250000), (mkRat (985627) 1000000)), ((mkRat (644969) 1000000), (mkRat (843547) 1000000)), ((mkRat (617793) 1000000), (mkRat (107979) 125000)), ((mkRat (489867) 500000), 1), ((mkRat (538613) 1000000), (mkRat (213641) 250000)), ((mkRat (450553) 1000000), (mkRat (40903) 50000))]
theorem bittt_node_rpmmpmmppmpStage0Cut12_checked : fastRefineBox (bittt_node_rpmmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmpStage0CutBox11 bittt_node_rpmmpmmppmpStage0CutData12 = some bittt_node_rpmmpmmppmpStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmmpmmppmpStage0CutData13 : List Cut := (bittt_node_rpmmpmmppmpStage0.coordinate.updates.drop 60).take 3
def bittt_node_rpmmpmmppmpStage0CutBox13 : Box := [((mkRat (436467) 500000), (mkRat (89099) 100000)), ((mkRat (436467) 500000), (mkRat (89099) 100000)), ((mkRat (31471) 250000), (mkRat (54739) 250000)), ((mkRat (360107) 1000000), (mkRat (379941) 1000000)), ((mkRat (539871) 1000000), (mkRat (327239) 500000)), ((mkRat (30017) 200000), (mkRat (39543) 125000)), ((mkRat (363797) 1000000), (mkRat (526729) 1000000)), ((mkRat (450351) 1000000), (mkRat (128507) 200000)), ((mkRat (205621) 250000), (mkRat (985627) 1000000)), ((mkRat (644969) 1000000), (mkRat (405719) 500000)), ((mkRat (339643) 500000), (mkRat (853313) 1000000)), ((mkRat (489867) 500000), 1), ((mkRat (538613) 1000000), (mkRat (213641) 250000)), ((mkRat (450553) 1000000), (mkRat (40903) 50000))]
theorem bittt_node_rpmmpmmppmpStage0Cut13_checked : fastRefineBox (bittt_node_rpmmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmpStage0CutBox12 bittt_node_rpmmpmmppmpStage0CutData13 = some bittt_node_rpmmpmmppmpStage0CutBox13 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0.coordinate.updates = some bittt_node_rpmmpmmppmpStage0.coordinate.final := by
  let chunks := bittt_node_rpmmpmmppmpStage0CutData1 ++ (bittt_node_rpmmpmmppmpStage0CutData2 ++ (bittt_node_rpmmpmmppmpStage0CutData3 ++ (bittt_node_rpmmpmmppmpStage0CutData4 ++ (bittt_node_rpmmpmmppmpStage0CutData5 ++ (bittt_node_rpmmpmmppmpStage0CutData6 ++ (bittt_node_rpmmpmmppmpStage0CutData7 ++ (bittt_node_rpmmpmmppmpStage0CutData8 ++ (bittt_node_rpmmpmmppmpStage0CutData9 ++ (bittt_node_rpmmpmmppmpStage0CutData10 ++ (bittt_node_rpmmpmmppmpStage0CutData11 ++ (bittt_node_rpmmpmmppmpStage0CutData12 ++ (bittt_node_rpmmpmmppmpStage0CutData13))))))))))))
  have hUpdates : chunks = bittt_node_rpmmpmmppmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmmpmmppmpStage0CutBox13 = bittt_node_rpmmpmmppmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmpStage0Input updates = some bittt_node_rpmmpmmppmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmmpmmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmmpmmppmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmmpmmppmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmmpmmppmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmmpmmppmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmmpmmppmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmmpmmppmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmmpmmppmpStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmmpmmppmpStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmmpmmppmpStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmmpmmppmpStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmmpmmppmpStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmmpmmppmpStage0Cut12_checked (bittt_node_rpmmpmmppmpStage0Cut13_checked))))))))))))))

theorem bittt_node_rpmmpmmppmpStage0Coordinate_checked :
    bittt_node_rpmmpmmppmpStage0.coordinate.check .bittt bittt_node_rpmmpmmppmpStage0Input bittt_node_rpmmpmmppmpStage0Facts5 bittt_node_rpmmpmmppmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmmppmpStage0Factors_checked bittt_node_rpmmpmmppmpStage0Cuts_checked

theorem bittt_node_rpmmpmmppmpStage0_checked : bittt_node_rpmmpmmppmpStage0.check .bittt bittt_node_rpmmpmmppmpStage0Input (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmmppmpStage0Signs_checked bittt_node_rpmmpmmppmpStage0Area_checked (bittt_node_rpmmpmmppmpStage0Records_eq ▸ bittt_node_rpmmpmmppmpStage0Coordinate_checked)

theorem bittt_node_rpmmpmmppmpEnd_checked : bittt_node_rpmmpmmppmpEnd.check .bittt [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (565707) 1000000)), ((mkRat (127763) 1000000), (mkRat (166231) 250000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (365007) 1000000), (mkRat (441077) 500000)), ((mkRat (342089) 1000000), (mkRat (881917) 1000000))] (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))) = true := by
  apply CoordinateLeaf.check_of_parts bittt_node_rpmmpmmppmpStage0_checked
  decide +kernel

def bittt_node_rpmmpmmppmp : Branch :=
  .coordinateEnd bittt_node_rpmmpmmppmpEnd

theorem bittt_node_rpmmpmmppmp_checked : bittt_node_rpmmpmmppmp.check .bittt [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (565707) 1000000)), ((mkRat (127763) 1000000), (mkRat (166231) 250000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (365007) 1000000), (mkRat (441077) 500000)), ((mkRat (342089) 1000000), (mkRat (881917) 1000000))] (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))) = true := by
  change bittt_node_rpmmpmmppmpEnd.check .bittt [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (565707) 1000000)), ((mkRat (127763) 1000000), (mkRat (166231) 250000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (365007) 1000000), (mkRat (441077) 500000)), ((mkRat (342089) 1000000), (mkRat (881917) 1000000))] (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))) = true
  rw [bittt_node_rpmmpmmppmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
