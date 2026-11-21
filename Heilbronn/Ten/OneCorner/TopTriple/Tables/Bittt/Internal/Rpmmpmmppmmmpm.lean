module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmmpmmppmmmpm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmmpmmppmmmpmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-5212573133) 45350000000)),
    .box (0, 3, 9) true ((mkRat (119985381) 14171875000)),
    .box (0, 4, 9) false ((mkRat (-2300158127) 226750000000)),
    .box (1, 5, 7) true ((mkRat (4916189333) 250000000000)),
    .box (1, 5, 8) true ((mkRat (8024102483) 125000000000)),
    .box (2, 5, 7) false ((mkRat (457575801) 6250000000)),
    .box (3, 4, 5) true ((mkRat (8497683) 125000000)),
    .box (3, 5, 8) false ((mkRat (251232231) 3906250000)),
    .box (4, 5, 7) true ((mkRat (5819962560031) 226750000000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 8, ((6, 8, 9), false)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 2, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨2, 0, 4, 6, 9⟩ ((2, 6, 9), false),
    .plucker ⟨5, 0, 4, 6, 8⟩ ((5, 6, 8), false),
    .plucker ⟨5, 0, 4, 6, 9⟩ ((5, 6, 9), false)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (120409) 250000))),
    (.floor (0, 1, 5) false, ((mkRat (118428671) 500000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 5) true .box, ((mkRat (96423) 250000))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (101769149) 125000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (38532959) 50000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (66356153) 113375000))),
    (.cap (4, 5, 7) true .box, ((mkRat (9557524661) 12500000000)))], #[⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 5, 23, 2, 34], ⟨areaIndex (2, 3, 4), true, ((mkRat (319) 2500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 5⟩), [38, 9, 21, 5, 31], ⟨areaIndex (3, 4, 5), true, ((mkRat (113539) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [21, 10, 26, 3, 35], ⟨areaIndex (2, 4, 6), true, ((mkRat (94971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [39, 10, 26, 5, 35], ⟨areaIndex (3, 4, 6), true, ((mkRat (57417) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [13, 6, 16, 2, 14, 5, 30], ⟨areaIndex (2, 4, 5), true, ((mkRat (129833) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [9, 15, 26, 0, 10, 14, 36], ⟨areaIndex (0, 5, 6), true, ((mkRat (135641) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [2, 16, 38, 1, 5, 14, 31], ⟨areaIndex (1, 3, 5), true, ((mkRat (134109) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [40, 31, 10], ⟨areaIndex (0, 2, 6), false, ((mkRat (812029) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [26, 10, 43], ⟨areaIndex (0, 4, 5), true, ((mkRat (321641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [30, 44, 6, 1, 11, 17, 24], ⟨areaIndex (4, 5, 9), true, ((mkRat (14743) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [31, 42, 46, 4, 8, 20, 24], ⟨areaIndex (3, 5, 9), true, ((mkRat (29287) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [45, 22, 43, 4, 5, 38, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (39959) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [33, 49, 46, 6, 2, 3], ⟨areaIndex (0, 2, 5), true, ((mkRat (47639) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [33, 49, 46, 6, 33], ⟨areaIndex (0, 4, 5), false, ((mkRat (174639) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [51, 26, 43, 10, 31, 32], ⟨areaIndex (0, 2, 6), false, ((mkRat (157017) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [51, 26, 43, 10, 5, 49], ⟨areaIndex (3, 4, 6), true, ((mkRat (138171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [51, 26, 43, 10, 8, 24, 48], ⟨areaIndex (3, 6, 9), true, ((mkRat (120977) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [37, 28, 27, 47, 38, 18, 19], ⟨areaIndex (2, 3, 9), true, ((mkRat (12151) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [48, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (75787) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [46, 15, 26, 0, 10, 14, 36], ⟨areaIndex (0, 5, 6), true, ((mkRat (8901) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [26, 10, 57], ⟨areaIndex (0, 4, 5), true, ((mkRat (10263) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [52, 22, 57, 50, 5, 38, 53], ⟨areaIndex (3, 4, 5), true, ((mkRat (106521) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [52, 22, 57, 50, 56, 55, 54], ⟨areaIndex (3, 5, 9), true, ((mkRat (124487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [33, 59, 58, 6, 2, 3], ⟨areaIndex (0, 2, 5), true, ((mkRat (47957) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [33, 59, 58, 6, 33], ⟨areaIndex (0, 4, 5), false, ((mkRat (685309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [62, 26, 57, 10, 31, 32], ⟨areaIndex (0, 2, 6), false, ((mkRat (78093) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [62, 26, 57, 10, 5, 59], ⟨areaIndex (3, 4, 6), true, ((mkRat (142639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [62, 26, 57, 10, 56, 24, 60], ⟨areaIndex (3, 6, 9), true, ((mkRat (125791) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [60, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (310487) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [58, 15, 26, 0, 10, 14, 36], ⟨areaIndex (0, 5, 6), true, ((mkRat (143493) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [26, 10, 67], ⟨areaIndex (0, 4, 5), true, ((mkRat (329493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [63, 22, 67, 61, 5, 38, 64], ⟨areaIndex (3, 4, 5), true, ((mkRat (107027) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [63, 22, 67, 61, 66, 55, 65], ⟨areaIndex (3, 5, 9), true, ((mkRat (126117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [33, 69, 68, 6, 2, 3], ⟨areaIndex (0, 2, 5), true, ((mkRat (19203) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [33, 69, 68, 6, 33], ⟨areaIndex (0, 4, 5), false, ((mkRat (684297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [72, 26, 67, 10, 31, 32], ⟨areaIndex (0, 2, 6), false, ((mkRat (780607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [72, 26, 67, 10, 5, 69], ⟨areaIndex (3, 4, 6), true, ((mkRat (35747) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [72, 26, 67, 10, 66, 24, 70], ⟨areaIndex (3, 6, 9), true, ((mkRat (63529) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [70, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (312117) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [68, 15, 26, 0, 10, 14, 36], ⟨areaIndex (0, 5, 6), true, ((mkRat (8979) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [26, 10, 77], ⟨areaIndex (0, 4, 5), true, ((mkRat (5151) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [73, 22, 77, 71, 5, 38, 74], ⟨areaIndex (3, 4, 5), true, ((mkRat (42827) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [73, 22, 77, 71, 76, 55, 75], ⟨areaIndex (3, 5, 9), true, ((mkRat (126483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [33, 79, 78, 6, 2, 3], ⟨areaIndex (0, 2, 5), true, ((mkRat (96031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [33, 79, 78, 6, 33], ⟨areaIndex (0, 4, 5), false, ((mkRat (85527) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [82, 26, 77, 10, 31, 32], ⟨areaIndex (0, 2, 6), false, ((mkRat (780581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [82, 26, 77, 10, 5, 79], ⟨areaIndex (3, 4, 6), true, ((mkRat (17877) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [82, 26, 77, 10, 76, 24, 80], ⟨areaIndex (3, 6, 9), true, ((mkRat (127333) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [80, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (312483) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [78, 15, 26, 0, 10, 14, 36], ⟨areaIndex (0, 5, 6), true, ((mkRat (143691) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [26, 10, 87], ⟨areaIndex (0, 4, 5), true, ((mkRat (329691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [83, 22, 87, 81, 5, 38, 84], ⟨areaIndex (3, 4, 5), true, ((mkRat (214141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [83, 22, 87, 81, 86, 55, 85], ⟨areaIndex (3, 5, 9), true, ((mkRat (63281) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [33, 89, 88, 6, 2, 3], ⟨areaIndex (0, 2, 5), true, ((mkRat (96033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [33, 89, 88, 6, 33], ⟨areaIndex (0, 4, 5), false, ((mkRat (68421) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [92, 26, 87, 10, 31, 32], ⟨areaIndex (0, 2, 6), false, ((mkRat (780579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [92, 26, 87, 10, 5, 89], ⟨areaIndex (3, 4, 6), true, ((mkRat (71509) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [92, 26, 87, 10, 86, 24, 90], ⟨areaIndex (3, 6, 9), true, ((mkRat (63697) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [90, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (156281) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [88, 15, 26, 0, 10, 14, 36], ⟨areaIndex (0, 5, 6), true, ((mkRat (28739) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [26, 10, 97], ⟨areaIndex (0, 4, 5), true, ((mkRat (65939) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [93, 22, 97, 91, 5, 38, 94], ⟨areaIndex (3, 4, 5), true, ((mkRat (107071) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [93, 22, 97, 91, 96, 55, 95], ⟨areaIndex (3, 5, 9), true, ((mkRat (126579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [33, 99, 98, 6, 2, 3], ⟨areaIndex (0, 2, 5), true, ((mkRat (48017) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [33, 99, 98, 6, 33], ⟨areaIndex (0, 4, 5), false, ((mkRat (684209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [102, 26, 97, 10, 31, 32], ⟨areaIndex (0, 2, 6), false, ((mkRat (390289) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [102, 26, 97, 10, 96, 24, 100], ⟨areaIndex (3, 6, 9), true, ((mkRat (127407) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [100, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (312579) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [98, 15, 26, 0, 10, 14, 36], ⟨areaIndex (0, 5, 6), true, ((mkRat (8981) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [103, 22, 106, 101, 105, 55, 104], ⟨areaIndex (3, 5, 9), true, ((mkRat (126583) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [102, 26, 106, 10, 105, 24, 107], ⟨areaIndex (3, 6, 9), true, ((mkRat (12741) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [107, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (312583) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [103, 22, 106, 101, 109, 55, 108], ⟨areaIndex (3, 5, 9), true, ((mkRat (15823) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [102, 26, 106, 10, 109, 24, 110], ⟨areaIndex (3, 6, 9), true, ((mkRat (127411) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [25, 111, 29], ⟨areaIndex (3, 6, 8), true, ((mkRat (313411) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 7 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 112 (3, 6, 8) false, [((mkRat (-313411) 1000000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩],
    [⟨0, 11, true, ((mkRat (91407) 125000))⟩,
    ⟨1, 6, false, ((mkRat (123587) 200000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (96423) 250000)), ((mkRat (31947) 250000), (mkRat (123587) 200000)), ((mkRat (187033) 500000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (36503) 100000), (mkRat (441077) 500000)), ((mkRat (346531) 1000000), (mkRat (881877) 1000000))]⟩⟩

def bittt_node_rpmmpmmppmmmpmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-5686702937) 45350000000)),
    .box (0, 3, 9) true ((mkRat (119985381) 14171875000)),
    .box (0, 4, 9) false ((mkRat (-2300158127) 226750000000)),
    .box (0, 5, 8) true ((mkRat (141667479) 1562500000)),
    .box (1, 5, 7) true ((mkRat (4916189333) 250000000000)),
    .box (1, 5, 8) true ((mkRat (-8967100879) 250000000000)),
    .box (2, 5, 7) false ((mkRat (457575801) 6250000000)),
    .box (2, 6, 7) false ((mkRat (18138578909) 200000000000)),
    .box (3, 4, 5) true ((mkRat (8497683) 125000000)),
    .box (3, 5, 8) false ((mkRat (9115918629) 250000000000)),
    .box (4, 5, 7) true ((mkRat (5819962560031) 226750000000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 8, ((5, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 8, ((6, 8, 9), false)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 2, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨5, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .capacity ⟨(1, 4, 8), [], 6, ((1, 6, 8), true)⟩ false ((mkRat (66618579) 250000000)),
    .plucker ⟨2, 0, 4, 6, 9⟩ ((2, 6, 9), false)],
   ⟨[], #[]⟩,
   ⟨[],
    [],
    [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (96423) 250000)), ((mkRat (31947) 250000), (mkRat (123587) 200000)), ((mkRat (187033) 500000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (36503) 100000), (mkRat (441077) 500000)), ((mkRat (346531) 1000000), (mkRat (881877) 1000000))]⟩⟩

def bittt_node_rpmmpmmppmmmpmStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (96423) 250000)), ((mkRat (31947) 250000), (mkRat (128783) 200000)), ((mkRat (187033) 500000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (36503) 100000), (mkRat (441077) 500000)), ((mkRat (346531) 1000000), (mkRat (881877) 1000000))]

def bittt_node_rpmmpmmppmmmpmStage0Facts0 : List SFact := (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))

def bittt_node_rpmmpmmppmmmpmStage0SignData1 : List SignStep := (bittt_node_rpmmpmmppmmmpmStage0.signs.drop 0).take 8
def bittt_node_rpmmpmmppmmmpmStage0Facts1 : List SFact := bittt_node_rpmmpmmppmmmpmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmStage0Facts0
theorem bittt_node_rpmmpmmppmmmpmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmStage0Input bittt_node_rpmmpmmppmmmpmStage0Facts0 bittt_node_rpmmpmmppmmmpmStage0SignData1 = some bittt_node_rpmmpmmppmmmpmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmStage0SignData2 : List SignStep := (bittt_node_rpmmpmmppmmmpmStage0.signs.drop 8).take 8
def bittt_node_rpmmpmmppmmmpmStage0Facts2 : List SFact := bittt_node_rpmmpmmppmmmpmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmStage0Facts1
theorem bittt_node_rpmmpmmppmmmpmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmStage0Input bittt_node_rpmmpmmppmmmpmStage0Facts1 bittt_node_rpmmpmmppmmmpmStage0SignData2 = some bittt_node_rpmmpmmppmmmpmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmStage0SignData3 : List SignStep := (bittt_node_rpmmpmmppmmmpmStage0.signs.drop 16).take 8
def bittt_node_rpmmpmmppmmmpmStage0Facts3 : List SFact := bittt_node_rpmmpmmppmmmpmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmStage0Facts2
theorem bittt_node_rpmmpmmppmmmpmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmStage0Input bittt_node_rpmmpmmppmmmpmStage0Facts2 bittt_node_rpmmpmmppmmmpmStage0SignData3 = some bittt_node_rpmmpmmppmmmpmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmStage0SignData4 : List SignStep := (bittt_node_rpmmpmmppmmmpmStage0.signs.drop 24).take 8
def bittt_node_rpmmpmmppmmmpmStage0Facts4 : List SFact := bittt_node_rpmmpmmppmmmpmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmStage0Facts3
theorem bittt_node_rpmmpmmppmmmpmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmStage0Input bittt_node_rpmmpmmppmmmpmStage0Facts3 bittt_node_rpmmpmmppmmmpmStage0SignData4 = some bittt_node_rpmmpmmppmmmpmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmStage0SignData5 : List SignStep := (bittt_node_rpmmpmmppmmmpmStage0.signs.drop 32).take 5
def bittt_node_rpmmpmmppmmmpmStage0Facts5 : List SFact := bittt_node_rpmmpmmppmmmpmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmStage0Facts4
theorem bittt_node_rpmmpmmppmmmpmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmStage0Input bittt_node_rpmmpmmppmmmpmStage0Facts4 bittt_node_rpmmpmmppmmmpmStage0SignData5 = some bittt_node_rpmmpmmppmmmpmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmStage0Input bittt_node_rpmmpmmppmmmpmStage0Facts0 bittt_node_rpmmpmmppmmmpmStage0.signs = some bittt_node_rpmmpmmppmmmpmStage0Facts5 := by
  let chunks := bittt_node_rpmmpmmppmmmpmStage0SignData1 ++ (bittt_node_rpmmpmmppmmmpmStage0SignData2 ++ (bittt_node_rpmmpmmppmmmpmStage0SignData3 ++ (bittt_node_rpmmpmmppmmmpmStage0SignData4 ++ (bittt_node_rpmmpmmppmmmpmStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmmpmmppmmmpmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmppmmmpmStage0Input bittt_node_rpmmpmmppmmmpmStage0Facts0 steps = some bittt_node_rpmmpmmppmmmpmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmmpmmppmmmpmStage0Signs1_checked (replaySigns_compose bittt_node_rpmmpmmppmmmpmStage0Signs2_checked (replaySigns_compose bittt_node_rpmmpmmppmmmpmStage0Signs3_checked (replaySigns_compose bittt_node_rpmmpmmppmmmpmStage0Signs4_checked (bittt_node_rpmmpmmppmmmpmStage0Signs5_checked)))))

theorem bittt_node_rpmmpmmppmmmpmStage0Seeds0_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmStage0Input bittt_node_rpmmpmmppmmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmStage0Seeds1_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmStage0Input bittt_node_rpmmpmmppmmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmStage0Seeds2_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmStage0Input bittt_node_rpmmpmmppmmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmStage0Seeds3_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmStage0Input bittt_node_rpmmpmmppmmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmStage0Seeds4_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmStage0.area.seeds (32,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmStage0Input bittt_node_rpmmpmmppmmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmStage0Seeds_checked : bittt_node_rpmmpmmppmmmpmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmStage0Input bittt_node_rpmmpmmppmmmpmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmpmStage0Seeds0_checked, bittt_node_rpmmpmmppmmmpmStage0Seeds1_checked, bittt_node_rpmmpmmppmmmpmStage0Seeds2_checked, bittt_node_rpmmpmmppmmmpmStage0Seeds3_checked, bittt_node_rpmmpmmppmmmpmStage0Seeds4_checked]

def bittt_node_rpmmpmmppmmmpmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (120409) 250000))⟩,
    ⟨15, true, ((mkRat (118428671) 500000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (279) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨245, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨24, false, (1)⟩,
    ⟨25, false, ((mkRat (96423) 250000))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (101769149) 125000000))⟩,
    ⟨45, false, ((mkRat (38532959) 50000000))⟩,
    ⟨124, false, ((mkRat (66356153) 113375000))⟩,
    ⟨457, false, ((mkRat (9557524661) 12500000000))⟩,
    ⟨234, true, ((mkRat (319) 2500))⟩,
    ⟨345, true, ((mkRat (113539) 1000000))⟩,
    ⟨246, true, ((mkRat (94971) 1000000))⟩,
    ⟨346, true, ((mkRat (57417) 500000))⟩,
    ⟨245, true, ((mkRat (129833) 1000000))⟩,
    ⟨56, true, ((mkRat (135641) 1000000))⟩,
    ⟨135, true, ((mkRat (134109) 1000000))⟩,
    ⟨26, false, ((mkRat (812029) 1000000))⟩,
    ⟨45, true, ((mkRat (321641) 1000000))⟩,
    ⟨459, true, ((mkRat (14743) 125000))⟩,
    ⟨359, true, ((mkRat (29287) 250000))⟩,
    ⟨345, true, ((mkRat (39959) 200000))⟩,
    ⟨25, true, ((mkRat (47639) 500000))⟩,
    ⟨45, false, ((mkRat (174639) 250000))⟩,
    ⟨26, false, ((mkRat (157017) 200000))⟩,
    ⟨346, true, ((mkRat (138171) 1000000))⟩,
    ⟨369, true, ((mkRat (120977) 1000000))⟩,
    ⟨239, true, ((mkRat (12151) 125000))⟩,
    ⟨39, true, ((mkRat (75787) 250000))⟩,
    ⟨56, true, ((mkRat (8901) 62500))⟩,
    ⟨45, true, ((mkRat (10263) 31250))⟩,
    ⟨345, true, ((mkRat (106521) 500000))⟩,
    ⟨359, true, ((mkRat (124487) 1000000))⟩,
    ⟨25, true, ((mkRat (47957) 500000))⟩,
    ⟨45, false, ((mkRat (685309) 1000000))⟩,
    ⟨26, false, ((mkRat (78093) 100000))⟩,
    ⟨346, true, ((mkRat (142639) 1000000))⟩,
    ⟨369, true, ((mkRat (125791) 1000000))⟩,
    ⟨39, true, ((mkRat (310487) 1000000))⟩,
    ⟨56, true, ((mkRat (143493) 1000000))⟩,
    ⟨45, true, ((mkRat (329493) 1000000))⟩,
    ⟨345, true, ((mkRat (107027) 500000))⟩,
    ⟨359, true, ((mkRat (126117) 1000000))⟩,
    ⟨25, true, ((mkRat (19203) 200000))⟩,
    ⟨45, false, ((mkRat (684297) 1000000))⟩,
    ⟨26, false, ((mkRat (780607) 1000000))⟩,
    ⟨346, true, ((mkRat (35747) 250000))⟩,
    ⟨369, true, ((mkRat (63529) 500000))⟩,
    ⟨39, true, ((mkRat (312117) 1000000))⟩,
    ⟨56, true, ((mkRat (8979) 62500))⟩,
    ⟨45, true, ((mkRat (5151) 15625))⟩,
    ⟨345, true, ((mkRat (42827) 200000))⟩,
    ⟨359, true, ((mkRat (126483) 1000000))⟩,
    ⟨25, true, ((mkRat (96031) 1000000))⟩,
    ⟨45, false, ((mkRat (85527) 125000))⟩,
    ⟨26, false, ((mkRat (780581) 1000000))⟩,
    ⟨346, true, ((mkRat (17877) 125000))⟩,
    ⟨369, true, ((mkRat (127333) 1000000))⟩,
    ⟨39, true, ((mkRat (312483) 1000000))⟩,
    ⟨56, true, ((mkRat (143691) 1000000))⟩,
    ⟨45, true, ((mkRat (329691) 1000000))⟩,
    ⟨345, true, ((mkRat (214141) 1000000))⟩,
    ⟨359, true, ((mkRat (63281) 500000))⟩,
    ⟨25, true, ((mkRat (96033) 1000000))⟩,
    ⟨45, false, ((mkRat (68421) 100000))⟩,
    ⟨26, false, ((mkRat (780579) 1000000))⟩,
    ⟨346, true, ((mkRat (71509) 500000))⟩,
    ⟨369, true, ((mkRat (63697) 500000))⟩,
    ⟨39, true, ((mkRat (156281) 500000))⟩,
    ⟨56, true, ((mkRat (28739) 200000))⟩,
    ⟨45, true, ((mkRat (65939) 200000))⟩,
    ⟨345, true, ((mkRat (107071) 500000))⟩,
    ⟨359, true, ((mkRat (126579) 1000000))⟩,
    ⟨25, true, ((mkRat (48017) 500000))⟩,
    ⟨45, false, ((mkRat (684209) 1000000))⟩,
    ⟨26, false, ((mkRat (390289) 500000))⟩,
    ⟨369, true, ((mkRat (127407) 1000000))⟩,
    ⟨39, true, ((mkRat (312579) 1000000))⟩,
    ⟨56, true, ((mkRat (8981) 62500))⟩,
    ⟨359, true, ((mkRat (126583) 1000000))⟩,
    ⟨369, true, ((mkRat (12741) 100000))⟩,
    ⟨39, true, ((mkRat (312583) 1000000))⟩,
    ⟨359, true, ((mkRat (15823) 125000))⟩,
    ⟨369, true, ((mkRat (127411) 1000000))⟩,
    ⟨368, true, ((mkRat (313411) 1000000))⟩]
theorem bittt_node_rpmmpmmppmmmpmStage0Records_eq : bittt_node_rpmmpmmppmmmpmStage0Records = bittt_node_rpmmpmmppmmmpmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmmppmmmpmStage0Area0_checked :
    bittt_node_rpmmpmmppmmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmStage0Input bittt_node_rpmmpmmppmmmpmStage0Facts5 bittt_node_rpmmpmmppmmmpmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmStage0Area1_checked :
    bittt_node_rpmmpmmppmmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmStage0Input bittt_node_rpmmpmmppmmmpmStage0Facts5 bittt_node_rpmmpmmppmmmpmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmStage0Area2_checked :
    bittt_node_rpmmpmmppmmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmStage0Input bittt_node_rpmmpmmppmmmpmStage0Facts5 bittt_node_rpmmpmmppmmmpmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmStage0Area3_checked :
    bittt_node_rpmmpmmppmmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmStage0Input bittt_node_rpmmpmmppmmmpmStage0Facts5 bittt_node_rpmmpmmppmmmpmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmStage0Area4_checked :
    bittt_node_rpmmpmmppmmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmStage0Input bittt_node_rpmmpmmppmmmpmStage0Facts5 bittt_node_rpmmpmmppmmmpmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmStage0Area5_checked :
    bittt_node_rpmmpmmppmmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmStage0Input bittt_node_rpmmpmmppmmmpmStage0Facts5 bittt_node_rpmmpmmppmmmpmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmStage0Area6_checked :
    bittt_node_rpmmpmmppmmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmStage0Input bittt_node_rpmmpmmppmmmpmStage0Facts5 bittt_node_rpmmpmmppmmmpmStage0Records (72,3) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmStage0Area_checked :
    bittt_node_rpmmpmmppmmmpmStage0.area.check .bittt bittt_node_rpmmpmmppmmmpmStage0Input bittt_node_rpmmpmmppmmmpmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmmppmmmpmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 3)] bittt_node_rpmmpmmppmmmpmStage0Records_eq (by decide +kernel) bittt_node_rpmmpmmppmmmpmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmpmStage0Area0_checked, bittt_node_rpmmpmmppmmmpmStage0Area1_checked, bittt_node_rpmmpmmppmmmpmStage0Area2_checked, bittt_node_rpmmpmmppmmmpmStage0Area3_checked, bittt_node_rpmmpmmppmmmpmStage0Area4_checked, bittt_node_rpmmpmmppmmmpmStage0Area5_checked, bittt_node_rpmmpmmppmmmpmStage0Area6_checked]

theorem bittt_node_rpmmpmmppmmmpmStage0Factors0_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmStage0.coordinate.factors (0,2)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmpmStage0Input bittt_node_rpmmpmmppmmmpmStage0Facts5 bittt_node_rpmmpmmppmmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmStage0Factors_checked : bittt_node_rpmmpmmppmmmpmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmpmStage0Input bittt_node_rpmmpmmppmmmpmStage0Facts5 bittt_node_rpmmpmmppmmmpmStage0Records) = true := by
  apply list_all_of_slices [(0, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmpmStage0Factors0_checked]

def bittt_node_rpmmpmmppmmmpmStage0CutData1 : List Cut := (bittt_node_rpmmpmmppmmmpmStage0.coordinate.updates.drop 0).take 2
def bittt_node_rpmmpmmppmmmpmStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (96423) 250000)), ((mkRat (31947) 250000), (mkRat (123587) 200000)), ((mkRat (187033) 500000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (36503) 100000), (mkRat (441077) 500000)), ((mkRat (346531) 1000000), (mkRat (881877) 1000000))]
theorem bittt_node_rpmmpmmppmmmpmStage0Cut1_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmStage0Input bittt_node_rpmmpmmppmmmpmStage0CutData1 = some bittt_node_rpmmpmmppmmmpmStage0CutBox1 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmmppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmStage0Input bittt_node_rpmmpmmppmmmpmStage0.coordinate.updates = some bittt_node_rpmmpmmppmmmpmStage0.coordinate.final := by
  exact bittt_node_rpmmpmmppmmmpmStage0Cut1_checked

theorem bittt_node_rpmmpmmppmmmpmStage0Coordinate_checked :
    bittt_node_rpmmpmmppmmmpmStage0.coordinate.check .bittt bittt_node_rpmmpmmppmmmpmStage0Input bittt_node_rpmmpmmppmmmpmStage0Facts5 bittt_node_rpmmpmmppmmmpmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmmppmmmpmStage0Factors_checked bittt_node_rpmmpmmppmmmpmStage0Cuts_checked

theorem bittt_node_rpmmpmmppmmmpmStage0_checked : bittt_node_rpmmpmmppmmmpmStage0.check .bittt bittt_node_rpmmpmmppmmmpmStage0Input (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmmppmmmpmStage0Signs_checked bittt_node_rpmmpmmppmmmpmStage0Area_checked (bittt_node_rpmmpmmppmmmpmStage0Records_eq ▸ bittt_node_rpmmpmmppmmmpmStage0Coordinate_checked)

def bittt_node_rpmmpmmppmmmpmStage1Input : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (96423) 250000)), ((mkRat (31947) 250000), (mkRat (123587) 200000)), ((mkRat (187033) 500000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (36503) 100000), (mkRat (441077) 500000)), ((mkRat (346531) 1000000), (mkRat (881877) 1000000))]

def bittt_node_rpmmpmmppmmmpmStage1Facts0 : List SFact := (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))

def bittt_node_rpmmpmmppmmmpmStage1SignData1 : List SignStep := (bittt_node_rpmmpmmppmmmpmStage1.signs.drop 0).take 8
def bittt_node_rpmmpmmppmmmpmStage1Facts1 : List SFact := bittt_node_rpmmpmmppmmmpmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmStage1Facts0
theorem bittt_node_rpmmpmmppmmmpmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmStage1Input bittt_node_rpmmpmmppmmmpmStage1Facts0 bittt_node_rpmmpmmppmmmpmStage1SignData1 = some bittt_node_rpmmpmmppmmmpmStage1Facts1 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmStage1SignData2 : List SignStep := (bittt_node_rpmmpmmppmmmpmStage1.signs.drop 8).take 8
def bittt_node_rpmmpmmppmmmpmStage1Facts2 : List SFact := bittt_node_rpmmpmmppmmmpmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmStage1Facts1
theorem bittt_node_rpmmpmmppmmmpmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmStage1Input bittt_node_rpmmpmmppmmmpmStage1Facts1 bittt_node_rpmmpmmppmmmpmStage1SignData2 = some bittt_node_rpmmpmmppmmmpmStage1Facts2 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmStage1SignData3 : List SignStep := (bittt_node_rpmmpmmppmmmpmStage1.signs.drop 16).take 8
def bittt_node_rpmmpmmppmmmpmStage1Facts3 : List SFact := bittt_node_rpmmpmmppmmmpmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmStage1Facts2
theorem bittt_node_rpmmpmmppmmmpmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmStage1Input bittt_node_rpmmpmmppmmmpmStage1Facts2 bittt_node_rpmmpmmppmmmpmStage1SignData3 = some bittt_node_rpmmpmmppmmmpmStage1Facts3 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmStage1SignData4 : List SignStep := (bittt_node_rpmmpmmppmmmpmStage1.signs.drop 24).take 8
def bittt_node_rpmmpmmppmmmpmStage1Facts4 : List SFact := bittt_node_rpmmpmmppmmmpmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmStage1Facts3
theorem bittt_node_rpmmpmmppmmmpmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmStage1Input bittt_node_rpmmpmmppmmmpmStage1Facts3 bittt_node_rpmmpmmppmmmpmStage1SignData4 = some bittt_node_rpmmpmmppmmmpmStage1Facts4 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmStage1SignData5 : List SignStep := (bittt_node_rpmmpmmppmmmpmStage1.signs.drop 32).take 6
def bittt_node_rpmmpmmppmmmpmStage1Facts5 : List SFact := bittt_node_rpmmpmmppmmmpmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmStage1Facts4
theorem bittt_node_rpmmpmmppmmmpmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmStage1Input bittt_node_rpmmpmmppmmmpmStage1Facts4 bittt_node_rpmmpmmppmmmpmStage1SignData5 = some bittt_node_rpmmpmmppmmmpmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmStage1Input bittt_node_rpmmpmmppmmmpmStage1Facts0 bittt_node_rpmmpmmppmmmpmStage1.signs = some bittt_node_rpmmpmmppmmmpmStage1Facts5 := by
  let chunks := bittt_node_rpmmpmmppmmmpmStage1SignData1 ++ (bittt_node_rpmmpmmppmmmpmStage1SignData2 ++ (bittt_node_rpmmpmmppmmmpmStage1SignData3 ++ (bittt_node_rpmmpmmppmmmpmStage1SignData4 ++ (bittt_node_rpmmpmmppmmmpmStage1SignData5))))
  have hSteps : chunks = bittt_node_rpmmpmmppmmmpmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmppmmmpmStage1Input bittt_node_rpmmpmmppmmmpmStage1Facts0 steps = some bittt_node_rpmmpmmppmmmpmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rpmmpmmppmmmpmStage1Signs1_checked (replaySigns_compose bittt_node_rpmmpmmppmmmpmStage1Signs2_checked (replaySigns_compose bittt_node_rpmmpmmppmmmpmStage1Signs3_checked (replaySigns_compose bittt_node_rpmmpmmppmmmpmStage1Signs4_checked (bittt_node_rpmmpmmppmmmpmStage1Signs5_checked)))))

theorem bittt_node_rpmmpmmppmmmpmStage1Area_checked : bittt_node_rpmmpmmppmmmpmStage1.area.check .bittt bittt_node_rpmmpmmppmmmpmStage1Input bittt_node_rpmmpmmppmmmpmStage1Facts5 = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmStage1Factors_checked : bittt_node_rpmmpmmppmmmpmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmpmStage1Input bittt_node_rpmmpmmppmmmpmStage1Facts5 bittt_node_rpmmpmmppmmmpmStage1.area.records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmmppmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmStage1Input bittt_node_rpmmpmmppmmmpmStage1.coordinate.updates = some bittt_node_rpmmpmmppmmmpmStage1.coordinate.final := by
  rfl

theorem bittt_node_rpmmpmmppmmmpmStage1Coordinate_checked :
    bittt_node_rpmmpmmppmmmpmStage1.coordinate.check .bittt bittt_node_rpmmpmmppmmmpmStage1Input bittt_node_rpmmpmmppmmmpmStage1Facts5 bittt_node_rpmmpmmppmmmpmStage1.area.records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmmppmmmpmStage1Factors_checked bittt_node_rpmmpmmppmmmpmStage1Cuts_checked

theorem bittt_node_rpmmpmmppmmmpmStage1_checked : bittt_node_rpmmpmmppmmmpmStage1.check .bittt bittt_node_rpmmpmmppmmmpmStage1Input (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmmppmmmpmStage1Signs_checked bittt_node_rpmmpmmppmmmpmStage1Area_checked (bittt_node_rpmmpmmppmmmpmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
