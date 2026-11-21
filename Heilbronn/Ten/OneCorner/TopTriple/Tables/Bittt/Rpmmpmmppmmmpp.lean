module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmmpmmppmmmpp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmmpmmppmmmppStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-5212573133) 45350000000)),
    .box (0, 3, 9) true ((mkRat (119985381) 14171875000)),
    .box (0, 4, 9) false ((mkRat (-2300158127) 226750000000)),
    .box (1, 5, 7) true ((mkRat (4916189333) 250000000000)),
    .box (1, 5, 8) true ((mkRat (8024102483) 125000000000)),
    .box (2, 5, 7) false ((mkRat (457575801) 6250000000)),
    .box (3, 4, 5) true ((mkRat (8497683) 125000000)),
    .box (3, 5, 8) false ((mkRat (251232231) 3906250000)),
    .box (4, 5, 7) true ((mkRat (5819962560031) 226750000000000)),
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), true)⟩ 3 7 true,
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
    .plucker ⟨5, 0, 4, 6, 9⟩ ((5, 6, 9), false),
    .plucker ⟨8, 0, 2, 5, 9⟩ ((5, 8, 9), true)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (120409) 250000))),
    (.floor (0, 1, 3) false, ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 8) true, ((mkRat (209360021) 500000000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 5) true .box, ((mkRat (96423) 250000))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (101769149) 125000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (38532959) 50000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (66356153) 113375000))),
    (.cap (1, 3, 4) true .box, ((mkRat (124226149) 226750000))),
    (.cap (2, 4, 8) false .box, ((mkRat (394577) 500000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000)))], #[⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [24, 7, 28, 3, 41], ⟨areaIndex (2, 3, 4), true, ((mkRat (319) 2500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 5⟩), [49, 10, 25, 7, 38], ⟨areaIndex (3, 4, 5), true, ((mkRat (113539) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [49, 14, 29, 4, 40], ⟨areaIndex (2, 4, 9), true, ((mkRat (12627) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [25, 11, 31, 4, 42], ⟨areaIndex (2, 4, 6), true, ((mkRat (94971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [50, 11, 31, 7, 42], ⟨areaIndex (3, 4, 6), true, ((mkRat (57417) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [33, 14, 34, 13, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (9399) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 7⟩), [27, 13, 33, 6, 47], ⟨areaIndex (0, 7, 8), true, ((mkRat (131131) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [17, 8, 20, 3, 18, 7, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (129833) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [10, 19, 31, 0, 11, 18, 45], ⟨areaIndex (0, 5, 6), true, ((mkRat (135641) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [28, 5, 12, 23, 9, 56, 40], ⟨areaIndex (2, 5, 7), true, ((mkRat (127817) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [55, 29, 35, 7, 16, 28, 48], ⟨areaIndex (0, 7, 9), true, ((mkRat (81089) 500000))⟩⟩,
    ⟨.relation (.six 3 7 0 4 8 9), [54, 9, 16, 28, 14, 30, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (94567) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [3, 34, 49, 59, 4, 60, 40], ⟨areaIndex (2, 7, 9), true, ((mkRat (479) 5000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [52, 38, 11], ⟨areaIndex (0, 2, 6), false, ((mkRat (812029) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [58, 5, 15], ⟨areaIndex (0, 2, 7), true, ((mkRat (313817) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [31, 11, 57], ⟨areaIndex (0, 4, 5), true, ((mkRat (321641) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [51, 61, 34], ⟨areaIndex (2, 4, 7), true, ((mkRat (36227) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [29, 60, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (280567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [38, 56, 64, 5, 9, 24, 66], ⟨areaIndex (3, 5, 7), true, ((mkRat (2103) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [62, 26, 57, 5, 7, 49, 53], ⟨areaIndex (3, 4, 5), true, ((mkRat (39959) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [40, 68, 64, 8, 3, 4], ⟨areaIndex (0, 2, 5), true, ((mkRat (47639) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [40, 68, 64, 8, 40], ⟨areaIndex (0, 4, 5), false, ((mkRat (174639) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [70, 31, 57, 11, 38, 39], ⟨areaIndex (0, 2, 6), false, ((mkRat (157017) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [70, 31, 57, 11, 4, 56], ⟨areaIndex (2, 4, 6), true, ((mkRat (54839) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [70, 31, 57, 11, 7, 68], ⟨areaIndex (3, 4, 6), true, ((mkRat (138171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 7, false⟩, [44, 54, 16, 14, 63, 65, 27], ⟨areaIndex (2, 7, 9), true, ((mkRat (140283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [44, 54, 16, 14, 9, 66, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (1691) 12500))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [67, 8, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (20037) 62500))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [72, 19, 21], ⟨areaIndex (1, 2, 4), true, ((mkRat (147839) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 75, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (1004) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [24, 7, 78, 3, 41], ⟨areaIndex (2, 3, 4), true, ((mkRat (13243) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [79, 14, 29, 4, 40], ⟨areaIndex (2, 4, 9), true, ((mkRat (819) 8000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [77, 8, 20, 3, 18, 7, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (16423) 125000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [64, 19, 31, 0, 11, 18, 45], ⟨areaIndex (0, 5, 6), true, ((mkRat (8901) 62500))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [78, 69, 12, 23, 76, 81, 40], ⟨areaIndex (2, 5, 7), true, ((mkRat (138471) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [83, 69, 15], ⟨areaIndex (0, 2, 7), true, ((mkRat (326749) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [31, 11, 82], ⟨areaIndex (0, 4, 5), true, ((mkRat (10263) 31250))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [80, 74, 34], ⟨areaIndex (2, 4, 7), true, ((mkRat (167829) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [38, 81, 85, 69, 76, 24, 78], ⟨areaIndex (3, 5, 7), true, ((mkRat (36163) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [71, 26, 82, 69, 7, 79, 73], ⟨areaIndex (3, 4, 5), true, ((mkRat (108357) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [40, 88, 85, 8, 3, 4], ⟨areaIndex (0, 2, 5), true, ((mkRat (47957) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [40, 88, 85, 8, 40], ⟨areaIndex (0, 4, 5), false, ((mkRat (681637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [90, 31, 82, 11, 38, 39], ⟨areaIndex (0, 2, 6), false, ((mkRat (3119) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [90, 31, 82, 11, 4, 81], ⟨areaIndex (2, 4, 6), true, ((mkRat (28153) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [90, 31, 82, 11, 7, 88], ⟨areaIndex (3, 4, 6), true, ((mkRat (143909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 7, false⟩, [44, 54, 16, 14, 84, 86, 27], ⟨areaIndex (2, 7, 9), true, ((mkRat (36729) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [44, 54, 16, 14, 76, 78, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (144597) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [87, 8, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (82663) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [92, 19, 21], ⟨areaIndex (1, 2, 4), true, ((mkRat (74653) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 95, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (330597) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [24, 7, 98, 3, 41], ⟨areaIndex (2, 3, 4), true, ((mkRat (66747) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [99, 14, 29, 4, 40], ⟨areaIndex (2, 4, 9), true, ((mkRat (51337) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [97, 8, 20, 3, 18, 7, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (131657) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [85, 19, 31, 0, 11, 18, 45], ⟨areaIndex (0, 5, 6), true, ((mkRat (143493) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [98, 89, 12, 23, 96, 101, 40], ⟨areaIndex (2, 5, 7), true, ((mkRat (141003) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [103, 89, 15], ⟨areaIndex (0, 2, 7), true, ((mkRat (329917) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [31, 11, 102], ⟨areaIndex (0, 4, 5), true, ((mkRat (329493) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [100, 94, 34], ⟨areaIndex (2, 4, 7), true, ((mkRat (34259) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [38, 101, 105, 89, 96, 24, 98], ⟨areaIndex (3, 5, 7), true, ((mkRat (147077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [91, 26, 102, 89, 7, 99, 93], ⟨areaIndex (3, 4, 5), true, ((mkRat (218807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [40, 108, 105, 8, 3, 4], ⟨areaIndex (0, 2, 5), true, ((mkRat (19203) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [40, 108, 105, 8, 40], ⟨areaIndex (0, 4, 5), false, ((mkRat (84943) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [110, 31, 102, 11, 38, 39], ⟨areaIndex (0, 2, 6), false, ((mkRat (12173) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [110, 31, 102, 11, 4, 101], ⟨areaIndex (2, 4, 6), true, ((mkRat (28249) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [110, 31, 102, 11, 7, 108], ⟨areaIndex (3, 4, 6), true, ((mkRat (72319) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 7, false⟩, [44, 54, 16, 14, 104, 106, 27], ⟨areaIndex (2, 7, 9), true, ((mkRat (148057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [44, 54, 16, 14, 96, 98, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (14679) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [107, 8, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (333077) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [112, 19, 21], ⟨areaIndex (1, 2, 4), true, ((mkRat (74749) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 115, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (33279) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [24, 7, 118, 3, 41], ⟨areaIndex (2, 3, 4), true, ((mkRat (8359) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [119, 14, 29, 4, 40], ⟨areaIndex (2, 4, 9), true, ((mkRat (20549) 200000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [117, 8, 20, 3, 18, 7, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (32923) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [105, 19, 31, 0, 11, 18, 45], ⟨areaIndex (0, 5, 6), true, ((mkRat (8979) 62500))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [118, 109, 12, 23, 116, 121, 40], ⟨areaIndex (2, 5, 7), true, ((mkRat (70791) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [123, 109, 15], ⟨areaIndex (0, 2, 7), true, ((mkRat (330597) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [31, 11, 122], ⟨areaIndex (0, 4, 5), true, ((mkRat (5151) 15625))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [120, 114, 34], ⟨areaIndex (2, 4, 7), true, ((mkRat (171901) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [38, 121, 125, 109, 116, 24, 118], ⟨areaIndex (3, 5, 7), true, ((mkRat (147639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [111, 26, 122, 109, 7, 119, 113], ⟨areaIndex (3, 4, 5), true, ((mkRat (109581) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [40, 128, 125, 8, 3, 4], ⟨areaIndex (0, 2, 5), true, ((mkRat (96031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [40, 128, 125, 8, 40], ⟨areaIndex (0, 4, 5), false, ((mkRat (679189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [130, 31, 122, 11, 38, 39], ⟨areaIndex (0, 2, 6), false, ((mkRat (778957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [130, 31, 122, 11, 4, 121], ⟨areaIndex (2, 4, 6), true, ((mkRat (5653) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [130, 31, 122, 11, 7, 128], ⟨areaIndex (3, 4, 6), true, ((mkRat (72381) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 7, false⟩, [44, 54, 16, 14, 124, 126, 27], ⟨areaIndex (2, 7, 9), true, ((mkRat (148271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [44, 54, 16, 14, 116, 118, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (147313) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [127, 8, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (333639) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [132, 19, 21], ⟨areaIndex (1, 2, 4), true, ((mkRat (14953) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 135, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (333313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [24, 7, 138, 3, 41], ⟨areaIndex (2, 3, 4), true, ((mkRat (33451) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [139, 14, 29, 4, 40], ⟨areaIndex (2, 4, 9), true, ((mkRat (51381) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [137, 8, 20, 3, 18, 7, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (65849) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [125, 19, 31, 0, 11, 18, 45], ⟨areaIndex (0, 5, 6), true, ((mkRat (143691) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [138, 129, 12, 23, 136, 141, 40], ⟨areaIndex (2, 5, 7), true, ((mkRat (28343) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [143, 129, 15], ⟨areaIndex (0, 2, 7), true, ((mkRat (165373) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [31, 11, 142], ⟨areaIndex (0, 4, 5), true, ((mkRat (329691) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [140, 134, 34], ⟨areaIndex (2, 4, 7), true, ((mkRat (344033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [38, 141, 145, 129, 136, 24, 138], ⟨areaIndex (3, 5, 7), true, ((mkRat (147769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [131, 26, 142, 129, 7, 139, 133], ⟨areaIndex (3, 4, 5), true, ((mkRat (54809) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [40, 148, 145, 8, 3, 4], ⟨areaIndex (0, 2, 5), true, ((mkRat (96033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [40, 148, 145, 8, 40], ⟨areaIndex (0, 4, 5), false, ((mkRat (135823) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [150, 31, 142, 11, 38, 39], ⟨areaIndex (0, 2, 6), false, ((mkRat (194733) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [150, 31, 142, 11, 4, 141], ⟨areaIndex (2, 4, 6), true, ((mkRat (113073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [150, 31, 142, 11, 7, 148], ⟨areaIndex (3, 4, 6), true, ((mkRat (36197) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 7, false⟩, [44, 54, 16, 14, 144, 146, 27], ⟨areaIndex (2, 7, 9), true, ((mkRat (74157) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [44, 54, 16, 14, 136, 138, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (36859) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [40, 153, 11], ⟨areaIndex (0, 3, 6), false, ((mkRat (753563) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [147, 8, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (333769) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [152, 19, 21], ⟨areaIndex (1, 2, 4), true, ((mkRat (299073) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 155, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (83359) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [24, 7, 159, 3, 41], ⟨areaIndex (2, 3, 4), true, ((mkRat (66909) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [160, 14, 29, 4, 40], ⟨areaIndex (2, 4, 9), true, ((mkRat (51383) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [158, 8, 20, 3, 18, 7, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (1317) 10000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [145, 19, 31, 0, 11, 18, 45], ⟨areaIndex (0, 5, 6), true, ((mkRat (28739) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [159, 149, 12, 23, 157, 162, 40], ⟨areaIndex (2, 5, 7), true, ((mkRat (70873) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [3, 31, 160, 163, 7, 26, 38], ⟨areaIndex (3, 5, 6), true, ((mkRat (105817) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [164, 149, 15], ⟨areaIndex (0, 2, 7), true, ((mkRat (330779) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [31, 11, 163], ⟨areaIndex (0, 4, 5), true, ((mkRat (65939) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [161, 154, 34], ⟨areaIndex (2, 4, 7), true, ((mkRat (4301) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [38, 162, 167, 149, 157, 24, 159], ⟨areaIndex (3, 5, 7), true, ((mkRat (147799) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [151, 26, 163, 149, 7, 160, 153], ⟨areaIndex (3, 4, 5), true, ((mkRat (54813) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [40, 170, 167, 8, 3, 4], ⟨areaIndex (0, 2, 5), true, ((mkRat (48017) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [40, 170, 167, 8, 40], ⟨areaIndex (0, 4, 5), false, ((mkRat (679099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 9, true⟩, [156, 165, 163, 8, 14, 29, 32], ⟨areaIndex (4, 5, 9), true, ((mkRat (59559) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [172, 31, 163, 11, 38, 39], ⟨areaIndex (0, 2, 6), false, ((mkRat (778927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [172, 31, 163, 11, 7, 170], ⟨areaIndex (3, 4, 6), true, ((mkRat (72397) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 7, false⟩, [44, 54, 16, 14, 166, 168, 27], ⟨areaIndex (2, 7, 9), true, ((mkRat (148323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [44, 54, 16, 14, 157, 159, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (18433) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [169, 8, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (333799) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [161, 176, 34], ⟨areaIndex (2, 4, 7), true, ((mkRat (344089) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 177, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (41683) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [24, 7, 180, 3, 41], ⟨areaIndex (2, 3, 4), true, ((mkRat (133821) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [167, 19, 31, 0, 11, 18, 45], ⟨areaIndex (0, 5, 6), true, ((mkRat (8981) 62500))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [180, 171, 12, 23, 178, 162, 40], ⟨areaIndex (2, 5, 7), true, ((mkRat (141753) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 35, 180, 16, 178, 54, 43], ⟨areaIndex (3, 8, 9), true, ((mkRat (29151) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [183, 171, 15], ⟨areaIndex (0, 2, 7), true, ((mkRat (330787) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [31, 11, 182], ⟨areaIndex (0, 4, 5), true, ((mkRat (10303) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [38, 162, 186, 171, 178, 24, 180], ⟨areaIndex (3, 5, 7), true, ((mkRat (29561) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [174, 26, 182, 171, 7, 181, 175], ⟨areaIndex (3, 4, 5), true, ((mkRat (27407) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [40, 188, 186, 8, 40], ⟨areaIndex (0, 4, 5), false, ((mkRat (135819) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [40, 188, 186, 8, 37, 46], ⟨areaIndex (1, 4, 5), false, ((mkRat (92859) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 8, 9, false⟩, [41, 187, 15, 8, 16, 184, 35], ⟨areaIndex (5, 8, 9), true, ((mkRat (49513) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [189, 31, 182, 11, 38, 39], ⟨areaIndex (0, 2, 6), false, ((mkRat (389463) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [189, 31, 182, 11, 4, 162], ⟨areaIndex (2, 4, 6), true, ((mkRat (113077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [189, 31, 182, 11, 7, 188], ⟨areaIndex (3, 4, 6), true, ((mkRat (28959) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 7, false⟩, [44, 54, 16, 14, 185, 179, 27], ⟨areaIndex (2, 7, 9), true, ((mkRat (5933) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [44, 54, 16, 14, 178, 180, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (147471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [190, 31, 22, 21, 1, 7, 8], ⟨areaIndex (0, 3, 6), true, ((mkRat (18131) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [187, 8, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (66761) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [193, 19, 21], ⟨areaIndex (1, 2, 4), true, ((mkRat (299077) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [161, 195, 34], ⟨areaIndex (2, 4, 7), true, ((mkRat (344091) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 196, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (333471) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [54, 173, 191], ⟨areaIndex (4, 5, 8), true, ((mkRat (156067) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [24, 7, 201, 3, 41], ⟨areaIndex (2, 3, 4), true, ((mkRat (66911) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [4, 35, 200, 16, 185, 54, 43], ⟨areaIndex (2, 8, 9), true, ((mkRat (33143) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [38, 162, 186, 171, 198, 24, 201], ⟨areaIndex (3, 5, 7), true, ((mkRat (147807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [192, 26, 182, 171, 7, 203, 194], ⟨areaIndex (3, 4, 5), true, ((mkRat (219257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [40, 206, 186, 8, 40], ⟨areaIndex (0, 4, 5), false, ((mkRat (339547) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 4, 8, true⟩, [207, 31, 182, 11, 13, 202], ⟨areaIndex (4, 6, 8), true, ((mkRat (137787) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [44, 54, 16, 14, 198, 201, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (147473) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [205, 8, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (333807) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 209, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (333473) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 35, 211, 16, 210, 54, 43], ⟨areaIndex (3, 8, 9), true, ((mkRat (145757) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 210 (0, 3, 7) true, [((mkRat (-333807) 1000000), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 12 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 13 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 27 (2, 7, 8) true, [((mkRat (-93) 1000), []), (1, [1, 9]), (-1, [1, 11]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 30 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 20 (1, 4, 5) false, [((mkRat (-279) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 208 (4, 6, 8) true, [((mkRat (-137787) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 209 (3, 7, 9) true, [((mkRat (-147473) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 54 (4, 8, 9) false, [((mkRat (-9399) 100000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 29 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 34 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 212 (3, 8, 9) true, [((mkRat (-145757) 1000000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 197 (0, 3, 6) true, [((mkRat (-18131) 50000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 193 (2, 4, 6) true, [((mkRat (-113077) 1000000), []), (1, [1]), (-1, [1, 7]), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (1, 5, 9, 4) [6] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 13]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.top .extremeSum, [((mkRat (-17029) 10000), []), (1, [8]), (1, [11])]⟩,
    ⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 24 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 199 (1, 2, 4) true, [((mkRat (-299077) 1000000), []), (-1, [0, 1]), (1, [0, 3]), (1, [1])]⟩,
    ⟨.endpoint 33 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 18 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 31 (4, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [3, 7]), (1, [4]), (-1, [4, 7]), (1, [5, 6]), (-1, [6])]⟩,
    ⟨.endpoint 8 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 11 (0, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 16 (0, 8, 9) true, [((mkRat (-93) 1000), []), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 204 (2, 8, 9) true, [((mkRat (-33143) 250000), []), (1, [1, 11]), (-1, [1, 13]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [6, 9] false), [((mkRat (-93) 125), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 9]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.relation (.quad (1, 5, 8, 4) [6, 9] false), [((mkRat (-93) 125), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 11]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    ⟨.top .deficits, [((mkRat (-2029) 250), []), (2, [2]), (3, [2, 3]), (-5, [2, 8]), (2, [3]), (-5, [3, 11]), (5, [8]), (5, [11])]⟩],
    [⟨0, 9, true, ((mkRat (401813) 1000000))⟩,
    ⟨1, 8, true, ((mkRat (91421) 125000))⟩,
    ⟨2, 3, false, ((mkRat (311853) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (75011) 100000))⟩,
    ⟨3, 8, true, ((mkRat (788771) 1000000))⟩,
    ⟨4, 8, true, ((mkRat (795817) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (465163) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (197429) 200000))⟩,
    ⟨6, 7, false, ((mkRat (443209) 500000))⟩,
    ⟨7, 12, false, ((mkRat (813127) 1000000))⟩,
    ⟨8, 13, false, ((mkRat (440449) 500000))⟩,
    ⟨9, 13, true, ((mkRat (47801) 125000))⟩,
    ⟨10, 13, false, ((mkRat (431061) 500000))⟩,
    ⟨11, 12, false, ((mkRat (25053) 31250))⟩,
    ⟨12, 7, true, ((mkRat (46813) 125000))⟩,
    ⟨13, 6, false, ((mkRat (62921) 100000))⟩,
    ⟨14, 1, false, ((mkRat (197429) 200000))⟩,
    ⟨15, 12, true, ((mkRat (76119) 200000))⟩,
    ⟨16, 8, true, ((mkRat (216989) 250000))⟩,
    ⟨17, 11, true, ((mkRat (7029) 10000))⟩,
    ⟨18, 2, true, ((mkRat (94211) 1000000))⟩,
    ⟨2, 3, false, ((mkRat (267683) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (759369) 1000000))⟩,
    ⟨19, 3, true, ((mkRat (94211) 1000000))⟩,
    ⟨20, 1, false, ((mkRat (229227) 250000))⟩,
    ⟨21, 0, false, ((mkRat (237911) 250000))⟩,
    ⟨4, 9, true, ((mkRat (240347) 500000))⟩,
    ⟨4, 10, false, ((mkRat (881973) 1000000))⟩,
    ⟨22, 9, false, ((mkRat (176389) 200000))⟩,
    ⟨23, 4, false, ((mkRat (174749) 250000))⟩,
    ⟨5, 0, false, ((mkRat (179269) 200000))⟩,
    ⟨5, 3, true, ((mkRat (114371) 1000000))⟩,
    ⟨5, 4, true, ((mkRat (206893) 500000))⟩,
    ⟨6, 7, false, ((mkRat (421679) 500000))⟩,
    ⟨9, 13, true, ((mkRat (402039) 1000000))⟩,
    ⟨10, 13, false, ((mkRat (859503) 1000000))⟩,
    ⟨11, 12, false, ((mkRat (199743) 250000))⟩,
    ⟨24, 6, false, ((mkRat (279127) 500000))⟩,
    ⟨25, 5, true, ((mkRat (131983) 1000000))⟩,
    ⟨26, 6, true, ((mkRat (16979) 125000))⟩,
    ⟨27, 13, true, ((mkRat (81753) 200000))⟩,
    ⟨12, 7, true, ((mkRat (46927) 125000))⟩,
    ⟨28, 12, false, ((mkRat (96257) 125000))⟩,
    ⟨14, 1, false, ((mkRat (179269) 200000))⟩,
    ⟨29, 2, false, ((mkRat (194001) 500000))⟩,
    ⟨30, 5, false, ((mkRat (182939) 500000))⟩,
    ⟨31, 5, false, ((mkRat (359273) 1000000))⟩,
    ⟨15, 12, true, ((mkRat (405801) 1000000))⟩,
    ⟨16, 8, true, ((mkRat (877429) 1000000))⟩,
    ⟨16, 10, false, ((mkRat (44097) 50000))⟩,
    ⟨32, 9, false, ((mkRat (878839) 1000000))⟩,
    ⟨33, 11, true, ((mkRat (14171) 20000))⟩,
    ⟨18, 2, true, ((mkRat (51877) 500000))⟩,
    ⟨2, 3, false, ((mkRat (132623) 500000))⟩,
    ⟨2, 10, true, ((mkRat (775037) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (103431) 200000))⟩,
    ⟨4, 10, false, ((mkRat (440007) 500000))⟩,
    ⟨22, 9, false, ((mkRat (439267) 500000))⟩,
    ⟨23, 4, false, ((mkRat (10322) 15625))⟩,
    ⟨5, 0, false, ((mkRat (438333) 500000))⟩,
    ⟨5, 3, true, ((mkRat (68373) 500000))⟩,
    ⟨5, 4, true, ((mkRat (212299) 500000))⟩,
    ⟨6, 7, false, ((mkRat (33489) 40000))⟩,
    ⟨9, 13, true, ((mkRat (450217) 1000000))⟩,
    ⟨10, 13, false, ((mkRat (854411) 1000000))⟩,
    ⟨24, 6, false, ((mkRat (1011) 2000))⟩,
    ⟨25, 5, true, ((mkRat (137053) 1000000))⟩,
    ⟨26, 6, true, ((mkRat (9021) 62500))⟩,
    ⟨12, 7, true, ((mkRat (75519) 200000))⟩,
    ⟨28, 12, false, ((mkRat (756421) 1000000))⟩,
    ⟨14, 1, false, ((mkRat (438333) 500000))⟩,
    ⟨29, 2, false, ((mkRat (372139) 1000000))⟩,
    ⟨30, 5, false, ((mkRat (352671) 1000000))⟩,
    ⟨31, 5, false, ((mkRat (168359) 500000))⟩,
    ⟨15, 12, true, ((mkRat (42293) 100000))⟩,
    ⟨16, 8, true, ((mkRat (895071) 1000000))⟩,
    ⟨16, 10, false, ((mkRat (439983) 500000))⟩,
    ⟨32, 9, false, ((mkRat (874869) 1000000))⟩,
    ⟨33, 11, true, ((mkRat (90101) 125000))⟩],
    [((mkRat (347) 500), (mkRat (438333) 500000)), ((mkRat (347) 500), (mkRat (438333) 500000)), ((mkRat (51877) 500000), (mkRat (372139) 1000000)), ((mkRat (68373) 500000), (mkRat (132623) 500000)), ((mkRat (212299) 500000), (mkRat (10322) 15625)), ((mkRat (137053) 1000000), (mkRat (168359) 500000)), ((mkRat (9021) 62500), (mkRat (1011) 2000)), ((mkRat (75519) 200000), (mkRat (33489) 40000)), ((mkRat (895071) 1000000), 1), ((mkRat (103431) 200000), (mkRat (874869) 1000000)), ((mkRat (775037) 1000000), (mkRat (439983) 500000)), ((mkRat (90101) 125000), 1), ((mkRat (42293) 100000), (mkRat (756421) 1000000)), ((mkRat (450217) 1000000), (mkRat (854411) 1000000))]⟩⟩

def bittt_node_rpmmpmmppmmmppStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-378957471) 2000000000)),
    .box (0, 3, 9) true ((mkRat (-168723245481) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-98150449947) 500000000000)),
    .box (0, 5, 8) true ((mkRat (-2438310899) 250000000000)),
    .box (1, 2, 9) true ((mkRat (1542493827) 500000000000)),
    .box (1, 3, 5) false ((mkRat (254993981) 7812500000)),
    .box (1, 5, 7) true ((mkRat (-101483767631) 500000000000)),
    .box (1, 5, 8) true ((mkRat (-144144696309) 500000000000)),
    .box (1, 5, 9) true ((mkRat (6669426669) 125000000000)),
    .box (2, 5, 7) false ((mkRat (-44826223523) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-35175584697) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (19060125549) 250000000000)),
    .box (2, 6, 7) false ((mkRat (-34681424349) 200000000000)),
    .box (2, 6, 8) false ((mkRat (-33294294803) 200000000000)),
    .box (2, 7, 9) true ((mkRat (-17957692279) 500000000000)),
    .box (2, 8, 9) true ((mkRat (25936764971) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-12883952197) 125000000000)),
    .box (3, 5, 8) false ((mkRat (-61293596781) 500000000000)),
    .box (3, 5, 9) false ((mkRat (2106220623) 125000000000)),
    .box (3, 6, 8) false ((mkRat (-33894839341) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-5671325519) 25000000000)),
    .box (4, 6, 7) true ((mkRat (10922934651) 200000000000)),
    .box (5, 6, 7) false ((mkRat (24305967381) 1000000000000)),
    .box (5, 6, 8) false ((mkRat (39335945361) 1000000000000)),
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 9), [], 4, ((4, 5, 9), true)⟩ 8 4 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 2, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨5, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .capacity ⟨(1, 4, 8), [], 6, ((1, 6, 8), true)⟩ false ((mkRat (16600231827) 62500000000)),
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (16600231827) 62500000000)),
    .plucker ⟨2, 0, 4, 6, 9⟩ ((2, 6, 9), false)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (347) 500))),
    (.floor (0, 1, 5) false, ((mkRat (73667753) 250000000))),
    (.cost (0, 1, 8) false [6, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 9) false, ((mkRat (14675671) 50000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 2, 5) true, ((mkRat (47557391) 500000000))),
    (.floor (0, 3, 4) true, ((mkRat (450645809403) 500000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (196669166363) 500000000000))),
    (.floor (0, 4, 5) false, ((mkRat (83821224343) 250000000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (44137850041) 250000000000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (1, 3, 4) true, ((mkRat (96163024571) 500000000000))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 5, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (4669281767) 25000000000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (4, 5, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (192135818889) 250000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (438333) 500000))),
    (.cap (0, 1, 4) false .box, ((mkRat (58133037459) 250000000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (192859068339) 250000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (438333) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (246453013879) 250000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (459793405551) 500000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (320933275231) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (92928112237) 100000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (48837399327) 62500000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (11308513) 25000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (4397794989) 5000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (206349102909) 250000000000))),
    (.cap (1, 4, 5) false .box, ((mkRat (174937005981) 500000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (16600231827) 62500000000))),
    (.cap (1, 5, 7) true .box, ((mkRat (369424998697) 500000000000))),
    (.cap (1, 5, 8) true .box, ((mkRat (73230972023) 100000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (16652698803) 25000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [19, 6, 1], ⟨areaIndex (0, 1, 2), true, ((mkRat (96557) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [46, 29, 16], ⟨areaIndex (0, 1, 9), false, ((mkRat (585437) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [4, 11, 5, 8, 48], ⟨areaIndex (0, 2, 5), true, ((mkRat (97101) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 8⟩), [38, 12, 37, 13, 50], ⟨areaIndex (4, 6, 8), true, ((mkRat (140977) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [39, 14, 40, 13, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (779) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 7, 8⟩), [27, 15, 1, 41, 58], ⟨areaIndex (0, 5, 8), true, ((mkRat (24889) 200000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [18, 8, 23, 4, 19, 7, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (154807) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 8), [19, 10, 27, 4, 21, 8, 44], ⟨areaIndex (2, 5, 8), true, ((mkRat (188971) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 8), [8, 21, 66, 17, 10, 19, 43], ⟨areaIndex (3, 5, 8), true, ((mkRat (40041) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [11, 20, 37, 61, 12, 19, 53], ⟨areaIndex (0, 5, 6), true, ((mkRat (187313) 1000000))⟩⟩,
    ⟨.relation (.six 3 7 0 2 4 5), [67, 9, 11, 31, 63, 34, 47], ⟨areaIndex (3, 5, 7), true, ((mkRat (57869) 500000))⟩⟩,
    ⟨.relation (.six 3 7 0 4 8 9), [65, 9, 16, 34, 14, 36, 52], ⟨areaIndex (3, 7, 9), true, ((mkRat (101179) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 1 2 5 8), [19, 64, 68, 24, 21, 37, 59], ⟨areaIndex (2, 4, 6), true, ((mkRat (32509) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 42, 34, 16, 9, 65, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (29471) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [27, 46, 1], ⟨areaIndex (0, 5, 8), true, ((mkRat (108617) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [71, 8, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (150869) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [69, 8, 75], ⟨areaIndex (0, 3, 8), true, ((mkRat (235199) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [37, 12, 70], ⟨areaIndex (0, 4, 5), true, ((mkRat (373313) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [73, 20, 24], ⟨areaIndex (1, 2, 4), true, ((mkRat (79009) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 5, 8)), [25, 56, 27], ⟨areaIndex (4, 5, 8), true, ((mkRat (3497) 8000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 72, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (287179) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 74, 65], ⟨areaIndex (3, 4, 8), true, ((mkRat (33773) 100000))⟩⟩,
    ⟨.support (.relation (.supportQuad (8, 0, 1, 4) [6, 9] false 2)) ⟨areaIndex (0, 4, 8), areaIndex (0, 1, 8), areaIndex (1, 4, 8), (mkRat (897) 1000)⟩, [13, 46], ⟨areaIndex (1, 4, 8), true, ((mkRat (97147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [43, 19, 63, 1, 7, 22, 30], ⟨areaIndex (3, 4, 5), true, ((mkRat (54787) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 5, 8, false⟩, [46, 29, 16, 3, 75, 27], ⟨areaIndex (5, 8, 9), true, ((mkRat (109853) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [47, 67, 78, 63, 76, 31, 81], ⟨areaIndex (3, 5, 7), true, ((mkRat (151367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [47, 67, 78, 63, 77, 32, 82], ⟨areaIndex (3, 5, 8), true, ((mkRat (186749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [48, 84, 78, 8, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (6293) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [48, 84, 78, 8, 48], ⟨areaIndex (0, 4, 5), false, ((mkRat (309439) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, false⟩, [48, 84, 78, 8, 49, 13], ⟨areaIndex (0, 5, 8), false, ((mkRat (63979) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 8, false⟩, [48, 84, 78, 8, 46, 55, 83], ⟨areaIndex (1, 5, 8), false, ((mkRat (723371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [89, 37, 70, 12, 7, 84], ⟨areaIndex (3, 4, 6), true, ((mkRat (176603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 4, 8, true⟩, [89, 37, 70, 12, 13, 80], ⟨areaIndex (4, 6, 8), true, ((mkRat (21247) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [52, 65, 16, 14, 76, 81, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (71061) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [56, 37, 26, 24, 0, 7, 8], ⟨areaIndex (0, 3, 6), true, ((mkRat (467603) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [19, 88, 1], ⟨areaIndex (0, 1, 2), true, ((mkRat (488359) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [86, 8, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (337367) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [87, 8, 75], ⟨areaIndex (0, 3, 8), true, ((mkRat (496983) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [35, 94, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (164061) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 5⟩), [27, 13, 57, 90, 46], ⟨areaIndex (4, 5, 8), true, ((mkRat (224057) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [79, 8, 23, 4, 19, 7, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (9921) 62500))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 8), [19, 98, 27, 4, 21, 8, 44], ⟨areaIndex (2, 5, 8), true, ((mkRat (99983) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 8), [8, 21, 75, 17, 98, 19, 43], ⟨areaIndex (3, 5, 8), true, ((mkRat (97011) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [78, 20, 37, 96, 12, 19, 53], ⟨areaIndex (0, 5, 6), true, ((mkRat (98139) 500000))⟩⟩,
    ⟨.relation (.six 4 6 1 2 5 8), [19, 93, 102, 24, 21, 37, 91], ⟨areaIndex (2, 4, 6), true, ((mkRat (27357) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 42, 99, 16, 97, 65, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (158387) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [105, 47, 12], ⟨areaIndex (0, 2, 6), false, ((mkRat (646881) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [103, 8, 75], ⟨areaIndex (0, 3, 8), true, ((mkRat (7879) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [37, 12, 104], ⟨areaIndex (0, 4, 5), true, ((mkRat (191139) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [105, 20, 24], ⟨areaIndex (1, 2, 4), true, ((mkRat (64557) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 106, 65], ⟨areaIndex (3, 4, 8), true, ((mkRat (174381) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [47, 101, 109, 88, 97, 31, 99], ⟨areaIndex (3, 5, 7), true, ((mkRat (164251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [47, 101, 109, 88, 108, 32, 111], ⟨areaIndex (3, 5, 8), true, ((mkRat (4921) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [107, 33, 104, 88, 7, 30, 92], ⟨areaIndex (3, 4, 5), true, ((mkRat (141937) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [48, 114, 109, 8, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (50767) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [48, 114, 109, 8, 48], ⟨areaIndex (0, 4, 5), false, ((mkRat (608939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, false⟩, [48, 114, 109, 8, 49, 13], ⟨areaIndex (0, 5, 8), false, ((mkRat (3141) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 8, false⟩, [48, 114, 109, 8, 46, 55, 83], ⟨areaIndex (1, 5, 8), false, ((mkRat (722827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [48, 114, 109, 8, 48], ⟨areaIndex (3, 4, 5), false, ((mkRat (102107) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [116, 37, 104, 12, 7, 114], ⟨areaIndex (3, 4, 6), true, ((mkRat (45251) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 4, 8, true⟩, [116, 37, 104, 12, 13, 100], ⟨areaIndex (4, 6, 8), true, ((mkRat (43607) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [52, 65, 16, 14, 97, 99, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (30287) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [19, 115, 1], ⟨areaIndex (0, 1, 2), true, ((mkRat (97841) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [112, 8, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (350251) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [113, 8, 75], ⟨areaIndex (0, 3, 8), true, ((mkRat (253537) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [35, 122, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (67487) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 5⟩), [23, 7, 119, 45, 116], ⟨areaIndex (1, 3, 4), true, ((mkRat (217993) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 5⟩), [27, 13, 57, 117, 46], ⟨areaIndex (4, 5, 8), true, ((mkRat (225653) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [110, 8, 23, 4, 19, 7, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (159451) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 8), [19, 125, 27, 4, 21, 8, 44], ⟨areaIndex (2, 5, 8), true, ((mkRat (50259) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [109, 20, 37, 123, 12, 19, 53], ⟨areaIndex (0, 5, 6), true, ((mkRat (39659) 200000))⟩⟩,
    ⟨.relation (.six 4 6 1 2 5 8), [19, 121, 130, 24, 21, 37, 118], ⟨areaIndex (2, 4, 6), true, ((mkRat (68799) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 42, 126, 16, 124, 65, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (160669) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [132, 47, 12], ⟨areaIndex (0, 2, 6), false, ((mkRat (161517) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [37, 12, 131], ⟨areaIndex (0, 4, 5), true, ((mkRat (76859) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [132, 20, 24], ⟨areaIndex (1, 2, 4), true, ((mkRat (161799) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 133, 65], ⟨areaIndex (3, 4, 8), true, ((mkRat (87761) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [47, 129, 135, 115, 124, 31, 126], ⟨areaIndex (3, 5, 7), true, ((mkRat (168099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [47, 129, 135, 115, 125, 32, 137], ⟨areaIndex (3, 5, 8), true, ((mkRat (198199) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [134, 33, 131, 115, 7, 30, 120], ⟨areaIndex (3, 4, 5), true, ((mkRat (286457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [48, 140, 135, 8, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (25431) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [48, 140, 135, 8, 48], ⟨areaIndex (0, 4, 5), false, ((mkRat (151589) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, false⟩, [48, 140, 135, 8, 49, 13], ⟨areaIndex (0, 5, 8), false, ((mkRat (500151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 3, false⟩, [48, 140, 135, 8, 44, 127], ⟨areaIndex (1, 3, 5), false, ((mkRat (431651) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 8, false⟩, [48, 140, 135, 8, 46, 55, 83], ⟨areaIndex (1, 5, 8), false, ((mkRat (361343) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [142, 37, 131, 12, 7, 140], ⟨areaIndex (3, 4, 6), true, ((mkRat (182171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 4, 8, true⟩, [142, 37, 131, 12, 13, 128], ⟨areaIndex (4, 6, 8), true, ((mkRat (175661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [52, 65, 16, 14, 124, 126, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (154149) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [19, 141, 1], ⟨areaIndex (0, 1, 2), true, ((mkRat (97879) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [138, 8, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (354099) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [139, 8, 75], ⟨areaIndex (0, 3, 8), true, ((mkRat (508433) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [35, 148, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (340149) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 5⟩), [27, 13, 57, 143, 46], ⟨areaIndex (4, 5, 8), true, ((mkRat (90427) 200000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [136, 8, 23, 4, 19, 7, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (79769) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 8), [19, 151, 27, 4, 21, 8, 44], ⟨areaIndex (2, 5, 8), true, ((mkRat (10059) 50000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [135, 20, 37, 149, 12, 19, 53], ⟨areaIndex (0, 5, 6), true, ((mkRat (49687) 250000))⟩⟩,
    ⟨.relation (.six 4 6 1 2 5 8), [19, 147, 155, 24, 21, 37, 145], ⟨areaIndex (2, 4, 6), true, ((mkRat (68901) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 42, 152, 16, 150, 65, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (2521) 15625))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [157, 47, 12], ⟨areaIndex (0, 2, 6), false, ((mkRat (80733) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [37, 12, 156], ⟨areaIndex (0, 4, 5), true, ((mkRat (96187) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [157, 20, 24], ⟨areaIndex (1, 2, 4), true, ((mkRat (161901) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 8)), [139, 144, 27], ⟨areaIndex (1, 3, 8), true, ((mkRat (115137) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 158, 65], ⟨areaIndex (3, 4, 8), true, ((mkRat (351719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [47, 154, 160, 141, 150, 31, 152], ⟨areaIndex (3, 5, 7), true, ((mkRat (169193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [47, 154, 160, 141, 151, 32, 163], ⟨areaIndex (3, 5, 8), true, ((mkRat (99311) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [159, 33, 156, 141, 7, 30, 146], ⟨areaIndex (3, 4, 5), true, ((mkRat (57427) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [48, 166, 160, 8, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (101767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [48, 166, 160, 8, 48], ⟨areaIndex (0, 4, 5), false, ((mkRat (302839) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, false⟩, [48, 166, 160, 8, 49, 13], ⟨areaIndex (0, 5, 8), false, ((mkRat (249759) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 8, false⟩, [48, 166, 160, 8, 46, 55, 83], ⟨areaIndex (1, 5, 8), false, ((mkRat (722649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [168, 37, 156, 12, 7, 166], ⟨areaIndex (3, 4, 6), true, ((mkRat (182479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 4, 8, true⟩, [168, 37, 156, 12, 13, 153], ⟨areaIndex (4, 6, 8), true, ((mkRat (35197) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [52, 65, 16, 14, 150, 152, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (19369) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [19, 167, 1], ⟨areaIndex (0, 1, 2), true, ((mkRat (244719) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [164, 8, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (355193) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [165, 8, 75], ⟨areaIndex (0, 3, 8), true, ((mkRat (63607) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [35, 173, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (42619) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 5, 8⟩), [17, 27, 19, 162, 54], ⟨areaIndex (1, 3, 5), true, ((mkRat (47) 250))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 5⟩), [27, 13, 57, 169, 46], ⟨areaIndex (4, 5, 8), true, ((mkRat (452353) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [161, 8, 23, 4, 19, 7, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (159559) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 8), [19, 176, 27, 4, 21, 8, 44], ⟨areaIndex (2, 5, 8), true, ((mkRat (8049) 40000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [160, 20, 37, 174, 12, 19, 53], ⟨areaIndex (0, 5, 6), true, ((mkRat (3977) 20000))⟩⟩,
    ⟨.relation (.six 4 6 1 2 5 8), [19, 172, 181, 24, 21, 37, 170], ⟨areaIndex (2, 4, 6), true, ((mkRat (137857) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 42, 177, 16, 175, 65, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (161539) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [183, 47, 12], ⟨areaIndex (0, 2, 6), false, ((mkRat (645809) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [37, 12, 182], ⟨areaIndex (0, 4, 5), true, ((mkRat (7697) 20000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [183, 20, 24], ⟨areaIndex (1, 2, 4), true, ((mkRat (323857) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 184, 65], ⟨areaIndex (3, 4, 8), true, ((mkRat (175957) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [47, 180, 186, 167, 175, 31, 177], ⟨areaIndex (3, 5, 7), true, ((mkRat (5297) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [47, 180, 186, 167, 176, 32, 188], ⟨areaIndex (3, 5, 8), true, ((mkRat (24843) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [185, 33, 182, 167, 7, 30, 171], ⟨areaIndex (3, 4, 5), true, ((mkRat (287313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [48, 191, 186, 8, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (101777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [48, 191, 186, 8, 48], ⟨areaIndex (0, 4, 5), false, ((mkRat (1211) 2000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, false⟩, [48, 191, 186, 8, 49, 13], ⟨areaIndex (0, 5, 8), false, ((mkRat (62419) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 8, false⟩, [48, 191, 186, 8, 46, 55, 83], ⟨areaIndex (1, 5, 8), false, ((mkRat (722639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [193, 37, 182, 12, 7, 191], ⟨areaIndex (3, 4, 6), true, ((mkRat (1141) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 4, 8, true⟩, [193, 37, 182, 12, 13, 179], ⟨areaIndex (4, 6, 8), true, ((mkRat (17607) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [52, 65, 16, 14, 175, 177, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (9699) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [60, 65, 184, 35, 178, 23, 27], ⟨areaIndex (1, 5, 9), true, ((mkRat (140357) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [19, 192, 1], ⟨areaIndex (0, 1, 2), true, ((mkRat (61181) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [189, 8, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (22219) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [190, 8, 75], ⟨areaIndex (0, 3, 8), true, ((mkRat (254489) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [35, 198, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (5331) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 8, 9⟩), [29, 1, 199, 2, 195], ⟨areaIndex (0, 1, 9), true, ((mkRat (307511) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 5⟩), [27, 13, 57, 194, 46], ⟨areaIndex (4, 5, 8), true, ((mkRat (452411) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [187, 8, 23, 4, 19, 7, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (31913) 200000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 8), [19, 202, 27, 4, 21, 8, 44], ⟨areaIndex (2, 5, 8), true, ((mkRat (100619) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [186, 20, 37, 200, 12, 19, 53], ⟨areaIndex (0, 5, 6), true, ((mkRat (198873) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 1 2 5 8), [19, 197, 207, 24, 21, 37, 195], ⟨areaIndex (2, 4, 6), true, ((mkRat (137871) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 42, 203, 16, 201, 65, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (32319) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [209, 47, 12], ⟨areaIndex (0, 2, 6), false, ((mkRat (129159) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [207, 192, 75], ⟨areaIndex (0, 2, 8), true, ((mkRat (520249) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [37, 12, 208], ⟨areaIndex (0, 4, 5), true, ((mkRat (384873) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [209, 20, 24], ⟨areaIndex (1, 2, 4), true, ((mkRat (323871) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 210, 65], ⟨areaIndex (3, 4, 8), true, ((mkRat (35197) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 8, false⟩, [46, 29, 16, 204, 212, 21], ⟨areaIndex (2, 8, 9), true, ((mkRat (146383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [47, 206, 213, 192, 201, 31, 203], ⟨areaIndex (3, 5, 7), true, ((mkRat (21199) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [47, 206, 213, 192, 202, 32, 215], ⟨areaIndex (3, 5, 8), true, ((mkRat (99389) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [211, 33, 208, 192, 7, 30, 196], ⟨areaIndex (3, 4, 5), true, ((mkRat (898) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [48, 219, 213, 8, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (101779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [48, 219, 213, 8, 48], ⟨areaIndex (0, 4, 5), false, ((mkRat (605453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, false⟩, [48, 219, 213, 8, 49, 13], ⟨areaIndex (0, 5, 8), false, ((mkRat (124827) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 8, false⟩, [48, 219, 213, 8, 46, 55, 83], ⟨areaIndex (1, 5, 8), false, ((mkRat (180659) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [221, 37, 208, 12, 7, 219], ⟨areaIndex (3, 4, 6), true, ((mkRat (182581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 4, 8, true⟩, [221, 37, 208, 12, 13, 205], ⟨areaIndex (4, 6, 8), true, ((mkRat (176093) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [52, 65, 16, 14, 201, 203, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (621) 4000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 5, 8, false⟩, [56, 37, 26, 24, 27, 205], ⟨areaIndex (5, 6, 8), true, ((mkRat (304727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 8), 6, 0, 1, true⟩, [223, 227, 28, 26, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (127237) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [19, 220, 1], ⟨areaIndex (0, 1, 2), true, ((mkRat (9789) 20000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [217, 8, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (44449) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [218, 8, 75], ⟨areaIndex (0, 3, 8), true, ((mkRat (127253) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [35, 226, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (273) 800))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 5⟩), [27, 13, 57, 222, 46], ⟨areaIndex (4, 5, 8), true, ((mkRat (226213) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [214, 8, 23, 4, 19, 7, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (159567) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 8), [19, 231, 27, 4, 21, 8, 44], ⟨areaIndex (2, 5, 8), true, ((mkRat (100621) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [213, 20, 37, 229, 12, 19, 53], ⟨areaIndex (0, 5, 6), true, ((mkRat (198879) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 1 2 5 8), [19, 225, 235, 24, 21, 37, 223], ⟨areaIndex (2, 4, 6), true, ((mkRat (1103) 8000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 42, 232, 16, 230, 65, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (161611) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [237, 47, 12], ⟨areaIndex (0, 2, 6), false, ((mkRat (645791) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [37, 12, 236], ⟨areaIndex (0, 4, 5), true, ((mkRat (384879) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 238, 65], ⟨areaIndex (3, 4, 8), true, ((mkRat (175993) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [47, 234, 240, 220, 231, 32, 241], ⟨areaIndex (3, 5, 8), true, ((mkRat (49697) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [239, 33, 236, 220, 7, 30, 224], ⟨areaIndex (3, 4, 5), true, ((mkRat (71843) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [48, 243, 240, 8, 48], ⟨areaIndex (0, 4, 5), false, ((mkRat (605441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, false⟩, [48, 243, 240, 8, 49, 13], ⟨areaIndex (0, 5, 8), false, ((mkRat (499297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [244, 37, 236, 12, 7, 243], ⟨areaIndex (3, 4, 6), true, ((mkRat (182587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 4, 8, true⟩, [244, 37, 236, 12, 13, 233], ⟨areaIndex (4, 6, 8), true, ((mkRat (176099) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [242, 8, 75], ⟨areaIndex (0, 3, 8), true, ((mkRat (254511) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 5⟩), [27, 13, 57, 245, 46], ⟨areaIndex (4, 5, 8), true, ((mkRat (452429) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 8), [19, 248, 27, 4, 21, 8, 44], ⟨areaIndex (2, 5, 8), true, ((mkRat (201243) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [240, 20, 37, 229, 12, 19, 53], ⟨areaIndex (0, 5, 6), true, ((mkRat (1243) 6250))⟩⟩,
    ⟨.relation (.six 4 6 1 2 5 8), [19, 247, 250, 24, 21, 37, 223], ⟨areaIndex (2, 4, 6), true, ((mkRat (34469) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [252, 47, 12], ⟨areaIndex (0, 2, 6), false, ((mkRat (64579) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [33, 220, 251], ⟨areaIndex (0, 2, 6), true, ((mkRat (393659) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [37, 12, 251], ⟨areaIndex (0, 4, 5), true, ((mkRat (4811) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [253, 33, 251, 220, 7, 30, 246], ⟨areaIndex (3, 4, 5), true, ((mkRat (17961) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [48, 256, 255, 8, 48], ⟨areaIndex (0, 4, 5), false, ((mkRat (605437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, false⟩, [48, 256, 255, 8, 49, 13], ⟨areaIndex (0, 5, 8), false, ((mkRat (499293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 4, 8, true⟩, [257, 37, 251, 12, 13, 249], ⟨areaIndex (4, 6, 8), true, ((mkRat (1761) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 5⟩), [27, 13, 57, 258, 46], ⟨areaIndex (4, 5, 8), true, ((mkRat (452431) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 1 2 5 8), [19, 259, 250, 24, 21, 37, 223], ⟨areaIndex (2, 4, 6), true, ((mkRat (137877) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 5)), [23, 257, 45], ⟨areaIndex (0, 1, 5), false, ((mkRat (55897) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [261, 20, 24], ⟨areaIndex (1, 2, 4), true, ((mkRat (323877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 4, 8, true⟩, [257, 37, 251, 12, 13, 260], ⟨areaIndex (4, 6, 8), true, ((mkRat (176101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 1, false⟩, [56, 37, 26, 24, 45, 262], ⟨areaIndex (0, 1, 6), false, ((mkRat (16181) 50000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 13 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 8) false, [((mkRat (-347) 500), []), (1, [0, 10])]⟩,
    ⟨.endpoint 21 (1, 2, 8) true, [((mkRat (-347) 500), []), (-1, [0, 1]), (1, [0, 10]), (1, [1, 11])]⟩,
    ⟨.endpoint 263 (1, 2, 4) true, [((mkRat (-323877) 1000000), []), (-1, [0, 1]), (1, [0, 3]), (1, [1])]⟩,
    ⟨.endpoint 36 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 39 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 19 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 23 (1, 4, 5) false, [((mkRat (-279) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 254 (0, 2, 6) true, [((mkRat (-393659) 1000000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 264 (4, 6, 8) true, [((mkRat (-176101) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 228 (0, 1, 6) false, [((mkRat (-127237) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 265 (0, 1, 6) false, [((mkRat (16181) 50000), []), (-1, [0, 6])]⟩,
    ⟨.endpoint 65 (4, 8, 9) false, [((mkRat (-779) 8000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 35 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 62 (0, 1, 9) false, [((mkRat (585437) 1000000), []), (-1, [0, 12])]⟩,
    ⟨.endpoint 40 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 37 (4, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [3, 7]), (1, [4]), (-1, [4, 7]), (1, [5, 6]), (-1, [6])]⟩,
    ⟨.endpoint 8 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 12 (0, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 95 (0, 3, 6) true, [((mkRat (-467603) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 27 (1, 5, 8) true, [((mkRat (-347) 500), []), (-1, [0, 4]), (1, [0, 10]), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 250 (2, 5, 8) false, [((mkRat (-201243) 1000000), []), (-1, [1, 5]), (1, [1, 11]), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 216 (2, 8, 9) true, [((mkRat (-146383) 1000000), []), (1, [1, 11]), (-1, [1, 13]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 85 (5, 8, 9) true, [((mkRat (-109853) 1000000), []), (1, [4, 11]), (-1, [4, 13]), (-1, [5, 10]), (1, [5, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 234 (2, 4, 5) true, [((mkRat (-159567) 1000000), []), (1, [1]), (-1, [1, 5]), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (1, 5, 2, 4) [6] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (1, [1]), (-1, [1, 5])]⟩,
    ⟨.relation (.quad (1, 5, 9, 4) [6] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 13]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩],
    [⟨0, 2, true, ((mkRat (106083) 1000000))⟩,
    ⟨1, 3, false, ((mkRat (257997) 1000000))⟩,
    ⟨1, 10, true, ((mkRat (792567) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (394333) 500000))⟩,
    ⟨3, 11, true, ((mkRat (382543) 500000))⟩,
    ⟨4, 3, true, ((mkRat (175749) 1000000))⟩,
    ⟨5, 8, true, ((mkRat (899133) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (27721) 50000))⟩,
    ⟨5, 10, false, ((mkRat (879031) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (867763) 1000000))⟩,
    ⟨7, 4, false, ((mkRat (63353) 100000))⟩,
    ⟨8, 0, false, ((mkRat (424957) 500000))⟩,
    ⟨8, 3, true, ((mkRat (222699) 1000000))⟩,
    ⟨8, 4, true, ((mkRat (262347) 500000))⟩,
    ⟨8, 5, false, ((mkRat (56551) 250000))⟩,
    ⟨9, 7, true, ((mkRat (449041) 1000000))⟩,
    ⟨10, 7, false, ((mkRat (759737) 1000000))⟩,
    ⟨11, 6, true, ((mkRat (29941) 200000))⟩,
    ⟨12, 6, false, ((mkRat (410339) 1000000))⟩,
    ⟨13, 13, false, ((mkRat (425819) 500000))⟩,
    ⟨14, 12, true, ((mkRat (227871) 500000))⟩,
    ⟨14, 13, true, ((mkRat (10117) 20000))⟩,
    ⟨15, 12, false, ((mkRat (742313) 1000000))⟩,
    ⟨16, 13, false, ((mkRat (84071) 100000))⟩,
    ⟨17, 6, false, ((mkRat (202599) 500000))⟩,
    ⟨18, 2, false, ((mkRat (25387) 100000))⟩,
    ⟨18, 5, true, ((mkRat (148661) 1000000))⟩,
    ⟨19, 6, true, ((mkRat (193) 1000))⟩,
    ⟨20, 7, true, ((mkRat (488077) 1000000))⟩,
    ⟨21, 5, false, ((mkRat (84289) 500000))⟩,
    ⟨21, 10, true, ((mkRat (170813) 200000))⟩,
    ⟨21, 11, true, ((mkRat (194473) 200000))⟩,
    ⟨22, 1, true, ((mkRat (138979) 200000))⟩,
    ⟨23, 12, false, ((mkRat (45767) 62500))⟩,
    ⟨24, 12, false, ((mkRat (176607) 250000))⟩,
    ⟨25, 1, true, ((mkRat (151739) 200000))⟩,
    ⟨25, 4, false, ((mkRat (78141) 125000))⟩,
    ⟨26, 1, false, ((mkRat (424957) 500000))⟩,
    ⟨27, 1, true, ((mkRat (193617) 250000))⟩,
    ⟨27, 4, false, ((mkRat (75767) 125000))⟩,
    ⟨28, 12, true, ((mkRat (125991) 250000))⟩,
    ⟨29, 2, false, ((mkRat (230493) 1000000))⟩,
    ⟨29, 8, true, ((mkRat (976163) 1000000))⟩,
    ⟨29, 9, true, ((mkRat (743353) 1000000))⟩,
    ⟨29, 10, false, ((mkRat (438951) 500000))⟩,
    ⟨30, 9, false, ((mkRat (42903) 50000))⟩,
    ⟨0, 2, true, ((mkRat (54711) 500000))⟩],
    [((mkRat (394333) 500000), (mkRat (424957) 500000)), ((mkRat (193617) 250000), (mkRat (424957) 500000)), ((mkRat (54711) 500000), (mkRat (230493) 1000000)), ((mkRat (222699) 1000000), (mkRat (257997) 1000000)), ((mkRat (262347) 500000), (mkRat (75767) 125000)), ((mkRat (148661) 1000000), (mkRat (84289) 500000)), ((mkRat (193) 1000), (mkRat (202599) 500000)), ((mkRat (488077) 1000000), (mkRat (759737) 1000000)), ((mkRat (976163) 1000000), 1), ((mkRat (743353) 1000000), (mkRat (42903) 50000)), ((mkRat (170813) 200000), (mkRat (438951) 500000)), ((mkRat (194473) 200000), 1), ((mkRat (125991) 250000), (mkRat (176607) 250000)), ((mkRat (10117) 20000), (mkRat (84071) 100000))]⟩⟩

def bittt_node_rpmmpmmppmmmppEnd : CoordinateLeaf := ⟨bittt_node_rpmmpmmppmmmppStage1, 1⟩

def bittt_node_rpmmpmmppmmmppStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (96423) 250000)), ((mkRat (31947) 250000), (mkRat (128783) 200000)), ((mkRat (187033) 500000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (36503) 100000), (mkRat (441077) 500000)), ((mkRat (346531) 1000000), (mkRat (881877) 1000000))]

def bittt_node_rpmmpmmppmmmppStage0Facts0 : List SFact := (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))

def bittt_node_rpmmpmmppmmmppStage0SignData1 : List SignStep := (bittt_node_rpmmpmmppmmmppStage0.signs.drop 0).take 8
def bittt_node_rpmmpmmppmmmppStage0Facts1 : List SFact := bittt_node_rpmmpmmppmmmppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmppStage0Facts0
theorem bittt_node_rpmmpmmppmmmppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts0 bittt_node_rpmmpmmppmmmppStage0SignData1 = some bittt_node_rpmmpmmppmmmppStage0Facts1 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmppStage0SignData2 : List SignStep := (bittt_node_rpmmpmmppmmmppStage0.signs.drop 8).take 8
def bittt_node_rpmmpmmppmmmppStage0Facts2 : List SFact := bittt_node_rpmmpmmppmmmppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmppStage0Facts1
theorem bittt_node_rpmmpmmppmmmppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts1 bittt_node_rpmmpmmppmmmppStage0SignData2 = some bittt_node_rpmmpmmppmmmppStage0Facts2 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmppStage0SignData3 : List SignStep := (bittt_node_rpmmpmmppmmmppStage0.signs.drop 16).take 8
def bittt_node_rpmmpmmppmmmppStage0Facts3 : List SFact := bittt_node_rpmmpmmppmmmppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmppStage0Facts2
theorem bittt_node_rpmmpmmppmmmppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts2 bittt_node_rpmmpmmppmmmppStage0SignData3 = some bittt_node_rpmmpmmppmmmppStage0Facts3 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmppStage0SignData4 : List SignStep := (bittt_node_rpmmpmmppmmmppStage0.signs.drop 24).take 8
def bittt_node_rpmmpmmppmmmppStage0Facts4 : List SFact := bittt_node_rpmmpmmppmmmppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmppStage0Facts3
theorem bittt_node_rpmmpmmppmmmppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts3 bittt_node_rpmmpmmppmmmppStage0SignData4 = some bittt_node_rpmmpmmppmmmppStage0Facts4 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmppStage0SignData5 : List SignStep := (bittt_node_rpmmpmmppmmmppStage0.signs.drop 32).take 5
def bittt_node_rpmmpmmppmmmppStage0Facts5 : List SFact := bittt_node_rpmmpmmppmmmppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmppStage0Facts4
theorem bittt_node_rpmmpmmppmmmppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts4 bittt_node_rpmmpmmppmmmppStage0SignData5 = some bittt_node_rpmmpmmppmmmppStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts0 bittt_node_rpmmpmmppmmmppStage0.signs = some bittt_node_rpmmpmmppmmmppStage0Facts5 := by
  let chunks := bittt_node_rpmmpmmppmmmppStage0SignData1 ++ (bittt_node_rpmmpmmppmmmppStage0SignData2 ++ (bittt_node_rpmmpmmppmmmppStage0SignData3 ++ (bittt_node_rpmmpmmppmmmppStage0SignData4 ++ (bittt_node_rpmmpmmppmmmppStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmmpmmppmmmppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts0 steps = some bittt_node_rpmmpmmppmmmppStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmmpmmppmmmppStage0Signs1_checked (replaySigns_compose bittt_node_rpmmpmmppmmmppStage0Signs2_checked (replaySigns_compose bittt_node_rpmmpmmppmmmppStage0Signs3_checked (replaySigns_compose bittt_node_rpmmpmmppmmmppStage0Signs4_checked (bittt_node_rpmmpmmppmmmppStage0Signs5_checked)))))

theorem bittt_node_rpmmpmmppmmmppStage0Seeds0_checked :
    (listSlice bittt_node_rpmmpmmppmmmppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage0Seeds1_checked :
    (listSlice bittt_node_rpmmpmmppmmmppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage0Seeds2_checked :
    (listSlice bittt_node_rpmmpmmppmmmppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage0Seeds3_checked :
    (listSlice bittt_node_rpmmpmmppmmmppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage0Seeds4_checked :
    (listSlice bittt_node_rpmmpmmppmmmppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage0Seeds5_checked :
    (listSlice bittt_node_rpmmpmmppmmmppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage0Seeds6_checked :
    (listSlice bittt_node_rpmmpmmppmmmppStage0.area.seeds (48,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage0Seeds_checked : bittt_node_rpmmpmmppmmmppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmppStage0Seeds0_checked, bittt_node_rpmmpmmppmmmppStage0Seeds1_checked, bittt_node_rpmmpmmppmmmppStage0Seeds2_checked, bittt_node_rpmmpmmppmmmppStage0Seeds3_checked, bittt_node_rpmmpmmppmmmppStage0Seeds4_checked, bittt_node_rpmmpmmppmmmppStage0Seeds5_checked, bittt_node_rpmmpmmppmmmppStage0Seeds6_checked]

def bittt_node_rpmmpmmppmmmppStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (120409) 250000))⟩,
    ⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨28, true, ((mkRat (209360021) 500000000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (279) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨245, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨25, false, ((mkRat (96423) 250000))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (101769149) 125000000))⟩,
    ⟨45, false, ((mkRat (38532959) 50000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨124, false, ((mkRat (66356153) 113375000))⟩,
    ⟨134, false, ((mkRat (124226149) 226750000))⟩,
    ⟨248, false, ((mkRat (394577) 500000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨234, true, ((mkRat (319) 2500))⟩,
    ⟨345, true, ((mkRat (113539) 1000000))⟩,
    ⟨249, true, ((mkRat (12627) 125000))⟩,
    ⟨246, true, ((mkRat (94971) 1000000))⟩,
    ⟨346, true, ((mkRat (57417) 500000))⟩,
    ⟨489, true, ((mkRat (9399) 100000))⟩,
    ⟨78, true, ((mkRat (131131) 1000000))⟩,
    ⟨245, true, ((mkRat (129833) 1000000))⟩,
    ⟨56, true, ((mkRat (135641) 1000000))⟩,
    ⟨257, true, ((mkRat (127817) 1000000))⟩,
    ⟨79, true, ((mkRat (81089) 500000))⟩,
    ⟨379, true, ((mkRat (94567) 1000000))⟩,
    ⟨279, true, ((mkRat (479) 5000))⟩,
    ⟨26, false, ((mkRat (812029) 1000000))⟩,
    ⟨27, true, ((mkRat (313817) 1000000))⟩,
    ⟨45, true, ((mkRat (321641) 1000000))⟩,
    ⟨247, true, ((mkRat (36227) 125000))⟩,
    ⟨347, true, ((mkRat (280567) 1000000))⟩,
    ⟨357, true, ((mkRat (2103) 15625))⟩,
    ⟨345, true, ((mkRat (39959) 200000))⟩,
    ⟨25, true, ((mkRat (47639) 500000))⟩,
    ⟨45, false, ((mkRat (174639) 250000))⟩,
    ⟨26, false, ((mkRat (157017) 200000))⟩,
    ⟨246, true, ((mkRat (54839) 500000))⟩,
    ⟨346, true, ((mkRat (138171) 1000000))⟩,
    ⟨279, true, ((mkRat (140283) 1000000))⟩,
    ⟨379, true, ((mkRat (1691) 12500))⟩,
    ⟨37, true, ((mkRat (20037) 62500))⟩,
    ⟨124, true, ((mkRat (147839) 500000))⟩,
    ⟨347, true, ((mkRat (1004) 3125))⟩,
    ⟨234, true, ((mkRat (13243) 100000))⟩,
    ⟨249, true, ((mkRat (819) 8000))⟩,
    ⟨245, true, ((mkRat (16423) 125000))⟩,
    ⟨56, true, ((mkRat (8901) 62500))⟩,
    ⟨257, true, ((mkRat (138471) 1000000))⟩,
    ⟨27, true, ((mkRat (326749) 1000000))⟩,
    ⟨45, true, ((mkRat (10263) 31250))⟩,
    ⟨247, true, ((mkRat (167829) 500000))⟩,
    ⟨357, true, ((mkRat (36163) 250000))⟩,
    ⟨345, true, ((mkRat (108357) 500000))⟩,
    ⟨25, true, ((mkRat (47957) 500000))⟩,
    ⟨45, false, ((mkRat (681637) 1000000))⟩,
    ⟨26, false, ((mkRat (3119) 4000))⟩,
    ⟨246, true, ((mkRat (28153) 250000))⟩,
    ⟨346, true, ((mkRat (143909) 1000000))⟩,
    ⟨279, true, ((mkRat (36729) 250000))⟩,
    ⟨379, true, ((mkRat (144597) 1000000))⟩,
    ⟨37, true, ((mkRat (82663) 250000))⟩,
    ⟨124, true, ((mkRat (74653) 250000))⟩,
    ⟨347, true, ((mkRat (330597) 1000000))⟩,
    ⟨234, true, ((mkRat (66747) 500000))⟩,
    ⟨249, true, ((mkRat (51337) 500000))⟩,
    ⟨245, true, ((mkRat (131657) 1000000))⟩,
    ⟨56, true, ((mkRat (143493) 1000000))⟩,
    ⟨257, true, ((mkRat (141003) 1000000))⟩,
    ⟨27, true, ((mkRat (329917) 1000000))⟩,
    ⟨45, true, ((mkRat (329493) 1000000))⟩,
    ⟨247, true, ((mkRat (34259) 100000))⟩,
    ⟨357, true, ((mkRat (147077) 1000000))⟩,
    ⟨345, true, ((mkRat (218807) 1000000))⟩,
    ⟨25, true, ((mkRat (19203) 200000))⟩,
    ⟨45, false, ((mkRat (84943) 125000))⟩,
    ⟨26, false, ((mkRat (12173) 15625))⟩,
    ⟨246, true, ((mkRat (28249) 250000))⟩,
    ⟨346, true, ((mkRat (72319) 500000))⟩,
    ⟨279, true, ((mkRat (148057) 1000000))⟩,
    ⟨379, true, ((mkRat (14679) 100000))⟩,
    ⟨37, true, ((mkRat (333077) 1000000))⟩,
    ⟨124, true, ((mkRat (74749) 250000))⟩,
    ⟨347, true, ((mkRat (33279) 100000))⟩,
    ⟨234, true, ((mkRat (8359) 62500))⟩,
    ⟨249, true, ((mkRat (20549) 200000))⟩,
    ⟨245, true, ((mkRat (32923) 250000))⟩,
    ⟨56, true, ((mkRat (8979) 62500))⟩,
    ⟨257, true, ((mkRat (70791) 500000))⟩,
    ⟨27, true, ((mkRat (330597) 1000000))⟩,
    ⟨45, true, ((mkRat (5151) 15625))⟩,
    ⟨247, true, ((mkRat (171901) 500000))⟩,
    ⟨357, true, ((mkRat (147639) 1000000))⟩,
    ⟨345, true, ((mkRat (109581) 500000))⟩,
    ⟨25, true, ((mkRat (96031) 1000000))⟩,
    ⟨45, false, ((mkRat (679189) 1000000))⟩,
    ⟨26, false, ((mkRat (778957) 1000000))⟩,
    ⟨246, true, ((mkRat (5653) 50000))⟩,
    ⟨346, true, ((mkRat (72381) 500000))⟩,
    ⟨279, true, ((mkRat (148271) 1000000))⟩,
    ⟨379, true, ((mkRat (147313) 1000000))⟩,
    ⟨37, true, ((mkRat (333639) 1000000))⟩,
    ⟨124, true, ((mkRat (14953) 50000))⟩,
    ⟨347, true, ((mkRat (333313) 1000000))⟩,
    ⟨234, true, ((mkRat (33451) 250000))⟩,
    ⟨249, true, ((mkRat (51381) 500000))⟩,
    ⟨245, true, ((mkRat (65849) 500000))⟩,
    ⟨56, true, ((mkRat (143691) 1000000))⟩,
    ⟨257, true, ((mkRat (28343) 200000))⟩,
    ⟨27, true, ((mkRat (165373) 500000))⟩,
    ⟨45, true, ((mkRat (329691) 1000000))⟩,
    ⟨247, true, ((mkRat (344033) 1000000))⟩,
    ⟨357, true, ((mkRat (147769) 1000000))⟩,
    ⟨345, true, ((mkRat (54809) 250000))⟩,
    ⟨25, true, ((mkRat (96033) 1000000))⟩,
    ⟨45, false, ((mkRat (135823) 200000))⟩,
    ⟨26, false, ((mkRat (194733) 250000))⟩,
    ⟨246, true, ((mkRat (113073) 1000000))⟩,
    ⟨346, true, ((mkRat (36197) 250000))⟩,
    ⟨279, true, ((mkRat (74157) 500000))⟩,
    ⟨379, true, ((mkRat (36859) 250000))⟩,
    ⟨36, false, ((mkRat (753563) 1000000))⟩,
    ⟨37, true, ((mkRat (333769) 1000000))⟩,
    ⟨124, true, ((mkRat (299073) 1000000))⟩,
    ⟨347, true, ((mkRat (83359) 250000))⟩,
    ⟨234, true, ((mkRat (66909) 500000))⟩,
    ⟨249, true, ((mkRat (51383) 500000))⟩,
    ⟨245, true, ((mkRat (1317) 10000))⟩,
    ⟨56, true, ((mkRat (28739) 200000))⟩,
    ⟨257, true, ((mkRat (70873) 500000))⟩,
    ⟨356, true, ((mkRat (105817) 1000000))⟩,
    ⟨27, true, ((mkRat (330779) 1000000))⟩,
    ⟨45, true, ((mkRat (65939) 200000))⟩,
    ⟨247, true, ((mkRat (4301) 12500))⟩,
    ⟨357, true, ((mkRat (147799) 1000000))⟩,
    ⟨345, true, ((mkRat (54813) 250000))⟩,
    ⟨25, true, ((mkRat (48017) 500000))⟩,
    ⟨45, false, ((mkRat (679099) 1000000))⟩,
    ⟨459, true, ((mkRat (59559) 500000))⟩,
    ⟨26, false, ((mkRat (778927) 1000000))⟩,
    ⟨346, true, ((mkRat (72397) 500000))⟩,
    ⟨279, true, ((mkRat (148323) 1000000))⟩,
    ⟨379, true, ((mkRat (18433) 125000))⟩,
    ⟨37, true, ((mkRat (333799) 1000000))⟩,
    ⟨247, true, ((mkRat (344089) 1000000))⟩,
    ⟨347, true, ((mkRat (41683) 125000))⟩,
    ⟨234, true, ((mkRat (133821) 1000000))⟩,
    ⟨56, true, ((mkRat (8981) 62500))⟩,
    ⟨257, true, ((mkRat (141753) 1000000))⟩,
    ⟨389, true, ((mkRat (29151) 200000))⟩,
    ⟨27, true, ((mkRat (330787) 1000000))⟩,
    ⟨45, true, ((mkRat (10303) 31250))⟩,
    ⟨357, true, ((mkRat (29561) 200000))⟩,
    ⟨345, true, ((mkRat (27407) 125000))⟩,
    ⟨45, false, ((mkRat (135819) 200000))⟩,
    ⟨145, false, ((mkRat (92859) 200000))⟩,
    ⟨589, true, ((mkRat (49513) 500000))⟩,
    ⟨26, false, ((mkRat (389463) 500000))⟩,
    ⟨246, true, ((mkRat (113077) 1000000))⟩,
    ⟨346, true, ((mkRat (28959) 200000))⟩,
    ⟨279, true, ((mkRat (5933) 40000))⟩,
    ⟨379, true, ((mkRat (147471) 1000000))⟩,
    ⟨36, true, ((mkRat (18131) 50000))⟩,
    ⟨37, true, ((mkRat (66761) 200000))⟩,
    ⟨124, true, ((mkRat (299077) 1000000))⟩,
    ⟨247, true, ((mkRat (344091) 1000000))⟩,
    ⟨347, true, ((mkRat (333471) 1000000))⟩,
    ⟨458, true, ((mkRat (156067) 500000))⟩,
    ⟨234, true, ((mkRat (66911) 500000))⟩,
    ⟨289, true, ((mkRat (33143) 250000))⟩,
    ⟨357, true, ((mkRat (147807) 1000000))⟩,
    ⟨345, true, ((mkRat (219257) 1000000))⟩,
    ⟨45, false, ((mkRat (339547) 500000))⟩,
    ⟨468, true, ((mkRat (137787) 1000000))⟩,
    ⟨379, true, ((mkRat (147473) 1000000))⟩,
    ⟨37, true, ((mkRat (333807) 1000000))⟩,
    ⟨347, true, ((mkRat (333473) 1000000))⟩,
    ⟨389, true, ((mkRat (145757) 1000000))⟩]
theorem bittt_node_rpmmpmmppmmmppStage0Records_eq : bittt_node_rpmmpmmppmmmppStage0Records = bittt_node_rpmmpmmppmmmppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmmppmmmppStage0Area0_checked :
    bittt_node_rpmmpmmppmmmppStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts5 bittt_node_rpmmpmmppmmmppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage0Area1_checked :
    bittt_node_rpmmpmmppmmmppStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts5 bittt_node_rpmmpmmppmmmppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage0Area2_checked :
    bittt_node_rpmmpmmppmmmppStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts5 bittt_node_rpmmpmmppmmmppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage0Area3_checked :
    bittt_node_rpmmpmmppmmmppStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts5 bittt_node_rpmmpmmppmmmppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage0Area4_checked :
    bittt_node_rpmmpmmppmmmppStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts5 bittt_node_rpmmpmmppmmmppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage0Area5_checked :
    bittt_node_rpmmpmmppmmmppStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts5 bittt_node_rpmmpmmppmmmppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage0Area6_checked :
    bittt_node_rpmmpmmppmmmppStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts5 bittt_node_rpmmpmmppmmmppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage0Area7_checked :
    bittt_node_rpmmpmmppmmmppStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts5 bittt_node_rpmmpmmppmmmppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage0Area8_checked :
    bittt_node_rpmmpmmppmmmppStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts5 bittt_node_rpmmpmmppmmmppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage0Area9_checked :
    bittt_node_rpmmpmmppmmmppStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts5 bittt_node_rpmmpmmppmmmppStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage0Area10_checked :
    bittt_node_rpmmpmmppmmmppStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts5 bittt_node_rpmmpmmppmmmppStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage0Area11_checked :
    bittt_node_rpmmpmmppmmmppStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts5 bittt_node_rpmmpmmppmmmppStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage0Area12_checked :
    bittt_node_rpmmpmmppmmmppStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts5 bittt_node_rpmmpmmppmmmppStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage0Area13_checked :
    bittt_node_rpmmpmmppmmmppStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts5 bittt_node_rpmmpmmppmmmppStage0Records (156,8) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage0Area_checked :
    bittt_node_rpmmpmmppmmmppStage0.area.check .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmmppmmmppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 8)] bittt_node_rpmmpmmppmmmppStage0Records_eq (by decide +kernel) bittt_node_rpmmpmmppmmmppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmppStage0Area0_checked, bittt_node_rpmmpmmppmmmppStage0Area1_checked, bittt_node_rpmmpmmppmmmppStage0Area2_checked, bittt_node_rpmmpmmppmmmppStage0Area3_checked, bittt_node_rpmmpmmppmmmppStage0Area4_checked, bittt_node_rpmmpmmppmmmppStage0Area5_checked, bittt_node_rpmmpmmppmmmppStage0Area6_checked, bittt_node_rpmmpmmppmmmppStage0Area7_checked, bittt_node_rpmmpmmppmmmppStage0Area8_checked, bittt_node_rpmmpmmppmmmppStage0Area9_checked, bittt_node_rpmmpmmppmmmppStage0Area10_checked, bittt_node_rpmmpmmppmmmppStage0Area11_checked, bittt_node_rpmmpmmppmmmppStage0Area12_checked, bittt_node_rpmmpmmppmmmppStage0Area13_checked]

theorem bittt_node_rpmmpmmppmmmppStage0Factors0_checked :
    (listSlice bittt_node_rpmmpmmppmmmppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts5 bittt_node_rpmmpmmppmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage0Factors1_checked :
    (listSlice bittt_node_rpmmpmmppmmmppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts5 bittt_node_rpmmpmmppmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage0Factors2_checked :
    (listSlice bittt_node_rpmmpmmppmmmppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts5 bittt_node_rpmmpmmppmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage0Factors3_checked :
    (listSlice bittt_node_rpmmpmmppmmmppStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts5 bittt_node_rpmmpmmppmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage0Factors4_checked :
    (listSlice bittt_node_rpmmpmmppmmmppStage0.coordinate.factors (32,2)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts5 bittt_node_rpmmpmmppmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage0Factors_checked : bittt_node_rpmmpmmppmmmppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts5 bittt_node_rpmmpmmppmmmppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmppStage0Factors0_checked, bittt_node_rpmmpmmppmmmppStage0Factors1_checked, bittt_node_rpmmpmmppmmmppStage0Factors2_checked, bittt_node_rpmmpmmppmmmppStage0Factors3_checked, bittt_node_rpmmpmmppmmmppStage0Factors4_checked]

def bittt_node_rpmmpmmppmmmppStage0CutData1 : List Cut := (bittt_node_rpmmpmmppmmmppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmmpmmppmmmppStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (96423) 250000)), ((mkRat (31947) 250000), (mkRat (128783) 200000)), ((mkRat (187033) 500000), (mkRat (907) 1000)), ((mkRat (788771) 1000000), 1), ((mkRat (401813) 1000000), (mkRat (11027) 12500)), ((mkRat (75011) 100000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (36503) 100000), (mkRat (441077) 500000)), ((mkRat (346531) 1000000), (mkRat (881877) 1000000))]
theorem bittt_node_rpmmpmmppmmmppStage0Cut1_checked : fastRefineBox (bittt_node_rpmmpmmppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0CutData1 = some bittt_node_rpmmpmmppmmmppStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmppStage0CutData2 : List Cut := (bittt_node_rpmmpmmppmmmppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmmpmmppmmmppStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (197429) 200000)), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (96423) 250000)), ((mkRat (31947) 250000), (mkRat (128783) 200000)), ((mkRat (187033) 500000), (mkRat (443209) 500000)), ((mkRat (795817) 1000000), 1), ((mkRat (465163) 1000000), (mkRat (11027) 12500)), ((mkRat (75011) 100000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (36503) 100000), (mkRat (813127) 1000000)), ((mkRat (346531) 1000000), (mkRat (881877) 1000000))]
theorem bittt_node_rpmmpmmppmmmppStage0Cut2_checked : fastRefineBox (bittt_node_rpmmpmmppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmppStage0CutBox1 bittt_node_rpmmpmmppmmmppStage0CutData2 = some bittt_node_rpmmpmmppmmmppStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmppStage0CutData3 : List Cut := (bittt_node_rpmmpmmppmmmppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmmpmmppmmmppStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (197429) 200000)), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (96423) 250000)), ((mkRat (31947) 250000), (mkRat (128783) 200000)), ((mkRat (46813) 125000), (mkRat (443209) 500000)), ((mkRat (795817) 1000000), 1), ((mkRat (465163) 1000000), (mkRat (11027) 12500)), ((mkRat (75011) 100000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (36503) 100000), (mkRat (25053) 31250)), ((mkRat (47801) 125000), (mkRat (431061) 500000))]
theorem bittt_node_rpmmpmmppmmmppStage0Cut3_checked : fastRefineBox (bittt_node_rpmmpmmppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmppStage0CutBox2 bittt_node_rpmmpmmppmmmppStage0CutData3 = some bittt_node_rpmmpmmppmmmppStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmppStage0CutData4 : List Cut := (bittt_node_rpmmpmmppmmmppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmmpmmppmmmppStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (197429) 200000)), ((mkRat (347) 500), (mkRat (197429) 200000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (96423) 250000)), ((mkRat (31947) 250000), (mkRat (62921) 100000)), ((mkRat (46813) 125000), (mkRat (443209) 500000)), ((mkRat (216989) 250000), 1), ((mkRat (465163) 1000000), (mkRat (11027) 12500)), ((mkRat (75011) 100000), (mkRat (441077) 500000)), ((mkRat (7029) 10000), 1), ((mkRat (76119) 200000), (mkRat (25053) 31250)), ((mkRat (47801) 125000), (mkRat (431061) 500000))]
theorem bittt_node_rpmmpmmppmmmppStage0Cut4_checked : fastRefineBox (bittt_node_rpmmpmmppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmppStage0CutBox3 bittt_node_rpmmpmmppmmmppStage0CutData4 = some bittt_node_rpmmpmmppmmmppStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmppStage0CutData5 : List Cut := (bittt_node_rpmmpmmppmmmppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmmpmmppmmmppStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (197429) 200000)), ((mkRat (347) 500), (mkRat (229227) 250000)), ((mkRat (94211) 1000000), (mkRat (91249) 226750)), ((mkRat (94211) 1000000), (mkRat (267683) 1000000)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (96423) 250000)), ((mkRat (31947) 250000), (mkRat (62921) 100000)), ((mkRat (46813) 125000), (mkRat (443209) 500000)), ((mkRat (216989) 250000), 1), ((mkRat (465163) 1000000), (mkRat (11027) 12500)), ((mkRat (759369) 1000000), (mkRat (441077) 500000)), ((mkRat (7029) 10000), 1), ((mkRat (76119) 200000), (mkRat (25053) 31250)), ((mkRat (47801) 125000), (mkRat (431061) 500000))]
theorem bittt_node_rpmmpmmppmmmppStage0Cut5_checked : fastRefineBox (bittt_node_rpmmpmmppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmppStage0CutBox4 bittt_node_rpmmpmmppmmmppStage0CutData5 = some bittt_node_rpmmpmmppmmmppStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmppStage0CutData6 : List Cut := (bittt_node_rpmmpmmppmmmppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmmpmmppmmmppStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (237911) 250000)), ((mkRat (347) 500), (mkRat (229227) 250000)), ((mkRat (94211) 1000000), (mkRat (91249) 226750)), ((mkRat (94211) 1000000), (mkRat (267683) 1000000)), ((mkRat (341293) 1000000), (mkRat (174749) 250000)), ((mkRat (6237) 50000), (mkRat (96423) 250000)), ((mkRat (31947) 250000), (mkRat (62921) 100000)), ((mkRat (46813) 125000), (mkRat (443209) 500000)), ((mkRat (216989) 250000), 1), ((mkRat (240347) 500000), (mkRat (176389) 200000)), ((mkRat (759369) 1000000), (mkRat (881973) 1000000)), ((mkRat (7029) 10000), 1), ((mkRat (76119) 200000), (mkRat (25053) 31250)), ((mkRat (47801) 125000), (mkRat (431061) 500000))]
theorem bittt_node_rpmmpmmppmmmppStage0Cut6_checked : fastRefineBox (bittt_node_rpmmpmmppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmppStage0CutBox5 bittt_node_rpmmpmmppmmmppStage0CutData6 = some bittt_node_rpmmpmmppmmmppStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmppStage0CutData7 : List Cut := (bittt_node_rpmmpmmppmmmppStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmmpmmppmmmppStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (179269) 200000)), ((mkRat (347) 500), (mkRat (229227) 250000)), ((mkRat (94211) 1000000), (mkRat (91249) 226750)), ((mkRat (114371) 1000000), (mkRat (267683) 1000000)), ((mkRat (206893) 500000), (mkRat (174749) 250000)), ((mkRat (6237) 50000), (mkRat (96423) 250000)), ((mkRat (31947) 250000), (mkRat (62921) 100000)), ((mkRat (46813) 125000), (mkRat (421679) 500000)), ((mkRat (216989) 250000), 1), ((mkRat (240347) 500000), (mkRat (176389) 200000)), ((mkRat (759369) 1000000), (mkRat (881973) 1000000)), ((mkRat (7029) 10000), 1), ((mkRat (76119) 200000), (mkRat (25053) 31250)), ((mkRat (402039) 1000000), (mkRat (431061) 500000))]
theorem bittt_node_rpmmpmmppmmmppStage0Cut7_checked : fastRefineBox (bittt_node_rpmmpmmppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmppStage0CutBox6 bittt_node_rpmmpmmppmmmppStage0CutData7 = some bittt_node_rpmmpmmppmmmppStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmppStage0CutData8 : List Cut := (bittt_node_rpmmpmmppmmmppStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmmpmmppmmmppStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (179269) 200000)), ((mkRat (347) 500), (mkRat (229227) 250000)), ((mkRat (94211) 1000000), (mkRat (91249) 226750)), ((mkRat (114371) 1000000), (mkRat (267683) 1000000)), ((mkRat (206893) 500000), (mkRat (174749) 250000)), ((mkRat (131983) 1000000), (mkRat (96423) 250000)), ((mkRat (16979) 125000), (mkRat (279127) 500000)), ((mkRat (46813) 125000), (mkRat (421679) 500000)), ((mkRat (216989) 250000), 1), ((mkRat (240347) 500000), (mkRat (176389) 200000)), ((mkRat (759369) 1000000), (mkRat (881973) 1000000)), ((mkRat (7029) 10000), 1), ((mkRat (76119) 200000), (mkRat (199743) 250000)), ((mkRat (402039) 1000000), (mkRat (859503) 1000000))]
theorem bittt_node_rpmmpmmppmmmppStage0Cut8_checked : fastRefineBox (bittt_node_rpmmpmmppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmppStage0CutBox7 bittt_node_rpmmpmmppmmmppStage0CutData8 = some bittt_node_rpmmpmmppmmmppStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmppStage0CutData9 : List Cut := (bittt_node_rpmmpmmppmmmppStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmmpmmppmmmppStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (179269) 200000)), ((mkRat (347) 500), (mkRat (179269) 200000)), ((mkRat (94211) 1000000), (mkRat (194001) 500000)), ((mkRat (114371) 1000000), (mkRat (267683) 1000000)), ((mkRat (206893) 500000), (mkRat (174749) 250000)), ((mkRat (131983) 1000000), (mkRat (96423) 250000)), ((mkRat (16979) 125000), (mkRat (279127) 500000)), ((mkRat (46927) 125000), (mkRat (421679) 500000)), ((mkRat (216989) 250000), 1), ((mkRat (240347) 500000), (mkRat (176389) 200000)), ((mkRat (759369) 1000000), (mkRat (881973) 1000000)), ((mkRat (7029) 10000), 1), ((mkRat (76119) 200000), (mkRat (96257) 125000)), ((mkRat (81753) 200000), (mkRat (859503) 1000000))]
theorem bittt_node_rpmmpmmppmmmppStage0Cut9_checked : fastRefineBox (bittt_node_rpmmpmmppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmppStage0CutBox8 bittt_node_rpmmpmmppmmmppStage0CutData9 = some bittt_node_rpmmpmmppmmmppStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmppStage0CutData10 : List Cut := (bittt_node_rpmmpmmppmmmppStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmmpmmppmmmppStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (179269) 200000)), ((mkRat (347) 500), (mkRat (179269) 200000)), ((mkRat (94211) 1000000), (mkRat (194001) 500000)), ((mkRat (114371) 1000000), (mkRat (267683) 1000000)), ((mkRat (206893) 500000), (mkRat (174749) 250000)), ((mkRat (131983) 1000000), (mkRat (359273) 1000000)), ((mkRat (16979) 125000), (mkRat (279127) 500000)), ((mkRat (46927) 125000), (mkRat (421679) 500000)), ((mkRat (877429) 1000000), 1), ((mkRat (240347) 500000), (mkRat (176389) 200000)), ((mkRat (759369) 1000000), (mkRat (44097) 50000)), ((mkRat (7029) 10000), 1), ((mkRat (405801) 1000000), (mkRat (96257) 125000)), ((mkRat (81753) 200000), (mkRat (859503) 1000000))]
theorem bittt_node_rpmmpmmppmmmppStage0Cut10_checked : fastRefineBox (bittt_node_rpmmpmmppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmppStage0CutBox9 bittt_node_rpmmpmmppmmmppStage0CutData10 = some bittt_node_rpmmpmmppmmmppStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmppStage0CutData11 : List Cut := (bittt_node_rpmmpmmppmmmppStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmmpmmppmmmppStage0CutBox11 : Box := [((mkRat (347) 500), (mkRat (179269) 200000)), ((mkRat (347) 500), (mkRat (179269) 200000)), ((mkRat (51877) 500000), (mkRat (194001) 500000)), ((mkRat (114371) 1000000), (mkRat (132623) 500000)), ((mkRat (206893) 500000), (mkRat (174749) 250000)), ((mkRat (131983) 1000000), (mkRat (359273) 1000000)), ((mkRat (16979) 125000), (mkRat (279127) 500000)), ((mkRat (46927) 125000), (mkRat (421679) 500000)), ((mkRat (877429) 1000000), 1), ((mkRat (240347) 500000), (mkRat (878839) 1000000)), ((mkRat (775037) 1000000), (mkRat (44097) 50000)), ((mkRat (14171) 20000), 1), ((mkRat (405801) 1000000), (mkRat (96257) 125000)), ((mkRat (81753) 200000), (mkRat (859503) 1000000))]
theorem bittt_node_rpmmpmmppmmmppStage0Cut11_checked : fastRefineBox (bittt_node_rpmmpmmppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmppStage0CutBox10 bittt_node_rpmmpmmppmmmppStage0CutData11 = some bittt_node_rpmmpmmppmmmppStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmppStage0CutData12 : List Cut := (bittt_node_rpmmpmmppmmmppStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmmpmmppmmmppStage0CutBox12 : Box := [((mkRat (347) 500), (mkRat (438333) 500000)), ((mkRat (347) 500), (mkRat (179269) 200000)), ((mkRat (51877) 500000), (mkRat (194001) 500000)), ((mkRat (114371) 1000000), (mkRat (132623) 500000)), ((mkRat (206893) 500000), (mkRat (10322) 15625)), ((mkRat (131983) 1000000), (mkRat (359273) 1000000)), ((mkRat (16979) 125000), (mkRat (279127) 500000)), ((mkRat (46927) 125000), (mkRat (421679) 500000)), ((mkRat (877429) 1000000), 1), ((mkRat (103431) 200000), (mkRat (439267) 500000)), ((mkRat (775037) 1000000), (mkRat (440007) 500000)), ((mkRat (14171) 20000), 1), ((mkRat (405801) 1000000), (mkRat (96257) 125000)), ((mkRat (81753) 200000), (mkRat (859503) 1000000))]
theorem bittt_node_rpmmpmmppmmmppStage0Cut12_checked : fastRefineBox (bittt_node_rpmmpmmppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmppStage0CutBox11 bittt_node_rpmmpmmppmmmppStage0CutData12 = some bittt_node_rpmmpmmppmmmppStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmppStage0CutData13 : List Cut := (bittt_node_rpmmpmmppmmmppStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmmpmmppmmmppStage0CutBox13 : Box := [((mkRat (347) 500), (mkRat (438333) 500000)), ((mkRat (347) 500), (mkRat (179269) 200000)), ((mkRat (51877) 500000), (mkRat (194001) 500000)), ((mkRat (68373) 500000), (mkRat (132623) 500000)), ((mkRat (212299) 500000), (mkRat (10322) 15625)), ((mkRat (131983) 1000000), (mkRat (359273) 1000000)), ((mkRat (16979) 125000), (mkRat (279127) 500000)), ((mkRat (46927) 125000), (mkRat (33489) 40000)), ((mkRat (877429) 1000000), 1), ((mkRat (103431) 200000), (mkRat (439267) 500000)), ((mkRat (775037) 1000000), (mkRat (440007) 500000)), ((mkRat (14171) 20000), 1), ((mkRat (405801) 1000000), (mkRat (96257) 125000)), ((mkRat (450217) 1000000), (mkRat (854411) 1000000))]
theorem bittt_node_rpmmpmmppmmmppStage0Cut13_checked : fastRefineBox (bittt_node_rpmmpmmppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmppStage0CutBox12 bittt_node_rpmmpmmppmmmppStage0CutData13 = some bittt_node_rpmmpmmppmmmppStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmppStage0CutData14 : List Cut := (bittt_node_rpmmpmmppmmmppStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmmpmmppmmmppStage0CutBox14 : Box := [((mkRat (347) 500), (mkRat (438333) 500000)), ((mkRat (347) 500), (mkRat (179269) 200000)), ((mkRat (51877) 500000), (mkRat (194001) 500000)), ((mkRat (68373) 500000), (mkRat (132623) 500000)), ((mkRat (212299) 500000), (mkRat (10322) 15625)), ((mkRat (137053) 1000000), (mkRat (359273) 1000000)), ((mkRat (9021) 62500), (mkRat (1011) 2000)), ((mkRat (75519) 200000), (mkRat (33489) 40000)), ((mkRat (877429) 1000000), 1), ((mkRat (103431) 200000), (mkRat (439267) 500000)), ((mkRat (775037) 1000000), (mkRat (440007) 500000)), ((mkRat (14171) 20000), 1), ((mkRat (405801) 1000000), (mkRat (756421) 1000000)), ((mkRat (450217) 1000000), (mkRat (854411) 1000000))]
theorem bittt_node_rpmmpmmppmmmppStage0Cut14_checked : fastRefineBox (bittt_node_rpmmpmmppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmppStage0CutBox13 bittt_node_rpmmpmmppmmmppStage0CutData14 = some bittt_node_rpmmpmmppmmmppStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmppStage0CutData15 : List Cut := (bittt_node_rpmmpmmppmmmppStage0.coordinate.updates.drop 70).take 5
def bittt_node_rpmmpmmppmmmppStage0CutBox15 : Box := [((mkRat (347) 500), (mkRat (438333) 500000)), ((mkRat (347) 500), (mkRat (438333) 500000)), ((mkRat (51877) 500000), (mkRat (372139) 1000000)), ((mkRat (68373) 500000), (mkRat (132623) 500000)), ((mkRat (212299) 500000), (mkRat (10322) 15625)), ((mkRat (137053) 1000000), (mkRat (168359) 500000)), ((mkRat (9021) 62500), (mkRat (1011) 2000)), ((mkRat (75519) 200000), (mkRat (33489) 40000)), ((mkRat (877429) 1000000), 1), ((mkRat (103431) 200000), (mkRat (439267) 500000)), ((mkRat (775037) 1000000), (mkRat (440007) 500000)), ((mkRat (14171) 20000), 1), ((mkRat (42293) 100000), (mkRat (756421) 1000000)), ((mkRat (450217) 1000000), (mkRat (854411) 1000000))]
theorem bittt_node_rpmmpmmppmmmppStage0Cut15_checked : fastRefineBox (bittt_node_rpmmpmmppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmppStage0CutBox14 bittt_node_rpmmpmmppmmmppStage0CutData15 = some bittt_node_rpmmpmmppmmmppStage0CutBox15 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmppStage0CutData16 : List Cut := (bittt_node_rpmmpmmppmmmppStage0.coordinate.updates.drop 75).take 4
def bittt_node_rpmmpmmppmmmppStage0CutBox16 : Box := [((mkRat (347) 500), (mkRat (438333) 500000)), ((mkRat (347) 500), (mkRat (438333) 500000)), ((mkRat (51877) 500000), (mkRat (372139) 1000000)), ((mkRat (68373) 500000), (mkRat (132623) 500000)), ((mkRat (212299) 500000), (mkRat (10322) 15625)), ((mkRat (137053) 1000000), (mkRat (168359) 500000)), ((mkRat (9021) 62500), (mkRat (1011) 2000)), ((mkRat (75519) 200000), (mkRat (33489) 40000)), ((mkRat (895071) 1000000), 1), ((mkRat (103431) 200000), (mkRat (874869) 1000000)), ((mkRat (775037) 1000000), (mkRat (439983) 500000)), ((mkRat (90101) 125000), 1), ((mkRat (42293) 100000), (mkRat (756421) 1000000)), ((mkRat (450217) 1000000), (mkRat (854411) 1000000))]
theorem bittt_node_rpmmpmmppmmmppStage0Cut16_checked : fastRefineBox (bittt_node_rpmmpmmppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmppStage0CutBox15 bittt_node_rpmmpmmppmmmppStage0CutData16 = some bittt_node_rpmmpmmppmmmppStage0CutBox16 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmmppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0.coordinate.updates = some bittt_node_rpmmpmmppmmmppStage0.coordinate.final := by
  let chunks := bittt_node_rpmmpmmppmmmppStage0CutData1 ++ (bittt_node_rpmmpmmppmmmppStage0CutData2 ++ (bittt_node_rpmmpmmppmmmppStage0CutData3 ++ (bittt_node_rpmmpmmppmmmppStage0CutData4 ++ (bittt_node_rpmmpmmppmmmppStage0CutData5 ++ (bittt_node_rpmmpmmppmmmppStage0CutData6 ++ (bittt_node_rpmmpmmppmmmppStage0CutData7 ++ (bittt_node_rpmmpmmppmmmppStage0CutData8 ++ (bittt_node_rpmmpmmppmmmppStage0CutData9 ++ (bittt_node_rpmmpmmppmmmppStage0CutData10 ++ (bittt_node_rpmmpmmppmmmppStage0CutData11 ++ (bittt_node_rpmmpmmppmmmppStage0CutData12 ++ (bittt_node_rpmmpmmppmmmppStage0CutData13 ++ (bittt_node_rpmmpmmppmmmppStage0CutData14 ++ (bittt_node_rpmmpmmppmmmppStage0CutData15 ++ (bittt_node_rpmmpmmppmmmppStage0CutData16)))))))))))))))
  have hUpdates : chunks = bittt_node_rpmmpmmppmmmppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmmpmmppmmmppStage0CutBox16 = bittt_node_rpmmpmmppmmmppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmmpmmppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmppStage0Input updates = some bittt_node_rpmmpmmppmmmppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmmpmmppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmmpmmppmmmppStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmppStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmppStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmppStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmppStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmppStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmppStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmppStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmppStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmppStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmppStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmppStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmppStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmppStage0Cut14_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmppStage0Cut15_checked (bittt_node_rpmmpmmppmmmppStage0Cut16_checked)))))))))))))))))

theorem bittt_node_rpmmpmmppmmmppStage0Coordinate_checked :
    bittt_node_rpmmpmmppmmmppStage0.coordinate.check .bittt bittt_node_rpmmpmmppmmmppStage0Input bittt_node_rpmmpmmppmmmppStage0Facts5 bittt_node_rpmmpmmppmmmppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmmppmmmppStage0Factors_checked bittt_node_rpmmpmmppmmmppStage0Cuts_checked

theorem bittt_node_rpmmpmmppmmmppStage0_checked : bittt_node_rpmmpmmppmmmppStage0.check .bittt bittt_node_rpmmpmmppmmmppStage0Input (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmmppmmmppStage0Signs_checked bittt_node_rpmmpmmppmmmppStage0Area_checked (bittt_node_rpmmpmmppmmmppStage0Records_eq ▸ bittt_node_rpmmpmmppmmmppStage0Coordinate_checked)

def bittt_node_rpmmpmmppmmmppStage1Input : Box := [((mkRat (347) 500), (mkRat (438333) 500000)), ((mkRat (347) 500), (mkRat (438333) 500000)), ((mkRat (51877) 500000), (mkRat (372139) 1000000)), ((mkRat (68373) 500000), (mkRat (132623) 500000)), ((mkRat (212299) 500000), (mkRat (10322) 15625)), ((mkRat (137053) 1000000), (mkRat (168359) 500000)), ((mkRat (9021) 62500), (mkRat (1011) 2000)), ((mkRat (75519) 200000), (mkRat (33489) 40000)), ((mkRat (895071) 1000000), 1), ((mkRat (103431) 200000), (mkRat (874869) 1000000)), ((mkRat (775037) 1000000), (mkRat (439983) 500000)), ((mkRat (90101) 125000), 1), ((mkRat (42293) 100000), (mkRat (756421) 1000000)), ((mkRat (450217) 1000000), (mkRat (854411) 1000000))]

def bittt_node_rpmmpmmppmmmppStage1Facts0 : List SFact := (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))

def bittt_node_rpmmpmmppmmmppStage1SignData1 : List SignStep := (bittt_node_rpmmpmmppmmmppStage1.signs.drop 0).take 8
def bittt_node_rpmmpmmppmmmppStage1Facts1 : List SFact := bittt_node_rpmmpmmppmmmppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmppStage1Facts0
theorem bittt_node_rpmmpmmppmmmppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts0 bittt_node_rpmmpmmppmmmppStage1SignData1 = some bittt_node_rpmmpmmppmmmppStage1Facts1 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmppStage1SignData2 : List SignStep := (bittt_node_rpmmpmmppmmmppStage1.signs.drop 8).take 8
def bittt_node_rpmmpmmppmmmppStage1Facts2 : List SFact := bittt_node_rpmmpmmppmmmppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmppStage1Facts1
theorem bittt_node_rpmmpmmppmmmppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts1 bittt_node_rpmmpmmppmmmppStage1SignData2 = some bittt_node_rpmmpmmppmmmppStage1Facts2 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmppStage1SignData3 : List SignStep := (bittt_node_rpmmpmmppmmmppStage1.signs.drop 16).take 8
def bittt_node_rpmmpmmppmmmppStage1Facts3 : List SFact := bittt_node_rpmmpmmppmmmppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmppStage1Facts2
theorem bittt_node_rpmmpmmppmmmppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts2 bittt_node_rpmmpmmppmmmppStage1SignData3 = some bittt_node_rpmmpmmppmmmppStage1Facts3 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmppStage1SignData4 : List SignStep := (bittt_node_rpmmpmmppmmmppStage1.signs.drop 24).take 8
def bittt_node_rpmmpmmppmmmppStage1Facts4 : List SFact := bittt_node_rpmmpmmppmmmppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmppStage1Facts3
theorem bittt_node_rpmmpmmppmmmppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts3 bittt_node_rpmmpmmppmmmppStage1SignData4 = some bittt_node_rpmmpmmppmmmppStage1Facts4 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmppStage1SignData5 : List SignStep := (bittt_node_rpmmpmmppmmmppStage1.signs.drop 32).take 7
def bittt_node_rpmmpmmppmmmppStage1Facts5 : List SFact := bittt_node_rpmmpmmppmmmppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmppStage1Facts4
theorem bittt_node_rpmmpmmppmmmppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts4 bittt_node_rpmmpmmppmmmppStage1SignData5 = some bittt_node_rpmmpmmppmmmppStage1Facts5 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts0 bittt_node_rpmmpmmppmmmppStage1.signs = some bittt_node_rpmmpmmppmmmppStage1Facts5 := by
  let chunks := bittt_node_rpmmpmmppmmmppStage1SignData1 ++ (bittt_node_rpmmpmmppmmmppStage1SignData2 ++ (bittt_node_rpmmpmmppmmmppStage1SignData3 ++ (bittt_node_rpmmpmmppmmmppStage1SignData4 ++ (bittt_node_rpmmpmmppmmmppStage1SignData5))))
  have hSteps : chunks = bittt_node_rpmmpmmppmmmppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts0 steps = some bittt_node_rpmmpmmppmmmppStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rpmmpmmppmmmppStage1Signs1_checked (replaySigns_compose bittt_node_rpmmpmmppmmmppStage1Signs2_checked (replaySigns_compose bittt_node_rpmmpmmppmmmppStage1Signs3_checked (replaySigns_compose bittt_node_rpmmpmmppmmmppStage1Signs4_checked (bittt_node_rpmmpmmppmmmppStage1Signs5_checked)))))

theorem bittt_node_rpmmpmmppmmmppStage1Seeds0_checked :
    (listSlice bittt_node_rpmmpmmppmmmppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage1Seeds1_checked :
    (listSlice bittt_node_rpmmpmmppmmmppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage1Seeds2_checked :
    (listSlice bittt_node_rpmmpmmppmmmppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage1Seeds3_checked :
    (listSlice bittt_node_rpmmpmmppmmmppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage1Seeds4_checked :
    (listSlice bittt_node_rpmmpmmppmmmppStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage1Seeds5_checked :
    (listSlice bittt_node_rpmmpmmppmmmppStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage1Seeds6_checked :
    (listSlice bittt_node_rpmmpmmppmmmppStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage1Seeds7_checked :
    (listSlice bittt_node_rpmmpmmppmmmppStage1.area.seeds (56,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage1Seeds_checked : bittt_node_rpmmpmmppmmmppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmppStage1Seeds0_checked, bittt_node_rpmmpmmppmmmppStage1Seeds1_checked, bittt_node_rpmmpmmppmmmppStage1Seeds2_checked, bittt_node_rpmmpmmppmmmppStage1Seeds3_checked, bittt_node_rpmmpmmppmmmppStage1Seeds4_checked, bittt_node_rpmmpmmppmmmppStage1Seeds5_checked, bittt_node_rpmmpmmppmmmppStage1Seeds6_checked, bittt_node_rpmmpmmppmmmppStage1Seeds7_checked]

def bittt_node_rpmmpmmppmmmppStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨15, true, ((mkRat (73667753) 250000000))⟩,
    ⟨18, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (14675671) 50000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨25, true, ((mkRat (47557391) 500000000))⟩,
    ⟨34, true, ((mkRat (450645809403) 500000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (196669166363) 500000000000))⟩,
    ⟨45, true, ((mkRat (83821224343) 250000000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (44137850041) 250000000000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨128, true, ((mkRat (347) 500))⟩,
    ⟨134, true, ((mkRat (96163024571) 500000000000))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨158, true, ((mkRat (347) 500))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (4669281767) 25000000000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (192135818889) 250000000000))⟩,
    ⟨13, false, ((mkRat (438333) 500000))⟩,
    ⟨14, false, ((mkRat (58133037459) 250000000000))⟩,
    ⟨18, false, ((mkRat (192859068339) 250000000000))⟩,
    ⟨24, false, ((mkRat (438333) 500000))⟩,
    ⟨34, false, ((mkRat (246453013879) 250000000000))⟩,
    ⟨38, false, ((mkRat (459793405551) 500000000000))⟩,
    ⟨45, false, ((mkRat (320933275231) 500000000000))⟩,
    ⟨47, false, ((mkRat (92928112237) 100000000000))⟩,
    ⟨48, false, ((mkRat (48837399327) 62500000000))⟩,
    ⟨124, false, ((mkRat (11308513) 25000000))⟩,
    ⟨128, false, ((mkRat (4397794989) 5000000000))⟩,
    ⟨138, false, ((mkRat (206349102909) 250000000000))⟩,
    ⟨145, false, ((mkRat (174937005981) 500000000000))⟩,
    ⟨148, false, ((mkRat (16600231827) 62500000000))⟩,
    ⟨157, false, ((mkRat (369424998697) 500000000000))⟩,
    ⟨158, false, ((mkRat (73230972023) 100000000000))⟩,
    ⟨348, false, ((mkRat (16652698803) 25000000000))⟩,
    ⟨12, true, ((mkRat (96557) 200000))⟩,
    ⟨19, false, ((mkRat (585437) 1000000))⟩,
    ⟨25, true, ((mkRat (97101) 1000000))⟩,
    ⟨468, true, ((mkRat (140977) 1000000))⟩,
    ⟨489, true, ((mkRat (779) 8000))⟩,
    ⟨58, true, ((mkRat (24889) 200000))⟩,
    ⟨245, true, ((mkRat (154807) 1000000))⟩,
    ⟨258, true, ((mkRat (188971) 1000000))⟩,
    ⟨358, true, ((mkRat (40041) 250000))⟩,
    ⟨56, true, ((mkRat (187313) 1000000))⟩,
    ⟨357, true, ((mkRat (57869) 500000))⟩,
    ⟨379, true, ((mkRat (101179) 1000000))⟩,
    ⟨246, true, ((mkRat (32509) 250000))⟩,
    ⟨389, true, ((mkRat (29471) 200000))⟩,
    ⟨58, true, ((mkRat (108617) 500000))⟩,
    ⟨37, true, ((mkRat (150869) 500000))⟩,
    ⟨38, true, ((mkRat (235199) 500000))⟩,
    ⟨45, true, ((mkRat (373313) 1000000))⟩,
    ⟨124, true, ((mkRat (79009) 250000))⟩,
    ⟨458, true, ((mkRat (3497) 8000))⟩,
    ⟨347, true, ((mkRat (287179) 1000000))⟩,
    ⟨348, true, ((mkRat (33773) 100000))⟩,
    ⟨148, true, ((mkRat (97147) 1000000))⟩,
    ⟨345, true, ((mkRat (54787) 200000))⟩,
    ⟨589, true, ((mkRat (109853) 1000000))⟩,
    ⟨357, true, ((mkRat (151367) 1000000))⟩,
    ⟨358, true, ((mkRat (186749) 1000000))⟩,
    ⟨25, true, ((mkRat (6293) 62500))⟩,
    ⟨45, false, ((mkRat (309439) 500000))⟩,
    ⟨58, false, ((mkRat (63979) 125000))⟩,
    ⟨158, false, ((mkRat (723371) 1000000))⟩,
    ⟨346, true, ((mkRat (176603) 1000000))⟩,
    ⟨468, true, ((mkRat (21247) 125000))⟩,
    ⟨379, true, ((mkRat (71061) 500000))⟩,
    ⟨36, true, ((mkRat (467603) 1000000))⟩,
    ⟨12, true, ((mkRat (488359) 1000000))⟩,
    ⟨37, true, ((mkRat (337367) 1000000))⟩,
    ⟨38, true, ((mkRat (496983) 1000000))⟩,
    ⟨347, true, ((mkRat (164061) 500000))⟩,
    ⟨458, true, ((mkRat (224057) 500000))⟩,
    ⟨245, true, ((mkRat (9921) 62500))⟩,
    ⟨258, true, ((mkRat (99983) 500000))⟩,
    ⟨358, true, ((mkRat (97011) 500000))⟩,
    ⟨56, true, ((mkRat (98139) 500000))⟩,
    ⟨246, true, ((mkRat (27357) 200000))⟩,
    ⟨389, true, ((mkRat (158387) 1000000))⟩,
    ⟨26, false, ((mkRat (646881) 1000000))⟩,
    ⟨38, true, ((mkRat (7879) 15625))⟩,
    ⟨45, true, ((mkRat (191139) 500000))⟩,
    ⟨124, true, ((mkRat (64557) 200000))⟩,
    ⟨348, true, ((mkRat (174381) 500000))⟩,
    ⟨357, true, ((mkRat (164251) 1000000))⟩,
    ⟨358, true, ((mkRat (4921) 25000))⟩,
    ⟨345, true, ((mkRat (141937) 500000))⟩,
    ⟨25, true, ((mkRat (50767) 500000))⟩,
    ⟨45, false, ((mkRat (608939) 1000000))⟩,
    ⟨58, false, ((mkRat (3141) 6250))⟩,
    ⟨158, false, ((mkRat (722827) 1000000))⟩,
    ⟨345, false, ((mkRat (102107) 200000))⟩,
    ⟨346, true, ((mkRat (45251) 250000))⟩,
    ⟨468, true, ((mkRat (43607) 250000))⟩,
    ⟨379, true, ((mkRat (30287) 200000))⟩,
    ⟨12, true, ((mkRat (97841) 200000))⟩,
    ⟨37, true, ((mkRat (350251) 1000000))⟩,
    ⟨38, true, ((mkRat (253537) 500000))⟩,
    ⟨347, true, ((mkRat (67487) 200000))⟩,
    ⟨134, true, ((mkRat (217993) 1000000))⟩,
    ⟨458, true, ((mkRat (225653) 500000))⟩,
    ⟨245, true, ((mkRat (159451) 1000000))⟩,
    ⟨258, true, ((mkRat (50259) 250000))⟩,
    ⟨56, true, ((mkRat (39659) 200000))⟩,
    ⟨246, true, ((mkRat (68799) 500000))⟩,
    ⟨389, true, ((mkRat (160669) 1000000))⟩,
    ⟨26, false, ((mkRat (161517) 250000))⟩,
    ⟨45, true, ((mkRat (76859) 200000))⟩,
    ⟨124, true, ((mkRat (161799) 500000))⟩,
    ⟨348, true, ((mkRat (87761) 250000))⟩,
    ⟨357, true, ((mkRat (168099) 1000000))⟩,
    ⟨358, true, ((mkRat (198199) 1000000))⟩,
    ⟨345, true, ((mkRat (286457) 1000000))⟩,
    ⟨25, true, ((mkRat (25431) 250000))⟩,
    ⟨45, false, ((mkRat (151589) 250000))⟩,
    ⟨58, false, ((mkRat (500151) 1000000))⟩,
    ⟨135, false, ((mkRat (431651) 1000000))⟩,
    ⟨158, false, ((mkRat (361343) 500000))⟩,
    ⟨346, true, ((mkRat (182171) 1000000))⟩,
    ⟨468, true, ((mkRat (175661) 1000000))⟩,
    ⟨379, true, ((mkRat (154149) 1000000))⟩,
    ⟨12, true, ((mkRat (97879) 200000))⟩,
    ⟨37, true, ((mkRat (354099) 1000000))⟩,
    ⟨38, true, ((mkRat (508433) 1000000))⟩,
    ⟨347, true, ((mkRat (340149) 1000000))⟩,
    ⟨458, true, ((mkRat (90427) 200000))⟩,
    ⟨245, true, ((mkRat (79769) 500000))⟩,
    ⟨258, true, ((mkRat (10059) 50000))⟩,
    ⟨56, true, ((mkRat (49687) 250000))⟩,
    ⟨246, true, ((mkRat (68901) 500000))⟩,
    ⟨389, true, ((mkRat (2521) 15625))⟩,
    ⟨26, false, ((mkRat (80733) 125000))⟩,
    ⟨45, true, ((mkRat (96187) 250000))⟩,
    ⟨124, true, ((mkRat (161901) 500000))⟩,
    ⟨138, true, ((mkRat (115137) 250000))⟩,
    ⟨348, true, ((mkRat (351719) 1000000))⟩,
    ⟨357, true, ((mkRat (169193) 1000000))⟩,
    ⟨358, true, ((mkRat (99311) 500000))⟩,
    ⟨345, true, ((mkRat (57427) 200000))⟩,
    ⟨25, true, ((mkRat (101767) 1000000))⟩,
    ⟨45, false, ((mkRat (302839) 500000))⟩,
    ⟨58, false, ((mkRat (249759) 500000))⟩,
    ⟨158, false, ((mkRat (722649) 1000000))⟩,
    ⟨346, true, ((mkRat (182479) 1000000))⟩,
    ⟨468, true, ((mkRat (35197) 200000))⟩,
    ⟨379, true, ((mkRat (19369) 125000))⟩,
    ⟨12, true, ((mkRat (244719) 500000))⟩,
    ⟨37, true, ((mkRat (355193) 1000000))⟩,
    ⟨38, true, ((mkRat (63607) 125000))⟩,
    ⟨347, true, ((mkRat (42619) 125000))⟩,
    ⟨135, true, ((mkRat (47) 250))⟩,
    ⟨458, true, ((mkRat (452353) 1000000))⟩,
    ⟨245, true, ((mkRat (159559) 1000000))⟩,
    ⟨258, true, ((mkRat (8049) 40000))⟩,
    ⟨56, true, ((mkRat (3977) 20000))⟩,
    ⟨246, true, ((mkRat (137857) 1000000))⟩,
    ⟨389, true, ((mkRat (161539) 1000000))⟩,
    ⟨26, false, ((mkRat (645809) 1000000))⟩,
    ⟨45, true, ((mkRat (7697) 20000))⟩,
    ⟨124, true, ((mkRat (323857) 1000000))⟩,
    ⟨348, true, ((mkRat (175957) 500000))⟩,
    ⟨357, true, ((mkRat (5297) 31250))⟩,
    ⟨358, true, ((mkRat (24843) 125000))⟩,
    ⟨345, true, ((mkRat (287313) 1000000))⟩,
    ⟨25, true, ((mkRat (101777) 1000000))⟩,
    ⟨45, false, ((mkRat (1211) 2000))⟩,
    ⟨58, false, ((mkRat (62419) 125000))⟩,
    ⟨158, false, ((mkRat (722639) 1000000))⟩,
    ⟨346, true, ((mkRat (1141) 6250))⟩,
    ⟨468, true, ((mkRat (17607) 100000))⟩,
    ⟨379, true, ((mkRat (9699) 62500))⟩,
    ⟨159, true, ((mkRat (140357) 500000))⟩,
    ⟨12, true, ((mkRat (61181) 125000))⟩,
    ⟨37, true, ((mkRat (22219) 62500))⟩,
    ⟨38, true, ((mkRat (254489) 500000))⟩,
    ⟨347, true, ((mkRat (5331) 15625))⟩,
    ⟨19, true, ((mkRat (307511) 1000000))⟩,
    ⟨458, true, ((mkRat (452411) 1000000))⟩,
    ⟨245, true, ((mkRat (31913) 200000))⟩,
    ⟨258, true, ((mkRat (100619) 500000))⟩,
    ⟨56, true, ((mkRat (198873) 1000000))⟩,
    ⟨246, true, ((mkRat (137871) 1000000))⟩,
    ⟨389, true, ((mkRat (32319) 200000))⟩,
    ⟨26, false, ((mkRat (129159) 200000))⟩,
    ⟨28, true, ((mkRat (520249) 1000000))⟩,
    ⟨45, true, ((mkRat (384873) 1000000))⟩,
    ⟨124, true, ((mkRat (323871) 1000000))⟩,
    ⟨348, true, ((mkRat (35197) 100000))⟩,
    ⟨289, true, ((mkRat (146383) 1000000))⟩,
    ⟨357, true, ((mkRat (21199) 125000))⟩,
    ⟨358, true, ((mkRat (99389) 500000))⟩,
    ⟨345, true, ((mkRat (898) 3125))⟩,
    ⟨25, true, ((mkRat (101779) 1000000))⟩,
    ⟨45, false, ((mkRat (605453) 1000000))⟩,
    ⟨58, false, ((mkRat (124827) 250000))⟩,
    ⟨158, false, ((mkRat (180659) 250000))⟩,
    ⟨346, true, ((mkRat (182581) 1000000))⟩,
    ⟨468, true, ((mkRat (176093) 1000000))⟩,
    ⟨379, true, ((mkRat (621) 4000))⟩,
    ⟨568, true, ((mkRat (304727) 1000000))⟩,
    ⟨16, true, ((mkRat (127237) 1000000))⟩,
    ⟨12, true, ((mkRat (9789) 20000))⟩,
    ⟨37, true, ((mkRat (44449) 125000))⟩,
    ⟨38, true, ((mkRat (127253) 250000))⟩,
    ⟨347, true, ((mkRat (273) 800))⟩,
    ⟨458, true, ((mkRat (226213) 500000))⟩,
    ⟨245, true, ((mkRat (159567) 1000000))⟩,
    ⟨258, true, ((mkRat (100621) 500000))⟩,
    ⟨56, true, ((mkRat (198879) 1000000))⟩,
    ⟨246, true, ((mkRat (1103) 8000))⟩,
    ⟨389, true, ((mkRat (161611) 1000000))⟩,
    ⟨26, false, ((mkRat (645791) 1000000))⟩,
    ⟨45, true, ((mkRat (384879) 1000000))⟩,
    ⟨348, true, ((mkRat (175993) 500000))⟩,
    ⟨358, true, ((mkRat (49697) 250000))⟩,
    ⟨345, true, ((mkRat (71843) 250000))⟩,
    ⟨45, false, ((mkRat (605441) 1000000))⟩,
    ⟨58, false, ((mkRat (499297) 1000000))⟩,
    ⟨346, true, ((mkRat (182587) 1000000))⟩,
    ⟨468, true, ((mkRat (176099) 1000000))⟩,
    ⟨38, true, ((mkRat (254511) 500000))⟩,
    ⟨458, true, ((mkRat (452429) 1000000))⟩,
    ⟨258, true, ((mkRat (201243) 1000000))⟩,
    ⟨56, true, ((mkRat (1243) 6250))⟩,
    ⟨246, true, ((mkRat (34469) 250000))⟩,
    ⟨26, false, ((mkRat (64579) 100000))⟩,
    ⟨26, true, ((mkRat (393659) 1000000))⟩,
    ⟨45, true, ((mkRat (4811) 12500))⟩,
    ⟨345, true, ((mkRat (17961) 62500))⟩,
    ⟨45, false, ((mkRat (605437) 1000000))⟩,
    ⟨58, false, ((mkRat (499293) 1000000))⟩,
    ⟨468, true, ((mkRat (1761) 10000))⟩,
    ⟨458, true, ((mkRat (452431) 1000000))⟩,
    ⟨246, true, ((mkRat (137877) 1000000))⟩,
    ⟨15, false, ((mkRat (55897) 100000))⟩,
    ⟨124, true, ((mkRat (323877) 1000000))⟩,
    ⟨468, true, ((mkRat (176101) 1000000))⟩,
    ⟨16, false, ((mkRat (16181) 50000))⟩]
theorem bittt_node_rpmmpmmppmmmppStage1Records_eq : bittt_node_rpmmpmmppmmmppStage1Records = bittt_node_rpmmpmmppmmmppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmmppmmmppStage1Area0_checked :
    bittt_node_rpmmpmmppmmmppStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts5 bittt_node_rpmmpmmppmmmppStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage1Area1_checked :
    bittt_node_rpmmpmmppmmmppStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts5 bittt_node_rpmmpmmppmmmppStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage1Area2_checked :
    bittt_node_rpmmpmmppmmmppStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts5 bittt_node_rpmmpmmppmmmppStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage1Area3_checked :
    bittt_node_rpmmpmmppmmmppStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts5 bittt_node_rpmmpmmppmmmppStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage1Area4_checked :
    bittt_node_rpmmpmmppmmmppStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts5 bittt_node_rpmmpmmppmmmppStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage1Area5_checked :
    bittt_node_rpmmpmmppmmmppStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts5 bittt_node_rpmmpmmppmmmppStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage1Area6_checked :
    bittt_node_rpmmpmmppmmmppStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts5 bittt_node_rpmmpmmppmmmppStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage1Area7_checked :
    bittt_node_rpmmpmmppmmmppStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts5 bittt_node_rpmmpmmppmmmppStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage1Area8_checked :
    bittt_node_rpmmpmmppmmmppStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts5 bittt_node_rpmmpmmppmmmppStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage1Area9_checked :
    bittt_node_rpmmpmmppmmmppStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts5 bittt_node_rpmmpmmppmmmppStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage1Area10_checked :
    bittt_node_rpmmpmmppmmmppStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts5 bittt_node_rpmmpmmppmmmppStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage1Area11_checked :
    bittt_node_rpmmpmmppmmmppStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts5 bittt_node_rpmmpmmppmmmppStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage1Area12_checked :
    bittt_node_rpmmpmmppmmmppStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts5 bittt_node_rpmmpmmppmmmppStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage1Area13_checked :
    bittt_node_rpmmpmmppmmmppStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts5 bittt_node_rpmmpmmppmmmppStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage1Area14_checked :
    bittt_node_rpmmpmmppmmmppStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts5 bittt_node_rpmmpmmppmmmppStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage1Area15_checked :
    bittt_node_rpmmpmmppmmmppStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts5 bittt_node_rpmmpmmppmmmppStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage1Area16_checked :
    bittt_node_rpmmpmmppmmmppStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts5 bittt_node_rpmmpmmppmmmppStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage1Area17_checked :
    bittt_node_rpmmpmmppmmmppStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts5 bittt_node_rpmmpmmppmmmppStage1Records (204,1) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage1Area_checked :
    bittt_node_rpmmpmmppmmmppStage1.area.check .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmmppmmmppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 1)] bittt_node_rpmmpmmppmmmppStage1Records_eq (by decide +kernel) bittt_node_rpmmpmmppmmmppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmppStage1Area0_checked, bittt_node_rpmmpmmppmmmppStage1Area1_checked, bittt_node_rpmmpmmppmmmppStage1Area2_checked, bittt_node_rpmmpmmppmmmppStage1Area3_checked, bittt_node_rpmmpmmppmmmppStage1Area4_checked, bittt_node_rpmmpmmppmmmppStage1Area5_checked, bittt_node_rpmmpmmppmmmppStage1Area6_checked, bittt_node_rpmmpmmppmmmppStage1Area7_checked, bittt_node_rpmmpmmppmmmppStage1Area8_checked, bittt_node_rpmmpmmppmmmppStage1Area9_checked, bittt_node_rpmmpmmppmmmppStage1Area10_checked, bittt_node_rpmmpmmppmmmppStage1Area11_checked, bittt_node_rpmmpmmppmmmppStage1Area12_checked, bittt_node_rpmmpmmppmmmppStage1Area13_checked, bittt_node_rpmmpmmppmmmppStage1Area14_checked, bittt_node_rpmmpmmppmmmppStage1Area15_checked, bittt_node_rpmmpmmppmmmppStage1Area16_checked, bittt_node_rpmmpmmppmmmppStage1Area17_checked]

theorem bittt_node_rpmmpmmppmmmppStage1Factors0_checked :
    (listSlice bittt_node_rpmmpmmppmmmppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts5 bittt_node_rpmmpmmppmmmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage1Factors1_checked :
    (listSlice bittt_node_rpmmpmmppmmmppStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts5 bittt_node_rpmmpmmppmmmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage1Factors2_checked :
    (listSlice bittt_node_rpmmpmmppmmmppStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts5 bittt_node_rpmmpmmppmmmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage1Factors3_checked :
    (listSlice bittt_node_rpmmpmmppmmmppStage1.coordinate.factors (24,7)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts5 bittt_node_rpmmpmmppmmmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage1Factors_checked : bittt_node_rpmmpmmppmmmppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts5 bittt_node_rpmmpmmppmmmppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmppStage1Factors0_checked, bittt_node_rpmmpmmppmmmppStage1Factors1_checked, bittt_node_rpmmpmmppmmmppStage1Factors2_checked, bittt_node_rpmmpmmppmmmppStage1Factors3_checked]

def bittt_node_rpmmpmmppmmmppStage1CutData1 : List Cut := (bittt_node_rpmmpmmppmmmppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmmpmmppmmmppStage1CutBox1 : Box := [((mkRat (394333) 500000), (mkRat (438333) 500000)), ((mkRat (347) 500), (mkRat (438333) 500000)), ((mkRat (106083) 1000000), (mkRat (372139) 1000000)), ((mkRat (68373) 500000), (mkRat (257997) 1000000)), ((mkRat (212299) 500000), (mkRat (10322) 15625)), ((mkRat (137053) 1000000), (mkRat (168359) 500000)), ((mkRat (9021) 62500), (mkRat (1011) 2000)), ((mkRat (75519) 200000), (mkRat (33489) 40000)), ((mkRat (895071) 1000000), 1), ((mkRat (103431) 200000), (mkRat (874869) 1000000)), ((mkRat (792567) 1000000), (mkRat (439983) 500000)), ((mkRat (382543) 500000), 1), ((mkRat (42293) 100000), (mkRat (756421) 1000000)), ((mkRat (450217) 1000000), (mkRat (854411) 1000000))]
theorem bittt_node_rpmmpmmppmmmppStage1Cut1_checked : fastRefineBox (bittt_node_rpmmpmmppmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1CutData1 = some bittt_node_rpmmpmmppmmmppStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmppStage1CutData2 : List Cut := (bittt_node_rpmmpmmppmmmppStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmmpmmppmmmppStage1CutBox2 : Box := [((mkRat (394333) 500000), (mkRat (438333) 500000)), ((mkRat (347) 500), (mkRat (438333) 500000)), ((mkRat (106083) 1000000), (mkRat (372139) 1000000)), ((mkRat (175749) 1000000), (mkRat (257997) 1000000)), ((mkRat (212299) 500000), (mkRat (10322) 15625)), ((mkRat (137053) 1000000), (mkRat (168359) 500000)), ((mkRat (9021) 62500), (mkRat (1011) 2000)), ((mkRat (75519) 200000), (mkRat (33489) 40000)), ((mkRat (899133) 1000000), 1), ((mkRat (27721) 50000), (mkRat (867763) 1000000)), ((mkRat (792567) 1000000), (mkRat (879031) 1000000)), ((mkRat (382543) 500000), 1), ((mkRat (42293) 100000), (mkRat (756421) 1000000)), ((mkRat (450217) 1000000), (mkRat (854411) 1000000))]
theorem bittt_node_rpmmpmmppmmmppStage1Cut2_checked : fastRefineBox (bittt_node_rpmmpmmppmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmppStage1CutBox1 bittt_node_rpmmpmmppmmmppStage1CutData2 = some bittt_node_rpmmpmmppmmmppStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmppStage1CutData3 : List Cut := (bittt_node_rpmmpmmppmmmppStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmmpmmppmmmppStage1CutBox3 : Box := [((mkRat (394333) 500000), (mkRat (424957) 500000)), ((mkRat (347) 500), (mkRat (438333) 500000)), ((mkRat (106083) 1000000), (mkRat (372139) 1000000)), ((mkRat (222699) 1000000), (mkRat (257997) 1000000)), ((mkRat (262347) 500000), (mkRat (63353) 100000)), ((mkRat (137053) 1000000), (mkRat (56551) 250000)), ((mkRat (9021) 62500), (mkRat (1011) 2000)), ((mkRat (75519) 200000), (mkRat (33489) 40000)), ((mkRat (899133) 1000000), 1), ((mkRat (27721) 50000), (mkRat (867763) 1000000)), ((mkRat (792567) 1000000), (mkRat (879031) 1000000)), ((mkRat (382543) 500000), 1), ((mkRat (42293) 100000), (mkRat (756421) 1000000)), ((mkRat (450217) 1000000), (mkRat (854411) 1000000))]
theorem bittt_node_rpmmpmmppmmmppStage1Cut3_checked : fastRefineBox (bittt_node_rpmmpmmppmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmppStage1CutBox2 bittt_node_rpmmpmmppmmmppStage1CutData3 = some bittt_node_rpmmpmmppmmmppStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmppStage1CutData4 : List Cut := (bittt_node_rpmmpmmppmmmppStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmmpmmppmmmppStage1CutBox4 : Box := [((mkRat (394333) 500000), (mkRat (424957) 500000)), ((mkRat (347) 500), (mkRat (438333) 500000)), ((mkRat (106083) 1000000), (mkRat (372139) 1000000)), ((mkRat (222699) 1000000), (mkRat (257997) 1000000)), ((mkRat (262347) 500000), (mkRat (63353) 100000)), ((mkRat (137053) 1000000), (mkRat (56551) 250000)), ((mkRat (29941) 200000), (mkRat (410339) 1000000)), ((mkRat (449041) 1000000), (mkRat (759737) 1000000)), ((mkRat (899133) 1000000), 1), ((mkRat (27721) 50000), (mkRat (867763) 1000000)), ((mkRat (792567) 1000000), (mkRat (879031) 1000000)), ((mkRat (382543) 500000), 1), ((mkRat (42293) 100000), (mkRat (756421) 1000000)), ((mkRat (450217) 1000000), (mkRat (425819) 500000))]
theorem bittt_node_rpmmpmmppmmmppStage1Cut4_checked : fastRefineBox (bittt_node_rpmmpmmppmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmppStage1CutBox3 bittt_node_rpmmpmmppmmmppStage1CutData4 = some bittt_node_rpmmpmmppmmmppStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmppStage1CutData5 : List Cut := (bittt_node_rpmmpmmppmmmppStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmmpmmppmmmppStage1CutBox5 : Box := [((mkRat (394333) 500000), (mkRat (424957) 500000)), ((mkRat (347) 500), (mkRat (438333) 500000)), ((mkRat (106083) 1000000), (mkRat (372139) 1000000)), ((mkRat (222699) 1000000), (mkRat (257997) 1000000)), ((mkRat (262347) 500000), (mkRat (63353) 100000)), ((mkRat (137053) 1000000), (mkRat (56551) 250000)), ((mkRat (29941) 200000), (mkRat (202599) 500000)), ((mkRat (449041) 1000000), (mkRat (759737) 1000000)), ((mkRat (899133) 1000000), 1), ((mkRat (27721) 50000), (mkRat (867763) 1000000)), ((mkRat (792567) 1000000), (mkRat (879031) 1000000)), ((mkRat (382543) 500000), 1), ((mkRat (227871) 500000), (mkRat (742313) 1000000)), ((mkRat (10117) 20000), (mkRat (84071) 100000))]
theorem bittt_node_rpmmpmmppmmmppStage1Cut5_checked : fastRefineBox (bittt_node_rpmmpmmppmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmppStage1CutBox4 bittt_node_rpmmpmmppmmmppStage1CutData5 = some bittt_node_rpmmpmmppmmmppStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmppStage1CutData6 : List Cut := (bittt_node_rpmmpmmppmmmppStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmmpmmppmmmppStage1CutBox6 : Box := [((mkRat (394333) 500000), (mkRat (424957) 500000)), ((mkRat (347) 500), (mkRat (438333) 500000)), ((mkRat (106083) 1000000), (mkRat (25387) 100000)), ((mkRat (222699) 1000000), (mkRat (257997) 1000000)), ((mkRat (262347) 500000), (mkRat (63353) 100000)), ((mkRat (148661) 1000000), (mkRat (84289) 500000)), ((mkRat (193) 1000), (mkRat (202599) 500000)), ((mkRat (488077) 1000000), (mkRat (759737) 1000000)), ((mkRat (899133) 1000000), 1), ((mkRat (27721) 50000), (mkRat (867763) 1000000)), ((mkRat (792567) 1000000), (mkRat (879031) 1000000)), ((mkRat (382543) 500000), 1), ((mkRat (227871) 500000), (mkRat (742313) 1000000)), ((mkRat (10117) 20000), (mkRat (84071) 100000))]
theorem bittt_node_rpmmpmmppmmmppStage1Cut6_checked : fastRefineBox (bittt_node_rpmmpmmppmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmppStage1CutBox5 bittt_node_rpmmpmmppmmmppStage1CutData6 = some bittt_node_rpmmpmmppmmmppStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmppStage1CutData7 : List Cut := (bittt_node_rpmmpmmppmmmppStage1.coordinate.updates.drop 30).take 5
def bittt_node_rpmmpmmppmmmppStage1CutBox7 : Box := [((mkRat (394333) 500000), (mkRat (424957) 500000)), ((mkRat (138979) 200000), (mkRat (438333) 500000)), ((mkRat (106083) 1000000), (mkRat (25387) 100000)), ((mkRat (222699) 1000000), (mkRat (257997) 1000000)), ((mkRat (262347) 500000), (mkRat (63353) 100000)), ((mkRat (148661) 1000000), (mkRat (84289) 500000)), ((mkRat (193) 1000), (mkRat (202599) 500000)), ((mkRat (488077) 1000000), (mkRat (759737) 1000000)), ((mkRat (899133) 1000000), 1), ((mkRat (27721) 50000), (mkRat (867763) 1000000)), ((mkRat (170813) 200000), (mkRat (879031) 1000000)), ((mkRat (194473) 200000), 1), ((mkRat (227871) 500000), (mkRat (176607) 250000)), ((mkRat (10117) 20000), (mkRat (84071) 100000))]
theorem bittt_node_rpmmpmmppmmmppStage1Cut7_checked : fastRefineBox (bittt_node_rpmmpmmppmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmppStage1CutBox6 bittt_node_rpmmpmmppmmmppStage1CutData7 = some bittt_node_rpmmpmmppmmmppStage1CutBox7 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmppStage1CutData8 : List Cut := (bittt_node_rpmmpmmppmmmppStage1.coordinate.updates.drop 35).take 5
def bittt_node_rpmmpmmppmmmppStage1CutBox8 : Box := [((mkRat (394333) 500000), (mkRat (424957) 500000)), ((mkRat (193617) 250000), (mkRat (424957) 500000)), ((mkRat (106083) 1000000), (mkRat (25387) 100000)), ((mkRat (222699) 1000000), (mkRat (257997) 1000000)), ((mkRat (262347) 500000), (mkRat (75767) 125000)), ((mkRat (148661) 1000000), (mkRat (84289) 500000)), ((mkRat (193) 1000), (mkRat (202599) 500000)), ((mkRat (488077) 1000000), (mkRat (759737) 1000000)), ((mkRat (899133) 1000000), 1), ((mkRat (27721) 50000), (mkRat (867763) 1000000)), ((mkRat (170813) 200000), (mkRat (879031) 1000000)), ((mkRat (194473) 200000), 1), ((mkRat (227871) 500000), (mkRat (176607) 250000)), ((mkRat (10117) 20000), (mkRat (84071) 100000))]
theorem bittt_node_rpmmpmmppmmmppStage1Cut8_checked : fastRefineBox (bittt_node_rpmmpmmppmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmppStage1CutBox7 bittt_node_rpmmpmmppmmmppStage1CutData8 = some bittt_node_rpmmpmmppmmmppStage1CutBox8 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmppStage1CutData9 : List Cut := (bittt_node_rpmmpmmppmmmppStage1.coordinate.updates.drop 40).take 5
def bittt_node_rpmmpmmppmmmppStage1CutBox9 : Box := [((mkRat (394333) 500000), (mkRat (424957) 500000)), ((mkRat (193617) 250000), (mkRat (424957) 500000)), ((mkRat (106083) 1000000), (mkRat (230493) 1000000)), ((mkRat (222699) 1000000), (mkRat (257997) 1000000)), ((mkRat (262347) 500000), (mkRat (75767) 125000)), ((mkRat (148661) 1000000), (mkRat (84289) 500000)), ((mkRat (193) 1000), (mkRat (202599) 500000)), ((mkRat (488077) 1000000), (mkRat (759737) 1000000)), ((mkRat (976163) 1000000), 1), ((mkRat (743353) 1000000), (mkRat (867763) 1000000)), ((mkRat (170813) 200000), (mkRat (438951) 500000)), ((mkRat (194473) 200000), 1), ((mkRat (125991) 250000), (mkRat (176607) 250000)), ((mkRat (10117) 20000), (mkRat (84071) 100000))]
theorem bittt_node_rpmmpmmppmmmppStage1Cut9_checked : fastRefineBox (bittt_node_rpmmpmmppmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmppStage1CutBox8 bittt_node_rpmmpmmppmmmppStage1CutData9 = some bittt_node_rpmmpmmppmmmppStage1CutBox9 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmppStage1CutData10 : List Cut := (bittt_node_rpmmpmmppmmmppStage1.coordinate.updates.drop 45).take 2
def bittt_node_rpmmpmmppmmmppStage1CutBox10 : Box := [((mkRat (394333) 500000), (mkRat (424957) 500000)), ((mkRat (193617) 250000), (mkRat (424957) 500000)), ((mkRat (54711) 500000), (mkRat (230493) 1000000)), ((mkRat (222699) 1000000), (mkRat (257997) 1000000)), ((mkRat (262347) 500000), (mkRat (75767) 125000)), ((mkRat (148661) 1000000), (mkRat (84289) 500000)), ((mkRat (193) 1000), (mkRat (202599) 500000)), ((mkRat (488077) 1000000), (mkRat (759737) 1000000)), ((mkRat (976163) 1000000), 1), ((mkRat (743353) 1000000), (mkRat (42903) 50000)), ((mkRat (170813) 200000), (mkRat (438951) 500000)), ((mkRat (194473) 200000), 1), ((mkRat (125991) 250000), (mkRat (176607) 250000)), ((mkRat (10117) 20000), (mkRat (84071) 100000))]
theorem bittt_node_rpmmpmmppmmmppStage1Cut10_checked : fastRefineBox (bittt_node_rpmmpmmppmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmppStage1CutBox9 bittt_node_rpmmpmmppmmmppStage1CutData10 = some bittt_node_rpmmpmmppmmmppStage1CutBox10 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmppStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmmppmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1.coordinate.updates = some bittt_node_rpmmpmmppmmmppStage1.coordinate.final := by
  let chunks := bittt_node_rpmmpmmppmmmppStage1CutData1 ++ (bittt_node_rpmmpmmppmmmppStage1CutData2 ++ (bittt_node_rpmmpmmppmmmppStage1CutData3 ++ (bittt_node_rpmmpmmppmmmppStage1CutData4 ++ (bittt_node_rpmmpmmppmmmppStage1CutData5 ++ (bittt_node_rpmmpmmppmmmppStage1CutData6 ++ (bittt_node_rpmmpmmppmmmppStage1CutData7 ++ (bittt_node_rpmmpmmppmmmppStage1CutData8 ++ (bittt_node_rpmmpmmppmmmppStage1CutData9 ++ (bittt_node_rpmmpmmppmmmppStage1CutData10)))))))))
  have hUpdates : chunks = bittt_node_rpmmpmmppmmmppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmmpmmppmmmppStage1CutBox10 = bittt_node_rpmmpmmppmmmppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmmpmmppmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmppStage1Input updates = some bittt_node_rpmmpmmppmmmppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmmpmmppmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmmpmmppmmmppStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmppStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmppStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmppStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmppStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmppStage1Cut6_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmppStage1Cut7_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmppStage1Cut8_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmppStage1Cut9_checked (bittt_node_rpmmpmmppmmmppStage1Cut10_checked)))))))))))

theorem bittt_node_rpmmpmmppmmmppStage1Coordinate_checked :
    bittt_node_rpmmpmmppmmmppStage1.coordinate.check .bittt bittt_node_rpmmpmmppmmmppStage1Input bittt_node_rpmmpmmppmmmppStage1Facts5 bittt_node_rpmmpmmppmmmppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmmppmmmppStage1Factors_checked bittt_node_rpmmpmmppmmmppStage1Cuts_checked

theorem bittt_node_rpmmpmmppmmmppStage1_checked : bittt_node_rpmmpmmppmmmppStage1.check .bittt bittt_node_rpmmpmmppmmmppStage1Input (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmmppmmmppStage1Signs_checked bittt_node_rpmmpmmppmmmppStage1Area_checked (bittt_node_rpmmpmmppmmmppStage1Records_eq ▸ bittt_node_rpmmpmmppmmmppStage1Coordinate_checked)

theorem bittt_node_rpmmpmmppmmmppEnd_checked : bittt_node_rpmmpmmppmmmppEnd.check .bittt [((mkRat (347) 500), (mkRat (438333) 500000)), ((mkRat (347) 500), (mkRat (438333) 500000)), ((mkRat (51877) 500000), (mkRat (372139) 1000000)), ((mkRat (68373) 500000), (mkRat (132623) 500000)), ((mkRat (212299) 500000), (mkRat (10322) 15625)), ((mkRat (137053) 1000000), (mkRat (168359) 500000)), ((mkRat (9021) 62500), (mkRat (1011) 2000)), ((mkRat (75519) 200000), (mkRat (33489) 40000)), ((mkRat (895071) 1000000), 1), ((mkRat (103431) 200000), (mkRat (874869) 1000000)), ((mkRat (775037) 1000000), (mkRat (439983) 500000)), ((mkRat (90101) 125000), 1), ((mkRat (42293) 100000), (mkRat (756421) 1000000)), ((mkRat (450217) 1000000), (mkRat (854411) 1000000))] (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  apply CoordinateLeaf.check_of_parts bittt_node_rpmmpmmppmmmppStage1_checked
  decide +kernel

def bittt_node_rpmmpmmppmmmpp : Branch :=
  .refine bittt_node_rpmmpmmppmmmppStage0 (.coordinateEnd bittt_node_rpmmpmmppmmmppEnd)

theorem bittt_node_rpmmpmmppmmmpp_checked : bittt_node_rpmmpmmppmmmpp.check .bittt [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (96423) 250000)), ((mkRat (31947) 250000), (mkRat (128783) 200000)), ((mkRat (187033) 500000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (36503) 100000), (mkRat (441077) 500000)), ((mkRat (346531) 1000000), (mkRat (881877) 1000000))] (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  change bittt_node_rpmmpmmppmmmppStage0.check .bittt bittt_node_rpmmpmmppmmmppStage0Input (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) && (bittt_node_rpmmpmmppmmmppEnd.check .bittt [((mkRat (347) 500), (mkRat (438333) 500000)), ((mkRat (347) 500), (mkRat (438333) 500000)), ((mkRat (51877) 500000), (mkRat (372139) 1000000)), ((mkRat (68373) 500000), (mkRat (132623) 500000)), ((mkRat (212299) 500000), (mkRat (10322) 15625)), ((mkRat (137053) 1000000), (mkRat (168359) 500000)), ((mkRat (9021) 62500), (mkRat (1011) 2000)), ((mkRat (75519) 200000), (mkRat (33489) 40000)), ((mkRat (895071) 1000000), 1), ((mkRat (103431) 200000), (mkRat (874869) 1000000)), ((mkRat (775037) 1000000), (mkRat (439983) 500000)), ((mkRat (90101) 125000), 1), ((mkRat (42293) 100000), (mkRat (756421) 1000000)), ((mkRat (450217) 1000000), (mkRat (854411) 1000000))] (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) = true
  rw [bittt_node_rpmmpmmppmmmppStage0_checked, bittt_node_rpmmpmmppmmmppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
