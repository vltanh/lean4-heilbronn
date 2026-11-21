module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmpmmpmpm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpmpmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-4484237503) 45350000000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 9) false ((mkRat (-20919550969) 226750000000)),
    .support ⟨(0, 1, 5), [], 8, ((1, 5, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 8), [], 0, ((0, 4, 5), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (332675365663) 500000000000)),
    .plucker ⟨0, 1, 5, 6, 7⟩ ((0, 6, 7), false),
    .plucker ⟨0, 1, 5, 6, 9⟩ ((0, 6, 9), false),
    .plucker ⟨0, 1, 5, 8, 9⟩ ((0, 8, 9), false),
    .plucker ⟨4, 0, 1, 5, 6⟩ ((0, 4, 6), false),
    .plucker ⟨5, 0, 1, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨6, 0, 2, 3, 7⟩ ((2, 6, 7), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 2, 3, 5, 8⟩ ((2, 6, 8), false),
    .plucker ⟨8, 0, 1, 3, 9⟩ ((1, 8, 9), false),
    .plucker ⟨8, 3, 5, 6, 9⟩ ((6, 8, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [5], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [5], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (960578137) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (813946591) 1000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (853009567) 1000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (830186298163) 1000000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (44109484081) 56687500000))),
    (.cap (3, 4, 5) true .box, ((mkRat (657547736231) 907000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000)))], #[⟨.relation (.fan (0, 3, 4) 6), [47, 27, 9], ⟨areaIndex (0, 3, 6), false, ((mkRat (805351) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [48, 35, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (588579) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [50, 39, 9], ⟨areaIndex (0, 6, 9), false, ((mkRat (66701) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 12, 6, 9, 55], ⟨areaIndex (0, 4, 5), true, ((mkRat (26879) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [5, 15, 8, 58, 50], ⟨areaIndex (0, 3, 5), true, ((mkRat (103091) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [11, 12, 9, 15, 57], ⟨areaIndex (0, 4, 5), true, ((mkRat (109729) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 5, 30, 2, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (73557) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [30, 7, 35, 5, 54], ⟨areaIndex (0, 3, 9), true, ((mkRat (99531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [29, 0, 22, 5, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (7977) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [29, 0, 22, 5, 52], ⟨areaIndex (0, 4, 8), true, ((mkRat (133509) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 60, 36, 5, 53], ⟨areaIndex (0, 4, 6), true, ((mkRat (121583) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 18, 35, 11, 56], ⟨areaIndex (4, 8, 9), true, ((mkRat (153741) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [63, 3, 5, 20, 0, 23, 43], ⟨areaIndex (2, 4, 5), true, ((mkRat (49229) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [29, 3, 64, 23, 7, 67, 47], ⟨areaIndex (2, 5, 8), true, ((mkRat (13453) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 29, 17, 26, 14, 28, 47], ⟨areaIndex (5, 7, 8), true, ((mkRat (65433) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 30, 18, 26, 15, 29, 47], ⟨areaIndex (5, 8, 9), true, ((mkRat (113417) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [68, 3, 14], ⟨areaIndex (0, 2, 8), true, ((mkRat (36703) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 47, 65], ⟨areaIndex (0, 3, 6), false, ((mkRat (12137) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [35, 48, 62], ⟨areaIndex (0, 8, 9), false, ((mkRat (668517) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [66, 11, 73], ⟨areaIndex (0, 4, 8), true, ((mkRat (22403) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 69], ⟨areaIndex (0, 7, 8), true, ((mkRat (158433) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 70], ⟨areaIndex (0, 8, 9), true, ((mkRat (299417) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 66], ⟨areaIndex (3, 4, 8), true, ((mkRat (339741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [72, 31, 12, 59, 5, 65], ⟨areaIndex (0, 4, 5), true, ((mkRat (58237) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [72, 31, 12, 59, 0, 63, 21], ⟨areaIndex (1, 4, 5), true, ((mkRat (48573) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 1, false⟩, [48, 35, 76, 62, 43, 44], ⟨areaIndex (0, 1, 9), false, ((mkRat (439381) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [48, 35, 76, 62, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (284081) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [50, 38, 15, 78, 2, 61, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (98899) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [50, 38, 15, 78, 75, 40, 42], ⟨areaIndex (5, 7, 8), true, ((mkRat (166221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 8, 9, true⟩, [50, 38, 15, 78, 76, 66], ⟨areaIndex (5, 8, 9), true, ((mkRat (57347) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [51, 83, 14, 13, 48, 33], ⟨areaIndex (3, 5, 8), false, ((mkRat (734947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 3, false⟩, [73, 84, 15, 14, 7, 62], ⟨areaIndex (0, 3, 5), true, ((mkRat (124237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [73, 84, 15, 14, 74, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (121477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [73, 84, 15, 14, 47, 77, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (65533) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [88, 36, 31, 27, 5, 87], ⟨areaIndex (0, 4, 6), true, ((mkRat (13617) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [88, 36, 31, 27, 54, 85], ⟨areaIndex (3, 6, 8), false, ((mkRat (313963) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [54, 66, 35, 30, 47, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (419747) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [90, 41, 35, 32, 2, 4, 71], ⟨areaIndex (0, 2, 9), true, ((mkRat (150261) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [91, 39, 89], ⟨areaIndex (0, 6, 9), false, ((mkRat (152581) 250000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [14, 15, 84], ⟨areaIndex (0, 8, 9), true, ((mkRat (150347) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [11, 12, 89, 15, 93], ⟨areaIndex (0, 4, 5), true, ((mkRat (126499) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 5, 30, 2, 81], ⟨areaIndex (2, 3, 4), true, ((mkRat (381) 2500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [77, 0, 22, 5, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (33643) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 95, 36, 5, 88], ⟨areaIndex (0, 4, 6), true, ((mkRat (136883) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 94, 35, 11, 81], ⟨areaIndex (4, 8, 9), true, ((mkRat (162817) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [35, 16, 32, 94, 81], ⟨areaIndex (6, 8, 9), true, ((mkRat (94887) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [19, 15, 79, 92, 20, 11, 80], ⟨areaIndex (2, 4, 5), true, ((mkRat (99899) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [77, 3, 74, 82, 7, 101, 47], ⟨areaIndex (2, 5, 8), true, ((mkRat (59843) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 30, 94, 26, 15, 77, 47], ⟨areaIndex (5, 8, 9), true, ((mkRat (125221) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [102, 3, 14], ⟨areaIndex (0, 2, 8), true, ((mkRat (152843) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 47, 98], ⟨areaIndex (0, 3, 6), false, ((mkRat (190367) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [77, 5, 48], ⟨areaIndex (0, 4, 8), true, ((mkRat (10861) 50000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 103], ⟨areaIndex (0, 8, 9), true, ((mkRat (311221) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 99], ⟨areaIndex (3, 4, 8), true, ((mkRat (348817) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [105, 31, 12, 86, 0, 97, 21], ⟨areaIndex (1, 4, 5), true, ((mkRat (98077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [48, 35, 107, 62, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (278179) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [91, 38, 15, 95, 2, 96, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (4979) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [73, 103, 15, 14, 106, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (126763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [73, 103, 15, 14, 47, 108, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (654067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [113, 36, 31, 27, 5, 112], ⟨areaIndex (0, 4, 6), true, ((mkRat (27437) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [113, 36, 31, 27, 54, 85], ⟨areaIndex (3, 6, 8), false, ((mkRat (15693) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [115, 100, 35, 32, 2, 4, 104], ⟨areaIndex (0, 2, 9), true, ((mkRat (152067) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [91, 39, 114], ⟨areaIndex (0, 6, 9), false, ((mkRat (609309) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [11, 12, 114, 15, 117], ⟨areaIndex (0, 4, 5), true, ((mkRat (25373) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 5, 30, 2, 110], ⟨areaIndex (2, 3, 4), true, ((mkRat (77817) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [108, 0, 22, 5, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (13561) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 118, 36, 5, 113], ⟨areaIndex (0, 4, 6), true, ((mkRat (137199) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 107, 35, 11, 110], ⟨areaIndex (4, 8, 9), true, ((mkRat (168031) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [35, 16, 32, 107, 110], ⟨areaIndex (6, 8, 9), true, ((mkRat (4933) 50000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [19, 15, 109, 116, 20, 11, 80], ⟨areaIndex (2, 4, 5), true, ((mkRat (5013) 50000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [108, 3, 106, 111, 7, 124, 47], ⟨areaIndex (2, 5, 8), true, ((mkRat (124729) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 30, 107, 26, 15, 108, 47], ⟨areaIndex (5, 8, 9), true, ((mkRat (25807) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [125, 3, 14], ⟨areaIndex (0, 2, 8), true, ((mkRat (310729) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 47, 121], ⟨areaIndex (0, 3, 6), false, ((mkRat (11893) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [108, 5, 48], ⟨areaIndex (0, 4, 8), true, ((mkRat (28287) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 126], ⟨areaIndex (0, 8, 9), true, ((mkRat (63007) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 122], ⟨areaIndex (3, 4, 8), true, ((mkRat (354031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [128, 31, 12, 86, 0, 120, 21], ⟨areaIndex (1, 4, 5), true, ((mkRat (49103) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [48, 35, 130, 62, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (17267) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [91, 38, 15, 118, 2, 119, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (49969) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [73, 126, 15, 14, 129, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (5121) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [73, 126, 15, 14, 47, 131, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (326671) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [136, 36, 31, 27, 5, 135], ⟨areaIndex (0, 4, 6), true, ((mkRat (137517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [136, 36, 31, 27, 54, 85], ⟨areaIndex (3, 6, 8), false, ((mkRat (627601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [138, 123, 35, 32, 2, 4, 127], ⟨areaIndex (0, 2, 9), true, ((mkRat (6113) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [47, 27, 137], ⟨areaIndex (0, 3, 6), false, ((mkRat (380417) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 5, 30, 2, 133], ⟨areaIndex (2, 3, 4), true, ((mkRat (39177) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [131, 0, 22, 5, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (27241) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 130, 35, 11, 133], ⟨areaIndex (4, 8, 9), true, ((mkRat (169833) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [35, 16, 32, 130, 133], ⟨areaIndex (6, 8, 9), true, ((mkRat (99983) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [19, 15, 132, 139, 20, 11, 80], ⟨areaIndex (2, 4, 5), true, ((mkRat (100367) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [131, 3, 129, 134, 7, 145, 47], ⟨areaIndex (2, 5, 8), true, ((mkRat (126287) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 30, 130, 26, 15, 131, 47], ⟨areaIndex (5, 8, 9), true, ((mkRat (65299) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [146, 3, 14], ⟨areaIndex (0, 2, 8), true, ((mkRat (312287) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [131, 5, 48], ⟨areaIndex (0, 4, 8), true, ((mkRat (23151) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 147], ⟨areaIndex (0, 8, 9), true, ((mkRat (158299) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 143], ⟨areaIndex (3, 4, 8), true, ((mkRat (355833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [140, 31, 12, 86, 0, 142, 21], ⟨areaIndex (1, 4, 5), true, ((mkRat (98281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [48, 35, 150, 62, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (550981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [91, 38, 15, 135, 2, 141, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (100057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [73, 147, 15, 14, 149, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (128751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [73, 147, 15, 14, 47, 151, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (653091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [156, 36, 31, 27, 5, 155], ⟨areaIndex (0, 4, 6), true, ((mkRat (137673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [156, 36, 31, 27, 54, 85], ⟨areaIndex (3, 6, 8), false, ((mkRat (627559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [158, 144, 35, 32, 2, 4, 148], ⟨areaIndex (0, 2, 9), true, ((mkRat (7653) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [47, 27, 157], ⟨areaIndex (0, 3, 6), false, ((mkRat (380339) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [5, 16, 62, 157, 91], ⟨areaIndex (0, 3, 6), true, ((mkRat (311167) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 5, 30, 2, 153], ⟨areaIndex (2, 3, 4), true, ((mkRat (157153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [151, 0, 22, 5, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (136411) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 150, 35, 11, 153], ⟨areaIndex (4, 8, 9), true, ((mkRat (85289) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [35, 16, 32, 150, 153], ⟨areaIndex (6, 8, 9), true, ((mkRat (10053) 100000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [19, 15, 152, 159, 20, 11, 80], ⟨areaIndex (2, 4, 5), true, ((mkRat (100407) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [151, 3, 149, 154, 7, 166, 47], ⟨areaIndex (2, 5, 8), true, ((mkRat (127037) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 30, 150, 26, 15, 151, 47], ⟨areaIndex (5, 8, 9), true, ((mkRat (131207) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [167, 3, 14], ⟨areaIndex (0, 2, 8), true, ((mkRat (313037) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [151, 5, 48], ⟨areaIndex (0, 4, 8), true, ((mkRat (7291) 31250))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 168], ⟨areaIndex (0, 8, 9), true, ((mkRat (317207) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 164], ⟨areaIndex (3, 4, 8), true, ((mkRat (178289) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [47, 27, 157, 161, 45, 46], ⟨areaIndex (0, 2, 6), false, ((mkRat (823201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [160, 31, 12, 86, 0, 163, 21], ⟨areaIndex (1, 4, 5), true, ((mkRat (98307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [48, 35, 171, 62, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (137593) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [91, 38, 15, 155, 2, 162, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (50053) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [73, 168, 15, 14, 170, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (129001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [73, 168, 15, 14, 47, 172, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (163247) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [178, 36, 31, 27, 5, 177], ⟨areaIndex (0, 4, 6), true, ((mkRat (13773) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [178, 36, 31, 27, 54, 85], ⟨areaIndex (3, 6, 8), false, ((mkRat (313771) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [180, 165, 35, 32, 2, 4, 169], ⟨areaIndex (0, 2, 9), true, ((mkRat (153173) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [47, 27, 179], ⟨areaIndex (0, 3, 6), false, ((mkRat (760621) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 5, 30, 2, 175], ⟨areaIndex (2, 3, 4), true, ((mkRat (78663) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [172, 0, 22, 5, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (8531) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 171, 35, 11, 175], ⟨areaIndex (4, 8, 9), true, ((mkRat (17087) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [35, 16, 32, 171, 175], ⟨areaIndex (6, 8, 9), true, ((mkRat (20149) 200000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [19, 15, 174, 181, 20, 11, 80], ⟨areaIndex (2, 4, 5), true, ((mkRat (12553) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [172, 3, 170, 176, 7, 187, 47], ⟨areaIndex (2, 5, 8), true, ((mkRat (127313) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 30, 171, 26, 15, 172, 47], ⟨areaIndex (5, 8, 9), true, ((mkRat (16431) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [188, 3, 14], ⟨areaIndex (0, 2, 8), true, ((mkRat (313313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [172, 5, 48], ⟨areaIndex (0, 4, 8), true, ((mkRat (234057) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 189], ⟨areaIndex (0, 8, 9), true, ((mkRat (39681) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 185], ⟨areaIndex (3, 4, 8), true, ((mkRat (35687) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [173, 25, 12, 3, 62, 24, 32], ⟨areaIndex (3, 5, 9), true, ((mkRat (52491) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [182, 31, 12, 86, 0, 184, 21], ⟨areaIndex (1, 4, 5), true, ((mkRat (49159) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [48, 35, 192, 62, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (550131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [91, 38, 15, 177, 2, 183, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (50063) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [73, 189, 15, 14, 191, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (25821) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [73, 189, 15, 14, 47, 193, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (652947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [199, 36, 31, 27, 5, 198], ⟨areaIndex (0, 4, 6), true, ((mkRat (68877) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [199, 36, 31, 27, 54, 85], ⟨areaIndex (3, 6, 8), false, ((mkRat (39221) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [201, 186, 35, 32, 2, 4, 190], ⟨areaIndex (0, 2, 9), true, ((mkRat (30643) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [47, 27, 200], ⟨areaIndex (0, 3, 6), false, ((mkRat (760597) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 5, 30, 2, 196], ⟨areaIndex (2, 3, 4), true, ((mkRat (31479) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [193, 0, 22, 5, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (13653) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 192, 35, 11, 196], ⟨areaIndex (4, 8, 9), true, ((mkRat (34197) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [35, 16, 32, 192, 196], ⟨areaIndex (6, 8, 9), true, ((mkRat (100829) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [19, 15, 195, 202, 20, 11, 80], ⟨areaIndex (2, 4, 5), true, ((mkRat (10043) 100000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [193, 3, 191, 197, 7, 208, 47], ⟨areaIndex (2, 5, 8), true, ((mkRat (1991) 15625))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 30, 192, 26, 15, 193, 47], ⟨areaIndex (5, 8, 9), true, ((mkRat (131543) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [209, 3, 14], ⟨areaIndex (0, 2, 8), true, ((mkRat (19589) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [193, 5, 48], ⟨areaIndex (0, 4, 8), true, ((mkRat (234349) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 210], ⟨areaIndex (0, 8, 9), true, ((mkRat (317543) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 206], ⟨areaIndex (3, 4, 8), true, ((mkRat (71397) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [203, 31, 12, 86, 0, 205, 21], ⟨areaIndex (1, 4, 5), true, ((mkRat (49161) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [48, 35, 213, 62, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (137509) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [91, 38, 15, 198, 2, 204, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (100133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [73, 210, 15, 14, 212, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (64573) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [73, 210, 15, 14, 47, 214, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (652931) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [219, 36, 31, 27, 5, 218], ⟨areaIndex (0, 4, 6), true, ((mkRat (137763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [219, 36, 31, 27, 54, 85], ⟨areaIndex (3, 6, 8), false, ((mkRat (627533) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [221, 207, 35, 32, 2, 4, 211], ⟨areaIndex (0, 2, 9), true, ((mkRat (153231) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [47, 27, 220], ⟨areaIndex (0, 3, 6), false, ((mkRat (190147) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [214, 0, 22, 5, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (136543) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 213, 35, 11, 216], ⟨areaIndex (4, 8, 9), true, ((mkRat (171031) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [35, 16, 32, 213, 216], ⟨areaIndex (6, 8, 9), true, ((mkRat (100863) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [19, 15, 215, 222, 20, 11, 80], ⟨areaIndex (2, 4, 5), true, ((mkRat (100433) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [214, 3, 212, 217, 7, 227, 47], ⟨areaIndex (2, 5, 8), true, ((mkRat (31867) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 30, 213, 26, 15, 214, 47], ⟨areaIndex (5, 8, 9), true, ((mkRat (131581) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [227, 3, 218], ⟨areaIndex (0, 2, 4), true, ((mkRat (322579) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [228, 3, 14], ⟨areaIndex (0, 2, 8), true, ((mkRat (78367) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [214, 5, 48], ⟨areaIndex (0, 4, 8), true, ((mkRat (7327) 31250))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 229], ⟨areaIndex (0, 8, 9), true, ((mkRat (317581) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 225], ⟨areaIndex (3, 4, 8), true, ((mkRat (357031) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [35, 194, 229], ⟨areaIndex (3, 5, 8), true, ((mkRat (329563) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [230], ⟨areaIndex (0, 1, 3), true, ((mkRat (322579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [223, 31, 12, 86, 0, 224, 21], ⟨areaIndex (1, 4, 5), true, ((mkRat (24581) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [48, 35, 233, 62, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (274999) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [73, 229, 15, 14, 232, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (64581) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [73, 229, 15, 14, 47, 234, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (26117) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [240, 36, 31, 27, 54, 85], ⟨areaIndex (3, 6, 8), false, ((mkRat (156883) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [241, 226, 35, 32, 2, 4, 231], ⟨areaIndex (0, 2, 9), true, ((mkRat (76619) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 5, 30, 2, 238], ⟨areaIndex (2, 3, 4), true, ((mkRat (157433) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [234, 0, 22, 5, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (34137) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 233, 35, 11, 238], ⟨areaIndex (4, 8, 9), true, ((mkRat (171049) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [19, 15, 237, 242, 20, 11, 80], ⟨areaIndex (2, 4, 5), true, ((mkRat (50217) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [2, 237, 243, 1, 5, 20, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (25431) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 30, 233, 26, 15, 234, 47], ⟨areaIndex (5, 8, 9), true, ((mkRat (32899) 250000))⟩⟩,
    ⟨.relation (.six 5 8 0 1 3 4), [236, 37, 244, 14, 0, 235, 47], ⟨areaIndex (1, 5, 8), true, ((mkRat (134511) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [234, 5, 48], ⟨areaIndex (0, 4, 8), true, ((mkRat (23451) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 248], ⟨areaIndex (0, 8, 9), true, ((mkRat (79399) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 245], ⟨areaIndex (3, 4, 8), true, ((mkRat (357049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [48, 35, 251, 62, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (549983) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [91, 38, 15, 239, 2, 243, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (100137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [73, 248, 15, 14, 250, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (8073) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [54, 245, 35, 30, 247, 237, 249], ⟨areaIndex (1, 5, 9), true, ((mkRat (51919) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [256, 1, 15], ⟨areaIndex (0, 1, 9), true, ((mkRat (144919) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [246, 3, 255], ⟨areaIndex (0, 2, 4), true, ((mkRat (161301) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 251, 35, 11, 253], ⟨areaIndex (4, 8, 9), true, ((mkRat (10691) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [35, 16, 32, 251, 253], ⟨areaIndex (6, 8, 9), true, ((mkRat (50441) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [252, 3, 250, 254, 7, 246, 47], ⟨areaIndex (2, 5, 8), true, ((mkRat (31873) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 30, 251, 26, 15, 252, 47], ⟨areaIndex (5, 8, 9), true, ((mkRat (65801) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [261, 3, 14], ⟨areaIndex (0, 2, 8), true, ((mkRat (78373) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 259], ⟨areaIndex (3, 4, 8), true, ((mkRat (5579) 15625))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [35, 194, 262], ⟨areaIndex (3, 5, 8), true, ((mkRat (20599) 62500))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [35, 32, 260], ⟨areaIndex (3, 6, 8), true, ((mkRat (143441) 500000))⟩⟩,
    ⟨.relation (.contact 0), [258], ⟨areaIndex (0, 1, 3), true, ((mkRat (161301) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 263 (0, 2, 8) true, [((mkRat (-78373) 250000), []), (1, [1, 11])]⟩,
    ⟨.endpoint 258 (0, 2, 4) true, [((mkRat (-161301) 500000), []), (1, [1])]⟩,
    ⟨.endpoint 267 (0, 1, 3) false, [((mkRat (-161301) 500000), []), (1, [0])]⟩,
    ⟨.endpoint 264 (3, 4, 8) false, [((mkRat (-21204) 15625), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 259 (4, 8, 9) false, [((mkRat (-10691) 62500), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 257 (0, 1, 9) false, [((mkRat (-144919) 500000), []), (1, [0, 12])]⟩,
    ⟨.endpoint 36 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 13 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 14 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 15 (0, 5, 9) false, [((mkRat (-93) 1000), []), (-1, [4, 13]), (1, [5, 12])]⟩,
    ⟨.endpoint 11 (0, 4, 9) false, [((mkRat (-347) 500), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 265 (3, 5, 8) false, [((mkRat (-20599) 62500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 266 (3, 6, 8) false, [((mkRat (-143441) 500000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 16 (0, 6, 9) false, [((mkRat (-279) 1000), []), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.endpoint 7 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 34 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 10 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩],
    [⟨0, 1, true, ((mkRat (78373) 250000))⟩,
    ⟨1, 1, true, ((mkRat (161301) 500000))⟩,
    ⟨2, 0, true, ((mkRat (161301) 500000))⟩,
    ⟨3, 10, true, ((mkRat (486667) 1000000))⟩,
    ⟨4, 13, false, ((mkRat (391621) 500000))⟩,
    ⟨5, 0, true, ((mkRat (328557) 1000000))⟩,
    ⟨6, 6, true, ((mkRat (210639) 1000000))⟩,
    ⟨7, 5, true, ((mkRat (4903) 31250))⟩,
    ⟨8, 4, true, ((mkRat (42339) 250000))⟩,
    ⟨9, 5, true, ((mkRat (82793) 500000))⟩,
    ⟨10, 12, true, ((mkRat (90393) 125000))⟩,
    ⟨11, 4, false, ((mkRat (130383) 200000))⟩,
    ⟨12, 6, false, ((mkRat (648573) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (391099) 1000000))⟩,
    ⟨14, 11, true, ((mkRat (36963) 50000))⟩,
    ⟨15, 9, true, ((mkRat (214457) 500000))⟩,
    ⟨6, 6, true, ((mkRat (42593) 200000))⟩,
    ⟨7, 5, true, ((mkRat (165639) 1000000))⟩,
    ⟨8, 4, true, ((mkRat (173611) 1000000))⟩,
    ⟨9, 5, true, ((mkRat (83549) 500000))⟩,
    ⟨11, 4, false, ((mkRat (81327) 125000))⟩,
    ⟨12, 6, false, ((mkRat (644971) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (195963) 500000))⟩,
    ⟨16, 8, true, ((mkRat (733889) 1000000))⟩,
    ⟨6, 6, true, ((mkRat (106829) 500000))⟩,
    ⟨7, 5, true, ((mkRat (20933) 125000))⟩,
    ⟨8, 4, true, ((mkRat (174499) 1000000))⟩,
    ⟨11, 4, false, ((mkRat (650301) 1000000))⟩,
    ⟨12, 6, false, ((mkRat (10076) 15625))⟩,
    ⟨13, 7, true, ((mkRat (98043) 250000))⟩],
    [((mkRat (328557) 1000000), 1), ((mkRat (161301) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (174499) 1000000), (mkRat (650301) 1000000)), ((mkRat (20933) 125000), (mkRat (646457) 1000000)), ((mkRat (106829) 500000), (mkRat (10076) 15625)), ((mkRat (98043) 250000), (mkRat (907) 1000)), ((mkRat (733889) 1000000), 1), ((mkRat (214457) 500000), (mkRat (11027) 12500)), ((mkRat (486667) 1000000), (mkRat (441077) 500000)), ((mkRat (36963) 50000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (391621) 500000))]⟩⟩

def bittt_node_rpmpmmpmpmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-3760225733) 28343750000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 5) false ((mkRat (19420906543) 226750000000)),
    .box (0, 4, 9) false ((mkRat (-46251426371) 113375000000)),
    .box (1, 2, 9) true ((mkRat (-1461) 40000)),
    .box (2, 4, 9) false ((mkRat (20313659119) 226750000000)),
    .box (3, 5, 8) false ((mkRat (58111266441) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (91684979159) 1000000000000)),
    .support ⟨(0, 1, 5), [], 8, ((1, 5, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 4, ((0, 4, 6), false)⟩ 8 4 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (41062444659) 62500000000)),
    .plucker ⟨0, 1, 5, 6, 7⟩ ((0, 6, 7), false),
    .plucker ⟨0, 1, 5, 6, 9⟩ ((0, 6, 9), false),
    .plucker ⟨0, 1, 5, 8, 9⟩ ((0, 8, 9), false),
    .plucker ⟨5, 0, 1, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨6, 0, 2, 3, 7⟩ ((2, 6, 7), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 2, 3, 5, 8⟩ ((2, 6, 8), false),
    .plucker ⟨8, 0, 1, 3, 9⟩ ((1, 8, 9), false),
    .plucker ⟨8, 3, 5, 6, 9⟩ ((6, 8, 9), false)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (328557) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [5], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [5], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (954739969) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (480055499) 500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (40670141) 50000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (853009567) 1000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (395630855181) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (173744040943) 226750000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (160178030967) 226750000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (3, 8, 9) true .box, ((mkRat (112568686337) 500000000000)))], #[⟨.relation (.fan (0, 3, 4) 6), [48, 28, 10], ⟨areaIndex (0, 3, 6), false, ((mkRat (805351) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [49, 35, 19], ⟨areaIndex (0, 3, 9), false, ((mkRat (29137) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [52, 39, 10], ⟨areaIndex (0, 6, 9), false, ((mkRat (66701) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [6, 13, 7, 10, 58], ⟨areaIndex (0, 4, 5), true, ((mkRat (26879) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [6, 16, 9, 61, 52], ⟨areaIndex (0, 3, 5), true, ((mkRat (103091) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [12, 13, 10, 16, 60], ⟨areaIndex (0, 4, 5), true, ((mkRat (109729) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [25, 6, 31, 3, 59], ⟨areaIndex (2, 3, 4), true, ((mkRat (37147) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [31, 8, 35, 6, 56], ⟨areaIndex (0, 3, 9), true, ((mkRat (99531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [30, 1, 23, 6, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (63859) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [30, 1, 23, 6, 54], ⟨areaIndex (0, 4, 8), true, ((mkRat (6779) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [28, 63, 36, 6, 55], ⟨areaIndex (0, 4, 6), true, ((mkRat (124777) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [29, 68, 28, 11, 48], ⟨areaIndex (4, 6, 7), true, ((mkRat (100221) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [31, 19, 35, 12, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (155281) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [66, 4, 6, 21, 1, 24, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (49233) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [30, 4, 67, 24, 8, 71, 48], ⟨areaIndex (2, 5, 8), true, ((mkRat (107823) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [14, 30, 18, 27, 15, 29, 48], ⟨areaIndex (5, 7, 8), true, ((mkRat (65433) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [15, 31, 19, 27, 16, 30, 48], ⟨areaIndex (5, 8, 9), true, ((mkRat (113417) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [72, 4, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (293823) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [28, 48, 68], ⟨areaIndex (0, 3, 6), false, ((mkRat (386787) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [35, 49, 65], ⟨areaIndex (0, 8, 9), false, ((mkRat (331339) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [70, 12, 77], ⟨areaIndex (0, 4, 8), true, ((mkRat (186603) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [14, 15, 73], ⟨areaIndex (0, 7, 8), true, ((mkRat (158433) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [15, 16, 74], ⟨areaIndex (0, 8, 9), true, ((mkRat (299417) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 35, 70], ⟨areaIndex (3, 4, 8), true, ((mkRat (341281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [76, 32, 13, 62, 6, 68], ⟨areaIndex (0, 4, 5), true, ((mkRat (5869) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [76, 32, 13, 62, 1, 66, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (97173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 1, false⟩, [49, 35, 80, 65, 44, 45], ⟨areaIndex (0, 1, 9), false, ((mkRat (878021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [49, 35, 80, 65, 49], ⟨areaIndex (0, 3, 9), false, ((mkRat (562323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [52, 38, 16, 82, 3, 64, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (4953) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [52, 38, 16, 82, 79, 40, 43], ⟨areaIndex (5, 7, 8), true, ((mkRat (166221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 8, 9, true⟩, [52, 38, 16, 82, 80, 70], ⟨areaIndex (5, 8, 9), true, ((mkRat (57431) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 7, false⟩, [53, 87, 15, 14, 50, 40], ⟨areaIndex (4, 5, 7), false, ((mkRat (72349) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 3, false⟩, [77, 88, 16, 15, 8, 65], ⟨areaIndex (0, 3, 5), true, ((mkRat (31333) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [77, 88, 16, 15, 78, 12], ⟨areaIndex (0, 4, 5), true, ((mkRat (123583) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [77, 88, 16, 15, 48, 81, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (652153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 8, true⟩, [77, 88, 16, 15, 49, 57], ⟨areaIndex (3, 5, 8), false, ((mkRat (17959) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [92, 36, 32, 28, 6, 91], ⟨areaIndex (0, 4, 6), true, ((mkRat (68567) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [92, 36, 32, 28, 56, 93], ⟨areaIndex (3, 6, 8), false, ((mkRat (615549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [56, 70, 35, 31, 48, 51], ⟨areaIndex (0, 4, 9), false, ((mkRat (839423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [95, 42, 35, 33, 3, 5, 75], ⟨areaIndex (0, 2, 9), true, ((mkRat (151443) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [89, 41, 69, 36, 56, 93, 34], ⟨areaIndex (3, 6, 8), false, ((mkRat (153433) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [96, 39, 94], ⟨areaIndex (0, 6, 9), false, ((mkRat (609289) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [15, 16, 88], ⟨areaIndex (0, 8, 9), true, ((mkRat (150431) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [12, 13, 94, 16, 99], ⟨areaIndex (0, 4, 5), true, ((mkRat (126861) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [25, 6, 31, 3, 85], ⟨areaIndex (2, 3, 4), true, ((mkRat (153983) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [81, 1, 23, 6, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (134839) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [28, 101, 36, 6, 92], ⟨areaIndex (0, 4, 6), true, ((mkRat (137601) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [31, 100, 35, 12, 85], ⟨areaIndex (4, 8, 9), true, ((mkRat (32907) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [35, 17, 33, 100, 85], ⟨areaIndex (6, 8, 9), true, ((mkRat (959) 10000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [20, 16, 83, 97, 21, 12, 84], ⟨areaIndex (2, 4, 5), true, ((mkRat (100119) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [81, 4, 78, 86, 8, 107, 48], ⟨areaIndex (2, 5, 8), true, ((mkRat (483) 4000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [15, 31, 100, 27, 16, 81, 48], ⟨areaIndex (5, 8, 9), true, ((mkRat (125413) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [108, 4, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (1227) 4000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [28, 48, 104], ⟨areaIndex (0, 3, 6), false, ((mkRat (3043) 4000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [81, 6, 49], ⟨areaIndex (0, 4, 8), true, ((mkRat (112299) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [15, 16, 109], ⟨areaIndex (0, 8, 9), true, ((mkRat (311413) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 35, 105], ⟨areaIndex (3, 4, 8), true, ((mkRat (70107) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [111, 32, 13, 90, 1, 103, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (49057) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [49, 35, 113, 65, 49], ⟨areaIndex (0, 3, 9), false, ((mkRat (550327) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [96, 38, 16, 101, 3, 102, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (24939) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [77, 109, 16, 15, 112, 12], ⟨areaIndex (0, 4, 5), true, ((mkRat (25783) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [77, 109, 16, 15, 48, 114, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (325427) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [119, 36, 32, 28, 6, 118], ⟨areaIndex (0, 4, 6), true, ((mkRat (138169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [98, 106, 35, 33, 3, 5, 110], ⟨areaIndex (0, 2, 9), true, ((mkRat (76787) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [48, 28, 120], ⟨areaIndex (0, 3, 6), false, ((mkRat (380091) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [25, 6, 31, 3, 116], ⟨areaIndex (2, 3, 4), true, ((mkRat (157339) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [114, 1, 23, 6, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (135897) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [31, 113, 35, 12, 116], ⟨areaIndex (4, 8, 9), true, ((mkRat (33981) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [35, 17, 33, 113, 116], ⟨areaIndex (6, 8, 9), true, ((mkRat (49887) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [20, 16, 115, 121, 21, 12, 84], ⟨areaIndex (2, 4, 5), true, ((mkRat (2513) 25000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [114, 4, 112, 117, 8, 127, 48], ⟨areaIndex (2, 5, 8), true, ((mkRat (62927) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [15, 31, 113, 27, 16, 114, 48], ⟨areaIndex (5, 8, 9), true, ((mkRat (517) 4000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [128, 4, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (155927) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [114, 6, 49], ⟨areaIndex (0, 4, 8), true, ((mkRat (58463) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [15, 16, 129], ⟨areaIndex (0, 8, 9), true, ((mkRat (1261) 4000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 35, 125], ⟨areaIndex (3, 4, 8), true, ((mkRat (71181) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [122, 32, 13, 90, 1, 124, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (98247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [49, 35, 132, 65, 49], ⟨areaIndex (0, 3, 9), false, ((mkRat (54649) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [96, 38, 16, 118, 3, 123, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (3129) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [77, 129, 16, 15, 131, 12], ⟨areaIndex (0, 4, 5), true, ((mkRat (65107) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [77, 129, 16, 15, 48, 133, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (650101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [138, 36, 32, 28, 6, 137], ⟨areaIndex (0, 4, 6), true, ((mkRat (27703) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [98, 126, 35, 33, 3, 5, 130], ⟨areaIndex (0, 2, 9), true, ((mkRat (38587) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [48, 28, 139], ⟨areaIndex (0, 3, 6), false, ((mkRat (189959) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [25, 6, 31, 3, 135], ⟨areaIndex (2, 3, 4), true, ((mkRat (39611) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [133, 1, 23, 6, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (136511) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [31, 132, 35, 12, 135], ⟨areaIndex (4, 8, 9), true, ((mkRat (171751) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [35, 17, 33, 132, 135], ⟨areaIndex (6, 8, 9), true, ((mkRat (101127) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [20, 16, 134, 140, 21, 12, 84], ⟨areaIndex (2, 4, 5), true, ((mkRat (100629) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [133, 4, 131, 136, 8, 146, 48], ⟨areaIndex (2, 5, 8), true, ((mkRat (127453) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [15, 31, 132, 27, 16, 133, 48], ⟨areaIndex (5, 8, 9), true, ((mkRat (65417) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [147, 4, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (313453) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [133, 6, 49], ⟨areaIndex (0, 4, 8), true, ((mkRat (119611) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [15, 16, 148], ⟨areaIndex (0, 8, 9), true, ((mkRat (158417) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 35, 144], ⟨areaIndex (3, 4, 8), true, ((mkRat (357751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [141, 32, 13, 90, 1, 143, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (3933) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [49, 35, 151, 65, 49], ⟨areaIndex (0, 3, 9), false, ((mkRat (272453) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [96, 38, 16, 137, 3, 142, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (401) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [77, 148, 16, 15, 150, 12], ⟨areaIndex (0, 4, 5), true, ((mkRat (16371) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [77, 148, 16, 15, 48, 152, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (324921) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [157, 36, 32, 28, 6, 156], ⟨areaIndex (0, 4, 6), true, ((mkRat (69339) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [98, 145, 35, 33, 3, 5, 149], ⟨areaIndex (0, 2, 9), true, ((mkRat (15459) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [48, 28, 158], ⟨areaIndex (0, 3, 6), false, ((mkRat (759673) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [6, 17, 65, 158, 96], ⟨areaIndex (0, 3, 6), true, ((mkRat (38929) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [25, 6, 31, 3, 154], ⟨areaIndex (2, 3, 4), true, ((mkRat (31781) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [152, 1, 23, 6, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (68361) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [31, 151, 35, 12, 154], ⟨areaIndex (4, 8, 9), true, ((mkRat (4313) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [35, 17, 33, 151, 154], ⟨areaIndex (6, 8, 9), true, ((mkRat (101691) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [20, 16, 153, 159, 21, 12, 84], ⟨areaIndex (2, 4, 5), true, ((mkRat (10067) 100000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [152, 4, 150, 155, 8, 166, 48], ⟨areaIndex (2, 5, 8), true, ((mkRat (64113) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [15, 31, 151, 27, 16, 152, 48], ⟨areaIndex (5, 8, 9), true, ((mkRat (131453) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [167, 4, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (157113) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [152, 6, 49], ⟨areaIndex (0, 4, 8), true, ((mkRat (60267) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [15, 16, 168], ⟨areaIndex (0, 8, 9), true, ((mkRat (317453) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 35, 164], ⟨areaIndex (3, 4, 8), true, ((mkRat (8963) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [48, 28, 158, 161, 46, 47], ⟨areaIndex (0, 2, 6), false, ((mkRat (164519) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [160, 32, 13, 90, 1, 163, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (6147) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [49, 35, 171, 65, 49], ⟨areaIndex (0, 3, 9), false, ((mkRat (544287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [96, 38, 16, 156, 3, 162, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (100301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [77, 168, 16, 15, 170, 12], ⟨areaIndex (0, 4, 5), true, ((mkRat (131227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [77, 168, 16, 15, 48, 172, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (324867) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [178, 36, 32, 28, 6, 177], ⟨areaIndex (0, 4, 6), true, ((mkRat (69369) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [98, 165, 35, 33, 3, 5, 169], ⟨areaIndex (0, 2, 9), true, ((mkRat (154707) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [48, 28, 179], ⟨areaIndex (0, 3, 6), false, ((mkRat (759613) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [25, 6, 31, 3, 175], ⟨areaIndex (2, 3, 4), true, ((mkRat (31817) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [172, 1, 23, 6, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (13681) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [31, 171, 35, 12, 175], ⟨areaIndex (4, 8, 9), true, ((mkRat (86411) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [35, 17, 33, 171, 175], ⟨areaIndex (6, 8, 9), true, ((mkRat (101913) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [20, 16, 174, 180, 21, 12, 84], ⟨areaIndex (2, 4, 5), true, ((mkRat (6293) 62500))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [172, 4, 170, 176, 8, 186, 48], ⟨areaIndex (2, 5, 8), true, ((mkRat (12851) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [15, 31, 171, 27, 16, 172, 48], ⟨areaIndex (5, 8, 9), true, ((mkRat (131699) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [187, 4, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (31451) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [172, 6, 49], ⟨areaIndex (0, 4, 8), true, ((mkRat (241837) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [15, 16, 188], ⟨areaIndex (0, 8, 9), true, ((mkRat (317699) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 35, 184], ⟨areaIndex (3, 4, 8), true, ((mkRat (179411) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [173, 26, 13, 4, 65, 25, 33], ⟨areaIndex (3, 5, 9), true, ((mkRat (104991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [181, 32, 13, 90, 1, 183, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (98363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [49, 35, 191, 65, 49], ⟨areaIndex (0, 3, 9), false, ((mkRat (544041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [96, 38, 16, 177, 3, 182, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (100321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [77, 188, 16, 15, 190, 12], ⟨areaIndex (0, 4, 5), true, ((mkRat (26267) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [77, 188, 16, 15, 48, 192, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (649691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [198, 36, 32, 28, 6, 197], ⟨areaIndex (0, 4, 6), true, ((mkRat (138763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [98, 185, 35, 33, 3, 5, 189], ⟨areaIndex (0, 2, 9), true, ((mkRat (619) 4000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [48, 28, 199], ⟨areaIndex (0, 3, 6), false, ((mkRat (189897) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [25, 6, 31, 3, 195], ⟨areaIndex (2, 3, 4), true, ((mkRat (159157) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [192, 1, 23, 6, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (34211) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [31, 191, 35, 12, 195], ⟨areaIndex (4, 8, 9), true, ((mkRat (86471) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [35, 17, 33, 191, 195], ⟨areaIndex (6, 8, 9), true, ((mkRat (102001) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [20, 16, 194, 200, 21, 12, 84], ⟨areaIndex (2, 4, 5), true, ((mkRat (20139) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [192, 4, 190, 196, 8, 206, 48], ⟨areaIndex (2, 5, 8), true, ((mkRat (64313) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [15, 31, 191, 27, 16, 192, 48], ⟨areaIndex (5, 8, 9), true, ((mkRat (131797) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [207, 4, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (157313) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [192, 6, 49], ⟨areaIndex (0, 4, 8), true, ((mkRat (242139) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [15, 16, 208], ⟨areaIndex (0, 8, 9), true, ((mkRat (317797) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 35, 204], ⟨areaIndex (3, 4, 8), true, ((mkRat (179471) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [201, 32, 13, 90, 1, 203, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (1537) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [49, 35, 211, 65, 49], ⟨areaIndex (0, 3, 9), false, ((mkRat (543943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [96, 38, 16, 197, 3, 202, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (100329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [77, 208, 16, 15, 210, 12], ⟨areaIndex (0, 4, 5), true, ((mkRat (131377) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [77, 208, 16, 15, 48, 212, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (324837) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [217, 36, 32, 28, 6, 216], ⟨areaIndex (0, 4, 6), true, ((mkRat (138773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [98, 205, 35, 33, 3, 5, 209], ⟨areaIndex (0, 2, 9), true, ((mkRat (9673) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [48, 28, 218], ⟨areaIndex (0, 3, 6), false, ((mkRat (379789) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [212, 1, 23, 6, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (68429) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [31, 211, 35, 12, 214], ⟨areaIndex (4, 8, 9), true, ((mkRat (17299) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [35, 17, 33, 211, 214], ⟨areaIndex (6, 8, 9), true, ((mkRat (25509) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [20, 16, 213, 219, 21, 12, 84], ⟨areaIndex (2, 4, 5), true, ((mkRat (50349) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [212, 4, 210, 215, 8, 224, 48], ⟨areaIndex (2, 5, 8), true, ((mkRat (4021) 31250))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [15, 31, 211, 27, 16, 212, 48], ⟨areaIndex (5, 8, 9), true, ((mkRat (32959) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [225, 4, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (19667) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [212, 6, 49], ⟨areaIndex (0, 4, 8), true, ((mkRat (242259) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [15, 16, 226], ⟨areaIndex (0, 8, 9), true, ((mkRat (79459) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 35, 222], ⟨areaIndex (3, 4, 8), true, ((mkRat (35899) 100000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [35, 193, 226], ⟨areaIndex (3, 5, 8), true, ((mkRat (329827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [220, 32, 13, 90, 1, 221, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (98369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [49, 35, 229, 65, 49], ⟨areaIndex (0, 3, 9), false, ((mkRat (16997) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [77, 226, 16, 15, 228, 12], ⟨areaIndex (0, 4, 5), true, ((mkRat (65697) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [77, 226, 16, 15, 48, 230, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (162417) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [235, 36, 32, 28, 6, 234], ⟨areaIndex (0, 4, 6), true, ((mkRat (17347) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [98, 223, 35, 33, 3, 5, 227], ⟨areaIndex (0, 2, 9), true, ((mkRat (6191) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [48, 28, 236], ⟨areaIndex (0, 3, 6), false, ((mkRat (30383) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [25, 6, 31, 3, 233], ⟨areaIndex (2, 3, 4), true, ((mkRat (159197) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [230, 1, 23, 6, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (136863) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [31, 229, 35, 12, 233], ⟨areaIndex (4, 8, 9), true, ((mkRat (173009) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [20, 16, 232, 237, 21, 12, 84], ⟨areaIndex (2, 4, 5), true, ((mkRat (100699) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 232, 239, 2, 6, 21, 47], ⟨areaIndex (1, 3, 5), true, ((mkRat (25473) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [15, 31, 229, 27, 16, 230, 48], ⟨areaIndex (5, 8, 9), true, ((mkRat (131851) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 0 1 3 4), [0, 37, 240, 15, 1, 231, 48], ⟨areaIndex (1, 5, 8), true, ((mkRat (136247) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [230, 6, 49], ⟨areaIndex (0, 4, 8), true, ((mkRat (242307) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [15, 16, 244], ⟨areaIndex (0, 8, 9), true, ((mkRat (317851) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 35, 241], ⟨areaIndex (3, 4, 8), true, ((mkRat (359009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [238, 32, 13, 90, 1, 240, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (9837) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [49, 35, 247, 65, 49], ⟨areaIndex (0, 3, 9), false, ((mkRat (543889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [77, 244, 16, 15, 246, 12], ⟨areaIndex (0, 4, 5), true, ((mkRat (657) 5000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [56, 241, 35, 31, 243, 249, 245], ⟨areaIndex (1, 5, 9), true, ((mkRat (52071) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [252, 2, 16], ⟨areaIndex (0, 1, 9), true, ((mkRat (145071) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [242, 4, 251], ⟨areaIndex (0, 2, 4), true, ((mkRat (325099) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [31, 247, 35, 12, 250], ⟨areaIndex (4, 8, 9), true, ((mkRat (173017) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [35, 17, 33, 247, 250], ⟨areaIndex (6, 8, 9), true, ((mkRat (12757) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [15, 31, 247, 27, 16, 248, 48], ⟨areaIndex (5, 8, 9), true, ((mkRat (131857) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 35, 255], ⟨areaIndex (3, 4, 8), true, ((mkRat (359017) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [35, 193, 257], ⟨areaIndex (3, 5, 8), true, ((mkRat (41231) 125000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [35, 33, 256], ⟨areaIndex (3, 6, 8), true, ((mkRat (36007) 125000))⟩⟩]⟩,
   ⟨[⟨.endpoint 254 (0, 2, 4) true, [((mkRat (-325099) 1000000), []), (1, [1])]⟩,
    ⟨.endpoint 258 (3, 4, 8) false, [((mkRat (-1359017) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 255 (4, 8, 9) false, [((mkRat (-173017) 1000000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 253 (0, 1, 9) false, [((mkRat (-145071) 500000), []), (1, [0, 12])]⟩,
    ⟨.endpoint 36 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 14 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 15 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 259 (3, 5, 8) false, [((mkRat (-41231) 125000), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 260 (3, 6, 8) false, [((mkRat (-36007) 125000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 17 (0, 6, 9) false, [((mkRat (-279) 1000), []), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.endpoint 8 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩],
    [⟨0, 1, true, ((mkRat (325099) 1000000))⟩,
    ⟨1, 10, true, ((mkRat (488829) 1000000))⟩,
    ⟨2, 13, false, ((mkRat (780757) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (328901) 1000000))⟩,
    ⟨4, 6, true, ((mkRat (21381) 100000))⟩,
    ⟨5, 5, true, ((mkRat (33569) 200000))⟩,
    ⟨6, 4, true, ((mkRat (175047) 1000000))⟩,
    ⟨7, 4, false, ((mkRat (162171) 250000))⟩,
    ⟨8, 6, false, ((mkRat (643537) 1000000))⟩,
    ⟨9, 7, true, ((mkRat (196113) 500000))⟩,
    ⟨10, 11, true, ((mkRat (739461) 1000000))⟩,
    ⟨4, 6, true, ((mkRat (213927) 1000000))⟩,
    ⟨5, 5, true, ((mkRat (2101) 12500))⟩,
    ⟨6, 4, true, ((mkRat (87581) 500000))⟩,
    ⟨7, 4, false, ((mkRat (648483) 1000000))⟩,
    ⟨9, 7, true, ((mkRat (392267) 1000000))⟩,
    ⟨4, 6, true, ((mkRat (106987) 500000))⟩,
    ⟨5, 5, true, ((mkRat (168129) 1000000))⟩,
    ⟨6, 4, true, ((mkRat (87593) 500000))⟩,
    ⟨7, 4, false, ((mkRat (648441) 1000000))⟩,
    ⟨8, 6, false, ((mkRat (25741) 40000))⟩,
    ⟨9, 7, true, ((mkRat (98071) 250000))⟩],
    [((mkRat (328901) 1000000), 1), ((mkRat (325099) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (87593) 500000), (mkRat (648441) 1000000)), ((mkRat (168129) 1000000), (mkRat (646457) 1000000)), ((mkRat (106987) 500000), (mkRat (25741) 40000)), ((mkRat (98071) 250000), (mkRat (907) 1000)), ((mkRat (733889) 1000000), 1), ((mkRat (214457) 500000), (mkRat (11027) 12500)), ((mkRat (488829) 1000000), (mkRat (441077) 500000)), ((mkRat (739461) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (780757) 1000000))]⟩⟩

def bittt_node_rpmpmmpmpmStage0Input : Box := [((mkRat (77169) 250000), 1), ((mkRat (77169) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (319) 2000), (mkRat (18749) 25000)), ((mkRat (156881) 1000000), (mkRat (646457) 1000000)), ((mkRat (210627) 1000000), (mkRat (131453) 200000)), ((mkRat (181689) 500000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (423891) 1000000), (mkRat (441077) 500000)), ((mkRat (733413) 1000000), 1), ((mkRat (435511) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (852969) 1000000))]

def bittt_node_rpmpmmpmpmStage0Facts0 : List SFact := (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))

def bittt_node_rpmpmmpmpmStage0SignData1 : List SignStep := (bittt_node_rpmpmmpmpmStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpmpmStage0Facts1 : List SFact := bittt_node_rpmpmmpmpmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmStage0Facts0
theorem bittt_node_rpmpmmpmpmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts0 bittt_node_rpmpmmpmpmStage0SignData1 = some bittt_node_rpmpmmpmpmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmStage0SignData2 : List SignStep := (bittt_node_rpmpmmpmpmStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpmpmStage0Facts2 : List SFact := bittt_node_rpmpmmpmpmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmStage0Facts1
theorem bittt_node_rpmpmmpmpmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts1 bittt_node_rpmpmmpmpmStage0SignData2 = some bittt_node_rpmpmmpmpmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmStage0SignData3 : List SignStep := (bittt_node_rpmpmmpmpmStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpmpmStage0Facts3 : List SFact := bittt_node_rpmpmmpmpmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmStage0Facts2
theorem bittt_node_rpmpmmpmpmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts2 bittt_node_rpmpmmpmpmStage0SignData3 = some bittt_node_rpmpmmpmpmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmStage0SignData4 : List SignStep := (bittt_node_rpmpmmpmpmStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpmpmStage0Facts4 : List SFact := bittt_node_rpmpmmpmpmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmStage0Facts3
theorem bittt_node_rpmpmmpmpmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts3 bittt_node_rpmpmmpmpmStage0SignData4 = some bittt_node_rpmpmmpmpmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmStage0SignData5 : List SignStep := (bittt_node_rpmpmmpmpmStage0.signs.drop 32).take 5
def bittt_node_rpmpmmpmpmStage0Facts5 : List SFact := bittt_node_rpmpmmpmpmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmStage0Facts4
theorem bittt_node_rpmpmmpmpmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts4 bittt_node_rpmpmmpmpmStage0SignData5 = some bittt_node_rpmpmmpmpmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts0 bittt_node_rpmpmmpmpmStage0.signs = some bittt_node_rpmpmmpmpmStage0Facts5 := by
  let chunks := bittt_node_rpmpmmpmpmStage0SignData1 ++ (bittt_node_rpmpmmpmpmStage0SignData2 ++ (bittt_node_rpmpmmpmpmStage0SignData3 ++ (bittt_node_rpmpmmpmpmStage0SignData4 ++ (bittt_node_rpmpmmpmpmStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpmpmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts0 steps = some bittt_node_rpmpmmpmpmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmpmStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpmpmStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpmpmStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmpmpmStage0Signs4_checked (bittt_node_rpmpmmpmpmStage0Signs5_checked)))))

theorem bittt_node_rpmpmmpmpmStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpmpmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpmpmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpmpmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpmpmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpmpmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmpmpmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage0Seeds6_checked :
    (listSlice bittt_node_rpmpmmpmpmStage0.area.seeds (48,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage0Seeds_checked : bittt_node_rpmpmmpmpmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmStage0Seeds0_checked, bittt_node_rpmpmmpmpmStage0Seeds1_checked, bittt_node_rpmpmmpmpmStage0Seeds2_checked, bittt_node_rpmpmmpmpmStage0Seeds3_checked, bittt_node_rpmpmmpmpmStage0Seeds4_checked, bittt_node_rpmpmmpmpmStage0Seeds5_checked, bittt_node_rpmpmmpmpmStage0Seeds6_checked]

def bittt_node_rpmpmmpmpmStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨38, false, ((mkRat (960578137) 1000000000))⟩,
    ⟨48, false, ((mkRat (813946591) 1000000000))⟩,
    ⟨49, false, ((mkRat (853009567) 1000000000))⟩,
    ⟨78, false, ((mkRat (830186298163) 1000000000000))⟩,
    ⟨134, false, ((mkRat (44109484081) 56687500000))⟩,
    ⟨345, false, ((mkRat (657547736231) 907000000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨36, false, ((mkRat (805351) 1000000))⟩,
    ⟨39, false, ((mkRat (588579) 1000000))⟩,
    ⟨69, false, ((mkRat (66701) 100000))⟩,
    ⟨45, true, ((mkRat (26879) 250000))⟩,
    ⟨35, true, ((mkRat (103091) 1000000))⟩,
    ⟨45, true, ((mkRat (109729) 1000000))⟩,
    ⟨234, true, ((mkRat (73557) 500000))⟩,
    ⟨39, true, ((mkRat (99531) 500000))⟩,
    ⟨134, true, ((mkRat (7977) 62500))⟩,
    ⟨48, true, ((mkRat (133509) 1000000))⟩,
    ⟨46, true, ((mkRat (121583) 1000000))⟩,
    ⟨489, true, ((mkRat (153741) 1000000))⟩,
    ⟨245, true, ((mkRat (49229) 500000))⟩,
    ⟨258, true, ((mkRat (13453) 125000))⟩,
    ⟨578, true, ((mkRat (65433) 500000))⟩,
    ⟨589, true, ((mkRat (113417) 1000000))⟩,
    ⟨28, true, ((mkRat (36703) 125000))⟩,
    ⟨36, false, ((mkRat (12137) 15625))⟩,
    ⟨89, false, ((mkRat (668517) 1000000))⟩,
    ⟨48, true, ((mkRat (22403) 125000))⟩,
    ⟨78, true, ((mkRat (158433) 500000))⟩,
    ⟨89, true, ((mkRat (299417) 1000000))⟩,
    ⟨348, true, ((mkRat (339741) 1000000))⟩,
    ⟨45, true, ((mkRat (58237) 500000))⟩,
    ⟨145, true, ((mkRat (48573) 500000))⟩,
    ⟨19, false, ((mkRat (439381) 500000))⟩,
    ⟨39, false, ((mkRat (284081) 500000))⟩,
    ⟨235, true, ((mkRat (98899) 1000000))⟩,
    ⟨578, true, ((mkRat (166221) 1000000))⟩,
    ⟨589, true, ((mkRat (57347) 500000))⟩,
    ⟨358, false, ((mkRat (734947) 1000000))⟩,
    ⟨35, true, ((mkRat (124237) 1000000))⟩,
    ⟨45, true, ((mkRat (121477) 1000000))⟩,
    ⟨345, false, ((mkRat (65533) 100000))⟩,
    ⟨46, true, ((mkRat (13617) 100000))⟩,
    ⟨368, false, ((mkRat (313963) 500000))⟩,
    ⟨49, false, ((mkRat (419747) 500000))⟩,
    ⟨29, true, ((mkRat (150261) 1000000))⟩,
    ⟨69, false, ((mkRat (152581) 250000))⟩,
    ⟨89, true, ((mkRat (150347) 500000))⟩,
    ⟨45, true, ((mkRat (126499) 1000000))⟩,
    ⟨234, true, ((mkRat (381) 2500))⟩,
    ⟨134, true, ((mkRat (33643) 250000))⟩,
    ⟨46, true, ((mkRat (136883) 1000000))⟩,
    ⟨489, true, ((mkRat (162817) 1000000))⟩,
    ⟨689, true, ((mkRat (94887) 1000000))⟩,
    ⟨245, true, ((mkRat (99899) 1000000))⟩,
    ⟨258, true, ((mkRat (59843) 500000))⟩,
    ⟨589, true, ((mkRat (125221) 1000000))⟩,
    ⟨28, true, ((mkRat (152843) 500000))⟩,
    ⟨36, false, ((mkRat (190367) 250000))⟩,
    ⟨48, true, ((mkRat (10861) 50000))⟩,
    ⟨89, true, ((mkRat (311221) 1000000))⟩,
    ⟨348, true, ((mkRat (348817) 1000000))⟩,
    ⟨145, true, ((mkRat (98077) 1000000))⟩,
    ⟨39, false, ((mkRat (278179) 500000))⟩,
    ⟨235, true, ((mkRat (4979) 50000))⟩,
    ⟨45, true, ((mkRat (126763) 1000000))⟩,
    ⟨345, false, ((mkRat (654067) 1000000))⟩,
    ⟨46, true, ((mkRat (27437) 200000))⟩,
    ⟨368, false, ((mkRat (15693) 25000))⟩,
    ⟨29, true, ((mkRat (152067) 1000000))⟩,
    ⟨69, false, ((mkRat (609309) 1000000))⟩,
    ⟨45, true, ((mkRat (25373) 200000))⟩,
    ⟨234, true, ((mkRat (77817) 500000))⟩,
    ⟨134, true, ((mkRat (13561) 100000))⟩,
    ⟨46, true, ((mkRat (137199) 1000000))⟩,
    ⟨489, true, ((mkRat (168031) 1000000))⟩,
    ⟨689, true, ((mkRat (4933) 50000))⟩,
    ⟨245, true, ((mkRat (5013) 50000))⟩,
    ⟨258, true, ((mkRat (124729) 1000000))⟩,
    ⟨589, true, ((mkRat (25807) 200000))⟩,
    ⟨28, true, ((mkRat (310729) 1000000))⟩,
    ⟨36, false, ((mkRat (11893) 15625))⟩,
    ⟨48, true, ((mkRat (28287) 125000))⟩,
    ⟨89, true, ((mkRat (63007) 200000))⟩,
    ⟨348, true, ((mkRat (354031) 1000000))⟩,
    ⟨145, true, ((mkRat (49103) 500000))⟩,
    ⟨39, false, ((mkRat (17267) 31250))⟩,
    ⟨235, true, ((mkRat (49969) 500000))⟩,
    ⟨45, true, ((mkRat (5121) 40000))⟩,
    ⟨345, false, ((mkRat (326671) 500000))⟩,
    ⟨46, true, ((mkRat (137517) 1000000))⟩,
    ⟨368, false, ((mkRat (627601) 1000000))⟩,
    ⟨29, true, ((mkRat (6113) 40000))⟩,
    ⟨36, false, ((mkRat (380417) 500000))⟩,
    ⟨234, true, ((mkRat (39177) 250000))⟩,
    ⟨134, true, ((mkRat (27241) 200000))⟩,
    ⟨489, true, ((mkRat (169833) 1000000))⟩,
    ⟨689, true, ((mkRat (99983) 1000000))⟩,
    ⟨245, true, ((mkRat (100367) 1000000))⟩,
    ⟨258, true, ((mkRat (126287) 1000000))⟩,
    ⟨589, true, ((mkRat (65299) 500000))⟩,
    ⟨28, true, ((mkRat (312287) 1000000))⟩,
    ⟨48, true, ((mkRat (23151) 100000))⟩,
    ⟨89, true, ((mkRat (158299) 500000))⟩,
    ⟨348, true, ((mkRat (355833) 1000000))⟩,
    ⟨145, true, ((mkRat (98281) 1000000))⟩,
    ⟨39, false, ((mkRat (550981) 1000000))⟩,
    ⟨235, true, ((mkRat (100057) 1000000))⟩,
    ⟨45, true, ((mkRat (128751) 1000000))⟩,
    ⟨345, false, ((mkRat (653091) 1000000))⟩,
    ⟨46, true, ((mkRat (137673) 1000000))⟩,
    ⟨368, false, ((mkRat (627559) 1000000))⟩,
    ⟨29, true, ((mkRat (7653) 50000))⟩,
    ⟨36, false, ((mkRat (380339) 500000))⟩,
    ⟨36, true, ((mkRat (311167) 1000000))⟩,
    ⟨234, true, ((mkRat (157153) 1000000))⟩,
    ⟨134, true, ((mkRat (136411) 1000000))⟩,
    ⟨489, true, ((mkRat (85289) 500000))⟩,
    ⟨689, true, ((mkRat (10053) 100000))⟩,
    ⟨245, true, ((mkRat (100407) 1000000))⟩,
    ⟨258, true, ((mkRat (127037) 1000000))⟩,
    ⟨589, true, ((mkRat (131207) 1000000))⟩,
    ⟨28, true, ((mkRat (313037) 1000000))⟩,
    ⟨48, true, ((mkRat (7291) 31250))⟩,
    ⟨89, true, ((mkRat (317207) 1000000))⟩,
    ⟨348, true, ((mkRat (178289) 500000))⟩,
    ⟨26, false, ((mkRat (823201) 1000000))⟩,
    ⟨145, true, ((mkRat (98307) 1000000))⟩,
    ⟨39, false, ((mkRat (137593) 250000))⟩,
    ⟨235, true, ((mkRat (50053) 500000))⟩,
    ⟨45, true, ((mkRat (129001) 1000000))⟩,
    ⟨345, false, ((mkRat (163247) 250000))⟩,
    ⟨46, true, ((mkRat (13773) 100000))⟩,
    ⟨368, false, ((mkRat (313771) 500000))⟩,
    ⟨29, true, ((mkRat (153173) 1000000))⟩,
    ⟨36, false, ((mkRat (760621) 1000000))⟩,
    ⟨234, true, ((mkRat (78663) 500000))⟩,
    ⟨134, true, ((mkRat (8531) 62500))⟩,
    ⟨489, true, ((mkRat (17087) 100000))⟩,
    ⟨689, true, ((mkRat (20149) 200000))⟩,
    ⟨245, true, ((mkRat (12553) 125000))⟩,
    ⟨258, true, ((mkRat (127313) 1000000))⟩,
    ⟨589, true, ((mkRat (16431) 125000))⟩,
    ⟨28, true, ((mkRat (313313) 1000000))⟩,
    ⟨48, true, ((mkRat (234057) 1000000))⟩,
    ⟨89, true, ((mkRat (39681) 125000))⟩,
    ⟨348, true, ((mkRat (35687) 100000))⟩,
    ⟨359, true, ((mkRat (52491) 500000))⟩,
    ⟨145, true, ((mkRat (49159) 500000))⟩,
    ⟨39, false, ((mkRat (550131) 1000000))⟩,
    ⟨235, true, ((mkRat (50063) 500000))⟩,
    ⟨45, true, ((mkRat (25821) 200000))⟩,
    ⟨345, false, ((mkRat (652947) 1000000))⟩,
    ⟨46, true, ((mkRat (68877) 500000))⟩,
    ⟨368, false, ((mkRat (39221) 62500))⟩,
    ⟨29, true, ((mkRat (30643) 200000))⟩,
    ⟨36, false, ((mkRat (760597) 1000000))⟩,
    ⟨234, true, ((mkRat (31479) 200000))⟩,
    ⟨134, true, ((mkRat (13653) 100000))⟩,
    ⟨489, true, ((mkRat (34197) 200000))⟩,
    ⟨689, true, ((mkRat (100829) 1000000))⟩,
    ⟨245, true, ((mkRat (10043) 100000))⟩,
    ⟨258, true, ((mkRat (1991) 15625))⟩,
    ⟨589, true, ((mkRat (131543) 1000000))⟩,
    ⟨28, true, ((mkRat (19589) 62500))⟩,
    ⟨48, true, ((mkRat (234349) 1000000))⟩,
    ⟨89, true, ((mkRat (317543) 1000000))⟩,
    ⟨348, true, ((mkRat (71397) 200000))⟩,
    ⟨145, true, ((mkRat (49161) 500000))⟩,
    ⟨39, false, ((mkRat (137509) 250000))⟩,
    ⟨235, true, ((mkRat (100133) 1000000))⟩,
    ⟨45, true, ((mkRat (64573) 500000))⟩,
    ⟨345, false, ((mkRat (652931) 1000000))⟩,
    ⟨46, true, ((mkRat (137763) 1000000))⟩,
    ⟨368, false, ((mkRat (627533) 1000000))⟩,
    ⟨29, true, ((mkRat (153231) 1000000))⟩,
    ⟨36, false, ((mkRat (190147) 250000))⟩,
    ⟨134, true, ((mkRat (136543) 1000000))⟩,
    ⟨489, true, ((mkRat (171031) 1000000))⟩,
    ⟨689, true, ((mkRat (100863) 1000000))⟩,
    ⟨245, true, ((mkRat (100433) 1000000))⟩,
    ⟨258, true, ((mkRat (31867) 250000))⟩,
    ⟨589, true, ((mkRat (131581) 1000000))⟩,
    ⟨24, true, ((mkRat (322579) 1000000))⟩,
    ⟨28, true, ((mkRat (78367) 250000))⟩,
    ⟨48, true, ((mkRat (7327) 31250))⟩,
    ⟨89, true, ((mkRat (317581) 1000000))⟩,
    ⟨348, true, ((mkRat (357031) 1000000))⟩,
    ⟨358, true, ((mkRat (329563) 1000000))⟩,
    ⟨13, true, ((mkRat (322579) 1000000))⟩,
    ⟨145, true, ((mkRat (24581) 250000))⟩,
    ⟨39, false, ((mkRat (274999) 500000))⟩,
    ⟨45, true, ((mkRat (64581) 500000))⟩,
    ⟨345, false, ((mkRat (26117) 40000))⟩,
    ⟨368, false, ((mkRat (156883) 250000))⟩,
    ⟨29, true, ((mkRat (76619) 500000))⟩,
    ⟨234, true, ((mkRat (157433) 1000000))⟩,
    ⟨134, true, ((mkRat (34137) 250000))⟩,
    ⟨489, true, ((mkRat (171049) 1000000))⟩,
    ⟨245, true, ((mkRat (50217) 500000))⟩,
    ⟨135, true, ((mkRat (25431) 250000))⟩,
    ⟨589, true, ((mkRat (32899) 250000))⟩,
    ⟨158, true, ((mkRat (134511) 1000000))⟩,
    ⟨48, true, ((mkRat (23451) 100000))⟩,
    ⟨89, true, ((mkRat (79399) 250000))⟩,
    ⟨348, true, ((mkRat (357049) 1000000))⟩,
    ⟨39, false, ((mkRat (549983) 1000000))⟩,
    ⟨235, true, ((mkRat (100137) 1000000))⟩,
    ⟨45, true, ((mkRat (8073) 62500))⟩,
    ⟨159, true, ((mkRat (51919) 500000))⟩,
    ⟨19, true, ((mkRat (144919) 500000))⟩,
    ⟨24, true, ((mkRat (161301) 500000))⟩,
    ⟨489, true, ((mkRat (10691) 62500))⟩,
    ⟨689, true, ((mkRat (50441) 500000))⟩,
    ⟨258, true, ((mkRat (31873) 250000))⟩,
    ⟨589, true, ((mkRat (65801) 500000))⟩,
    ⟨28, true, ((mkRat (78373) 250000))⟩,
    ⟨348, true, ((mkRat (5579) 15625))⟩,
    ⟨358, true, ((mkRat (20599) 62500))⟩,
    ⟨368, true, ((mkRat (143441) 500000))⟩,
    ⟨13, true, ((mkRat (161301) 500000))⟩]
theorem bittt_node_rpmpmmpmpmStage0Records_eq : bittt_node_rpmpmmpmpmStage0Records = bittt_node_rpmpmmpmpmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpmpmStage0Area0_checked :
    bittt_node_rpmpmmpmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts5 bittt_node_rpmpmmpmpmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage0Area1_checked :
    bittt_node_rpmpmmpmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts5 bittt_node_rpmpmmpmpmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage0Area2_checked :
    bittt_node_rpmpmmpmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts5 bittt_node_rpmpmmpmpmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage0Area3_checked :
    bittt_node_rpmpmmpmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts5 bittt_node_rpmpmmpmpmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage0Area4_checked :
    bittt_node_rpmpmmpmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts5 bittt_node_rpmpmmpmpmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage0Area5_checked :
    bittt_node_rpmpmmpmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts5 bittt_node_rpmpmmpmpmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage0Area6_checked :
    bittt_node_rpmpmmpmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts5 bittt_node_rpmpmmpmpmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage0Area7_checked :
    bittt_node_rpmpmmpmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts5 bittt_node_rpmpmmpmpmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage0Area8_checked :
    bittt_node_rpmpmmpmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts5 bittt_node_rpmpmmpmpmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage0Area9_checked :
    bittt_node_rpmpmmpmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts5 bittt_node_rpmpmmpmpmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage0Area10_checked :
    bittt_node_rpmpmmpmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts5 bittt_node_rpmpmmpmpmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage0Area11_checked :
    bittt_node_rpmpmmpmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts5 bittt_node_rpmpmmpmpmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage0Area12_checked :
    bittt_node_rpmpmmpmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts5 bittt_node_rpmpmmpmpmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage0Area13_checked :
    bittt_node_rpmpmmpmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts5 bittt_node_rpmpmmpmpmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage0Area14_checked :
    bittt_node_rpmpmmpmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts5 bittt_node_rpmpmmpmpmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage0Area15_checked :
    bittt_node_rpmpmmpmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts5 bittt_node_rpmpmmpmpmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage0Area16_checked :
    bittt_node_rpmpmmpmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts5 bittt_node_rpmpmmpmpmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage0Area17_checked :
    bittt_node_rpmpmmpmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts5 bittt_node_rpmpmmpmpmStage0Records (204,9) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage0Area_checked :
    bittt_node_rpmpmmpmpmStage0.area.check .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpmpmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 9)] bittt_node_rpmpmmpmpmStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpmpmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmStage0Area0_checked, bittt_node_rpmpmmpmpmStage0Area1_checked, bittt_node_rpmpmmpmpmStage0Area2_checked, bittt_node_rpmpmmpmpmStage0Area3_checked, bittt_node_rpmpmmpmpmStage0Area4_checked, bittt_node_rpmpmmpmpmStage0Area5_checked, bittt_node_rpmpmmpmpmStage0Area6_checked, bittt_node_rpmpmmpmpmStage0Area7_checked, bittt_node_rpmpmmpmpmStage0Area8_checked, bittt_node_rpmpmmpmpmStage0Area9_checked, bittt_node_rpmpmmpmpmStage0Area10_checked, bittt_node_rpmpmmpmpmStage0Area11_checked, bittt_node_rpmpmmpmpmStage0Area12_checked, bittt_node_rpmpmmpmpmStage0Area13_checked, bittt_node_rpmpmmpmpmStage0Area14_checked, bittt_node_rpmpmmpmpmStage0Area15_checked, bittt_node_rpmpmmpmpmStage0Area16_checked, bittt_node_rpmpmmpmpmStage0Area17_checked]

theorem bittt_node_rpmpmmpmpmStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpmpmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts5 bittt_node_rpmpmmpmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmpmpmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts5 bittt_node_rpmpmmpmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmpmpmStage0.coordinate.factors (16,1)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts5 bittt_node_rpmpmmpmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage0Factors_checked : bittt_node_rpmpmmpmpmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts5 bittt_node_rpmpmmpmpmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmStage0Factors0_checked, bittt_node_rpmpmmpmpmStage0Factors1_checked, bittt_node_rpmpmmpmpmStage0Factors2_checked]

def bittt_node_rpmpmmpmpmStage0CutData1 : List Cut := (bittt_node_rpmpmmpmpmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpmpmStage0CutBox1 : Box := [((mkRat (161301) 500000), 1), ((mkRat (161301) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (319) 2000), (mkRat (18749) 25000)), ((mkRat (156881) 1000000), (mkRat (646457) 1000000)), ((mkRat (210627) 1000000), (mkRat (131453) 200000)), ((mkRat (181689) 500000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (486667) 1000000), (mkRat (441077) 500000)), ((mkRat (733413) 1000000), 1), ((mkRat (435511) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (391621) 500000))]
theorem bittt_node_rpmpmmpmpmStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0CutData1 = some bittt_node_rpmpmmpmpmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmStage0CutData2 : List Cut := (bittt_node_rpmpmmpmpmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpmpmStage0CutBox2 : Box := [((mkRat (328557) 1000000), 1), ((mkRat (161301) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (42339) 250000), (mkRat (18749) 25000)), ((mkRat (82793) 500000), (mkRat (646457) 1000000)), ((mkRat (210639) 1000000), (mkRat (131453) 200000)), ((mkRat (181689) 500000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (486667) 1000000), (mkRat (441077) 500000)), ((mkRat (733413) 1000000), 1), ((mkRat (435511) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (391621) 500000))]
theorem bittt_node_rpmpmmpmpmStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmpmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmStage0CutBox1 bittt_node_rpmpmmpmpmStage0CutData2 = some bittt_node_rpmpmmpmpmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmStage0CutData3 : List Cut := (bittt_node_rpmpmmpmpmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpmpmStage0CutBox3 : Box := [((mkRat (328557) 1000000), 1), ((mkRat (161301) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (42339) 250000), (mkRat (130383) 200000)), ((mkRat (82793) 500000), (mkRat (646457) 1000000)), ((mkRat (210639) 1000000), (mkRat (648573) 1000000)), ((mkRat (391099) 1000000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (486667) 1000000), (mkRat (441077) 500000)), ((mkRat (36963) 50000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (391621) 500000))]
theorem bittt_node_rpmpmmpmpmStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmpmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmStage0CutBox2 bittt_node_rpmpmmpmpmStage0CutData3 = some bittt_node_rpmpmmpmpmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmStage0CutData4 : List Cut := (bittt_node_rpmpmmpmpmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpmpmStage0CutBox4 : Box := [((mkRat (328557) 1000000), 1), ((mkRat (161301) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (173611) 1000000), (mkRat (130383) 200000)), ((mkRat (83549) 500000), (mkRat (646457) 1000000)), ((mkRat (42593) 200000), (mkRat (648573) 1000000)), ((mkRat (391099) 1000000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (214457) 500000), (mkRat (11027) 12500)), ((mkRat (486667) 1000000), (mkRat (441077) 500000)), ((mkRat (36963) 50000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (391621) 500000))]
theorem bittt_node_rpmpmmpmpmStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmpmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmStage0CutBox3 bittt_node_rpmpmmpmpmStage0CutData4 = some bittt_node_rpmpmmpmpmStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmStage0CutData5 : List Cut := (bittt_node_rpmpmmpmpmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpmpmStage0CutBox5 : Box := [((mkRat (328557) 1000000), 1), ((mkRat (161301) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (173611) 1000000), (mkRat (81327) 125000)), ((mkRat (83549) 500000), (mkRat (646457) 1000000)), ((mkRat (106829) 500000), (mkRat (644971) 1000000)), ((mkRat (195963) 500000), (mkRat (907) 1000)), ((mkRat (733889) 1000000), 1), ((mkRat (214457) 500000), (mkRat (11027) 12500)), ((mkRat (486667) 1000000), (mkRat (441077) 500000)), ((mkRat (36963) 50000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (391621) 500000))]
theorem bittt_node_rpmpmmpmpmStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmpmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmStage0CutBox4 bittt_node_rpmpmmpmpmStage0CutData5 = some bittt_node_rpmpmmpmpmStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpmpmStage0CutData6 : List Cut := (bittt_node_rpmpmmpmpmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpmpmStage0CutBox6 : Box := [((mkRat (328557) 1000000), 1), ((mkRat (161301) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (174499) 1000000), (mkRat (650301) 1000000)), ((mkRat (20933) 125000), (mkRat (646457) 1000000)), ((mkRat (106829) 500000), (mkRat (10076) 15625)), ((mkRat (98043) 250000), (mkRat (907) 1000)), ((mkRat (733889) 1000000), 1), ((mkRat (214457) 500000), (mkRat (11027) 12500)), ((mkRat (486667) 1000000), (mkRat (441077) 500000)), ((mkRat (36963) 50000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (391621) 500000))]
theorem bittt_node_rpmpmmpmpmStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmpmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmStage0CutBox5 bittt_node_rpmpmmpmpmStage0CutData6 = some bittt_node_rpmpmmpmpmStage0CutBox6 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0.coordinate.updates = some bittt_node_rpmpmmpmpmStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmpmpmStage0CutData1 ++ (bittt_node_rpmpmmpmpmStage0CutData2 ++ (bittt_node_rpmpmmpmpmStage0CutData3 ++ (bittt_node_rpmpmmpmpmStage0CutData4 ++ (bittt_node_rpmpmmpmpmStage0CutData5 ++ (bittt_node_rpmpmmpmpmStage0CutData6)))))
  have hUpdates : chunks = bittt_node_rpmpmmpmpmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpmpmStage0CutBox6 = bittt_node_rpmpmmpmpmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmStage0Input updates = some bittt_node_rpmpmmpmpmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpmpmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmStage0Cut5_checked (bittt_node_rpmpmmpmpmStage0Cut6_checked)))))))

theorem bittt_node_rpmpmmpmpmStage0Coordinate_checked :
    bittt_node_rpmpmmpmpmStage0.coordinate.check .bittt bittt_node_rpmpmmpmpmStage0Input bittt_node_rpmpmmpmpmStage0Facts5 bittt_node_rpmpmmpmpmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpmpmStage0Factors_checked bittt_node_rpmpmmpmpmStage0Cuts_checked

theorem bittt_node_rpmpmmpmpmStage0_checked : bittt_node_rpmpmmpmpmStage0.check .bittt bittt_node_rpmpmmpmpmStage0Input (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpmpmStage0Signs_checked bittt_node_rpmpmmpmpmStage0Area_checked (bittt_node_rpmpmmpmpmStage0Records_eq ▸ bittt_node_rpmpmmpmpmStage0Coordinate_checked)

def bittt_node_rpmpmmpmpmStage1Input : Box := [((mkRat (328557) 1000000), 1), ((mkRat (161301) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (174499) 1000000), (mkRat (650301) 1000000)), ((mkRat (20933) 125000), (mkRat (646457) 1000000)), ((mkRat (106829) 500000), (mkRat (10076) 15625)), ((mkRat (98043) 250000), (mkRat (907) 1000)), ((mkRat (733889) 1000000), 1), ((mkRat (214457) 500000), (mkRat (11027) 12500)), ((mkRat (486667) 1000000), (mkRat (441077) 500000)), ((mkRat (36963) 50000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (391621) 500000))]

def bittt_node_rpmpmmpmpmStage1Facts0 : List SFact := (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))

def bittt_node_rpmpmmpmpmStage1SignData1 : List SignStep := (bittt_node_rpmpmmpmpmStage1.signs.drop 0).take 8
def bittt_node_rpmpmmpmpmStage1Facts1 : List SFact := bittt_node_rpmpmmpmpmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmStage1Facts0
theorem bittt_node_rpmpmmpmpmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts0 bittt_node_rpmpmmpmpmStage1SignData1 = some bittt_node_rpmpmmpmpmStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmStage1SignData2 : List SignStep := (bittt_node_rpmpmmpmpmStage1.signs.drop 8).take 8
def bittt_node_rpmpmmpmpmStage1Facts2 : List SFact := bittt_node_rpmpmmpmpmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmStage1Facts1
theorem bittt_node_rpmpmmpmpmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts1 bittt_node_rpmpmmpmpmStage1SignData2 = some bittt_node_rpmpmmpmpmStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmStage1SignData3 : List SignStep := (bittt_node_rpmpmmpmpmStage1.signs.drop 16).take 8
def bittt_node_rpmpmmpmpmStage1Facts3 : List SFact := bittt_node_rpmpmmpmpmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmStage1Facts2
theorem bittt_node_rpmpmmpmpmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts2 bittt_node_rpmpmmpmpmStage1SignData3 = some bittt_node_rpmpmmpmpmStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmStage1SignData4 : List SignStep := (bittt_node_rpmpmmpmpmStage1.signs.drop 24).take 8
def bittt_node_rpmpmmpmpmStage1Facts4 : List SFact := bittt_node_rpmpmmpmpmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmStage1Facts3
theorem bittt_node_rpmpmmpmpmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts3 bittt_node_rpmpmmpmpmStage1SignData4 = some bittt_node_rpmpmmpmpmStage1Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmStage1SignData5 : List SignStep := (bittt_node_rpmpmmpmpmStage1.signs.drop 32).take 5
def bittt_node_rpmpmmpmpmStage1Facts5 : List SFact := bittt_node_rpmpmmpmpmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmStage1Facts4
theorem bittt_node_rpmpmmpmpmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts4 bittt_node_rpmpmmpmpmStage1SignData5 = some bittt_node_rpmpmmpmpmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts0 bittt_node_rpmpmmpmpmStage1.signs = some bittt_node_rpmpmmpmpmStage1Facts5 := by
  let chunks := bittt_node_rpmpmmpmpmStage1SignData1 ++ (bittt_node_rpmpmmpmpmStage1SignData2 ++ (bittt_node_rpmpmmpmpmStage1SignData3 ++ (bittt_node_rpmpmmpmpmStage1SignData4 ++ (bittt_node_rpmpmmpmpmStage1SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpmpmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts0 steps = some bittt_node_rpmpmmpmpmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmpmStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmpmpmStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmpmpmStage1Signs3_checked (replaySigns_compose bittt_node_rpmpmmpmpmStage1Signs4_checked (bittt_node_rpmpmmpmpmStage1Signs5_checked)))))

theorem bittt_node_rpmpmmpmpmStage1Seeds0_checked :
    (listSlice bittt_node_rpmpmmpmpmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage1Seeds1_checked :
    (listSlice bittt_node_rpmpmmpmpmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage1Seeds2_checked :
    (listSlice bittt_node_rpmpmmpmpmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage1Seeds3_checked :
    (listSlice bittt_node_rpmpmmpmpmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage1Seeds4_checked :
    (listSlice bittt_node_rpmpmmpmpmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage1Seeds5_checked :
    (listSlice bittt_node_rpmpmmpmpmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage1Seeds6_checked :
    (listSlice bittt_node_rpmpmmpmpmStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage1Seeds7_checked :
    (listSlice bittt_node_rpmpmmpmpmStage1.area.seeds (56,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage1Seeds_checked : bittt_node_rpmpmmpmpmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmStage1Seeds0_checked, bittt_node_rpmpmmpmpmStage1Seeds1_checked, bittt_node_rpmpmmpmpmStage1Seeds2_checked, bittt_node_rpmpmmpmpmStage1Seeds3_checked, bittt_node_rpmpmmpmpmStage1Seeds4_checked, bittt_node_rpmpmmpmpmStage1Seeds5_checked, bittt_node_rpmpmmpmpmStage1Seeds6_checked, bittt_node_rpmpmmpmpmStage1Seeds7_checked]

def bittt_node_rpmpmmpmpmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (328557) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨38, false, ((mkRat (954739969) 1000000000))⟩,
    ⟨47, false, ((mkRat (480055499) 500000000))⟩,
    ⟨48, false, ((mkRat (40670141) 50000000))⟩,
    ⟨49, false, ((mkRat (853009567) 1000000000))⟩,
    ⟨78, false, ((mkRat (395630855181) 500000000000))⟩,
    ⟨134, false, ((mkRat (173744040943) 226750000000))⟩,
    ⟨345, false, ((mkRat (160178030967) 226750000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨389, false, ((mkRat (112568686337) 500000000000))⟩,
    ⟨36, false, ((mkRat (805351) 1000000))⟩,
    ⟨39, false, ((mkRat (29137) 50000))⟩,
    ⟨69, false, ((mkRat (66701) 100000))⟩,
    ⟨45, true, ((mkRat (26879) 250000))⟩,
    ⟨35, true, ((mkRat (103091) 1000000))⟩,
    ⟨45, true, ((mkRat (109729) 1000000))⟩,
    ⟨234, true, ((mkRat (37147) 250000))⟩,
    ⟨39, true, ((mkRat (99531) 500000))⟩,
    ⟨134, true, ((mkRat (63859) 500000))⟩,
    ⟨48, true, ((mkRat (6779) 50000))⟩,
    ⟨46, true, ((mkRat (124777) 1000000))⟩,
    ⟨467, true, ((mkRat (100221) 1000000))⟩,
    ⟨489, true, ((mkRat (155281) 1000000))⟩,
    ⟨245, true, ((mkRat (49233) 500000))⟩,
    ⟨258, true, ((mkRat (107823) 1000000))⟩,
    ⟨578, true, ((mkRat (65433) 500000))⟩,
    ⟨589, true, ((mkRat (113417) 1000000))⟩,
    ⟨28, true, ((mkRat (293823) 1000000))⟩,
    ⟨36, false, ((mkRat (386787) 500000))⟩,
    ⟨89, false, ((mkRat (331339) 500000))⟩,
    ⟨48, true, ((mkRat (186603) 1000000))⟩,
    ⟨78, true, ((mkRat (158433) 500000))⟩,
    ⟨89, true, ((mkRat (299417) 1000000))⟩,
    ⟨348, true, ((mkRat (341281) 1000000))⟩,
    ⟨45, true, ((mkRat (5869) 50000))⟩,
    ⟨145, true, ((mkRat (97173) 1000000))⟩,
    ⟨19, false, ((mkRat (878021) 1000000))⟩,
    ⟨39, false, ((mkRat (562323) 1000000))⟩,
    ⟨235, true, ((mkRat (4953) 50000))⟩,
    ⟨578, true, ((mkRat (166221) 1000000))⟩,
    ⟨589, true, ((mkRat (57431) 500000))⟩,
    ⟨457, false, ((mkRat (72349) 100000))⟩,
    ⟨35, true, ((mkRat (31333) 250000))⟩,
    ⟨45, true, ((mkRat (123583) 1000000))⟩,
    ⟨345, false, ((mkRat (652153) 1000000))⟩,
    ⟨358, false, ((mkRat (17959) 25000))⟩,
    ⟨46, true, ((mkRat (68567) 500000))⟩,
    ⟨368, false, ((mkRat (615549) 1000000))⟩,
    ⟨49, false, ((mkRat (839423) 1000000))⟩,
    ⟨29, true, ((mkRat (151443) 1000000))⟩,
    ⟨368, false, ((mkRat (153433) 250000))⟩,
    ⟨69, false, ((mkRat (609289) 1000000))⟩,
    ⟨89, true, ((mkRat (150431) 500000))⟩,
    ⟨45, true, ((mkRat (126861) 1000000))⟩,
    ⟨234, true, ((mkRat (153983) 1000000))⟩,
    ⟨134, true, ((mkRat (134839) 1000000))⟩,
    ⟨46, true, ((mkRat (137601) 1000000))⟩,
    ⟨489, true, ((mkRat (32907) 200000))⟩,
    ⟨689, true, ((mkRat (959) 10000))⟩,
    ⟨245, true, ((mkRat (100119) 1000000))⟩,
    ⟨258, true, ((mkRat (483) 4000))⟩,
    ⟨589, true, ((mkRat (125413) 1000000))⟩,
    ⟨28, true, ((mkRat (1227) 4000))⟩,
    ⟨36, false, ((mkRat (3043) 4000))⟩,
    ⟨48, true, ((mkRat (112299) 500000))⟩,
    ⟨89, true, ((mkRat (311413) 1000000))⟩,
    ⟨348, true, ((mkRat (70107) 200000))⟩,
    ⟨145, true, ((mkRat (49057) 500000))⟩,
    ⟨39, false, ((mkRat (550327) 1000000))⟩,
    ⟨235, true, ((mkRat (24939) 250000))⟩,
    ⟨45, true, ((mkRat (25783) 200000))⟩,
    ⟨345, false, ((mkRat (325427) 500000))⟩,
    ⟨46, true, ((mkRat (138169) 1000000))⟩,
    ⟨29, true, ((mkRat (76787) 500000))⟩,
    ⟨36, false, ((mkRat (380091) 500000))⟩,
    ⟨234, true, ((mkRat (157339) 1000000))⟩,
    ⟨134, true, ((mkRat (135897) 1000000))⟩,
    ⟨489, true, ((mkRat (33981) 200000))⟩,
    ⟨689, true, ((mkRat (49887) 500000))⟩,
    ⟨245, true, ((mkRat (2513) 25000))⟩,
    ⟨258, true, ((mkRat (62927) 500000))⟩,
    ⟨589, true, ((mkRat (517) 4000))⟩,
    ⟨28, true, ((mkRat (155927) 500000))⟩,
    ⟨48, true, ((mkRat (58463) 250000))⟩,
    ⟨89, true, ((mkRat (1261) 4000))⟩,
    ⟨348, true, ((mkRat (71181) 200000))⟩,
    ⟨145, true, ((mkRat (98247) 1000000))⟩,
    ⟨39, false, ((mkRat (54649) 100000))⟩,
    ⟨235, true, ((mkRat (3129) 31250))⟩,
    ⟨45, true, ((mkRat (65107) 500000))⟩,
    ⟨345, false, ((mkRat (650101) 1000000))⟩,
    ⟨46, true, ((mkRat (27703) 200000))⟩,
    ⟨29, true, ((mkRat (38587) 250000))⟩,
    ⟨36, false, ((mkRat (189959) 250000))⟩,
    ⟨234, true, ((mkRat (39611) 250000))⟩,
    ⟨134, true, ((mkRat (136511) 1000000))⟩,
    ⟨489, true, ((mkRat (171751) 1000000))⟩,
    ⟨689, true, ((mkRat (101127) 1000000))⟩,
    ⟨245, true, ((mkRat (100629) 1000000))⟩,
    ⟨258, true, ((mkRat (127453) 1000000))⟩,
    ⟨589, true, ((mkRat (65417) 500000))⟩,
    ⟨28, true, ((mkRat (313453) 1000000))⟩,
    ⟨48, true, ((mkRat (119611) 500000))⟩,
    ⟨89, true, ((mkRat (158417) 500000))⟩,
    ⟨348, true, ((mkRat (357751) 1000000))⟩,
    ⟨145, true, ((mkRat (3933) 40000))⟩,
    ⟨39, false, ((mkRat (272453) 500000))⟩,
    ⟨235, true, ((mkRat (401) 4000))⟩,
    ⟨45, true, ((mkRat (16371) 125000))⟩,
    ⟨345, false, ((mkRat (324921) 500000))⟩,
    ⟨46, true, ((mkRat (69339) 500000))⟩,
    ⟨29, true, ((mkRat (15459) 100000))⟩,
    ⟨36, false, ((mkRat (759673) 1000000))⟩,
    ⟨36, true, ((mkRat (38929) 125000))⟩,
    ⟨234, true, ((mkRat (31781) 200000))⟩,
    ⟨134, true, ((mkRat (68361) 500000))⟩,
    ⟨489, true, ((mkRat (4313) 25000))⟩,
    ⟨689, true, ((mkRat (101691) 1000000))⟩,
    ⟨245, true, ((mkRat (10067) 100000))⟩,
    ⟨258, true, ((mkRat (64113) 500000))⟩,
    ⟨589, true, ((mkRat (131453) 1000000))⟩,
    ⟨28, true, ((mkRat (157113) 500000))⟩,
    ⟨48, true, ((mkRat (60267) 250000))⟩,
    ⟨89, true, ((mkRat (317453) 1000000))⟩,
    ⟨348, true, ((mkRat (8963) 25000))⟩,
    ⟨26, false, ((mkRat (164519) 200000))⟩,
    ⟨145, true, ((mkRat (6147) 62500))⟩,
    ⟨39, false, ((mkRat (544287) 1000000))⟩,
    ⟨235, true, ((mkRat (100301) 1000000))⟩,
    ⟨45, true, ((mkRat (131227) 1000000))⟩,
    ⟨345, false, ((mkRat (324867) 500000))⟩,
    ⟨46, true, ((mkRat (69369) 500000))⟩,
    ⟨29, true, ((mkRat (154707) 1000000))⟩,
    ⟨36, false, ((mkRat (759613) 1000000))⟩,
    ⟨234, true, ((mkRat (31817) 200000))⟩,
    ⟨134, true, ((mkRat (13681) 100000))⟩,
    ⟨489, true, ((mkRat (86411) 500000))⟩,
    ⟨689, true, ((mkRat (101913) 1000000))⟩,
    ⟨245, true, ((mkRat (6293) 62500))⟩,
    ⟨258, true, ((mkRat (12851) 100000))⟩,
    ⟨589, true, ((mkRat (131699) 1000000))⟩,
    ⟨28, true, ((mkRat (31451) 100000))⟩,
    ⟨48, true, ((mkRat (241837) 1000000))⟩,
    ⟨89, true, ((mkRat (317699) 1000000))⟩,
    ⟨348, true, ((mkRat (179411) 500000))⟩,
    ⟨359, true, ((mkRat (104991) 1000000))⟩,
    ⟨145, true, ((mkRat (98363) 1000000))⟩,
    ⟨39, false, ((mkRat (544041) 1000000))⟩,
    ⟨235, true, ((mkRat (100321) 1000000))⟩,
    ⟨45, true, ((mkRat (26267) 200000))⟩,
    ⟨345, false, ((mkRat (649691) 1000000))⟩,
    ⟨46, true, ((mkRat (138763) 1000000))⟩,
    ⟨29, true, ((mkRat (619) 4000))⟩,
    ⟨36, false, ((mkRat (189897) 250000))⟩,
    ⟨234, true, ((mkRat (159157) 1000000))⟩,
    ⟨134, true, ((mkRat (34211) 250000))⟩,
    ⟨489, true, ((mkRat (86471) 500000))⟩,
    ⟨689, true, ((mkRat (102001) 1000000))⟩,
    ⟨245, true, ((mkRat (20139) 200000))⟩,
    ⟨258, true, ((mkRat (64313) 500000))⟩,
    ⟨589, true, ((mkRat (131797) 1000000))⟩,
    ⟨28, true, ((mkRat (157313) 500000))⟩,
    ⟨48, true, ((mkRat (242139) 1000000))⟩,
    ⟨89, true, ((mkRat (317797) 1000000))⟩,
    ⟨348, true, ((mkRat (179471) 500000))⟩,
    ⟨145, true, ((mkRat (1537) 15625))⟩,
    ⟨39, false, ((mkRat (543943) 1000000))⟩,
    ⟨235, true, ((mkRat (100329) 1000000))⟩,
    ⟨45, true, ((mkRat (131377) 1000000))⟩,
    ⟨345, false, ((mkRat (324837) 500000))⟩,
    ⟨46, true, ((mkRat (138773) 1000000))⟩,
    ⟨29, true, ((mkRat (9673) 62500))⟩,
    ⟨36, false, ((mkRat (379789) 500000))⟩,
    ⟨134, true, ((mkRat (68429) 500000))⟩,
    ⟨489, true, ((mkRat (17299) 100000))⟩,
    ⟨689, true, ((mkRat (25509) 250000))⟩,
    ⟨245, true, ((mkRat (50349) 500000))⟩,
    ⟨258, true, ((mkRat (4021) 31250))⟩,
    ⟨589, true, ((mkRat (32959) 250000))⟩,
    ⟨28, true, ((mkRat (19667) 62500))⟩,
    ⟨48, true, ((mkRat (242259) 1000000))⟩,
    ⟨89, true, ((mkRat (79459) 250000))⟩,
    ⟨348, true, ((mkRat (35899) 100000))⟩,
    ⟨358, true, ((mkRat (329827) 1000000))⟩,
    ⟨145, true, ((mkRat (98369) 1000000))⟩,
    ⟨39, false, ((mkRat (16997) 31250))⟩,
    ⟨45, true, ((mkRat (65697) 500000))⟩,
    ⟨345, false, ((mkRat (162417) 250000))⟩,
    ⟨46, true, ((mkRat (17347) 125000))⟩,
    ⟨29, true, ((mkRat (6191) 40000))⟩,
    ⟨36, false, ((mkRat (30383) 40000))⟩,
    ⟨234, true, ((mkRat (159197) 1000000))⟩,
    ⟨134, true, ((mkRat (136863) 1000000))⟩,
    ⟨489, true, ((mkRat (173009) 1000000))⟩,
    ⟨245, true, ((mkRat (100699) 1000000))⟩,
    ⟨135, true, ((mkRat (25473) 250000))⟩,
    ⟨589, true, ((mkRat (131851) 1000000))⟩,
    ⟨158, true, ((mkRat (136247) 1000000))⟩,
    ⟨48, true, ((mkRat (242307) 1000000))⟩,
    ⟨89, true, ((mkRat (317851) 1000000))⟩,
    ⟨348, true, ((mkRat (359009) 1000000))⟩,
    ⟨145, true, ((mkRat (9837) 100000))⟩,
    ⟨39, false, ((mkRat (543889) 1000000))⟩,
    ⟨45, true, ((mkRat (657) 5000))⟩,
    ⟨159, true, ((mkRat (52071) 500000))⟩,
    ⟨19, true, ((mkRat (145071) 500000))⟩,
    ⟨24, true, ((mkRat (325099) 1000000))⟩,
    ⟨489, true, ((mkRat (173017) 1000000))⟩,
    ⟨689, true, ((mkRat (12757) 125000))⟩,
    ⟨589, true, ((mkRat (131857) 1000000))⟩,
    ⟨348, true, ((mkRat (359017) 1000000))⟩,
    ⟨358, true, ((mkRat (41231) 125000))⟩,
    ⟨368, true, ((mkRat (36007) 125000))⟩]
theorem bittt_node_rpmpmmpmpmStage1Records_eq : bittt_node_rpmpmmpmpmStage1Records = bittt_node_rpmpmmpmpmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpmpmStage1Area0_checked :
    bittt_node_rpmpmmpmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts5 bittt_node_rpmpmmpmpmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage1Area1_checked :
    bittt_node_rpmpmmpmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts5 bittt_node_rpmpmmpmpmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage1Area2_checked :
    bittt_node_rpmpmmpmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts5 bittt_node_rpmpmmpmpmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage1Area3_checked :
    bittt_node_rpmpmmpmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts5 bittt_node_rpmpmmpmpmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage1Area4_checked :
    bittt_node_rpmpmmpmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts5 bittt_node_rpmpmmpmpmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage1Area5_checked :
    bittt_node_rpmpmmpmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts5 bittt_node_rpmpmmpmpmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage1Area6_checked :
    bittt_node_rpmpmmpmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts5 bittt_node_rpmpmmpmpmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage1Area7_checked :
    bittt_node_rpmpmmpmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts5 bittt_node_rpmpmmpmpmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage1Area8_checked :
    bittt_node_rpmpmmpmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts5 bittt_node_rpmpmmpmpmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage1Area9_checked :
    bittt_node_rpmpmmpmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts5 bittt_node_rpmpmmpmpmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage1Area10_checked :
    bittt_node_rpmpmmpmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts5 bittt_node_rpmpmmpmpmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage1Area11_checked :
    bittt_node_rpmpmmpmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts5 bittt_node_rpmpmmpmpmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage1Area12_checked :
    bittt_node_rpmpmmpmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts5 bittt_node_rpmpmmpmpmStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage1Area13_checked :
    bittt_node_rpmpmmpmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts5 bittt_node_rpmpmmpmpmStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage1Area14_checked :
    bittt_node_rpmpmmpmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts5 bittt_node_rpmpmmpmpmStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage1Area15_checked :
    bittt_node_rpmpmmpmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts5 bittt_node_rpmpmmpmpmStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage1Area16_checked :
    bittt_node_rpmpmmpmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts5 bittt_node_rpmpmmpmpmStage1Records (192,11) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage1Area_checked :
    bittt_node_rpmpmmpmpmStage1.area.check .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpmpmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 11)] bittt_node_rpmpmmpmpmStage1Records_eq (by decide +kernel) bittt_node_rpmpmmpmpmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmStage1Area0_checked, bittt_node_rpmpmmpmpmStage1Area1_checked, bittt_node_rpmpmmpmpmStage1Area2_checked, bittt_node_rpmpmmpmpmStage1Area3_checked, bittt_node_rpmpmmpmpmStage1Area4_checked, bittt_node_rpmpmmpmpmStage1Area5_checked, bittt_node_rpmpmmpmpmStage1Area6_checked, bittt_node_rpmpmmpmpmStage1Area7_checked, bittt_node_rpmpmmpmpmStage1Area8_checked, bittt_node_rpmpmmpmpmStage1Area9_checked, bittt_node_rpmpmmpmpmStage1Area10_checked, bittt_node_rpmpmmpmpmStage1Area11_checked, bittt_node_rpmpmmpmpmStage1Area12_checked, bittt_node_rpmpmmpmpmStage1Area13_checked, bittt_node_rpmpmmpmpmStage1Area14_checked, bittt_node_rpmpmmpmpmStage1Area15_checked, bittt_node_rpmpmmpmpmStage1Area16_checked]

theorem bittt_node_rpmpmmpmpmStage1Factors0_checked :
    (listSlice bittt_node_rpmpmmpmpmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts5 bittt_node_rpmpmmpmpmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage1Factors1_checked :
    (listSlice bittt_node_rpmpmmpmpmStage1.coordinate.factors (8,3)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts5 bittt_node_rpmpmmpmpmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage1Factors_checked : bittt_node_rpmpmmpmpmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts5 bittt_node_rpmpmmpmpmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmStage1Factors0_checked, bittt_node_rpmpmmpmpmStage1Factors1_checked]

def bittt_node_rpmpmmpmpmStage1CutData1 : List Cut := (bittt_node_rpmpmmpmpmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpmpmStage1CutBox1 : Box := [((mkRat (328901) 1000000), 1), ((mkRat (325099) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (174499) 1000000), (mkRat (650301) 1000000)), ((mkRat (20933) 125000), (mkRat (646457) 1000000)), ((mkRat (21381) 100000), (mkRat (10076) 15625)), ((mkRat (98043) 250000), (mkRat (907) 1000)), ((mkRat (733889) 1000000), 1), ((mkRat (214457) 500000), (mkRat (11027) 12500)), ((mkRat (488829) 1000000), (mkRat (441077) 500000)), ((mkRat (36963) 50000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (780757) 1000000))]
theorem bittt_node_rpmpmmpmpmStage1Cut1_checked : fastRefineBox (bittt_node_rpmpmmpmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1CutData1 = some bittt_node_rpmpmmpmpmStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmStage1CutData2 : List Cut := (bittt_node_rpmpmmpmpmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpmpmStage1CutBox2 : Box := [((mkRat (328901) 1000000), 1), ((mkRat (325099) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (175047) 1000000), (mkRat (162171) 250000)), ((mkRat (33569) 200000), (mkRat (646457) 1000000)), ((mkRat (21381) 100000), (mkRat (643537) 1000000)), ((mkRat (196113) 500000), (mkRat (907) 1000)), ((mkRat (733889) 1000000), 1), ((mkRat (214457) 500000), (mkRat (11027) 12500)), ((mkRat (488829) 1000000), (mkRat (441077) 500000)), ((mkRat (36963) 50000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (780757) 1000000))]
theorem bittt_node_rpmpmmpmpmStage1Cut2_checked : fastRefineBox (bittt_node_rpmpmmpmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmStage1CutBox1 bittt_node_rpmpmmpmpmStage1CutData2 = some bittt_node_rpmpmmpmpmStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmStage1CutData3 : List Cut := (bittt_node_rpmpmmpmpmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpmpmStage1CutBox3 : Box := [((mkRat (328901) 1000000), 1), ((mkRat (325099) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (87581) 500000), (mkRat (648483) 1000000)), ((mkRat (2101) 12500), (mkRat (646457) 1000000)), ((mkRat (213927) 1000000), (mkRat (643537) 1000000)), ((mkRat (196113) 500000), (mkRat (907) 1000)), ((mkRat (733889) 1000000), 1), ((mkRat (214457) 500000), (mkRat (11027) 12500)), ((mkRat (488829) 1000000), (mkRat (441077) 500000)), ((mkRat (739461) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (780757) 1000000))]
theorem bittt_node_rpmpmmpmpmStage1Cut3_checked : fastRefineBox (bittt_node_rpmpmmpmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmStage1CutBox2 bittt_node_rpmpmmpmpmStage1CutData3 = some bittt_node_rpmpmmpmpmStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmStage1CutData4 : List Cut := (bittt_node_rpmpmmpmpmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpmpmStage1CutBox4 : Box := [((mkRat (328901) 1000000), 1), ((mkRat (325099) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (87593) 500000), (mkRat (648441) 1000000)), ((mkRat (168129) 1000000), (mkRat (646457) 1000000)), ((mkRat (106987) 500000), (mkRat (643537) 1000000)), ((mkRat (392267) 1000000), (mkRat (907) 1000)), ((mkRat (733889) 1000000), 1), ((mkRat (214457) 500000), (mkRat (11027) 12500)), ((mkRat (488829) 1000000), (mkRat (441077) 500000)), ((mkRat (739461) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (780757) 1000000))]
theorem bittt_node_rpmpmmpmpmStage1Cut4_checked : fastRefineBox (bittt_node_rpmpmmpmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmStage1CutBox3 bittt_node_rpmpmmpmpmStage1CutData4 = some bittt_node_rpmpmmpmpmStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmStage1CutData5 : List Cut := (bittt_node_rpmpmmpmpmStage1.coordinate.updates.drop 20).take 2
def bittt_node_rpmpmmpmpmStage1CutBox5 : Box := [((mkRat (328901) 1000000), 1), ((mkRat (325099) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (87593) 500000), (mkRat (648441) 1000000)), ((mkRat (168129) 1000000), (mkRat (646457) 1000000)), ((mkRat (106987) 500000), (mkRat (25741) 40000)), ((mkRat (98071) 250000), (mkRat (907) 1000)), ((mkRat (733889) 1000000), 1), ((mkRat (214457) 500000), (mkRat (11027) 12500)), ((mkRat (488829) 1000000), (mkRat (441077) 500000)), ((mkRat (739461) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (780757) 1000000))]
theorem bittt_node_rpmpmmpmpmStage1Cut5_checked : fastRefineBox (bittt_node_rpmpmmpmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmStage1CutBox4 bittt_node_rpmpmmpmpmStage1CutData5 = some bittt_node_rpmpmmpmpmStage1CutBox5 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1.coordinate.updates = some bittt_node_rpmpmmpmpmStage1.coordinate.final := by
  let chunks := bittt_node_rpmpmmpmpmStage1CutData1 ++ (bittt_node_rpmpmmpmpmStage1CutData2 ++ (bittt_node_rpmpmmpmpmStage1CutData3 ++ (bittt_node_rpmpmmpmpmStage1CutData4 ++ (bittt_node_rpmpmmpmpmStage1CutData5))))
  have hUpdates : chunks = bittt_node_rpmpmmpmpmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpmpmStage1CutBox5 = bittt_node_rpmpmmpmpmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmStage1Input updates = some bittt_node_rpmpmmpmpmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpmpmStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmStage1Cut4_checked (bittt_node_rpmpmmpmpmStage1Cut5_checked))))))

theorem bittt_node_rpmpmmpmpmStage1Coordinate_checked :
    bittt_node_rpmpmmpmpmStage1.coordinate.check .bittt bittt_node_rpmpmmpmpmStage1Input bittt_node_rpmpmmpmpmStage1Facts5 bittt_node_rpmpmmpmpmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpmpmStage1Factors_checked bittt_node_rpmpmmpmpmStage1Cuts_checked

theorem bittt_node_rpmpmmpmpmStage1_checked : bittt_node_rpmpmmpmpmStage1.check .bittt bittt_node_rpmpmmpmpmStage1Input (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpmpmStage1Signs_checked bittt_node_rpmpmmpmpmStage1Area_checked (bittt_node_rpmpmmpmpmStage1Records_eq ▸ bittt_node_rpmpmmpmpmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
