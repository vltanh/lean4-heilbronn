module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppppmmpp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmppStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-10459821109) 113375000000)),
    .box (0, 4, 6) false ((mkRat (-22419959771) 226750000000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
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
    .support ⟨(3, 5, 7), [], 0, ((0, 3, 5), true)⟩ 0 2 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (166335199) 250000000)),
    .plucker ⟨0, 1, 5, 6, 8⟩ ((0, 6, 8), true),
    .plucker ⟨0, 1, 5, 6, 9⟩ ((0, 6, 9), true),
    .plucker ⟨0, 1, 5, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨3, 0, 2, 5, 6⟩ ((0, 3, 6), true),
    .plucker ⟨6, 0, 1, 4, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 0, 1, 4, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 1, 4, 5, 7⟩ ((1, 6, 7), true),
    .plucker ⟨7, 0, 2, 3, 9⟩ ((2, 7, 9), true),
    .plucker ⟨7, 3, 5, 6, 9⟩ ((6, 7, 9), true)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [5], ((mkRat (279) 1000))),
    (.cost (1, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 7) true .box, ((mkRat (11027) 12500))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (813952591) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (426504237) 500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (960575719) 1000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (830175882381) 1000000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (35595743639) 45350000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (164381942467) 226750000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000)))], #[⟨.relation (.fan (0, 3, 9) 6), [49, 32, 6], ⟨areaIndex (0, 6, 9), false, ((mkRat (667009) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [50, 37, 16], ⟨areaIndex (0, 4, 9), false, ((mkRat (18393) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [8, 10, 6, 13, 55], ⟨areaIndex (0, 3, 5), true, ((mkRat (10973) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 5, 26, 3, 47], ⟨areaIndex (2, 3, 4), true, ((mkRat (127631) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 5, 26, 3, 52], ⟨areaIndex (0, 3, 7), true, ((mkRat (66177) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [25, 57, 29, 5, 53], ⟨areaIndex (0, 3, 6), true, ((mkRat (60793) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [28, 0, 20, 5, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (73557) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [28, 9, 37, 5, 54], ⟨areaIndex (0, 4, 9), true, ((mkRat (9953) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [28, 16, 37, 8, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (76871) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 19, 58, 1, 5, 18, 44], ⟨areaIndex (1, 3, 5), true, ((mkRat (49229) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [26, 1, 9, 64, 59, 19, 46], ⟨areaIndex (1, 5, 7), true, ((mkRat (21503) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [11, 27, 15, 24, 12, 26, 46], ⟨areaIndex (5, 7, 8), true, ((mkRat (65433) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [11, 28, 16, 24, 13, 26, 46], ⟨areaIndex (5, 7, 9), true, ((mkRat (113417) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [65, 1, 11], ⟨areaIndex (0, 1, 7), true, ((mkRat (58703) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [25, 46, 60], ⟨areaIndex (0, 4, 6), false, ((mkRat (155353) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [26, 5, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (156481) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [27, 5, 48], ⟨areaIndex (0, 4, 8), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [32, 49, 60], ⟨areaIndex (0, 6, 9), false, ((mkRat (638423) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [37, 50, 62], ⟨areaIndex (0, 7, 9), false, ((mkRat (167129) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [11, 12, 66], ⟨areaIndex (0, 7, 8), true, ((mkRat (158433) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [11, 13, 67], ⟨areaIndex (0, 7, 9), true, ((mkRat (299417) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 63, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (169871) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [49, 31, 13, 57, 5, 62], ⟨areaIndex (0, 4, 5), true, ((mkRat (7311) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [49, 31, 13, 57, 0, 61, 20], ⟨areaIndex (1, 4, 5), true, ((mkRat (98899) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [49, 31, 13, 57, 74, 33, 41], ⟨areaIndex (5, 7, 8), true, ((mkRat (166221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 9, false⟩, [49, 31, 13, 57, 75, 63], ⟨areaIndex (5, 7, 9), true, ((mkRat (57347) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [69, 34, 10, 77, 3, 58, 22], ⟨areaIndex (2, 3, 5), true, ((mkRat (48573) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 2, true⟩, [50, 37, 75, 62, 44, 45], ⟨areaIndex (0, 2, 9), false, ((mkRat (219691) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [50, 37, 75, 62, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (568159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 9), 5, 0, 3, false⟩, [72, 39, 13, 10, 60, 8], ⟨areaIndex (0, 3, 5), true, ((mkRat (118807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 7, false⟩, [51, 79, 12, 11, 50, 36], ⟨areaIndex (4, 5, 7), false, ((mkRat (367471) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 4, true⟩, [73, 80, 13, 11, 9, 62], ⟨areaIndex (0, 4, 5), true, ((mkRat (124237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [73, 80, 13, 11, 46, 76, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (655329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [87, 34, 29, 25, 5, 84], ⟨areaIndex (0, 3, 6), true, ((mkRat (135791) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [87, 34, 29, 25, 54, 85], ⟨areaIndex (4, 6, 7), false, ((mkRat (627923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [54, 37, 63, 28, 46, 47], ⟨areaIndex (0, 3, 9), false, ((mkRat (167899) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [89, 40, 37, 35, 0, 2, 68], ⟨areaIndex (0, 1, 9), true, ((mkRat (30049) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [90, 32, 88], ⟨areaIndex (0, 6, 9), false, ((mkRat (38169) 62500))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [11, 13, 80], ⟨areaIndex (0, 7, 9), true, ((mkRat (150347) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [8, 10, 88, 13, 92], ⟨areaIndex (0, 3, 5), true, ((mkRat (126363) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 5, 76, 3, 47], ⟨areaIndex (2, 3, 4), true, ((mkRat (33643) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [25, 94, 29, 5, 87], ⟨areaIndex (0, 3, 6), true, ((mkRat (4277) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [28, 0, 20, 5, 83], ⟨areaIndex (1, 3, 4), true, ((mkRat (152401) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [28, 93, 37, 8, 83], ⟨areaIndex (3, 7, 9), true, ((mkRat (81409) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 7⟩), [37, 14, 35, 93, 83], ⟨areaIndex (6, 7, 9), true, ((mkRat (11861) 125000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [17, 13, 81, 91, 18, 8, 82], ⟨areaIndex (1, 3, 5), true, ((mkRat (99897) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [76, 1, 9, 100, 70, 78, 46], ⟨areaIndex (1, 5, 7), true, ((mkRat (23483) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [11, 28, 93, 24, 13, 76, 46], ⟨areaIndex (5, 7, 9), true, ((mkRat (125221) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [101, 1, 11], ⟨areaIndex (0, 1, 7), true, ((mkRat (60683) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [25, 46, 96], ⟨areaIndex (0, 4, 6), false, ((mkRat (761487) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [76, 5, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (217223) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [11, 13, 102], ⟨areaIndex (0, 7, 9), true, ((mkRat (311221) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 98, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (174409) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [90, 31, 13, 94, 0, 97, 20], ⟨areaIndex (1, 4, 5), true, ((mkRat (4979) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [104, 34, 10, 86, 3, 95, 22], ⟨areaIndex (2, 3, 5), true, ((mkRat (98077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [50, 37, 106, 62, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (111271) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [73, 102, 13, 11, 105, 8], ⟨areaIndex (0, 3, 5), true, ((mkRat (126763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [73, 102, 13, 11, 46, 107, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (654067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [112, 34, 29, 25, 5, 111], ⟨areaIndex (0, 3, 6), true, ((mkRat (27437) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [112, 34, 29, 25, 54, 85], ⟨areaIndex (4, 6, 7), false, ((mkRat (627717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [114, 99, 37, 35, 0, 2, 103], ⟨areaIndex (0, 1, 9), true, ((mkRat (151731) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [90, 32, 113], ⟨areaIndex (0, 6, 9), false, ((mkRat (60931) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [8, 10, 113, 13, 116], ⟨areaIndex (0, 3, 5), true, ((mkRat (25373) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 5, 107, 3, 47], ⟨areaIndex (2, 3, 4), true, ((mkRat (135609) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [25, 117, 29, 5, 112], ⟨areaIndex (0, 3, 6), true, ((mkRat (137199) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [28, 0, 20, 5, 110], ⟨areaIndex (1, 3, 4), true, ((mkRat (31127) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [28, 106, 37, 8, 110], ⟨areaIndex (3, 7, 9), true, ((mkRat (5251) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 7⟩), [37, 14, 35, 106, 110], ⟨areaIndex (6, 7, 9), true, ((mkRat (98661) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [17, 13, 109, 115, 18, 8, 82], ⟨areaIndex (1, 3, 5), true, ((mkRat (50111) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [107, 1, 9, 123, 105, 108, 46], ⟨areaIndex (1, 5, 7), true, ((mkRat (124703) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [11, 28, 106, 24, 13, 107, 46], ⟨areaIndex (5, 7, 9), true, ((mkRat (25807) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [124, 1, 11], ⟨areaIndex (0, 1, 7), true, ((mkRat (310703) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [25, 46, 119], ⟨areaIndex (0, 4, 6), false, ((mkRat (11893) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [107, 5, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (226299) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [11, 13, 125], ⟨areaIndex (0, 7, 9), true, ((mkRat (63007) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 121, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (22127) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [90, 31, 13, 117, 0, 120, 20], ⟨areaIndex (1, 4, 5), true, ((mkRat (49969) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [127, 34, 10, 86, 3, 118, 22], ⟨areaIndex (2, 3, 5), true, ((mkRat (49103) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [50, 37, 129, 62, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (552541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [73, 125, 13, 11, 128, 8], ⟨areaIndex (0, 3, 5), true, ((mkRat (64013) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [73, 125, 13, 11, 46, 130, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (653341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [135, 34, 29, 25, 5, 134], ⟨areaIndex (0, 3, 6), true, ((mkRat (137517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [135, 34, 29, 25, 54, 85], ⟨areaIndex (4, 6, 7), false, ((mkRat (313799) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [137, 122, 37, 35, 0, 2, 126], ⟨areaIndex (0, 1, 9), true, ((mkRat (76411) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [46, 25, 136], ⟨areaIndex (0, 4, 6), false, ((mkRat (380417) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 5, 130, 3, 47], ⟨areaIndex (2, 3, 4), true, ((mkRat (34051) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [28, 0, 20, 5, 133], ⟨areaIndex (1, 3, 4), true, ((mkRat (156709) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [28, 129, 37, 8, 133], ⟨areaIndex (3, 7, 9), true, ((mkRat (84917) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 7⟩), [37, 14, 35, 129, 133], ⟨areaIndex (6, 7, 9), true, ((mkRat (99983) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [17, 13, 132, 138, 18, 8, 82], ⟨areaIndex (1, 3, 5), true, ((mkRat (100367) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [130, 1, 9, 144, 128, 131, 46], ⟨areaIndex (1, 5, 7), true, ((mkRat (126287) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [11, 28, 129, 24, 13, 130, 46], ⟨areaIndex (5, 7, 9), true, ((mkRat (65299) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [145, 1, 11], ⟨areaIndex (0, 1, 7), true, ((mkRat (312287) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [130, 5, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (231513) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [11, 13, 146], ⟨areaIndex (0, 7, 9), true, ((mkRat (158299) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 142, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (177917) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [90, 31, 13, 134, 0, 141, 20], ⟨areaIndex (1, 4, 5), true, ((mkRat (100057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [139, 34, 10, 86, 3, 140, 22], ⟨areaIndex (2, 3, 5), true, ((mkRat (98281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [50, 37, 149, 62, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (275489) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [73, 146, 13, 11, 148, 8], ⟨areaIndex (0, 3, 5), true, ((mkRat (128751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [73, 146, 13, 11, 46, 150, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (653091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [155, 34, 29, 25, 5, 154], ⟨areaIndex (0, 3, 6), true, ((mkRat (137673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [155, 34, 29, 25, 54, 85], ⟨areaIndex (4, 6, 7), false, ((mkRat (627557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [157, 143, 37, 35, 0, 2, 147], ⟨areaIndex (0, 1, 9), true, ((mkRat (7653) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [46, 25, 156], ⟨areaIndex (0, 4, 6), false, ((mkRat (380339) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 5, 150, 3, 47], ⟨areaIndex (2, 3, 4), true, ((mkRat (13641) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [28, 0, 20, 5, 153], ⟨areaIndex (1, 3, 4), true, ((mkRat (157153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [28, 149, 37, 8, 153], ⟨areaIndex (3, 7, 9), true, ((mkRat (170579) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 7⟩), [37, 14, 35, 149, 153], ⟨areaIndex (6, 7, 9), true, ((mkRat (100531) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [17, 13, 152, 158, 18, 8, 82], ⟨areaIndex (1, 3, 5), true, ((mkRat (50203) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [150, 1, 9, 164, 148, 151, 46], ⟨areaIndex (1, 5, 7), true, ((mkRat (127037) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [11, 28, 149, 24, 13, 150, 46], ⟨areaIndex (5, 7, 9), true, ((mkRat (131207) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [165, 1, 11], ⟨areaIndex (0, 1, 7), true, ((mkRat (313037) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [150, 5, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (46663) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [11, 13, 166], ⟨areaIndex (0, 7, 9), true, ((mkRat (317207) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 162, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (356579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [90, 31, 13, 154, 0, 161, 20], ⟨areaIndex (1, 4, 5), true, ((mkRat (50053) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [159, 34, 10, 86, 3, 160, 22], ⟨areaIndex (2, 3, 5), true, ((mkRat (98307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [50, 37, 169, 62, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (550369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [73, 166, 13, 11, 168, 8], ⟨areaIndex (0, 3, 5), true, ((mkRat (64501) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [73, 166, 13, 11, 46, 170, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (652987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [175, 34, 29, 25, 5, 174], ⟨areaIndex (0, 3, 6), true, ((mkRat (13773) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [175, 34, 29, 25, 54, 85], ⟨areaIndex (4, 6, 7), false, ((mkRat (627539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [177, 163, 37, 35, 0, 2, 167], ⟨areaIndex (0, 1, 9), true, ((mkRat (153173) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [46, 25, 176], ⟨areaIndex (0, 4, 6), false, ((mkRat (760621) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [5, 14, 176, 62, 90], ⟨areaIndex (0, 4, 6), true, ((mkRat (15559) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 5, 170, 3, 47], ⟨areaIndex (2, 3, 4), true, ((mkRat (27299) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [28, 0, 20, 5, 173], ⟨areaIndex (1, 3, 4), true, ((mkRat (157327) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [28, 169, 37, 8, 173], ⟨areaIndex (3, 7, 9), true, ((mkRat (170871) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 7⟩), [37, 14, 35, 169, 173], ⟨areaIndex (6, 7, 9), true, ((mkRat (20149) 200000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [17, 13, 172, 178, 18, 8, 82], ⟨areaIndex (1, 3, 5), true, ((mkRat (100423) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [170, 1, 9, 185, 168, 171, 46], ⟨areaIndex (1, 5, 7), true, ((mkRat (7957) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [11, 28, 169, 24, 13, 170, 46], ⟨areaIndex (5, 7, 9), true, ((mkRat (16431) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [186, 1, 11], ⟨areaIndex (0, 1, 7), true, ((mkRat (9791) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [170, 5, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (11703) 50000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [11, 13, 187], ⟨areaIndex (0, 7, 9), true, ((mkRat (39681) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 183, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (356871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [46, 25, 180, 176, 42, 43], ⟨areaIndex (0, 1, 6), false, ((mkRat (823167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [90, 31, 13, 174, 0, 182, 20], ⟨areaIndex (1, 4, 5), true, ((mkRat (50063) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [179, 34, 10, 86, 3, 181, 22], ⟨areaIndex (2, 3, 5), true, ((mkRat (49159) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [50, 37, 190, 62, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (34383) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [73, 187, 13, 11, 189, 8], ⟨areaIndex (0, 3, 5), true, ((mkRat (64553) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [73, 187, 13, 11, 46, 191, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (326473) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [197, 34, 29, 25, 5, 196], ⟨areaIndex (0, 3, 6), true, ((mkRat (68877) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [197, 34, 29, 25, 54, 85], ⟨areaIndex (4, 6, 7), false, ((mkRat (627533) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [199, 184, 37, 35, 0, 2, 188], ⟨areaIndex (0, 1, 9), true, ((mkRat (30643) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [46, 25, 198], ⟨areaIndex (0, 4, 6), false, ((mkRat (760597) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 5, 191, 3, 47], ⟨areaIndex (2, 3, 4), true, ((mkRat (136529) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [28, 0, 20, 5, 195], ⟨areaIndex (1, 3, 4), true, ((mkRat (39349) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [28, 190, 37, 8, 195], ⟨areaIndex (3, 7, 9), true, ((mkRat (85493) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 7⟩), [37, 14, 35, 190, 195], ⟨areaIndex (6, 7, 9), true, ((mkRat (10083) 100000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [17, 13, 194, 200, 18, 8, 82], ⟨areaIndex (1, 3, 5), true, ((mkRat (10043) 100000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [191, 1, 9, 206, 189, 193, 46], ⟨areaIndex (1, 5, 7), true, ((mkRat (5097) 40000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [11, 28, 190, 24, 13, 191, 46], ⟨areaIndex (5, 7, 9), true, ((mkRat (131543) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [207, 1, 11], ⟨areaIndex (0, 1, 7), true, ((mkRat (12537) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [191, 5, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (14647) 62500))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [11, 13, 208], ⟨areaIndex (0, 7, 9), true, ((mkRat (317543) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 204, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (178493) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [192, 21, 10, 1, 62, 20, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (52491) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [90, 31, 13, 196, 0, 203, 20], ⟨areaIndex (1, 4, 5), true, ((mkRat (100133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [201, 34, 10, 86, 3, 202, 22], ⟨areaIndex (2, 3, 5), true, ((mkRat (49161) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [50, 37, 211, 62, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (550033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [73, 208, 13, 11, 210, 8], ⟨areaIndex (0, 3, 5), true, ((mkRat (64573) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [73, 208, 13, 11, 46, 212, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (65293) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [218, 34, 29, 25, 5, 217], ⟨areaIndex (0, 3, 6), true, ((mkRat (137763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [218, 34, 29, 25, 54, 85], ⟨areaIndex (4, 6, 7), false, ((mkRat (62753) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [220, 205, 37, 35, 0, 2, 209], ⟨areaIndex (0, 1, 9), true, ((mkRat (9577) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [46, 25, 219], ⟨areaIndex (0, 4, 6), false, ((mkRat (190147) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 5, 212, 3, 47], ⟨areaIndex (2, 3, 4), true, ((mkRat (68271) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [28, 0, 20, 5, 216], ⟨areaIndex (1, 3, 4), true, ((mkRat (157423) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [28, 211, 37, 8, 216], ⟨areaIndex (3, 7, 9), true, ((mkRat (21379) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 7⟩), [37, 14, 35, 211, 216], ⟨areaIndex (6, 7, 9), true, ((mkRat (100863) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [17, 13, 215, 221, 18, 8, 82], ⟨areaIndex (1, 3, 5), true, ((mkRat (100433) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [212, 1, 9, 227, 210, 214, 46], ⟨areaIndex (1, 5, 7), true, ((mkRat (127469) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [224, 4, 5, 18, 0, 215, 42], ⟨areaIndex (2, 4, 5), true, ((mkRat (101723) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [11, 28, 211, 24, 13, 212, 46], ⟨areaIndex (5, 7, 9), true, ((mkRat (131581) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [228, 1, 11], ⟨areaIndex (0, 1, 7), true, ((mkRat (313469) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [229, 4, 86], ⟨areaIndex (0, 2, 4), true, ((mkRat (3987) 12500))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [11, 13, 230], ⟨areaIndex (0, 7, 9), true, ((mkRat (317581) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 225, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (44629) 125000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [37, 213, 230], ⟨areaIndex (4, 5, 7), true, ((mkRat (329563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [222, 34, 10, 86, 3, 223, 22], ⟨areaIndex (2, 3, 5), true, ((mkRat (24581) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [50, 37, 233, 62, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (109999) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [73, 230, 13, 11, 46, 234, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (163231) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [238, 34, 29, 25, 54, 85], ⟨areaIndex (4, 6, 7), false, ((mkRat (627529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [239, 226, 37, 35, 0, 2, 231], ⟨areaIndex (0, 1, 9), true, ((mkRat (76619) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 5, 234, 3, 47], ⟨areaIndex (2, 3, 4), true, ((mkRat (136547) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [28, 0, 20, 5, 237], ⟨areaIndex (1, 3, 4), true, ((mkRat (78717) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [28, 233, 37, 8, 237], ⟨areaIndex (3, 7, 9), true, ((mkRat (3421) 20000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [17, 13, 236, 240, 18, 8, 82], ⟨areaIndex (1, 3, 5), true, ((mkRat (50217) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [242, 4, 5, 18, 0, 236, 42], ⟨areaIndex (2, 4, 5), true, ((mkRat (25431) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [11, 28, 233, 24, 13, 234, 46], ⟨areaIndex (5, 7, 9), true, ((mkRat (32899) 250000))⟩⟩,
    ⟨.relation (.six 5 7 0 2 3 4), [3, 235, 241, 11, 232, 30, 46], ⟨areaIndex (2, 5, 7), true, ((mkRat (33373) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [234, 5, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (234513) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [11, 13, 246], ⟨areaIndex (0, 7, 9), true, ((mkRat (79399) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 243, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (7141) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [50, 37, 249, 62, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (27499) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [73, 246, 13, 11, 248, 8], ⟨areaIndex (0, 3, 5), true, ((mkRat (129169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [54, 37, 243, 28, 236, 245, 247], ⟨areaIndex (2, 5, 9), true, ((mkRat (20741) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [244, 252, 1], ⟨areaIndex (0, 1, 3), true, ((mkRat (322603) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 5), [253, 4, 13], ⟨areaIndex (0, 2, 9), true, ((mkRat (57941) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [28, 0, 20, 5, 251], ⟨areaIndex (1, 3, 4), true, ((mkRat (157439) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [28, 249, 37, 8, 251], ⟨areaIndex (3, 7, 9), true, ((mkRat (171057) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 7⟩), [37, 14, 35, 249, 251], ⟨areaIndex (6, 7, 9), true, ((mkRat (50441) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [256, 4, 5, 18, 0, 236, 42], ⟨areaIndex (2, 4, 5), true, ((mkRat (4069) 40000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [27, 4, 71, 236, 7, 259, 46], ⟨areaIndex (2, 5, 8), true, ((mkRat (112691) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [11, 28, 249, 24, 13, 250, 46], ⟨areaIndex (5, 7, 9), true, ((mkRat (65801) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [259, 4, 86], ⟨areaIndex (0, 2, 4), true, ((mkRat (159481) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [260, 4, 12], ⟨areaIndex (0, 2, 8), true, ((mkRat (298691) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 257, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (357057) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [37, 213, 261], ⟨areaIndex (4, 5, 7), true, ((mkRat (20599) 62500))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [37, 35, 258], ⟨areaIndex (4, 6, 7), true, ((mkRat (143441) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 263 (0, 2, 8) true, [((mkRat (-298691) 1000000), []), (1, [1, 11])]⟩,
    ⟨.endpoint 262 (0, 2, 4) true, [((mkRat (-159481) 500000), []), (1, [1])]⟩,
    ⟨.endpoint 254 (0, 1, 3) false, [((mkRat (-322603) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 9 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 264 (3, 4, 7) false, [((mkRat (-1357057) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 257 (3, 7, 9) true, [((mkRat (-171057) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 255 (0, 2, 9) true, [((mkRat (-57941) 200000), []), (1, [1, 13])]⟩,
    ⟨.endpoint 11 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 12 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 13 (0, 5, 9) true, [((mkRat (-93) 1000), []), (1, [4, 13]), (-1, [5, 12])]⟩,
    ⟨.endpoint 8 (0, 3, 9) true, [((mkRat (-347) 500), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 265 (4, 5, 7) true, [((mkRat (-20599) 62500), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 266 (4, 6, 7) true, [((mkRat (-143441) 500000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 14 (0, 6, 9) true, [((mkRat (-279) 1000), []), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.endpoint 38 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 29 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 7 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩],
    [⟨0, 1, true, ((mkRat (298691) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (159481) 500000))⟩,
    ⟨2, 0, true, ((mkRat (322603) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (45839) 62500))⟩,
    ⟨4, 9, true, ((mkRat (121667) 250000))⟩,
    ⟨5, 12, false, ((mkRat (391621) 500000))⟩,
    ⟨6, 1, true, ((mkRat (164203) 500000))⟩,
    ⟨7, 5, true, ((mkRat (84679) 500000))⟩,
    ⟨8, 4, true, ((mkRat (80423) 500000))⟩,
    ⟨9, 4, true, ((mkRat (165587) 1000000))⟩,
    ⟨10, 13, true, ((mkRat (90393) 125000))⟩,
    ⟨11, 5, false, ((mkRat (651913) 1000000))⟩,
    ⟨12, 7, false, ((mkRat (25943) 40000))⟩,
    ⟨13, 6, true, ((mkRat (3911) 10000))⟩,
    ⟨14, 0, true, ((mkRat (164203) 500000))⟩,
    ⟨3, 8, true, ((mkRat (36963) 50000))⟩,
    ⟨15, 10, true, ((mkRat (214457) 500000))⟩,
    ⟨16, 7, true, ((mkRat (106483) 500000))⟩,
    ⟨7, 5, true, ((mkRat (34717) 200000))⟩,
    ⟨8, 4, true, ((mkRat (167453) 1000000))⟩,
    ⟨11, 5, false, ((mkRat (650311) 1000000))⟩,
    ⟨12, 7, false, ((mkRat (644973) 1000000))⟩,
    ⟨13, 6, true, ((mkRat (391927) 1000000))⟩,
    ⟨17, 11, true, ((mkRat (733889) 1000000))⟩,
    ⟨16, 7, true, ((mkRat (213707) 1000000))⟩,
    ⟨7, 5, true, ((mkRat (87247) 500000))⟩,
    ⟨8, 4, true, ((mkRat (83921) 500000))⟩,
    ⟨11, 5, false, ((mkRat (81247) 125000))⟩,
    ⟨12, 7, false, ((mkRat (128973) 200000))⟩,
    ⟨13, 6, true, ((mkRat (39219) 100000))⟩],
    [((mkRat (164203) 500000), 1), ((mkRat (164203) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (83921) 500000), (mkRat (32323) 50000)), ((mkRat (87247) 500000), (mkRat (81247) 125000)), ((mkRat (39219) 100000), (mkRat (907) 1000)), ((mkRat (213707) 1000000), (mkRat (128973) 200000)), ((mkRat (36963) 50000), 1), ((mkRat (121667) 250000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (391621) 500000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmmppppmmppStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (485557851) 5668750000)),
    .box (0, 3, 9) true ((mkRat (-46251426371) 113375000000)),
    .box (0, 4, 6) false ((mkRat (-6017159223) 45350000000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .box (1, 2, 9) true ((mkRat (-18263) 500000)),
    .box (1, 3, 9) true ((mkRat (10156761809) 113375000000)),
    .box (3, 5, 8) false ((mkRat (22875324719) 250000000000)),
    .box (4, 5, 7) true ((mkRat (723777731) 12500000000)),
    .support ⟨(0, 1, 5), [], 8, ((1, 5, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (8208822591) 12500000000)),
    .plucker ⟨0, 1, 5, 6, 8⟩ ((0, 6, 8), true),
    .plucker ⟨0, 1, 5, 6, 9⟩ ((0, 6, 9), true),
    .plucker ⟨0, 1, 5, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨6, 0, 1, 4, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 0, 1, 4, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 1, 4, 5, 7⟩ ((1, 6, 7), true),
    .plucker ⟨7, 0, 2, 3, 9⟩ ((2, 7, 9), true),
    .plucker ⟨7, 3, 5, 6, 9⟩ ((6, 7, 9), true)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (164203) 500000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [5], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (40670441) 50000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (426504237) 500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (238684969) 250000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000)))], #[⟨.relation (.fan (0, 3, 9) 6), [35, 27, 6], ⟨areaIndex (0, 6, 9), false, ((mkRat (667009) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [36, 30, 14], ⟨areaIndex (0, 4, 9), false, ((mkRat (29137) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [7, 9, 6, 12, 38], ⟨areaIndex (0, 3, 5), true, ((mkRat (10973) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [23, 8, 30, 5, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (9953) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [23, 14, 30, 7, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (155281) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [10, 23, 14, 20, 12, 22, 33], ⟨areaIndex (5, 7, 9), true, ((mkRat (113417) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [30, 36, 41], ⟨areaIndex (0, 7, 9), false, ((mkRat (16567) 25000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [10, 12, 43], ⟨areaIndex (0, 7, 9), true, ((mkRat (299417) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 42, 30], ⟨areaIndex (3, 4, 7), true, ((mkRat (341281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 9, false⟩, [35, 26, 12, 40, 45, 42], ⟨areaIndex (5, 7, 9), true, ((mkRat (57431) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [36, 30, 45, 41, 36], ⟨areaIndex (0, 4, 9), false, ((mkRat (562323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 4, true⟩, [44, 47, 12, 10, 8, 41], ⟨areaIndex (0, 4, 5), true, ((mkRat (125331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [37, 30, 42, 23, 33, 34], ⟨areaIndex (0, 3, 9), false, ((mkRat (33577) 40000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [10, 12, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (150431) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [23, 51, 30, 7, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (32907) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [10, 23, 51, 20, 12, 46, 33], ⟨areaIndex (5, 7, 9), true, ((mkRat (125413) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [10, 12, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (311413) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 52, 30], ⟨areaIndex (3, 4, 7), true, ((mkRat (70107) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [36, 30, 54, 41, 36], ⟨areaIndex (0, 4, 9), false, ((mkRat (550327) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [23, 54, 30, 7, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (33981) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [10, 23, 54, 20, 12, 55, 33], ⟨areaIndex (5, 7, 9), true, ((mkRat (517) 4000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [10, 12, 58], ⟨areaIndex (0, 7, 9), true, ((mkRat (1261) 4000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 57, 30], ⟨areaIndex (3, 4, 7), true, ((mkRat (71181) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [36, 30, 59, 41, 36], ⟨areaIndex (0, 4, 9), false, ((mkRat (54649) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [23, 59, 30, 7, 61], ⟨areaIndex (3, 7, 9), true, ((mkRat (171751) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [10, 23, 59, 20, 12, 60, 33], ⟨areaIndex (5, 7, 9), true, ((mkRat (65417) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [10, 12, 63], ⟨areaIndex (0, 7, 9), true, ((mkRat (158417) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 62, 30], ⟨areaIndex (3, 4, 7), true, ((mkRat (357751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [36, 30, 64, 41, 36], ⟨areaIndex (0, 4, 9), false, ((mkRat (272453) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [23, 64, 30, 7, 66], ⟨areaIndex (3, 7, 9), true, ((mkRat (4313) 25000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [10, 23, 64, 20, 12, 65, 33], ⟨areaIndex (5, 7, 9), true, ((mkRat (131453) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [65, 5, 36], ⟨areaIndex (0, 3, 7), true, ((mkRat (60267) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [10, 12, 68], ⟨areaIndex (0, 7, 9), true, ((mkRat (317453) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 67, 30], ⟨areaIndex (3, 4, 7), true, ((mkRat (8963) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [36, 30, 70, 41, 36], ⟨areaIndex (0, 4, 9), false, ((mkRat (544287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [44, 68, 12, 10, 69, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (65613) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [44, 68, 12, 10, 33, 71, 23], ⟨areaIndex (3, 4, 5), false, ((mkRat (129947) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [74, 28, 24, 21, 5, 73], ⟨areaIndex (0, 3, 6), true, ((mkRat (69369) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [5, 13, 75, 41, 50], ⟨areaIndex (0, 4, 6), true, ((mkRat (62289) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [23, 70, 30, 7, 72], ⟨areaIndex (3, 7, 9), true, ((mkRat (86411) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [10, 23, 70, 20, 12, 71, 33], ⟨areaIndex (5, 7, 9), true, ((mkRat (131699) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [10, 12, 78], ⟨areaIndex (0, 7, 9), true, ((mkRat (317699) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 77, 30], ⟨areaIndex (3, 4, 7), true, ((mkRat (179411) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [33, 21, 76, 75, 31, 32], ⟨areaIndex (0, 1, 6), false, ((mkRat (822559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [36, 30, 79, 41, 36], ⟨areaIndex (0, 4, 9), false, ((mkRat (544041) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [23, 79, 30, 7, 82], ⟨areaIndex (3, 7, 9), true, ((mkRat (86471) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [10, 23, 79, 20, 12, 80, 33], ⟨areaIndex (5, 7, 9), true, ((mkRat (131797) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [80, 5, 36], ⟨areaIndex (0, 3, 7), true, ((mkRat (242139) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [10, 12, 84], ⟨areaIndex (0, 7, 9), true, ((mkRat (317797) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 83, 30], ⟨areaIndex (3, 4, 7), true, ((mkRat (179471) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [81, 17, 9, 1, 41, 16, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (104991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [36, 30, 86, 41, 36], ⟨areaIndex (0, 4, 9), false, ((mkRat (543943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [44, 84, 12, 10, 85, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (131377) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [44, 84, 12, 10, 33, 87, 23], ⟨areaIndex (3, 4, 5), false, ((mkRat (25987) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [91, 28, 24, 21, 5, 90], ⟨areaIndex (0, 3, 6), true, ((mkRat (138773) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [33, 21, 92], ⟨areaIndex (0, 4, 6), false, ((mkRat (379789) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 5, 87, 2, 34], ⟨areaIndex (2, 3, 4), true, ((mkRat (136857) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [23, 86, 30, 7, 89], ⟨areaIndex (3, 7, 9), true, ((mkRat (17299) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [10, 23, 86, 20, 12, 87, 33], ⟨areaIndex (5, 7, 9), true, ((mkRat (32959) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [87, 5, 36], ⟨areaIndex (0, 3, 7), true, ((mkRat (242259) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [10, 12, 96], ⟨areaIndex (0, 7, 9), true, ((mkRat (79459) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 95, 30], ⟨areaIndex (3, 4, 7), true, ((mkRat (35899) 100000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [30, 88, 96], ⟨areaIndex (4, 5, 7), true, ((mkRat (329827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [93, 28, 9, 49, 2, 94, 18], ⟨areaIndex (2, 3, 5), true, ((mkRat (98369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [36, 30, 98, 41, 36], ⟨areaIndex (0, 4, 9), false, ((mkRat (16997) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [44, 96, 12, 10, 97, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (131393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [44, 96, 12, 10, 33, 99, 23], ⟨areaIndex (3, 4, 5), false, ((mkRat (649669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [104, 28, 24, 21, 5, 103], ⟨areaIndex (0, 3, 6), true, ((mkRat (17347) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [33, 21, 105], ⟨areaIndex (0, 4, 6), false, ((mkRat (30383) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 5, 99, 2, 34], ⟨areaIndex (2, 3, 4), true, ((mkRat (68431) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [23, 0, 16, 5, 102], ⟨areaIndex (1, 3, 4), true, ((mkRat (159197) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [23, 98, 30, 7, 102], ⟨areaIndex (3, 7, 9), true, ((mkRat (173009) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [108, 4, 5, 15, 0, 101, 31], ⟨areaIndex (2, 4, 5), true, ((mkRat (25473) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [10, 23, 98, 20, 12, 99, 33], ⟨areaIndex (5, 7, 9), true, ((mkRat (131851) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 2 3 4), [2, 100, 107, 10, 3, 25, 33], ⟨areaIndex (2, 5, 7), true, ((mkRat (27241) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [10, 12, 111], ⟨areaIndex (0, 7, 9), true, ((mkRat (317851) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 109, 30], ⟨areaIndex (3, 4, 7), true, ((mkRat (359009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [106, 28, 9, 49, 2, 107, 18], ⟨areaIndex (2, 3, 5), true, ((mkRat (9837) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [36, 30, 113, 41, 36], ⟨areaIndex (0, 4, 9), false, ((mkRat (543889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [37, 30, 109, 23, 115, 110, 112], ⟨areaIndex (2, 5, 9), true, ((mkRat (104137) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 5), [117, 4, 12], ⟨areaIndex (0, 2, 9), true, ((mkRat (290137) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [23, 113, 30, 7, 116], ⟨areaIndex (3, 7, 9), true, ((mkRat (173017) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 7⟩), [30, 13, 29, 113, 116], ⟨areaIndex (6, 7, 9), true, ((mkRat (12757) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [10, 23, 113, 20, 12, 114, 33], ⟨areaIndex (5, 7, 9), true, ((mkRat (131857) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 119, 30], ⟨areaIndex (3, 4, 7), true, ((mkRat (359017) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [30, 88, 121], ⟨areaIndex (4, 5, 7), true, ((mkRat (41231) 125000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [30, 29, 120], ⟨areaIndex (4, 6, 7), true, ((mkRat (36007) 125000))⟩⟩]⟩,
   ⟨[⟨.endpoint 122 (3, 4, 7) false, [((mkRat (-1359017) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 119 (3, 7, 9) true, [((mkRat (-173017) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 118 (0, 2, 9) true, [((mkRat (-290137) 1000000), []), (1, [1, 13])]⟩,
    ⟨.endpoint 24 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 10 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 11 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 123 (4, 5, 7) true, [((mkRat (-41231) 125000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 124 (4, 6, 7) true, [((mkRat (-36007) 125000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 13 (0, 6, 9) true, [((mkRat (-279) 1000), []), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.endpoint 8 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩],
    [⟨0, 9, true, ((mkRat (488829) 1000000))⟩,
    ⟨1, 12, false, ((mkRat (780759) 1000000))⟩,
    ⟨2, 1, true, ((mkRat (5139) 15625))⟩,
    ⟨3, 7, true, ((mkRat (42773) 200000))⟩,
    ⟨4, 5, true, ((mkRat (87523) 500000))⟩,
    ⟨5, 4, true, ((mkRat (168079) 1000000))⟩,
    ⟨6, 5, false, ((mkRat (162121) 250000))⟩,
    ⟨7, 7, false, ((mkRat (643537) 1000000))⟩,
    ⟨8, 6, true, ((mkRat (196123) 500000))⟩,
    ⟨9, 0, true, ((mkRat (5139) 15625))⟩,
    ⟨10, 8, true, ((mkRat (739461) 1000000))⟩,
    ⟨3, 7, true, ((mkRat (213961) 1000000))⟩,
    ⟨4, 5, true, ((mkRat (175161) 1000000))⟩,
    ⟨5, 4, true, ((mkRat (168129) 1000000))⟩,
    ⟨6, 5, false, ((mkRat (648441) 1000000))⟩,
    ⟨8, 6, true, ((mkRat (9807) 25000))⟩,
    ⟨3, 7, true, ((mkRat (213981) 1000000))⟩,
    ⟨4, 5, true, ((mkRat (87593) 500000))⟩,
    ⟨5, 4, true, ((mkRat (168139) 1000000))⟩,
    ⟨7, 7, false, ((mkRat (25741) 40000))⟩],
    [((mkRat (5139) 15625), 1), ((mkRat (5139) 15625), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (168139) 1000000), (mkRat (32323) 50000)), ((mkRat (87593) 500000), (mkRat (648441) 1000000)), ((mkRat (9807) 25000), (mkRat (907) 1000)), ((mkRat (213981) 1000000), (mkRat (25741) 40000)), ((mkRat (739461) 1000000), 1), ((mkRat (488829) 1000000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (780759) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmmppppmmppStage0Input : Box := [((mkRat (154341) 500000), 1), ((mkRat (59461) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (1569) 10000), (mkRat (32323) 50000)), ((mkRat (39877) 250000), (mkRat (749931) 1000000)), ((mkRat (2907) 8000), (mkRat (907) 1000)), ((mkRat (210639) 1000000), (mkRat (657271) 1000000)), ((mkRat (733413) 1000000), 1), ((mkRat (423917) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (106621) 125000)), ((mkRat (435511) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmmppppmmppStage0Facts0 : List SFact := (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))

def bittt_node_rmmppppmmppStage0SignData1 : List SignStep := (bittt_node_rmmppppmmppStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmppStage0Facts1 : List SFact := bittt_node_rmmppppmmppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppStage0Facts0
theorem bittt_node_rmmppppmmppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts0 bittt_node_rmmppppmmppStage0SignData1 = some bittt_node_rmmppppmmppStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmppStage0SignData2 : List SignStep := (bittt_node_rmmppppmmppStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmppStage0Facts2 : List SFact := bittt_node_rmmppppmmppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppStage0Facts1
theorem bittt_node_rmmppppmmppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts1 bittt_node_rmmppppmmppStage0SignData2 = some bittt_node_rmmppppmmppStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmppStage0SignData3 : List SignStep := (bittt_node_rmmppppmmppStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmppStage0Facts3 : List SFact := bittt_node_rmmppppmmppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppStage0Facts2
theorem bittt_node_rmmppppmmppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts2 bittt_node_rmmppppmmppStage0SignData3 = some bittt_node_rmmppppmmppStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmppStage0SignData4 : List SignStep := (bittt_node_rmmppppmmppStage0.signs.drop 24).take 8
def bittt_node_rmmppppmmppStage0Facts4 : List SFact := bittt_node_rmmppppmmppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppStage0Facts3
theorem bittt_node_rmmppppmmppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts3 bittt_node_rmmppppmmppStage0SignData4 = some bittt_node_rmmppppmmppStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmppStage0SignData5 : List SignStep := (bittt_node_rmmppppmmppStage0.signs.drop 32).take 4
def bittt_node_rmmppppmmppStage0Facts5 : List SFact := bittt_node_rmmppppmmppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppStage0Facts4
theorem bittt_node_rmmppppmmppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts4 bittt_node_rmmppppmmppStage0SignData5 = some bittt_node_rmmppppmmppStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts0 bittt_node_rmmppppmmppStage0.signs = some bittt_node_rmmppppmmppStage0Facts5 := by
  let chunks := bittt_node_rmmppppmmppStage0SignData1 ++ (bittt_node_rmmppppmmppStage0SignData2 ++ (bittt_node_rmmppppmmppStage0SignData3 ++ (bittt_node_rmmppppmmppStage0SignData4 ++ (bittt_node_rmmppppmmppStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts0 steps = some bittt_node_rmmppppmmppStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmppStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmppStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmppStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmmppStage0Signs4_checked (bittt_node_rmmppppmmppStage0Signs5_checked)))))

theorem bittt_node_rmmppppmmppStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppmmppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage0Seeds6_checked :
    (listSlice bittt_node_rmmppppmmppStage0.area.seeds (48,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage0Seeds_checked : bittt_node_rmmppppmmppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmppStage0Seeds0_checked, bittt_node_rmmppppmmppStage0Seeds1_checked, bittt_node_rmmppppmmppStage0Seeds2_checked, bittt_node_rmmppppmmppStage0Seeds3_checked, bittt_node_rmmppppmmppStage0Seeds4_checked, bittt_node_rmmppppmmppStage0Seeds5_checked, bittt_node_rmmppppmmppStage0Seeds6_checked]

def bittt_node_rmmppppmmppStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨27, false, ((mkRat (11027) 12500))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (813952591) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨39, false, ((mkRat (426504237) 500000000))⟩,
    ⟨47, false, ((mkRat (960575719) 1000000000))⟩,
    ⟨78, false, ((mkRat (830175882381) 1000000000000))⟩,
    ⟨234, false, ((mkRat (35595743639) 45350000000))⟩,
    ⟨345, false, ((mkRat (164381942467) 226750000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨69, false, ((mkRat (667009) 1000000))⟩,
    ⟨49, false, ((mkRat (18393) 31250))⟩,
    ⟨35, true, ((mkRat (10973) 100000))⟩,
    ⟨234, true, ((mkRat (127631) 1000000))⟩,
    ⟨37, true, ((mkRat (66177) 500000))⟩,
    ⟨36, true, ((mkRat (60793) 500000))⟩,
    ⟨134, true, ((mkRat (73557) 500000))⟩,
    ⟨49, true, ((mkRat (9953) 50000))⟩,
    ⟨379, true, ((mkRat (76871) 500000))⟩,
    ⟨135, true, ((mkRat (49229) 500000))⟩,
    ⟨157, true, ((mkRat (21503) 200000))⟩,
    ⟨578, true, ((mkRat (65433) 500000))⟩,
    ⟨579, true, ((mkRat (113417) 1000000))⟩,
    ⟨17, true, ((mkRat (58703) 200000))⟩,
    ⟨46, false, ((mkRat (155353) 200000))⟩,
    ⟨37, true, ((mkRat (156481) 1000000))⟩,
    ⟨48, true, ((mkRat (154313) 1000000))⟩,
    ⟨69, false, ((mkRat (638423) 1000000))⟩,
    ⟨79, false, ((mkRat (167129) 250000))⟩,
    ⟨78, true, ((mkRat (158433) 500000))⟩,
    ⟨79, true, ((mkRat (299417) 1000000))⟩,
    ⟨347, true, ((mkRat (169871) 500000))⟩,
    ⟨45, true, ((mkRat (7311) 62500))⟩,
    ⟨145, true, ((mkRat (98899) 1000000))⟩,
    ⟨578, true, ((mkRat (166221) 1000000))⟩,
    ⟨579, true, ((mkRat (57347) 500000))⟩,
    ⟨235, true, ((mkRat (48573) 500000))⟩,
    ⟨29, false, ((mkRat (219691) 250000))⟩,
    ⟨49, false, ((mkRat (568159) 1000000))⟩,
    ⟨35, true, ((mkRat (118807) 1000000))⟩,
    ⟨457, false, ((mkRat (367471) 500000))⟩,
    ⟨45, true, ((mkRat (124237) 1000000))⟩,
    ⟨345, false, ((mkRat (655329) 1000000))⟩,
    ⟨36, true, ((mkRat (135791) 1000000))⟩,
    ⟨467, false, ((mkRat (627923) 1000000))⟩,
    ⟨39, false, ((mkRat (167899) 200000))⟩,
    ⟨19, true, ((mkRat (30049) 200000))⟩,
    ⟨69, false, ((mkRat (38169) 62500))⟩,
    ⟨79, true, ((mkRat (150347) 500000))⟩,
    ⟨35, true, ((mkRat (126363) 1000000))⟩,
    ⟨234, true, ((mkRat (33643) 250000))⟩,
    ⟨36, true, ((mkRat (4277) 31250))⟩,
    ⟨134, true, ((mkRat (152401) 1000000))⟩,
    ⟨379, true, ((mkRat (81409) 500000))⟩,
    ⟨679, true, ((mkRat (11861) 125000))⟩,
    ⟨135, true, ((mkRat (99897) 1000000))⟩,
    ⟨157, true, ((mkRat (23483) 200000))⟩,
    ⟨579, true, ((mkRat (125221) 1000000))⟩,
    ⟨17, true, ((mkRat (60683) 200000))⟩,
    ⟨46, false, ((mkRat (761487) 1000000))⟩,
    ⟨37, true, ((mkRat (217223) 1000000))⟩,
    ⟨79, true, ((mkRat (311221) 1000000))⟩,
    ⟨347, true, ((mkRat (174409) 500000))⟩,
    ⟨145, true, ((mkRat (4979) 50000))⟩,
    ⟨235, true, ((mkRat (98077) 1000000))⟩,
    ⟨49, false, ((mkRat (111271) 200000))⟩,
    ⟨35, true, ((mkRat (126763) 1000000))⟩,
    ⟨345, false, ((mkRat (654067) 1000000))⟩,
    ⟨36, true, ((mkRat (27437) 200000))⟩,
    ⟨467, false, ((mkRat (627717) 1000000))⟩,
    ⟨19, true, ((mkRat (151731) 1000000))⟩,
    ⟨69, false, ((mkRat (60931) 100000))⟩,
    ⟨35, true, ((mkRat (25373) 200000))⟩,
    ⟨234, true, ((mkRat (135609) 1000000))⟩,
    ⟨36, true, ((mkRat (137199) 1000000))⟩,
    ⟨134, true, ((mkRat (31127) 200000))⟩,
    ⟨379, true, ((mkRat (5251) 31250))⟩,
    ⟨679, true, ((mkRat (98661) 1000000))⟩,
    ⟨135, true, ((mkRat (50111) 500000))⟩,
    ⟨157, true, ((mkRat (124703) 1000000))⟩,
    ⟨579, true, ((mkRat (25807) 200000))⟩,
    ⟨17, true, ((mkRat (310703) 1000000))⟩,
    ⟨46, false, ((mkRat (11893) 15625))⟩,
    ⟨37, true, ((mkRat (226299) 1000000))⟩,
    ⟨79, true, ((mkRat (63007) 200000))⟩,
    ⟨347, true, ((mkRat (22127) 62500))⟩,
    ⟨145, true, ((mkRat (49969) 500000))⟩,
    ⟨235, true, ((mkRat (49103) 500000))⟩,
    ⟨49, false, ((mkRat (552541) 1000000))⟩,
    ⟨35, true, ((mkRat (64013) 500000))⟩,
    ⟨345, false, ((mkRat (653341) 1000000))⟩,
    ⟨36, true, ((mkRat (137517) 1000000))⟩,
    ⟨467, false, ((mkRat (313799) 500000))⟩,
    ⟨19, true, ((mkRat (76411) 500000))⟩,
    ⟨46, false, ((mkRat (380417) 500000))⟩,
    ⟨234, true, ((mkRat (34051) 250000))⟩,
    ⟨134, true, ((mkRat (156709) 1000000))⟩,
    ⟨379, true, ((mkRat (84917) 500000))⟩,
    ⟨679, true, ((mkRat (99983) 1000000))⟩,
    ⟨135, true, ((mkRat (100367) 1000000))⟩,
    ⟨157, true, ((mkRat (126287) 1000000))⟩,
    ⟨579, true, ((mkRat (65299) 500000))⟩,
    ⟨17, true, ((mkRat (312287) 1000000))⟩,
    ⟨37, true, ((mkRat (231513) 1000000))⟩,
    ⟨79, true, ((mkRat (158299) 500000))⟩,
    ⟨347, true, ((mkRat (177917) 500000))⟩,
    ⟨145, true, ((mkRat (100057) 1000000))⟩,
    ⟨235, true, ((mkRat (98281) 1000000))⟩,
    ⟨49, false, ((mkRat (275489) 500000))⟩,
    ⟨35, true, ((mkRat (128751) 1000000))⟩,
    ⟨345, false, ((mkRat (653091) 1000000))⟩,
    ⟨36, true, ((mkRat (137673) 1000000))⟩,
    ⟨467, false, ((mkRat (627557) 1000000))⟩,
    ⟨19, true, ((mkRat (7653) 50000))⟩,
    ⟨46, false, ((mkRat (380339) 500000))⟩,
    ⟨234, true, ((mkRat (13641) 100000))⟩,
    ⟨134, true, ((mkRat (157153) 1000000))⟩,
    ⟨379, true, ((mkRat (170579) 1000000))⟩,
    ⟨679, true, ((mkRat (100531) 1000000))⟩,
    ⟨135, true, ((mkRat (50203) 500000))⟩,
    ⟨157, true, ((mkRat (127037) 1000000))⟩,
    ⟨579, true, ((mkRat (131207) 1000000))⟩,
    ⟨17, true, ((mkRat (313037) 1000000))⟩,
    ⟨37, true, ((mkRat (46663) 200000))⟩,
    ⟨79, true, ((mkRat (317207) 1000000))⟩,
    ⟨347, true, ((mkRat (356579) 1000000))⟩,
    ⟨145, true, ((mkRat (50053) 500000))⟩,
    ⟨235, true, ((mkRat (98307) 1000000))⟩,
    ⟨49, false, ((mkRat (550369) 1000000))⟩,
    ⟨35, true, ((mkRat (64501) 500000))⟩,
    ⟨345, false, ((mkRat (652987) 1000000))⟩,
    ⟨36, true, ((mkRat (13773) 100000))⟩,
    ⟨467, false, ((mkRat (627539) 1000000))⟩,
    ⟨19, true, ((mkRat (153173) 1000000))⟩,
    ⟨46, false, ((mkRat (760621) 1000000))⟩,
    ⟨46, true, ((mkRat (15559) 50000))⟩,
    ⟨234, true, ((mkRat (27299) 200000))⟩,
    ⟨134, true, ((mkRat (157327) 1000000))⟩,
    ⟨379, true, ((mkRat (170871) 1000000))⟩,
    ⟨679, true, ((mkRat (20149) 200000))⟩,
    ⟨135, true, ((mkRat (100423) 1000000))⟩,
    ⟨157, true, ((mkRat (7957) 62500))⟩,
    ⟨579, true, ((mkRat (16431) 125000))⟩,
    ⟨17, true, ((mkRat (9791) 31250))⟩,
    ⟨37, true, ((mkRat (11703) 50000))⟩,
    ⟨79, true, ((mkRat (39681) 125000))⟩,
    ⟨347, true, ((mkRat (356871) 1000000))⟩,
    ⟨16, false, ((mkRat (823167) 1000000))⟩,
    ⟨145, true, ((mkRat (50063) 500000))⟩,
    ⟨235, true, ((mkRat (49159) 500000))⟩,
    ⟨49, false, ((mkRat (34383) 62500))⟩,
    ⟨35, true, ((mkRat (64553) 500000))⟩,
    ⟨345, false, ((mkRat (326473) 500000))⟩,
    ⟨36, true, ((mkRat (68877) 500000))⟩,
    ⟨467, false, ((mkRat (627533) 1000000))⟩,
    ⟨19, true, ((mkRat (30643) 200000))⟩,
    ⟨46, false, ((mkRat (760597) 1000000))⟩,
    ⟨234, true, ((mkRat (136529) 1000000))⟩,
    ⟨134, true, ((mkRat (39349) 250000))⟩,
    ⟨379, true, ((mkRat (85493) 500000))⟩,
    ⟨679, true, ((mkRat (10083) 100000))⟩,
    ⟨135, true, ((mkRat (10043) 100000))⟩,
    ⟨157, true, ((mkRat (5097) 40000))⟩,
    ⟨579, true, ((mkRat (131543) 1000000))⟩,
    ⟨17, true, ((mkRat (12537) 40000))⟩,
    ⟨37, true, ((mkRat (14647) 62500))⟩,
    ⟨79, true, ((mkRat (317543) 1000000))⟩,
    ⟨347, true, ((mkRat (178493) 500000))⟩,
    ⟨459, true, ((mkRat (52491) 500000))⟩,
    ⟨145, true, ((mkRat (100133) 1000000))⟩,
    ⟨235, true, ((mkRat (49161) 500000))⟩,
    ⟨49, false, ((mkRat (550033) 1000000))⟩,
    ⟨35, true, ((mkRat (64573) 500000))⟩,
    ⟨345, false, ((mkRat (65293) 100000))⟩,
    ⟨36, true, ((mkRat (137763) 1000000))⟩,
    ⟨467, false, ((mkRat (62753) 100000))⟩,
    ⟨19, true, ((mkRat (9577) 62500))⟩,
    ⟨46, false, ((mkRat (190147) 250000))⟩,
    ⟨234, true, ((mkRat (68271) 500000))⟩,
    ⟨134, true, ((mkRat (157423) 1000000))⟩,
    ⟨379, true, ((mkRat (21379) 125000))⟩,
    ⟨679, true, ((mkRat (100863) 1000000))⟩,
    ⟨135, true, ((mkRat (100433) 1000000))⟩,
    ⟨157, true, ((mkRat (127469) 1000000))⟩,
    ⟨245, true, ((mkRat (101723) 1000000))⟩,
    ⟨579, true, ((mkRat (131581) 1000000))⟩,
    ⟨17, true, ((mkRat (313469) 1000000))⟩,
    ⟨24, true, ((mkRat (3987) 12500))⟩,
    ⟨79, true, ((mkRat (317581) 1000000))⟩,
    ⟨347, true, ((mkRat (44629) 125000))⟩,
    ⟨457, true, ((mkRat (329563) 1000000))⟩,
    ⟨235, true, ((mkRat (24581) 250000))⟩,
    ⟨49, false, ((mkRat (109999) 200000))⟩,
    ⟨345, false, ((mkRat (163231) 250000))⟩,
    ⟨467, false, ((mkRat (627529) 1000000))⟩,
    ⟨19, true, ((mkRat (76619) 500000))⟩,
    ⟨234, true, ((mkRat (136547) 1000000))⟩,
    ⟨134, true, ((mkRat (78717) 500000))⟩,
    ⟨379, true, ((mkRat (3421) 20000))⟩,
    ⟨135, true, ((mkRat (50217) 500000))⟩,
    ⟨245, true, ((mkRat (25431) 250000))⟩,
    ⟨579, true, ((mkRat (32899) 250000))⟩,
    ⟨257, true, ((mkRat (33373) 250000))⟩,
    ⟨37, true, ((mkRat (234513) 1000000))⟩,
    ⟨79, true, ((mkRat (79399) 250000))⟩,
    ⟨347, true, ((mkRat (7141) 20000))⟩,
    ⟨49, false, ((mkRat (27499) 50000))⟩,
    ⟨35, true, ((mkRat (129169) 1000000))⟩,
    ⟨259, true, ((mkRat (20741) 200000))⟩,
    ⟨13, true, ((mkRat (322603) 1000000))⟩,
    ⟨29, true, ((mkRat (57941) 200000))⟩,
    ⟨134, true, ((mkRat (157439) 1000000))⟩,
    ⟨379, true, ((mkRat (171057) 1000000))⟩,
    ⟨679, true, ((mkRat (50441) 500000))⟩,
    ⟨245, true, ((mkRat (4069) 40000))⟩,
    ⟨258, true, ((mkRat (112691) 1000000))⟩,
    ⟨579, true, ((mkRat (65801) 500000))⟩,
    ⟨24, true, ((mkRat (159481) 500000))⟩,
    ⟨28, true, ((mkRat (298691) 1000000))⟩,
    ⟨347, true, ((mkRat (357057) 1000000))⟩,
    ⟨457, true, ((mkRat (20599) 62500))⟩,
    ⟨467, true, ((mkRat (143441) 500000))⟩]
theorem bittt_node_rmmppppmmppStage0Records_eq : bittt_node_rmmppppmmppStage0Records = bittt_node_rmmppppmmppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmppStage0Area0_checked :
    bittt_node_rmmppppmmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts5 bittt_node_rmmppppmmppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage0Area1_checked :
    bittt_node_rmmppppmmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts5 bittt_node_rmmppppmmppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage0Area2_checked :
    bittt_node_rmmppppmmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts5 bittt_node_rmmppppmmppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage0Area3_checked :
    bittt_node_rmmppppmmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts5 bittt_node_rmmppppmmppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage0Area4_checked :
    bittt_node_rmmppppmmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts5 bittt_node_rmmppppmmppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage0Area5_checked :
    bittt_node_rmmppppmmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts5 bittt_node_rmmppppmmppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage0Area6_checked :
    bittt_node_rmmppppmmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts5 bittt_node_rmmppppmmppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage0Area7_checked :
    bittt_node_rmmppppmmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts5 bittt_node_rmmppppmmppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage0Area8_checked :
    bittt_node_rmmppppmmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts5 bittt_node_rmmppppmmppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage0Area9_checked :
    bittt_node_rmmppppmmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts5 bittt_node_rmmppppmmppStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage0Area10_checked :
    bittt_node_rmmppppmmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts5 bittt_node_rmmppppmmppStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage0Area11_checked :
    bittt_node_rmmppppmmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts5 bittt_node_rmmppppmmppStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage0Area12_checked :
    bittt_node_rmmppppmmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts5 bittt_node_rmmppppmmppStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage0Area13_checked :
    bittt_node_rmmppppmmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts5 bittt_node_rmmppppmmppStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage0Area14_checked :
    bittt_node_rmmppppmmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts5 bittt_node_rmmppppmmppStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage0Area15_checked :
    bittt_node_rmmppppmmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts5 bittt_node_rmmppppmmppStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage0Area16_checked :
    bittt_node_rmmppppmmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts5 bittt_node_rmmppppmmppStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage0Area17_checked :
    bittt_node_rmmppppmmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts5 bittt_node_rmmppppmmppStage0Records (204,8) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage0Area_checked :
    bittt_node_rmmppppmmppStage0.area.check .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 8)] bittt_node_rmmppppmmppStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmppStage0Area0_checked, bittt_node_rmmppppmmppStage0Area1_checked, bittt_node_rmmppppmmppStage0Area2_checked, bittt_node_rmmppppmmppStage0Area3_checked, bittt_node_rmmppppmmppStage0Area4_checked, bittt_node_rmmppppmmppStage0Area5_checked, bittt_node_rmmppppmmppStage0Area6_checked, bittt_node_rmmppppmmppStage0Area7_checked, bittt_node_rmmppppmmppStage0Area8_checked, bittt_node_rmmppppmmppStage0Area9_checked, bittt_node_rmmppppmmppStage0Area10_checked, bittt_node_rmmppppmmppStage0Area11_checked, bittt_node_rmmppppmmppStage0Area12_checked, bittt_node_rmmppppmmppStage0Area13_checked, bittt_node_rmmppppmmppStage0Area14_checked, bittt_node_rmmppppmmppStage0Area15_checked, bittt_node_rmmppppmmppStage0Area16_checked, bittt_node_rmmppppmmppStage0Area17_checked]

theorem bittt_node_rmmppppmmppStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts5 bittt_node_rmmppppmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmmppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts5 bittt_node_rmmppppmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage0Factors2_checked :
    (listSlice bittt_node_rmmppppmmppStage0.coordinate.factors (16,2)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts5 bittt_node_rmmppppmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage0Factors_checked : bittt_node_rmmppppmmppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts5 bittt_node_rmmppppmmppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmppStage0Factors0_checked, bittt_node_rmmppppmmppStage0Factors1_checked, bittt_node_rmmppppmmppStage0Factors2_checked]

def bittt_node_rmmppppmmppStage0CutData1 : List Cut := (bittt_node_rmmppppmmppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmppStage0CutBox1 : Box := [((mkRat (322603) 1000000), 1), ((mkRat (159481) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (1569) 10000), (mkRat (32323) 50000)), ((mkRat (39877) 250000), (mkRat (749931) 1000000)), ((mkRat (2907) 8000), (mkRat (907) 1000)), ((mkRat (210639) 1000000), (mkRat (657271) 1000000)), ((mkRat (45839) 62500), 1), ((mkRat (121667) 250000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (106621) 125000)), ((mkRat (435511) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmppStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0CutData1 = some bittt_node_rmmppppmmppStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmppStage0CutData2 : List Cut := (bittt_node_rmmppppmmppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmppStage0CutBox2 : Box := [((mkRat (322603) 1000000), 1), ((mkRat (164203) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (165587) 1000000), (mkRat (32323) 50000)), ((mkRat (84679) 500000), (mkRat (749931) 1000000)), ((mkRat (2907) 8000), (mkRat (907) 1000)), ((mkRat (210639) 1000000), (mkRat (657271) 1000000)), ((mkRat (45839) 62500), 1), ((mkRat (121667) 250000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (391621) 500000)), ((mkRat (435511) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmppStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppStage0CutBox1 bittt_node_rmmppppmmppStage0CutData2 = some bittt_node_rmmppppmmppStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmppStage0CutData3 : List Cut := (bittt_node_rmmppppmmppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmppStage0CutBox3 : Box := [((mkRat (164203) 500000), 1), ((mkRat (164203) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (165587) 1000000), (mkRat (32323) 50000)), ((mkRat (84679) 500000), (mkRat (651913) 1000000)), ((mkRat (3911) 10000), (mkRat (907) 1000)), ((mkRat (210639) 1000000), (mkRat (25943) 40000)), ((mkRat (45839) 62500), 1), ((mkRat (121667) 250000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (391621) 500000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmppStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppStage0CutBox2 bittt_node_rmmppppmmppStage0CutData3 = some bittt_node_rmmppppmmppStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmppStage0CutData4 : List Cut := (bittt_node_rmmppppmmppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmppStage0CutBox4 : Box := [((mkRat (164203) 500000), 1), ((mkRat (164203) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (167453) 1000000), (mkRat (32323) 50000)), ((mkRat (34717) 200000), (mkRat (651913) 1000000)), ((mkRat (3911) 10000), (mkRat (907) 1000)), ((mkRat (106483) 500000), (mkRat (25943) 40000)), ((mkRat (36963) 50000), 1), ((mkRat (121667) 250000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (391621) 500000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmppStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppStage0CutBox3 bittt_node_rmmppppmmppStage0CutData4 = some bittt_node_rmmppppmmppStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmppStage0CutData5 : List Cut := (bittt_node_rmmppppmmppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmppStage0CutBox5 : Box := [((mkRat (164203) 500000), 1), ((mkRat (164203) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (167453) 1000000), (mkRat (32323) 50000)), ((mkRat (34717) 200000), (mkRat (650311) 1000000)), ((mkRat (391927) 1000000), (mkRat (907) 1000)), ((mkRat (213707) 1000000), (mkRat (644973) 1000000)), ((mkRat (36963) 50000), 1), ((mkRat (121667) 250000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (391621) 500000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmppStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppStage0CutBox4 bittt_node_rmmppppmmppStage0CutData5 = some bittt_node_rmmppppmmppStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmppStage0CutData6 : List Cut := (bittt_node_rmmppppmmppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmppStage0CutBox6 : Box := [((mkRat (164203) 500000), 1), ((mkRat (164203) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (83921) 500000), (mkRat (32323) 50000)), ((mkRat (87247) 500000), (mkRat (81247) 125000)), ((mkRat (39219) 100000), (mkRat (907) 1000)), ((mkRat (213707) 1000000), (mkRat (128973) 200000)), ((mkRat (36963) 50000), 1), ((mkRat (121667) 250000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (391621) 500000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmppStage0Cut6_checked : fastRefineBox (bittt_node_rmmppppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppStage0CutBox5 bittt_node_rmmppppmmppStage0CutData6 = some bittt_node_rmmppppmmppStage0CutBox6 := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0.coordinate.updates = some bittt_node_rmmppppmmppStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmmppStage0CutData1 ++ (bittt_node_rmmppppmmppStage0CutData2 ++ (bittt_node_rmmppppmmppStage0CutData3 ++ (bittt_node_rmmppppmmppStage0CutData4 ++ (bittt_node_rmmppppmmppStage0CutData5 ++ (bittt_node_rmmppppmmppStage0CutData6)))))
  have hUpdates : chunks = bittt_node_rmmppppmmppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmppStage0CutBox6 = bittt_node_rmmppppmmppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppStage0Input updates = some bittt_node_rmmppppmmppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmppStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmppStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmppStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmppStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmppStage0Cut5_checked (bittt_node_rmmppppmmppStage0Cut6_checked)))))))

theorem bittt_node_rmmppppmmppStage0Coordinate_checked :
    bittt_node_rmmppppmmppStage0.coordinate.check .bittt bittt_node_rmmppppmmppStage0Input bittt_node_rmmppppmmppStage0Facts5 bittt_node_rmmppppmmppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmppStage0Factors_checked bittt_node_rmmppppmmppStage0Cuts_checked

theorem bittt_node_rmmppppmmppStage0_checked : bittt_node_rmmppppmmppStage0.check .bittt bittt_node_rmmppppmmppStage0Input (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmppStage0Signs_checked bittt_node_rmmppppmmppStage0Area_checked (bittt_node_rmmppppmmppStage0Records_eq ▸ bittt_node_rmmppppmmppStage0Coordinate_checked)

def bittt_node_rmmppppmmppStage1Input : Box := [((mkRat (164203) 500000), 1), ((mkRat (164203) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (83921) 500000), (mkRat (32323) 50000)), ((mkRat (87247) 500000), (mkRat (81247) 125000)), ((mkRat (39219) 100000), (mkRat (907) 1000)), ((mkRat (213707) 1000000), (mkRat (128973) 200000)), ((mkRat (36963) 50000), 1), ((mkRat (121667) 250000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (391621) 500000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]

def bittt_node_rmmppppmmppStage1Facts0 : List SFact := (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))

def bittt_node_rmmppppmmppStage1SignData1 : List SignStep := (bittt_node_rmmppppmmppStage1.signs.drop 0).take 8
def bittt_node_rmmppppmmppStage1Facts1 : List SFact := bittt_node_rmmppppmmppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppStage1Facts0
theorem bittt_node_rmmppppmmppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmppStage1Input bittt_node_rmmppppmmppStage1Facts0 bittt_node_rmmppppmmppStage1SignData1 = some bittt_node_rmmppppmmppStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmppStage1SignData2 : List SignStep := (bittt_node_rmmppppmmppStage1.signs.drop 8).take 8
def bittt_node_rmmppppmmppStage1Facts2 : List SFact := bittt_node_rmmppppmmppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppStage1Facts1
theorem bittt_node_rmmppppmmppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmppStage1Input bittt_node_rmmppppmmppStage1Facts1 bittt_node_rmmppppmmppStage1SignData2 = some bittt_node_rmmppppmmppStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmppStage1SignData3 : List SignStep := (bittt_node_rmmppppmmppStage1.signs.drop 16).take 8
def bittt_node_rmmppppmmppStage1Facts3 : List SFact := bittt_node_rmmppppmmppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppStage1Facts2
theorem bittt_node_rmmppppmmppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmppStage1Input bittt_node_rmmppppmmppStage1Facts2 bittt_node_rmmppppmmppStage1SignData3 = some bittt_node_rmmppppmmppStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmppStage1SignData4 : List SignStep := (bittt_node_rmmppppmmppStage1.signs.drop 24).take 8
def bittt_node_rmmppppmmppStage1Facts4 : List SFact := bittt_node_rmmppppmmppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppStage1Facts3
theorem bittt_node_rmmppppmmppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmppStage1Input bittt_node_rmmppppmmppStage1Facts3 bittt_node_rmmppppmmppStage1SignData4 = some bittt_node_rmmppppmmppStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmppStage1SignData5 : List SignStep := (bittt_node_rmmppppmmppStage1.signs.drop 32).take 4
def bittt_node_rmmppppmmppStage1Facts5 : List SFact := bittt_node_rmmppppmmppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppStage1Facts4
theorem bittt_node_rmmppppmmppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmppStage1Input bittt_node_rmmppppmmppStage1Facts4 bittt_node_rmmppppmmppStage1SignData5 = some bittt_node_rmmppppmmppStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmppStage1Input bittt_node_rmmppppmmppStage1Facts0 bittt_node_rmmppppmmppStage1.signs = some bittt_node_rmmppppmmppStage1Facts5 := by
  let chunks := bittt_node_rmmppppmmppStage1SignData1 ++ (bittt_node_rmmppppmmppStage1SignData2 ++ (bittt_node_rmmppppmmppStage1SignData3 ++ (bittt_node_rmmppppmmppStage1SignData4 ++ (bittt_node_rmmppppmmppStage1SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmppStage1Input bittt_node_rmmppppmmppStage1Facts0 steps = some bittt_node_rmmppppmmppStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmppStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmmppStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmmppStage1Signs3_checked (replaySigns_compose bittt_node_rmmppppmmppStage1Signs4_checked (bittt_node_rmmppppmmppStage1Signs5_checked)))))

theorem bittt_node_rmmppppmmppStage1Seeds0_checked :
    (listSlice bittt_node_rmmppppmmppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppStage1Input bittt_node_rmmppppmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage1Seeds1_checked :
    (listSlice bittt_node_rmmppppmmppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppStage1Input bittt_node_rmmppppmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage1Seeds2_checked :
    (listSlice bittt_node_rmmppppmmppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppStage1Input bittt_node_rmmppppmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage1Seeds3_checked :
    (listSlice bittt_node_rmmppppmmppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppStage1Input bittt_node_rmmppppmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage1Seeds4_checked :
    (listSlice bittt_node_rmmppppmmppStage1.area.seeds (32,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppStage1Input bittt_node_rmmppppmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage1Seeds_checked : bittt_node_rmmppppmmppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppStage1Input bittt_node_rmmppppmmppStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmppStage1Seeds0_checked, bittt_node_rmmppppmmppStage1Seeds1_checked, bittt_node_rmmppppmmppStage1Seeds2_checked, bittt_node_rmmppppmmppStage1Seeds3_checked, bittt_node_rmmppppmmppStage1Seeds4_checked]

def bittt_node_rmmppppmmppStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (164203) 500000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (40670441) 50000000))⟩,
    ⟨39, false, ((mkRat (426504237) 500000000))⟩,
    ⟨47, false, ((mkRat (238684969) 250000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨69, false, ((mkRat (667009) 1000000))⟩,
    ⟨49, false, ((mkRat (29137) 50000))⟩,
    ⟨35, true, ((mkRat (10973) 100000))⟩,
    ⟨49, true, ((mkRat (9953) 50000))⟩,
    ⟨379, true, ((mkRat (155281) 1000000))⟩,
    ⟨579, true, ((mkRat (113417) 1000000))⟩,
    ⟨79, false, ((mkRat (16567) 25000))⟩,
    ⟨79, true, ((mkRat (299417) 1000000))⟩,
    ⟨347, true, ((mkRat (341281) 1000000))⟩,
    ⟨579, true, ((mkRat (57431) 500000))⟩,
    ⟨49, false, ((mkRat (562323) 1000000))⟩,
    ⟨45, true, ((mkRat (125331) 1000000))⟩,
    ⟨39, false, ((mkRat (33577) 40000))⟩,
    ⟨79, true, ((mkRat (150431) 500000))⟩,
    ⟨379, true, ((mkRat (32907) 200000))⟩,
    ⟨579, true, ((mkRat (125413) 1000000))⟩,
    ⟨79, true, ((mkRat (311413) 1000000))⟩,
    ⟨347, true, ((mkRat (70107) 200000))⟩,
    ⟨49, false, ((mkRat (550327) 1000000))⟩,
    ⟨379, true, ((mkRat (33981) 200000))⟩,
    ⟨579, true, ((mkRat (517) 4000))⟩,
    ⟨79, true, ((mkRat (1261) 4000))⟩,
    ⟨347, true, ((mkRat (71181) 200000))⟩,
    ⟨49, false, ((mkRat (54649) 100000))⟩,
    ⟨379, true, ((mkRat (171751) 1000000))⟩,
    ⟨579, true, ((mkRat (65417) 500000))⟩,
    ⟨79, true, ((mkRat (158417) 500000))⟩,
    ⟨347, true, ((mkRat (357751) 1000000))⟩,
    ⟨49, false, ((mkRat (272453) 500000))⟩,
    ⟨379, true, ((mkRat (4313) 25000))⟩,
    ⟨579, true, ((mkRat (131453) 1000000))⟩,
    ⟨37, true, ((mkRat (60267) 250000))⟩,
    ⟨79, true, ((mkRat (317453) 1000000))⟩,
    ⟨347, true, ((mkRat (8963) 25000))⟩,
    ⟨49, false, ((mkRat (544287) 1000000))⟩,
    ⟨35, true, ((mkRat (65613) 500000))⟩,
    ⟨345, false, ((mkRat (129947) 200000))⟩,
    ⟨36, true, ((mkRat (69369) 500000))⟩,
    ⟨46, true, ((mkRat (62289) 200000))⟩,
    ⟨379, true, ((mkRat (86411) 500000))⟩,
    ⟨579, true, ((mkRat (131699) 1000000))⟩,
    ⟨79, true, ((mkRat (317699) 1000000))⟩,
    ⟨347, true, ((mkRat (179411) 500000))⟩,
    ⟨16, false, ((mkRat (822559) 1000000))⟩,
    ⟨49, false, ((mkRat (544041) 1000000))⟩,
    ⟨379, true, ((mkRat (86471) 500000))⟩,
    ⟨579, true, ((mkRat (131797) 1000000))⟩,
    ⟨37, true, ((mkRat (242139) 1000000))⟩,
    ⟨79, true, ((mkRat (317797) 1000000))⟩,
    ⟨347, true, ((mkRat (179471) 500000))⟩,
    ⟨459, true, ((mkRat (104991) 1000000))⟩,
    ⟨49, false, ((mkRat (543943) 1000000))⟩,
    ⟨35, true, ((mkRat (131377) 1000000))⟩,
    ⟨345, false, ((mkRat (25987) 40000))⟩,
    ⟨36, true, ((mkRat (138773) 1000000))⟩,
    ⟨46, false, ((mkRat (379789) 500000))⟩,
    ⟨234, true, ((mkRat (136857) 1000000))⟩,
    ⟨379, true, ((mkRat (17299) 100000))⟩,
    ⟨579, true, ((mkRat (32959) 250000))⟩,
    ⟨37, true, ((mkRat (242259) 1000000))⟩,
    ⟨79, true, ((mkRat (79459) 250000))⟩,
    ⟨347, true, ((mkRat (35899) 100000))⟩,
    ⟨457, true, ((mkRat (329827) 1000000))⟩,
    ⟨235, true, ((mkRat (98369) 1000000))⟩,
    ⟨49, false, ((mkRat (16997) 31250))⟩,
    ⟨35, true, ((mkRat (131393) 1000000))⟩,
    ⟨345, false, ((mkRat (649669) 1000000))⟩,
    ⟨36, true, ((mkRat (17347) 125000))⟩,
    ⟨46, false, ((mkRat (30383) 40000))⟩,
    ⟨234, true, ((mkRat (68431) 500000))⟩,
    ⟨134, true, ((mkRat (159197) 1000000))⟩,
    ⟨379, true, ((mkRat (173009) 1000000))⟩,
    ⟨245, true, ((mkRat (25473) 250000))⟩,
    ⟨579, true, ((mkRat (131851) 1000000))⟩,
    ⟨257, true, ((mkRat (27241) 200000))⟩,
    ⟨79, true, ((mkRat (317851) 1000000))⟩,
    ⟨347, true, ((mkRat (359009) 1000000))⟩,
    ⟨235, true, ((mkRat (9837) 100000))⟩,
    ⟨49, false, ((mkRat (543889) 1000000))⟩,
    ⟨259, true, ((mkRat (104137) 1000000))⟩,
    ⟨29, true, ((mkRat (290137) 1000000))⟩,
    ⟨379, true, ((mkRat (173017) 1000000))⟩,
    ⟨679, true, ((mkRat (12757) 125000))⟩,
    ⟨579, true, ((mkRat (131857) 1000000))⟩,
    ⟨347, true, ((mkRat (359017) 1000000))⟩,
    ⟨457, true, ((mkRat (41231) 125000))⟩,
    ⟨467, true, ((mkRat (36007) 125000))⟩]
theorem bittt_node_rmmppppmmppStage1Records_eq : bittt_node_rmmppppmmppStage1Records = bittt_node_rmmppppmmppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmppStage1Area0_checked :
    bittt_node_rmmppppmmppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppStage1Input bittt_node_rmmppppmmppStage1Facts5 bittt_node_rmmppppmmppStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage1Area1_checked :
    bittt_node_rmmppppmmppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppStage1Input bittt_node_rmmppppmmppStage1Facts5 bittt_node_rmmppppmmppStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage1Area2_checked :
    bittt_node_rmmppppmmppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppStage1Input bittt_node_rmmppppmmppStage1Facts5 bittt_node_rmmppppmmppStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage1Area3_checked :
    bittt_node_rmmppppmmppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppStage1Input bittt_node_rmmppppmmppStage1Facts5 bittt_node_rmmppppmmppStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage1Area4_checked :
    bittt_node_rmmppppmmppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppStage1Input bittt_node_rmmppppmmppStage1Facts5 bittt_node_rmmppppmmppStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage1Area5_checked :
    bittt_node_rmmppppmmppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppStage1Input bittt_node_rmmppppmmppStage1Facts5 bittt_node_rmmppppmmppStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage1Area6_checked :
    bittt_node_rmmppppmmppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppStage1Input bittt_node_rmmppppmmppStage1Facts5 bittt_node_rmmppppmmppStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage1Area7_checked :
    bittt_node_rmmppppmmppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppStage1Input bittt_node_rmmppppmmppStage1Facts5 bittt_node_rmmppppmmppStage1Records (84,3) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage1Area_checked :
    bittt_node_rmmppppmmppStage1.area.check .bittt bittt_node_rmmppppmmppStage1Input bittt_node_rmmppppmmppStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 3)] bittt_node_rmmppppmmppStage1Records_eq (by decide +kernel) bittt_node_rmmppppmmppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmppStage1Area0_checked, bittt_node_rmmppppmmppStage1Area1_checked, bittt_node_rmmppppmmppStage1Area2_checked, bittt_node_rmmppppmmppStage1Area3_checked, bittt_node_rmmppppmmppStage1Area4_checked, bittt_node_rmmppppmmppStage1Area5_checked, bittt_node_rmmppppmmppStage1Area6_checked, bittt_node_rmmppppmmppStage1Area7_checked]

theorem bittt_node_rmmppppmmppStage1Factors0_checked :
    (listSlice bittt_node_rmmppppmmppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmppStage1Input bittt_node_rmmppppmmppStage1Facts5 bittt_node_rmmppppmmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage1Factors1_checked :
    (listSlice bittt_node_rmmppppmmppStage1.coordinate.factors (8,3)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmppStage1Input bittt_node_rmmppppmmppStage1Facts5 bittt_node_rmmppppmmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage1Factors_checked : bittt_node_rmmppppmmppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmppStage1Input bittt_node_rmmppppmmppStage1Facts5 bittt_node_rmmppppmmppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmppStage1Factors0_checked, bittt_node_rmmppppmmppStage1Factors1_checked]

def bittt_node_rmmppppmmppStage1CutData1 : List Cut := (bittt_node_rmmppppmmppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmppStage1CutBox1 : Box := [((mkRat (164203) 500000), 1), ((mkRat (5139) 15625), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (83921) 500000), (mkRat (32323) 50000)), ((mkRat (87523) 500000), (mkRat (81247) 125000)), ((mkRat (39219) 100000), (mkRat (907) 1000)), ((mkRat (42773) 200000), (mkRat (128973) 200000)), ((mkRat (36963) 50000), 1), ((mkRat (488829) 1000000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (780759) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmppStage1Cut1_checked : fastRefineBox (bittt_node_rmmppppmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppStage1Input bittt_node_rmmppppmmppStage1CutData1 = some bittt_node_rmmppppmmppStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmppStage1CutData2 : List Cut := (bittt_node_rmmppppmmppStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmppStage1CutBox2 : Box := [((mkRat (5139) 15625), 1), ((mkRat (5139) 15625), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (168079) 1000000), (mkRat (32323) 50000)), ((mkRat (87523) 500000), (mkRat (162121) 250000)), ((mkRat (196123) 500000), (mkRat (907) 1000)), ((mkRat (42773) 200000), (mkRat (643537) 1000000)), ((mkRat (36963) 50000), 1), ((mkRat (488829) 1000000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (780759) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmppStage1Cut2_checked : fastRefineBox (bittt_node_rmmppppmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppStage1CutBox1 bittt_node_rmmppppmmppStage1CutData2 = some bittt_node_rmmppppmmppStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmppStage1CutData3 : List Cut := (bittt_node_rmmppppmmppStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmppStage1CutBox3 : Box := [((mkRat (5139) 15625), 1), ((mkRat (5139) 15625), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (168129) 1000000), (mkRat (32323) 50000)), ((mkRat (175161) 1000000), (mkRat (648441) 1000000)), ((mkRat (196123) 500000), (mkRat (907) 1000)), ((mkRat (213961) 1000000), (mkRat (643537) 1000000)), ((mkRat (739461) 1000000), 1), ((mkRat (488829) 1000000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (780759) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmppStage1Cut3_checked : fastRefineBox (bittt_node_rmmppppmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppStage1CutBox2 bittt_node_rmmppppmmppStage1CutData3 = some bittt_node_rmmppppmmppStage1CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmppStage1CutData4 : List Cut := (bittt_node_rmmppppmmppStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmppStage1CutBox4 : Box := [((mkRat (5139) 15625), 1), ((mkRat (5139) 15625), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (168139) 1000000), (mkRat (32323) 50000)), ((mkRat (87593) 500000), (mkRat (648441) 1000000)), ((mkRat (9807) 25000), (mkRat (907) 1000)), ((mkRat (213981) 1000000), (mkRat (25741) 40000)), ((mkRat (739461) 1000000), 1), ((mkRat (488829) 1000000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (780759) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmppStage1Cut4_checked : fastRefineBox (bittt_node_rmmppppmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppStage1CutBox3 bittt_node_rmmppppmmppStage1CutData4 = some bittt_node_rmmppppmmppStage1CutBox4 := by
  decide +kernel

theorem bittt_node_rmmppppmmppStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppStage1Input bittt_node_rmmppppmmppStage1.coordinate.updates = some bittt_node_rmmppppmmppStage1.coordinate.final := by
  let chunks := bittt_node_rmmppppmmppStage1CutData1 ++ (bittt_node_rmmppppmmppStage1CutData2 ++ (bittt_node_rmmppppmmppStage1CutData3 ++ (bittt_node_rmmppppmmppStage1CutData4)))
  have hUpdates : chunks = bittt_node_rmmppppmmppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmppStage1CutBox4 = bittt_node_rmmppppmmppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppStage1Input updates = some bittt_node_rmmppppmmppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmppStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmppStage1Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmppStage1Cut3_checked (bittt_node_rmmppppmmppStage1Cut4_checked)))))

theorem bittt_node_rmmppppmmppStage1Coordinate_checked :
    bittt_node_rmmppppmmppStage1.coordinate.check .bittt bittt_node_rmmppppmmppStage1Input bittt_node_rmmppppmmppStage1Facts5 bittt_node_rmmppppmmppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmppStage1Factors_checked bittt_node_rmmppppmmppStage1Cuts_checked

theorem bittt_node_rmmppppmmppStage1_checked : bittt_node_rmmppppmmppStage1.check .bittt bittt_node_rmmppppmmppStage1Input (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmppStage1Signs_checked bittt_node_rmmppppmmppStage1Area_checked (bittt_node_rmmppppmmppStage1Records_eq ▸ bittt_node_rmmppppmmppStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
