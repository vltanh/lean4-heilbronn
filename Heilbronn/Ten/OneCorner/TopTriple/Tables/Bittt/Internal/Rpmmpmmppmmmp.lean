module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmmpmmppmmmp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmmpmmppmmmpStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-12042409837) 113375000000)),
    .box (0, 3, 9) true ((mkRat (731747399) 56687500000)),
    .box (0, 4, 9) false ((mkRat (-2300158127) 226750000000)),
    .support ⟨(0, 1, 5), [], 7, ((1, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 5), [], 7, ((4, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), true)⟩ 3 7 true,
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
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (38532959) 50000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (66356153) 113375000))),
    (.cap (4, 5, 7) true .box, ((mkRat (9557524661) 12500000000)))], #[⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 5, 24, 2, 32], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 5⟩), [36, 8, 22, 5, 30], ⟨areaIndex (3, 4, 5), true, ((mkRat (56513) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [22, 9, 26, 3, 33], ⟨areaIndex (2, 4, 6), true, ((mkRat (94971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [37, 9, 26, 5, 33], ⟨areaIndex (3, 4, 6), true, ((mkRat (28693) 250000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [13, 6, 16, 2, 14, 5, 29], ⟨areaIndex (2, 4, 5), true, ((mkRat (129833) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [8, 15, 26, 0, 9, 14, 34], ⟨areaIndex (0, 5, 6), true, ((mkRat (135641) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [2, 16, 36, 1, 5, 14, 30], ⟨areaIndex (1, 3, 5), true, ((mkRat (133673) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [38, 30, 9], ⟨areaIndex (0, 2, 6), false, ((mkRat (812029) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [26, 9, 41], ⟨areaIndex (0, 4, 5), true, ((mkRat (321641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [29, 42, 6, 1, 11, 18, 25], ⟨areaIndex (4, 5, 9), true, ((mkRat (117863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [30, 40, 44, 4, 7, 21, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (29287) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [43, 23, 41, 4, 5, 36, 39], ⟨areaIndex (3, 4, 5), true, ((mkRat (49861) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [31, 47, 44, 6, 2, 3], ⟨areaIndex (0, 2, 5), true, ((mkRat (47639) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [31, 47, 44, 6, 31], ⟨areaIndex (0, 4, 5), false, ((mkRat (698907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [49, 26, 41, 9, 3, 40], ⟨areaIndex (2, 4, 6), true, ((mkRat (109623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [49, 26, 41, 9, 5, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (27611) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [49, 26, 41, 9, 7, 25, 46], ⟨areaIndex (3, 6, 9), true, ((mkRat (120963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [35, 28, 27, 45, 36, 19, 20], ⟨areaIndex (2, 3, 9), true, ((mkRat (12123) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [30, 50, 9], ⟨areaIndex (0, 2, 6), false, ((mkRat (797377) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [46, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (75787) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [50, 15, 17], ⟨areaIndex (1, 2, 4), true, ((mkRat (295623) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [56, 6, 16, 2, 14, 5, 29], ⟨areaIndex (2, 4, 5), true, ((mkRat (131379) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [44, 15, 26, 0, 9, 14, 34], ⟨areaIndex (0, 5, 6), true, ((mkRat (8901) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [26, 9, 58], ⟨areaIndex (0, 4, 5), true, ((mkRat (10263) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [54, 23, 58, 48, 5, 36, 51], ⟨areaIndex (3, 4, 5), true, ((mkRat (210307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [54, 23, 58, 48, 55, 53, 52], ⟨areaIndex (3, 5, 9), true, ((mkRat (61947) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [31, 60, 59, 6, 2, 3], ⟨areaIndex (0, 2, 5), true, ((mkRat (47957) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [31, 60, 59, 6, 31], ⟨areaIndex (0, 4, 5), false, ((mkRat (172011) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [63, 26, 58, 9, 3, 57], ⟨areaIndex (2, 4, 6), true, ((mkRat (55781) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [63, 26, 58, 9, 5, 60], ⟨areaIndex (3, 4, 6), true, ((mkRat (70851) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [63, 26, 58, 9, 55, 25, 61], ⟨areaIndex (3, 6, 9), true, ((mkRat (6279) 50000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [30, 64, 9], ⟨areaIndex (0, 2, 6), false, ((mkRat (397719) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [61, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (154947) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [64, 15, 17], ⟨areaIndex (1, 2, 4), true, ((mkRat (148781) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [69, 6, 16, 2, 14, 5, 29], ⟨areaIndex (2, 4, 5), true, ((mkRat (131559) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [59, 15, 26, 0, 9, 14, 34], ⟨areaIndex (0, 5, 6), true, ((mkRat (143493) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [26, 9, 71], ⟨areaIndex (0, 4, 5), true, ((mkRat (329493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [67, 23, 71, 62, 5, 36, 65], ⟨areaIndex (3, 4, 5), true, ((mkRat (210963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [67, 23, 71, 62, 68, 53, 66], ⟨areaIndex (3, 5, 9), true, ((mkRat (31331) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [31, 73, 72, 6, 2, 3], ⟨areaIndex (0, 2, 5), true, ((mkRat (19203) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [31, 73, 72, 6, 31], ⟨areaIndex (0, 4, 5), false, ((mkRat (171847) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [76, 26, 71, 9, 3, 70], ⟨areaIndex (2, 4, 6), true, ((mkRat (111693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [76, 26, 71, 9, 5, 73], ⟨areaIndex (3, 4, 6), true, ((mkRat (70963) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [76, 26, 71, 9, 68, 25, 74], ⟨areaIndex (3, 6, 9), true, ((mkRat (126717) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [30, 77, 9], ⟨areaIndex (0, 2, 6), false, ((mkRat (795307) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [74, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (77831) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [77, 15, 17], ⟨areaIndex (1, 2, 4), true, ((mkRat (297693) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [82, 6, 16, 2, 14, 5, 29], ⟨areaIndex (2, 4, 5), true, ((mkRat (131571) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [72, 15, 26, 0, 9, 14, 34], ⟨areaIndex (0, 5, 6), true, ((mkRat (8979) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [26, 9, 84], ⟨areaIndex (0, 4, 5), true, ((mkRat (5151) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [80, 23, 84, 75, 5, 36, 78], ⟨areaIndex (3, 4, 5), true, ((mkRat (105503) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [80, 23, 84, 75, 81, 53, 79], ⟨areaIndex (3, 5, 9), true, ((mkRat (125637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [31, 86, 85, 6, 2, 3], ⟨areaIndex (0, 2, 5), true, ((mkRat (96031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [31, 86, 85, 6, 31], ⟨areaIndex (0, 4, 5), false, ((mkRat (137469) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [89, 26, 84, 9, 3, 83], ⟨areaIndex (2, 4, 6), true, ((mkRat (55851) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [89, 26, 84, 9, 5, 86], ⟨areaIndex (3, 4, 6), true, ((mkRat (141941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [89, 26, 84, 9, 81, 25, 87], ⟨areaIndex (3, 6, 9), true, ((mkRat (25391) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [30, 90, 9], ⟨areaIndex (0, 2, 6), false, ((mkRat (397649) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [87, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (311637) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [90, 15, 17], ⟨areaIndex (1, 2, 4), true, ((mkRat (148851) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [95, 6, 16, 2, 14, 5, 29], ⟨areaIndex (2, 4, 5), true, ((mkRat (32893) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [85, 15, 26, 0, 9, 14, 34], ⟨areaIndex (0, 5, 6), true, ((mkRat (143691) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [26, 9, 97], ⟨areaIndex (0, 4, 5), true, ((mkRat (329691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [93, 23, 97, 88, 5, 36, 91], ⟨areaIndex (3, 4, 5), true, ((mkRat (211009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [93, 23, 97, 88, 94, 53, 92], ⟨areaIndex (3, 5, 9), true, ((mkRat (125703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [31, 99, 98, 6, 2, 3], ⟨areaIndex (0, 2, 5), true, ((mkRat (96033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [31, 99, 98, 6, 31], ⟨areaIndex (0, 4, 5), false, ((mkRat (343671) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [102, 26, 97, 9, 3, 96], ⟨areaIndex (2, 4, 6), true, ((mkRat (111703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [102, 26, 97, 9, 94, 25, 100], ⟨areaIndex (3, 6, 9), true, ((mkRat (127007) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [30, 103, 9], ⟨areaIndex (0, 2, 6), false, ((mkRat (795297) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [100, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (311703) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [98, 15, 26, 0, 9, 14, 34], ⟨areaIndex (0, 5, 6), true, ((mkRat (28739) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [26, 9, 107], ⟨areaIndex (0, 4, 5), true, ((mkRat (65939) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [105, 23, 107, 101, 106, 53, 104], ⟨areaIndex (3, 5, 9), true, ((mkRat (62859) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [31, 99, 108, 6, 2, 3], ⟨areaIndex (0, 2, 5), true, ((mkRat (48017) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [102, 26, 107, 9, 106, 25, 109], ⟨areaIndex (3, 6, 9), true, ((mkRat (63509) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [109, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (155859) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [108, 15, 26, 0, 9, 14, 34], ⟨areaIndex (0, 5, 6), true, ((mkRat (8981) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [105, 23, 113, 110, 112, 53, 111], ⟨areaIndex (3, 5, 9), true, ((mkRat (125721) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [114, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (311721) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 10 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 115 (0, 3, 9) true, [((mkRat (-311721) 1000000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [6, 9] false), [((mkRat (-93) 125), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 9]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 26 (4, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [3, 7]), (1, [4]), (-1, [4, 7]), (1, [5, 6]), (-1, [6])]⟩],
    [⟨0, 8, true, ((mkRat (91407) 125000))⟩,
    ⟨1, 13, true, ((mkRat (86417) 250000))⟩,
    ⟨2, 5, false, ((mkRat (96423) 250000))⟩,
    ⟨3, 6, false, ((mkRat (644217) 1000000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (96423) 250000)), ((mkRat (127763) 1000000), (mkRat (644217) 1000000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (36503) 100000), (mkRat (441077) 500000)), ((mkRat (86417) 250000), (mkRat (881877) 1000000))]⟩⟩

def bittt_node_rpmmpmmppmmmpStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-25974312717) 226750000000)),
    .box (0, 3, 9) true ((mkRat (1057725673) 113375000000)),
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
    .plucker ⟨5, 0, 4, 6, 9⟩ ((5, 6, 9), false)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (120409) 250000))),
    (.floor (0, 1, 3) false, ((mkRat (347) 500))),
    (.floor (0, 1, 5) false, ((mkRat (118428671) 500000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 5) true .box, ((mkRat (96423) 250000))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (101769149) 125000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (38532959) 50000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (66356153) 113375000))),
    (.cap (1, 3, 4) true .box, ((mkRat (124226149) 226750000))),
    (.cap (4, 5, 7) true .box, ((mkRat (9557524661) 12500000000)))], #[⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [21, 6, 25, 3, 35], ⟨areaIndex (2, 3, 4), true, ((mkRat (319) 2500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 5⟩), [40, 9, 23, 6, 32], ⟨areaIndex (3, 4, 5), true, ((mkRat (113539) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [23, 10, 27, 4, 36], ⟨areaIndex (2, 4, 6), true, ((mkRat (94971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [41, 10, 27, 6, 36], ⟨areaIndex (3, 4, 6), true, ((mkRat (57417) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [13, 7, 16, 3, 14, 6, 30], ⟨areaIndex (2, 4, 5), true, ((mkRat (129833) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [9, 15, 27, 0, 10, 14, 37], ⟨areaIndex (0, 5, 6), true, ((mkRat (135641) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 16, 40, 2, 6, 14, 32], ⟨areaIndex (1, 3, 5), true, ((mkRat (134109) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [42, 32, 10], ⟨areaIndex (0, 2, 6), false, ((mkRat (812029) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [27, 10, 45], ⟨areaIndex (0, 4, 5), true, ((mkRat (321641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [30, 46, 7, 2, 11, 18, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (14743) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [32, 44, 48, 5, 8, 22, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (29287) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [47, 24, 45, 5, 6, 40, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (39959) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [34, 51, 48, 7, 3, 4], ⟨areaIndex (0, 2, 5), true, ((mkRat (47639) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [34, 51, 48, 7, 34], ⟨areaIndex (0, 4, 5), false, ((mkRat (174639) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [53, 27, 45, 10, 32, 33], ⟨areaIndex (0, 2, 6), false, ((mkRat (157017) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [53, 27, 45, 10, 6, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (138171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [53, 27, 45, 10, 8, 26, 50], ⟨areaIndex (3, 6, 9), true, ((mkRat (120977) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [39, 29, 28, 49, 40, 20, 21], ⟨areaIndex (2, 3, 9), true, ((mkRat (12151) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [50, 7, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (75787) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [48, 15, 27, 0, 10, 14, 37], ⟨areaIndex (0, 5, 6), true, ((mkRat (8901) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [27, 10, 59], ⟨areaIndex (0, 4, 5), true, ((mkRat (10263) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [54, 24, 59, 52, 6, 40, 55], ⟨areaIndex (3, 4, 5), true, ((mkRat (106521) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [54, 24, 59, 52, 58, 57, 56], ⟨areaIndex (3, 5, 9), true, ((mkRat (124487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [34, 61, 60, 7, 3, 4], ⟨areaIndex (0, 2, 5), true, ((mkRat (47957) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [34, 61, 60, 7, 34], ⟨areaIndex (0, 4, 5), false, ((mkRat (685309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [64, 27, 59, 10, 32, 33], ⟨areaIndex (0, 2, 6), false, ((mkRat (78093) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [64, 27, 59, 10, 6, 61], ⟨areaIndex (3, 4, 6), true, ((mkRat (142639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [64, 27, 59, 10, 58, 26, 62], ⟨areaIndex (3, 6, 9), true, ((mkRat (125791) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [62, 7, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (310487) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [60, 15, 27, 0, 10, 14, 37], ⟨areaIndex (0, 5, 6), true, ((mkRat (143493) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [27, 10, 69], ⟨areaIndex (0, 4, 5), true, ((mkRat (329493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [65, 24, 69, 63, 6, 40, 66], ⟨areaIndex (3, 4, 5), true, ((mkRat (107027) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [65, 24, 69, 63, 68, 57, 67], ⟨areaIndex (3, 5, 9), true, ((mkRat (126117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [34, 71, 70, 7, 3, 4], ⟨areaIndex (0, 2, 5), true, ((mkRat (19203) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [34, 71, 70, 7, 34], ⟨areaIndex (0, 4, 5), false, ((mkRat (684297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [74, 27, 69, 10, 32, 33], ⟨areaIndex (0, 2, 6), false, ((mkRat (780607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [74, 27, 69, 10, 6, 71], ⟨areaIndex (3, 4, 6), true, ((mkRat (35747) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [74, 27, 69, 10, 68, 26, 72], ⟨areaIndex (3, 6, 9), true, ((mkRat (63529) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [72, 7, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (312117) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [70, 15, 27, 0, 10, 14, 37], ⟨areaIndex (0, 5, 6), true, ((mkRat (8979) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [27, 10, 79], ⟨areaIndex (0, 4, 5), true, ((mkRat (5151) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [75, 24, 79, 73, 6, 40, 76], ⟨areaIndex (3, 4, 5), true, ((mkRat (42827) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [75, 24, 79, 73, 78, 57, 77], ⟨areaIndex (3, 5, 9), true, ((mkRat (126483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [34, 81, 80, 7, 3, 4], ⟨areaIndex (0, 2, 5), true, ((mkRat (96031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [34, 81, 80, 7, 34], ⟨areaIndex (0, 4, 5), false, ((mkRat (85527) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [84, 27, 79, 10, 32, 33], ⟨areaIndex (0, 2, 6), false, ((mkRat (780581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [84, 27, 79, 10, 6, 81], ⟨areaIndex (3, 4, 6), true, ((mkRat (17877) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [84, 27, 79, 10, 78, 26, 82], ⟨areaIndex (3, 6, 9), true, ((mkRat (127333) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [82, 7, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (312483) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [80, 15, 27, 0, 10, 14, 37], ⟨areaIndex (0, 5, 6), true, ((mkRat (143691) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [27, 10, 89], ⟨areaIndex (0, 4, 5), true, ((mkRat (329691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [85, 24, 89, 83, 6, 40, 86], ⟨areaIndex (3, 4, 5), true, ((mkRat (214141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [85, 24, 89, 83, 88, 57, 87], ⟨areaIndex (3, 5, 9), true, ((mkRat (63281) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [34, 91, 90, 7, 3, 4], ⟨areaIndex (0, 2, 5), true, ((mkRat (96033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [34, 91, 90, 7, 34], ⟨areaIndex (0, 4, 5), false, ((mkRat (68421) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [34, 91, 90, 7, 31, 38], ⟨areaIndex (1, 4, 5), false, ((mkRat (93009) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [94, 27, 89, 10, 32, 33], ⟨areaIndex (0, 2, 6), false, ((mkRat (780579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [94, 27, 89, 10, 6, 91], ⟨areaIndex (3, 4, 6), true, ((mkRat (71509) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [94, 27, 89, 10, 88, 26, 92], ⟨areaIndex (3, 6, 9), true, ((mkRat (63697) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [95, 27, 19, 17, 1, 6, 7], ⟨areaIndex (0, 3, 6), true, ((mkRat (72437) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [92, 7, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (156281) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [90, 15, 27, 0, 10, 14, 37], ⟨areaIndex (0, 5, 6), true, ((mkRat (28739) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [27, 10, 101], ⟨areaIndex (0, 4, 5), true, ((mkRat (65939) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [96, 24, 101, 93, 6, 40, 97], ⟨areaIndex (3, 4, 5), true, ((mkRat (107071) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [96, 24, 101, 93, 100, 57, 98], ⟨areaIndex (3, 5, 9), true, ((mkRat (126579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [34, 103, 102, 7, 3, 4], ⟨areaIndex (0, 2, 5), true, ((mkRat (48017) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [34, 103, 102, 7, 34], ⟨areaIndex (0, 4, 5), false, ((mkRat (684209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [106, 27, 101, 10, 32, 33], ⟨areaIndex (0, 2, 6), false, ((mkRat (390289) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [106, 27, 101, 10, 100, 26, 104], ⟨areaIndex (3, 6, 9), true, ((mkRat (127407) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [104, 7, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (312579) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [102, 15, 27, 0, 10, 14, 37], ⟨areaIndex (0, 5, 6), true, ((mkRat (8981) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [107, 24, 110, 105, 109, 57, 108], ⟨areaIndex (3, 5, 9), true, ((mkRat (126583) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [106, 27, 110, 10, 109, 26, 111], ⟨areaIndex (3, 6, 9), true, ((mkRat (12741) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [111, 7, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (312583) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [107, 24, 110, 105, 113, 57, 112], ⟨areaIndex (3, 5, 9), true, ((mkRat (15823) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [114, 7, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (39073) 125000))⟩⟩]⟩,
   ⟨[⟨.endpoint 99 (0, 3, 6) true, [((mkRat (-72437) 200000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 115 (0, 3, 9) true, [((mkRat (-39073) 125000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 27 (4, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [3, 7]), (1, [4]), (-1, [4, 7]), (1, [5, 6]), (-1, [6])]⟩,
    ⟨.endpoint 10 (0, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 7]), (1, [6])]⟩],
    [⟨0, 7, true, ((mkRat (187033) 500000))⟩,
    ⟨1, 13, true, ((mkRat (346531) 1000000))⟩,
    ⟨2, 6, false, ((mkRat (128783) 200000))⟩,
    ⟨3, 6, true, ((mkRat (31947) 250000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (96423) 250000)), ((mkRat (31947) 250000), (mkRat (128783) 200000)), ((mkRat (187033) 500000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (36503) 100000), (mkRat (441077) 500000)), ((mkRat (346531) 1000000), (mkRat (881877) 1000000))]⟩⟩

def bittt_node_rpmmpmmppmmmpStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (565707) 1000000)), ((mkRat (127763) 1000000), (mkRat (166231) 250000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (36503) 100000), (mkRat (441077) 500000)), ((mkRat (342089) 1000000), (mkRat (881877) 1000000))]

def bittt_node_rpmmpmmppmmmpStage0Facts0 : List SFact := (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))

def bittt_node_rpmmpmmppmmmpStage0SignData1 : List SignStep := (bittt_node_rpmmpmmppmmmpStage0.signs.drop 0).take 8
def bittt_node_rpmmpmmppmmmpStage0Facts1 : List SFact := bittt_node_rpmmpmmppmmmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpStage0Facts0
theorem bittt_node_rpmmpmmppmmmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpStage0Input bittt_node_rpmmpmmppmmmpStage0Facts0 bittt_node_rpmmpmmppmmmpStage0SignData1 = some bittt_node_rpmmpmmppmmmpStage0Facts1 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpStage0SignData2 : List SignStep := (bittt_node_rpmmpmmppmmmpStage0.signs.drop 8).take 8
def bittt_node_rpmmpmmppmmmpStage0Facts2 : List SFact := bittt_node_rpmmpmmppmmmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpStage0Facts1
theorem bittt_node_rpmmpmmppmmmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpStage0Input bittt_node_rpmmpmmppmmmpStage0Facts1 bittt_node_rpmmpmmppmmmpStage0SignData2 = some bittt_node_rpmmpmmppmmmpStage0Facts2 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpStage0SignData3 : List SignStep := (bittt_node_rpmmpmmppmmmpStage0.signs.drop 16).take 8
def bittt_node_rpmmpmmppmmmpStage0Facts3 : List SFact := bittt_node_rpmmpmmppmmmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpStage0Facts2
theorem bittt_node_rpmmpmmppmmmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpStage0Input bittt_node_rpmmpmmppmmmpStage0Facts2 bittt_node_rpmmpmmppmmmpStage0SignData3 = some bittt_node_rpmmpmmppmmmpStage0Facts3 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpStage0SignData4 : List SignStep := (bittt_node_rpmmpmmppmmmpStage0.signs.drop 24).take 8
def bittt_node_rpmmpmmppmmmpStage0Facts4 : List SFact := bittt_node_rpmmpmmppmmmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpStage0Facts3
theorem bittt_node_rpmmpmmppmmmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpStage0Input bittt_node_rpmmpmmppmmmpStage0Facts3 bittt_node_rpmmpmmppmmmpStage0SignData4 = some bittt_node_rpmmpmmppmmmpStage0Facts4 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpStage0SignData5 : List SignStep := (bittt_node_rpmmpmmppmmmpStage0.signs.drop 32).take 3
def bittt_node_rpmmpmmppmmmpStage0Facts5 : List SFact := bittt_node_rpmmpmmppmmmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpStage0Facts4
theorem bittt_node_rpmmpmmppmmmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpStage0Input bittt_node_rpmmpmmppmmmpStage0Facts4 bittt_node_rpmmpmmppmmmpStage0SignData5 = some bittt_node_rpmmpmmppmmmpStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpStage0Input bittt_node_rpmmpmmppmmmpStage0Facts0 bittt_node_rpmmpmmppmmmpStage0.signs = some bittt_node_rpmmpmmppmmmpStage0Facts5 := by
  let chunks := bittt_node_rpmmpmmppmmmpStage0SignData1 ++ (bittt_node_rpmmpmmppmmmpStage0SignData2 ++ (bittt_node_rpmmpmmppmmmpStage0SignData3 ++ (bittt_node_rpmmpmmppmmmpStage0SignData4 ++ (bittt_node_rpmmpmmppmmmpStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmmpmmppmmmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmppmmmpStage0Input bittt_node_rpmmpmmppmmmpStage0Facts0 steps = some bittt_node_rpmmpmmppmmmpStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmmpmmppmmmpStage0Signs1_checked (replaySigns_compose bittt_node_rpmmpmmppmmmpStage0Signs2_checked (replaySigns_compose bittt_node_rpmmpmmppmmmpStage0Signs3_checked (replaySigns_compose bittt_node_rpmmpmmppmmmpStage0Signs4_checked (bittt_node_rpmmpmmppmmmpStage0Signs5_checked)))))

theorem bittt_node_rpmmpmmppmmmpStage0Seeds0_checked :
    (listSlice bittt_node_rpmmpmmppmmmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpStage0Input bittt_node_rpmmpmmppmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpStage0Seeds1_checked :
    (listSlice bittt_node_rpmmpmmppmmmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpStage0Input bittt_node_rpmmpmmppmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpStage0Seeds2_checked :
    (listSlice bittt_node_rpmmpmmppmmmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpStage0Input bittt_node_rpmmpmmppmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpStage0Seeds3_checked :
    (listSlice bittt_node_rpmmpmmppmmmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpStage0Input bittt_node_rpmmpmmppmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpStage0Seeds4_checked :
    (listSlice bittt_node_rpmmpmmppmmmpStage0.area.seeds (32,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpStage0Input bittt_node_rpmmpmmppmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpStage0Seeds_checked : bittt_node_rpmmpmmppmmmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpStage0Input bittt_node_rpmmpmmppmmmpStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmpStage0Seeds0_checked, bittt_node_rpmmpmmppmmmpStage0Seeds1_checked, bittt_node_rpmmpmmppmmmpStage0Seeds2_checked, bittt_node_rpmmpmmppmmmpStage0Seeds3_checked, bittt_node_rpmmpmmppmmmpStage0Seeds4_checked]

def bittt_node_rpmmpmmppmmmpStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (120409) 250000))⟩,
    ⟨15, true, ((mkRat (118428671) 500000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (279) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨245, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨45, false, ((mkRat (38532959) 50000000))⟩,
    ⟨124, false, ((mkRat (66356153) 113375000))⟩,
    ⟨457, false, ((mkRat (9557524661) 12500000000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨345, true, ((mkRat (56513) 500000))⟩,
    ⟨246, true, ((mkRat (94971) 1000000))⟩,
    ⟨346, true, ((mkRat (28693) 250000))⟩,
    ⟨245, true, ((mkRat (129833) 1000000))⟩,
    ⟨56, true, ((mkRat (135641) 1000000))⟩,
    ⟨135, true, ((mkRat (133673) 1000000))⟩,
    ⟨26, false, ((mkRat (812029) 1000000))⟩,
    ⟨45, true, ((mkRat (321641) 1000000))⟩,
    ⟨459, true, ((mkRat (117863) 1000000))⟩,
    ⟨359, true, ((mkRat (29287) 250000))⟩,
    ⟨345, true, ((mkRat (49861) 250000))⟩,
    ⟨25, true, ((mkRat (47639) 500000))⟩,
    ⟨45, false, ((mkRat (698907) 1000000))⟩,
    ⟨246, true, ((mkRat (109623) 1000000))⟩,
    ⟨346, true, ((mkRat (27611) 200000))⟩,
    ⟨369, true, ((mkRat (120963) 1000000))⟩,
    ⟨239, true, ((mkRat (12123) 125000))⟩,
    ⟨26, false, ((mkRat (797377) 1000000))⟩,
    ⟨39, true, ((mkRat (75787) 250000))⟩,
    ⟨124, true, ((mkRat (295623) 1000000))⟩,
    ⟨245, true, ((mkRat (131379) 1000000))⟩,
    ⟨56, true, ((mkRat (8901) 62500))⟩,
    ⟨45, true, ((mkRat (10263) 31250))⟩,
    ⟨345, true, ((mkRat (210307) 1000000))⟩,
    ⟨359, true, ((mkRat (61947) 500000))⟩,
    ⟨25, true, ((mkRat (47957) 500000))⟩,
    ⟨45, false, ((mkRat (172011) 250000))⟩,
    ⟨246, true, ((mkRat (55781) 500000))⟩,
    ⟨346, true, ((mkRat (70851) 500000))⟩,
    ⟨369, true, ((mkRat (6279) 50000))⟩,
    ⟨26, false, ((mkRat (397719) 500000))⟩,
    ⟨39, true, ((mkRat (154947) 500000))⟩,
    ⟨124, true, ((mkRat (148781) 500000))⟩,
    ⟨245, true, ((mkRat (131559) 1000000))⟩,
    ⟨56, true, ((mkRat (143493) 1000000))⟩,
    ⟨45, true, ((mkRat (329493) 1000000))⟩,
    ⟨345, true, ((mkRat (210963) 1000000))⟩,
    ⟨359, true, ((mkRat (31331) 250000))⟩,
    ⟨25, true, ((mkRat (19203) 200000))⟩,
    ⟨45, false, ((mkRat (171847) 250000))⟩,
    ⟨246, true, ((mkRat (111693) 1000000))⟩,
    ⟨346, true, ((mkRat (70963) 500000))⟩,
    ⟨369, true, ((mkRat (126717) 1000000))⟩,
    ⟨26, false, ((mkRat (795307) 1000000))⟩,
    ⟨39, true, ((mkRat (77831) 250000))⟩,
    ⟨124, true, ((mkRat (297693) 1000000))⟩,
    ⟨245, true, ((mkRat (131571) 1000000))⟩,
    ⟨56, true, ((mkRat (8979) 62500))⟩,
    ⟨45, true, ((mkRat (5151) 15625))⟩,
    ⟨345, true, ((mkRat (105503) 500000))⟩,
    ⟨359, true, ((mkRat (125637) 1000000))⟩,
    ⟨25, true, ((mkRat (96031) 1000000))⟩,
    ⟨45, false, ((mkRat (137469) 200000))⟩,
    ⟨246, true, ((mkRat (55851) 500000))⟩,
    ⟨346, true, ((mkRat (141941) 1000000))⟩,
    ⟨369, true, ((mkRat (25391) 200000))⟩,
    ⟨26, false, ((mkRat (397649) 500000))⟩,
    ⟨39, true, ((mkRat (311637) 1000000))⟩,
    ⟨124, true, ((mkRat (148851) 500000))⟩,
    ⟨245, true, ((mkRat (32893) 250000))⟩,
    ⟨56, true, ((mkRat (143691) 1000000))⟩,
    ⟨45, true, ((mkRat (329691) 1000000))⟩,
    ⟨345, true, ((mkRat (211009) 1000000))⟩,
    ⟨359, true, ((mkRat (125703) 1000000))⟩,
    ⟨25, true, ((mkRat (96033) 1000000))⟩,
    ⟨45, false, ((mkRat (343671) 500000))⟩,
    ⟨246, true, ((mkRat (111703) 1000000))⟩,
    ⟨369, true, ((mkRat (127007) 1000000))⟩,
    ⟨26, false, ((mkRat (795297) 1000000))⟩,
    ⟨39, true, ((mkRat (311703) 1000000))⟩,
    ⟨56, true, ((mkRat (28739) 200000))⟩,
    ⟨45, true, ((mkRat (65939) 200000))⟩,
    ⟨359, true, ((mkRat (62859) 500000))⟩,
    ⟨25, true, ((mkRat (48017) 500000))⟩,
    ⟨369, true, ((mkRat (63509) 500000))⟩,
    ⟨39, true, ((mkRat (155859) 500000))⟩,
    ⟨56, true, ((mkRat (8981) 62500))⟩,
    ⟨359, true, ((mkRat (125721) 1000000))⟩,
    ⟨39, true, ((mkRat (311721) 1000000))⟩]
theorem bittt_node_rpmmpmmppmmmpStage0Records_eq : bittt_node_rpmmpmmppmmmpStage0Records = bittt_node_rpmmpmmppmmmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmmppmmmpStage0Area0_checked :
    bittt_node_rpmmpmmppmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpStage0Input bittt_node_rpmmpmmppmmmpStage0Facts5 bittt_node_rpmmpmmppmmmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpStage0Area1_checked :
    bittt_node_rpmmpmmppmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpStage0Input bittt_node_rpmmpmmppmmmpStage0Facts5 bittt_node_rpmmpmmppmmmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpStage0Area2_checked :
    bittt_node_rpmmpmmppmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpStage0Input bittt_node_rpmmpmmppmmmpStage0Facts5 bittt_node_rpmmpmmppmmmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpStage0Area3_checked :
    bittt_node_rpmmpmmppmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpStage0Input bittt_node_rpmmpmmppmmmpStage0Facts5 bittt_node_rpmmpmmppmmmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpStage0Area4_checked :
    bittt_node_rpmmpmmppmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpStage0Input bittt_node_rpmmpmmppmmmpStage0Facts5 bittt_node_rpmmpmmppmmmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpStage0Area5_checked :
    bittt_node_rpmmpmmppmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpStage0Input bittt_node_rpmmpmmppmmmpStage0Facts5 bittt_node_rpmmpmmppmmmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpStage0Area6_checked :
    bittt_node_rpmmpmmppmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpStage0Input bittt_node_rpmmpmmppmmmpStage0Facts5 bittt_node_rpmmpmmppmmmpStage0Records (72,8) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpStage0Area_checked :
    bittt_node_rpmmpmmppmmmpStage0.area.check .bittt bittt_node_rpmmpmmppmmmpStage0Input bittt_node_rpmmpmmppmmmpStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmmppmmmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 8)] bittt_node_rpmmpmmppmmmpStage0Records_eq (by decide +kernel) bittt_node_rpmmpmmppmmmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmpStage0Area0_checked, bittt_node_rpmmpmmppmmmpStage0Area1_checked, bittt_node_rpmmpmmppmmmpStage0Area2_checked, bittt_node_rpmmpmmppmmmpStage0Area3_checked, bittt_node_rpmmpmmppmmmpStage0Area4_checked, bittt_node_rpmmpmmppmmmpStage0Area5_checked, bittt_node_rpmmpmmppmmmpStage0Area6_checked]

theorem bittt_node_rpmmpmmppmmmpStage0Factors0_checked :
    (listSlice bittt_node_rpmmpmmppmmmpStage0.coordinate.factors (0,4)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmpStage0Input bittt_node_rpmmpmmppmmmpStage0Facts5 bittt_node_rpmmpmmppmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpStage0Factors_checked : bittt_node_rpmmpmmppmmmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmpStage0Input bittt_node_rpmmpmmppmmmpStage0Facts5 bittt_node_rpmmpmmppmmmpStage0Records) = true := by
  apply list_all_of_slices [(0, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmpStage0Factors0_checked]

def bittt_node_rpmmpmmppmmmpStage0CutData1 : List Cut := (bittt_node_rpmmpmmppmmmpStage0.coordinate.updates.drop 0).take 4
def bittt_node_rpmmpmmppmmmpStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (96423) 250000)), ((mkRat (127763) 1000000), (mkRat (644217) 1000000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (36503) 100000), (mkRat (441077) 500000)), ((mkRat (86417) 250000), (mkRat (881877) 1000000))]
theorem bittt_node_rpmmpmmppmmmpStage0Cut1_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpStage0Input bittt_node_rpmmpmmppmmmpStage0CutData1 = some bittt_node_rpmmpmmppmmmpStage0CutBox1 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmmppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpStage0Input bittt_node_rpmmpmmppmmmpStage0.coordinate.updates = some bittt_node_rpmmpmmppmmmpStage0.coordinate.final := by
  exact bittt_node_rpmmpmmppmmmpStage0Cut1_checked

theorem bittt_node_rpmmpmmppmmmpStage0Coordinate_checked :
    bittt_node_rpmmpmmppmmmpStage0.coordinate.check .bittt bittt_node_rpmmpmmppmmmpStage0Input bittt_node_rpmmpmmppmmmpStage0Facts5 bittt_node_rpmmpmmppmmmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmmppmmmpStage0Factors_checked bittt_node_rpmmpmmppmmmpStage0Cuts_checked

theorem bittt_node_rpmmpmmppmmmpStage0_checked : bittt_node_rpmmpmmppmmmpStage0.check .bittt bittt_node_rpmmpmmppmmmpStage0Input (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmmppmmmpStage0Signs_checked bittt_node_rpmmpmmppmmmpStage0Area_checked (bittt_node_rpmmpmmppmmmpStage0Records_eq ▸ bittt_node_rpmmpmmppmmmpStage0Coordinate_checked)

def bittt_node_rpmmpmmppmmmpStage1Input : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (96423) 250000)), ((mkRat (127763) 1000000), (mkRat (644217) 1000000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (36503) 100000), (mkRat (441077) 500000)), ((mkRat (86417) 250000), (mkRat (881877) 1000000))]

def bittt_node_rpmmpmmppmmmpStage1Facts0 : List SFact := (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))

def bittt_node_rpmmpmmppmmmpStage1SignData1 : List SignStep := (bittt_node_rpmmpmmppmmmpStage1.signs.drop 0).take 8
def bittt_node_rpmmpmmppmmmpStage1Facts1 : List SFact := bittt_node_rpmmpmmppmmmpStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpStage1Facts0
theorem bittt_node_rpmmpmmppmmmpStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpStage1Input bittt_node_rpmmpmmppmmmpStage1Facts0 bittt_node_rpmmpmmppmmmpStage1SignData1 = some bittt_node_rpmmpmmppmmmpStage1Facts1 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpStage1SignData2 : List SignStep := (bittt_node_rpmmpmmppmmmpStage1.signs.drop 8).take 8
def bittt_node_rpmmpmmppmmmpStage1Facts2 : List SFact := bittt_node_rpmmpmmppmmmpStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpStage1Facts1
theorem bittt_node_rpmmpmmppmmmpStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpStage1Input bittt_node_rpmmpmmppmmmpStage1Facts1 bittt_node_rpmmpmmppmmmpStage1SignData2 = some bittt_node_rpmmpmmppmmmpStage1Facts2 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpStage1SignData3 : List SignStep := (bittt_node_rpmmpmmppmmmpStage1.signs.drop 16).take 8
def bittt_node_rpmmpmmppmmmpStage1Facts3 : List SFact := bittt_node_rpmmpmmppmmmpStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpStage1Facts2
theorem bittt_node_rpmmpmmppmmmpStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpStage1Input bittt_node_rpmmpmmppmmmpStage1Facts2 bittt_node_rpmmpmmppmmmpStage1SignData3 = some bittt_node_rpmmpmmppmmmpStage1Facts3 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpStage1SignData4 : List SignStep := (bittt_node_rpmmpmmppmmmpStage1.signs.drop 24).take 8
def bittt_node_rpmmpmmppmmmpStage1Facts4 : List SFact := bittt_node_rpmmpmmppmmmpStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpStage1Facts3
theorem bittt_node_rpmmpmmppmmmpStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpStage1Input bittt_node_rpmmpmmppmmmpStage1Facts3 bittt_node_rpmmpmmppmmmpStage1SignData4 = some bittt_node_rpmmpmmppmmmpStage1Facts4 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpStage1SignData5 : List SignStep := (bittt_node_rpmmpmmppmmmpStage1.signs.drop 32).take 3
def bittt_node_rpmmpmmppmmmpStage1Facts5 : List SFact := bittt_node_rpmmpmmppmmmpStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpStage1Facts4
theorem bittt_node_rpmmpmmppmmmpStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpStage1Input bittt_node_rpmmpmmppmmmpStage1Facts4 bittt_node_rpmmpmmppmmmpStage1SignData5 = some bittt_node_rpmmpmmppmmmpStage1Facts5 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpStage1Input bittt_node_rpmmpmmppmmmpStage1Facts0 bittt_node_rpmmpmmppmmmpStage1.signs = some bittt_node_rpmmpmmppmmmpStage1Facts5 := by
  let chunks := bittt_node_rpmmpmmppmmmpStage1SignData1 ++ (bittt_node_rpmmpmmppmmmpStage1SignData2 ++ (bittt_node_rpmmpmmppmmmpStage1SignData3 ++ (bittt_node_rpmmpmmppmmmpStage1SignData4 ++ (bittt_node_rpmmpmmppmmmpStage1SignData5))))
  have hSteps : chunks = bittt_node_rpmmpmmppmmmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmppmmmpStage1Input bittt_node_rpmmpmmppmmmpStage1Facts0 steps = some bittt_node_rpmmpmmppmmmpStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rpmmpmmppmmmpStage1Signs1_checked (replaySigns_compose bittt_node_rpmmpmmppmmmpStage1Signs2_checked (replaySigns_compose bittt_node_rpmmpmmppmmmpStage1Signs3_checked (replaySigns_compose bittt_node_rpmmpmmppmmmpStage1Signs4_checked (bittt_node_rpmmpmmppmmmpStage1Signs5_checked)))))

theorem bittt_node_rpmmpmmppmmmpStage1Seeds0_checked :
    (listSlice bittt_node_rpmmpmmppmmmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpStage1Input bittt_node_rpmmpmmppmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpStage1Seeds1_checked :
    (listSlice bittt_node_rpmmpmmppmmmpStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpStage1Input bittt_node_rpmmpmmppmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpStage1Seeds2_checked :
    (listSlice bittt_node_rpmmpmmppmmmpStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpStage1Input bittt_node_rpmmpmmppmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpStage1Seeds3_checked :
    (listSlice bittt_node_rpmmpmmppmmmpStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpStage1Input bittt_node_rpmmpmmppmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpStage1Seeds4_checked :
    (listSlice bittt_node_rpmmpmmppmmmpStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpStage1Input bittt_node_rpmmpmmppmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpStage1Seeds_checked : bittt_node_rpmmpmmppmmmpStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpStage1Input bittt_node_rpmmpmmppmmmpStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmpStage1Seeds0_checked, bittt_node_rpmmpmmppmmmpStage1Seeds1_checked, bittt_node_rpmmpmmppmmmpStage1Seeds2_checked, bittt_node_rpmmpmmppmmmpStage1Seeds3_checked, bittt_node_rpmmpmmppmmmpStage1Seeds4_checked]

def bittt_node_rpmmpmmppmmmpStage1Records : Array Endpoint := #[⟨12, true, ((mkRat (120409) 250000))⟩,
    ⟨13, true, ((mkRat (347) 500))⟩,
    ⟨15, true, ((mkRat (118428671) 500000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (279) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨245, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨25, false, ((mkRat (96423) 250000))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (101769149) 125000000))⟩,
    ⟨45, false, ((mkRat (38532959) 50000000))⟩,
    ⟨124, false, ((mkRat (66356153) 113375000))⟩,
    ⟨134, false, ((mkRat (124226149) 226750000))⟩,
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
    ⟨145, false, ((mkRat (93009) 200000))⟩,
    ⟨26, false, ((mkRat (780579) 1000000))⟩,
    ⟨346, true, ((mkRat (71509) 500000))⟩,
    ⟨369, true, ((mkRat (63697) 500000))⟩,
    ⟨36, true, ((mkRat (72437) 200000))⟩,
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
    ⟨39, true, ((mkRat (39073) 125000))⟩]
theorem bittt_node_rpmmpmmppmmmpStage1Records_eq : bittt_node_rpmmpmmppmmmpStage1Records = bittt_node_rpmmpmmppmmmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmmppmmmpStage1Area0_checked :
    bittt_node_rpmmpmmppmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpStage1Input bittt_node_rpmmpmmppmmmpStage1Facts5 bittt_node_rpmmpmmppmmmpStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpStage1Area1_checked :
    bittt_node_rpmmpmmppmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpStage1Input bittt_node_rpmmpmmppmmmpStage1Facts5 bittt_node_rpmmpmmppmmmpStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpStage1Area2_checked :
    bittt_node_rpmmpmmppmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpStage1Input bittt_node_rpmmpmmppmmmpStage1Facts5 bittt_node_rpmmpmmppmmmpStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpStage1Area3_checked :
    bittt_node_rpmmpmmppmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpStage1Input bittt_node_rpmmpmmppmmmpStage1Facts5 bittt_node_rpmmpmmppmmmpStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpStage1Area4_checked :
    bittt_node_rpmmpmmppmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpStage1Input bittt_node_rpmmpmmppmmmpStage1Facts5 bittt_node_rpmmpmmppmmmpStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpStage1Area5_checked :
    bittt_node_rpmmpmmppmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpStage1Input bittt_node_rpmmpmmppmmmpStage1Facts5 bittt_node_rpmmpmmppmmmpStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpStage1Area6_checked :
    bittt_node_rpmmpmmppmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpStage1Input bittt_node_rpmmpmmppmmmpStage1Facts5 bittt_node_rpmmpmmppmmmpStage1Records (72,4) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpStage1Area_checked :
    bittt_node_rpmmpmmppmmmpStage1.area.check .bittt bittt_node_rpmmpmmppmmmpStage1Input bittt_node_rpmmpmmppmmmpStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmmppmmmpStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 4)] bittt_node_rpmmpmmppmmmpStage1Records_eq (by decide +kernel) bittt_node_rpmmpmmppmmmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmpStage1Area0_checked, bittt_node_rpmmpmmppmmmpStage1Area1_checked, bittt_node_rpmmpmmppmmmpStage1Area2_checked, bittt_node_rpmmpmmppmmmpStage1Area3_checked, bittt_node_rpmmpmmppmmmpStage1Area4_checked, bittt_node_rpmmpmmppmmmpStage1Area5_checked, bittt_node_rpmmpmmppmmmpStage1Area6_checked]

theorem bittt_node_rpmmpmmppmmmpStage1Factors0_checked :
    (listSlice bittt_node_rpmmpmmppmmmpStage1.coordinate.factors (0,4)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmpStage1Input bittt_node_rpmmpmmppmmmpStage1Facts5 bittt_node_rpmmpmmppmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpStage1Factors_checked : bittt_node_rpmmpmmppmmmpStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmpStage1Input bittt_node_rpmmpmmppmmmpStage1Facts5 bittt_node_rpmmpmmppmmmpStage1Records) = true := by
  apply list_all_of_slices [(0, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmpStage1Factors0_checked]

def bittt_node_rpmmpmmppmmmpStage1CutData1 : List Cut := (bittt_node_rpmmpmmppmmmpStage1.coordinate.updates.drop 0).take 4
def bittt_node_rpmmpmmppmmmpStage1CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (96423) 250000)), ((mkRat (31947) 250000), (mkRat (128783) 200000)), ((mkRat (187033) 500000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (36503) 100000), (mkRat (441077) 500000)), ((mkRat (346531) 1000000), (mkRat (881877) 1000000))]
theorem bittt_node_rpmmpmmppmmmpStage1Cut1_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpStage1Input bittt_node_rpmmpmmppmmmpStage1CutData1 = some bittt_node_rpmmpmmppmmmpStage1CutBox1 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmmppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpStage1Input bittt_node_rpmmpmmppmmmpStage1.coordinate.updates = some bittt_node_rpmmpmmppmmmpStage1.coordinate.final := by
  exact bittt_node_rpmmpmmppmmmpStage1Cut1_checked

theorem bittt_node_rpmmpmmppmmmpStage1Coordinate_checked :
    bittt_node_rpmmpmmppmmmpStage1.coordinate.check .bittt bittt_node_rpmmpmmppmmmpStage1Input bittt_node_rpmmpmmppmmmpStage1Facts5 bittt_node_rpmmpmmppmmmpStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmmppmmmpStage1Factors_checked bittt_node_rpmmpmmppmmmpStage1Cuts_checked

theorem bittt_node_rpmmpmmppmmmpStage1_checked : bittt_node_rpmmpmmppmmmpStage1.check .bittt bittt_node_rpmmpmmppmmmpStage1Input (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmmppmmmpStage1Signs_checked bittt_node_rpmmpmmppmmmpStage1Area_checked (bittt_node_rpmmpmmppmmmpStage1Records_eq ▸ bittt_node_rpmmpmmppmmmpStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
