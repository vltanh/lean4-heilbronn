module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmmpmppm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmmpmppmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (1835739) 1133750000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 1, 5), [], 7, ((1, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 4, ((2, 4, 6), true)⟩ 8 4 true,
    .support ⟨(0, 4, 5), [], 7, ((4, 5, 7), true)⟩ 3 7 true,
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
    .support ⟨(4, 6, 7), [], 0, ((0, 6, 7), false)⟩ 0 2 true,
    .support ⟨(4, 6, 7), [], 2, ((2, 6, 7), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 0, ((0, 6, 8), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 2, ((2, 6, 8), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨0, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨2, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨0, 1, 5, 7, 9⟩ ((0, 7, 9), false),
    .plucker ⟨0, 1, 5, 8, 9⟩ ((0, 8, 9), false),
    .plucker ⟨5, 0, 1, 6, 9⟩ ((5, 6, 9), false),
    .plucker ⟨5, 0, 1, 7, 9⟩ ((5, 7, 9), false),
    .plucker ⟨5, 0, 1, 8, 9⟩ ((5, 8, 9), false),
    .plucker ⟨5, 0, 4, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨5, 0, 4, 6, 8⟩ ((5, 6, 8), false),
    .plucker ⟨7, 0, 1, 3, 9⟩ ((1, 7, 9), false),
    .plucker ⟨7, 0, 3, 6, 9⟩ ((6, 7, 9), false),
    .plucker ⟨8, 0, 1, 3, 9⟩ ((1, 8, 9), false),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), false)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (170789) 500000))),
    (.cost (0, 1, 4) false [6], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 7) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 7) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (5631180741) 22675000000))),
    (.cost (0, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [5], ((mkRat (279) 1000))),
    (.cost (1, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .unit, (1)),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 7) true .box, ((mkRat (11027) 12500))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (853009567) 1000000000))),
    (.cap (0, 7, 9) false .box, ((mkRat (589124739957) 1000000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (85989841211) 113375000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (19729) 25000))),
    (.cap (1, 3, 8) true .box, ((mkRat (219426519253) 250000000000))),
    (.cap (1, 4, 9) false .box, ((mkRat (134276060077029) 226750000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (13912235163) 25000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (394577) 500000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (3, 6, 8) false .box, ((mkRat (399543847841) 500000000000)))], #[⟨.relation (.fan (0, 1, 4) 6), [49, 28, 14], ⟨areaIndex (0, 1, 6), false, ((mkRat (108211) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [54, 39, 20], ⟨areaIndex (0, 3, 9), false, ((mkRat (9081) 20000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [67, 36, 40], ⟨areaIndex (4, 8, 9), false, ((mkRat (529763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [11, 1, 15, 0, 53], ⟨areaIndex (0, 1, 7), true, ((mkRat (280883) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [12, 1, 16, 0, 53], ⟨areaIndex (0, 1, 8), true, ((mkRat (227359) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [8, 18, 9, 15, 54], ⟨areaIndex (0, 4, 5), true, ((mkRat (122311) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [8, 20, 13, 15, 54], ⟨areaIndex (0, 4, 9), true, ((mkRat (62203) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [11, 19, 13, 18, 59], ⟨areaIndex (0, 3, 5), true, ((mkRat (31059) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [34, 8, 36, 4, 70], ⟨areaIndex (2, 3, 4), true, ((mkRat (95351) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [36, 11, 39, 8, 70], ⟨areaIndex (3, 4, 7), true, ((mkRat (1569) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [36, 12, 40, 8, 70], ⟨areaIndex (3, 4, 8), true, ((mkRat (1569) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [36, 12, 40, 8, 67], ⟨areaIndex (0, 3, 9), true, ((mkRat (99531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [79, 1, 30, 8, 57], ⟨areaIndex (1, 3, 4), true, ((mkRat (10017) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [79, 1, 30, 8, 60], ⟨areaIndex (0, 4, 8), true, ((mkRat (13637) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 2, 4⟩), [24, 14, 28, 6, 69], ⟨areaIndex (2, 4, 6), true, ((mkRat (79927) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [38, 15, 42, 11, 66], ⟨areaIndex (0, 7, 8), true, ((mkRat (61219) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [22, 76, 27, 4, 23, 8, 48], ⟨areaIndex (2, 4, 5), true, ((mkRat (34637) 250000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 4 8), [79, 3, 30, 10, 25, 14, 60], ⟨areaIndex (0, 6, 8), true, ((mkRat (53449) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 9), [77, 20, 36, 7, 34, 15, 54], ⟨areaIndex (2, 4, 9), true, ((mkRat (6189) 50000))⟩⟩,
    ⟨.relation (.six 1 4 0 3 7 9), [39, 1, 20, 81, 80, 29, 54], ⟨areaIndex (1, 4, 9), true, ((mkRat (121487) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 27, 77, 2, 8, 23, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (121621) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [78, 2, 15, 89, 11, 27, 53], ⟨areaIndex (1, 5, 7), true, ((mkRat (12761) 50000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [36, 2, 75, 89, 80, 27, 53], ⟨areaIndex (1, 5, 9), true, ((mkRat (102903) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 7 9), [39, 73, 20, 25, 80, 32, 54], ⟨areaIndex (1, 8, 9), true, ((mkRat (142241) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [78, 5, 15, 33, 11, 85, 53], ⟨areaIndex (2, 5, 7), true, ((mkRat (74863) 500000))⟩⟩,
    ⟨.relation (.six 4 8 0 3 7 9), [39, 82, 20, 79, 80, 42, 54], ⟨areaIndex (4, 8, 9), true, ((mkRat (76481) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 41, 77, 17, 8, 35, 51], ⟨areaIndex (3, 5, 6), true, ((mkRat (104323) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 3 4 8), [8, 43, 79, 18, 82, 37, 55], ⟨areaIndex (4, 5, 7), true, ((mkRat (174499) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 46, 25, 20, 73, 39, 55], ⟨areaIndex (1, 7, 9), true, ((mkRat (33953) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 46, 79, 20, 82, 39, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (19297) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [91, 2, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (288903) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [85, 5, 74], ⟨areaIndex (0, 2, 4), true, ((mkRat (353859) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [93, 5, 18], ⟨areaIndex (0, 2, 7), true, ((mkRat (167863) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [78, 8, 54], ⟨areaIndex (0, 4, 7), true, ((mkRat (20363) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 8, 70], ⟨areaIndex (0, 4, 9), true, ((mkRat (477007) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [39, 54, 80], ⟨areaIndex (0, 7, 9), false, ((mkRat (133497) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [40, 55, 80], ⟨areaIndex (0, 8, 9), false, ((mkRat (335341) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [83, 24, 28], ⟨areaIndex (1, 2, 4), true, ((mkRat (172927) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [39, 26, 97], ⟨areaIndex (1, 3, 7), true, ((mkRat (80453) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [40, 26, 92], ⟨areaIndex (1, 3, 8), true, ((mkRat (328241) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 39, 98], ⟨areaIndex (3, 4, 7), true, ((mkRat (37897) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [36, 40, 94], ⟨areaIndex (3, 4, 8), true, ((mkRat (169481) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 2, true⟩, [49, 28, 14, 3, 47, 51], ⟨areaIndex (0, 2, 6), false, ((mkRat (768899) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 3, true⟩, [49, 28, 14, 3, 48, 53], ⟨areaIndex (0, 3, 6), false, ((mkRat (766901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 8, true⟩, [49, 28, 14, 3, 50, 57], ⟨areaIndex (0, 6, 8), false, ((mkRat (16633) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 3, false⟩, [49, 28, 14, 3, 4, 21, 77], ⟨areaIndex (2, 3, 6), true, ((mkRat (115579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [49, 28, 14, 3, 100, 106], ⟨areaIndex (2, 4, 6), true, ((mkRat (20213) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [49, 28, 14, 3, 8, 81], ⟨areaIndex (3, 4, 6), true, ((mkRat (119987) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 8, false⟩, [49, 28, 14, 3, 12, 108, 110], ⟨areaIndex (3, 6, 8), true, ((mkRat (83049) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 9, false⟩, [49, 28, 14, 3, 80, 26, 36], ⟨areaIndex (3, 6, 9), true, ((mkRat (117511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 4, 7, true⟩, [49, 28, 14, 3, 102, 29], ⟨areaIndex (4, 6, 7), true, ((mkRat (96787) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 4, 9, true⟩, [49, 28, 14, 3, 103, 88], ⟨areaIndex (4, 6, 9), true, ((mkRat (17289) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 5, 7, false⟩, [49, 28, 14, 3, 18, 90, 96], ⟨areaIndex (5, 6, 7), true, ((mkRat (149323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 7, 8, false⟩, [49, 28, 14, 3, 84, 32, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (99803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [111, 35, 17, 5, 8, 77, 116], ⟨areaIndex (3, 4, 5), true, ((mkRat (3437) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [111, 35, 17, 5, 80, 34, 118], ⟨areaIndex (3, 5, 9), true, ((mkRat (108793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 4, 9, true⟩, [111, 35, 17, 5, 103, 87, 120], ⟨areaIndex (4, 5, 9), true, ((mkRat (168261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [54, 37, 18, 76, 8, 102], ⟨areaIndex (0, 4, 5), true, ((mkRat (17919) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [54, 37, 18, 76, 12, 84], ⟨areaIndex (0, 5, 8), true, ((mkRat (96547) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 4, 6, false⟩, [54, 37, 18, 76, 14, 116, 119], ⟨areaIndex (4, 5, 6), true, ((mkRat (27529) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 4, true⟩, [54, 39, 20, 80, 1, 81, 29], ⟨areaIndex (1, 4, 9), true, ((mkRat (75097) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 7, true⟩, [54, 39, 20, 80, 72, 107], ⟨areaIndex (1, 7, 9), true, ((mkRat (28063) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [54, 39, 20, 80, 73, 108, 32], ⟨areaIndex (1, 8, 9), true, ((mkRat (187579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 39, 20, 80, 82, 110, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (23771) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [54, 39, 20, 80, 86, 117, 122], ⟨areaIndex (6, 8, 9), true, ((mkRat (207143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [58, 125, 19, 126, 4, 77, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (25913) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 1, true⟩, [104, 44, 19, 18, 72, 99], ⟨areaIndex (0, 1, 5), true, ((mkRat (49617) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 3, false⟩, [104, 44, 19, 18, 11, 80], ⟨areaIndex (0, 3, 5), true, ((mkRat (9721) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [61, 39, 130, 26, 1, 53, 56], ⟨areaIndex (0, 4, 9), false, ((mkRat (838273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 5, false⟩, [66, 98, 39, 36, 89, 27, 90], ⟨areaIndex (1, 5, 9), true, ((mkRat (159427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 5, 6, true⟩, [66, 98, 39, 36, 95, 128, 121], ⟨areaIndex (5, 6, 9), true, ((mkRat (55461) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 6, false⟩, [68, 133, 40, 118, 112, 113], ⟨areaIndex (0, 6, 9), false, ((mkRat (662709) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(3, 2, 0, 1, 4), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (66) 125)), ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 2) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 1, 4) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 4) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 2, 3) true .box), ((mkRat (90232919711) 113375000000))⟩, ⟨.seed (.cost (1, 3, 4) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 2, 4) true .box), ((mkRat (90232919711) 113375000000))⟩⟩) ⟨areaIndex (2, 3, 4), areaIndex (1, 3, 4), areaIndex (1, 2, 3), (mkRat (1156) 625)⟩, [77, 60], ⟨areaIndex (1, 2, 3), true, ((mkRat (112501) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 5, 135], ⟨areaIndex (0, 1, 2), true, ((mkRat (142617) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [89, 136, 135], ⟨areaIndex (0, 1, 3), true, ((mkRat (376391) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [138, 135, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (351661) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [85, 5, 126], ⟨areaIndex (0, 2, 4), true, ((mkRat (3749) 10000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [53, 123, 136], ⟨areaIndex (0, 4, 5), false, ((mkRat (112171) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 6) 5), [95, 136, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (352859) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [140, 19, 139], ⟨areaIndex (0, 5, 6), false, ((mkRat (458787) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [127, 19, 45], ⟨areaIndex (0, 8, 9), true, ((mkRat (282547) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [115, 24, 28], ⟨areaIndex (1, 2, 4), true, ((mkRat (43463) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [40, 26, 131], ⟨areaIndex (1, 3, 8), true, ((mkRat (373579) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 5) 6), [128, 28, 31], ⟨areaIndex (1, 4, 5), true, ((mkRat (74029) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 40, 132], ⟨areaIndex (3, 4, 8), true, ((mkRat (47021) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [11, 1, 102, 143, 53], ⟨areaIndex (0, 1, 7), true, ((mkRat (39877) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [12, 1, 82, 143, 53], ⟨areaIndex (0, 1, 8), true, ((mkRat (278157) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 9⟩), [154, 19, 144, 18, 104], ⟨areaIndex (0, 1, 5), true, ((mkRat (23361) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [8, 18, 136, 102, 54], ⟨areaIndex (0, 4, 5), true, ((mkRat (77849) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [11, 14, 147, 102, 53], ⟨areaIndex (0, 6, 7), true, ((mkRat (11317) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [12, 18, 136, 84, 54], ⟨areaIndex (0, 5, 8), true, ((mkRat (101187) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [150, 14, 28, 145, 49], ⟨areaIndex (2, 4, 6), true, ((mkRat (83497) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [153, 1, 30, 8, 57], ⟨areaIndex (1, 3, 4), true, ((mkRat (44281) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [153, 1, 30, 8, 60], ⟨areaIndex (0, 4, 8), true, ((mkRat (48227) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 6, 9⟩), [129, 14, 28, 103, 49], ⟨areaIndex (4, 6, 9), true, ((mkRat (72473) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [38, 102, 42, 11, 66], ⟨areaIndex (0, 7, 8), true, ((mkRat (16563) 125000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [150, 136, 152, 4, 23, 8, 48], ⟨areaIndex (2, 4, 5), true, ((mkRat (79779) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 9), [77, 20, 36, 101, 34, 102, 54], ⟨areaIndex (2, 4, 9), true, ((mkRat (17361) 125000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [134, 158, 35, 11, 114, 18, 52], ⟨areaIndex (3, 5, 6), true, ((mkRat (106623) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 8), [153, 142, 162, 141, 12, 150, 53], ⟨areaIndex (1, 2, 8), true, ((mkRat (5922) 15625))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 152, 77, 156, 8, 23, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (127753) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [109, 156, 102, 169, 11, 152, 53], ⟨areaIndex (1, 5, 7), true, ((mkRat (58787) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [109, 5, 102, 134, 11, 165, 53], ⟨areaIndex (2, 5, 7), true, ((mkRat (45329) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [18, 36, 20, 123, 19, 109, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (121659) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [159, 36, 149, 123, 19, 153, 53], ⟨areaIndex (5, 8, 9), true, ((mkRat (30787) 250000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [154, 40, 20, 151, 144, 38, 55], ⟨areaIndex (1, 7, 9), true, ((mkRat (21631) 125000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [150, 40, 30, 34, 168, 36, 65], ⟨areaIndex (1, 3, 9), true, ((mkRat (96601) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 46, 153, 20, 162, 39, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (213261) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [24, 111, 69], ⟨areaIndex (0, 1, 2), false, ((mkRat (892321) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [31, 69, 148], ⟨areaIndex (0, 1, 5), false, ((mkRat (582209) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [138, 156, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (23077) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [165, 5, 157], ⟨areaIndex (0, 2, 4), true, ((mkRat (6379) 15625))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [171, 5, 18], ⟨areaIndex (0, 2, 7), true, ((mkRat (91829) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [109, 8, 54], ⟨areaIndex (0, 4, 7), true, ((mkRat (195489) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [153, 8, 55], ⟨areaIndex (0, 4, 8), true, ((mkRat (251481) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [167, 136, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (355159) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [18, 19, 172], ⟨areaIndex (0, 7, 9), true, ((mkRat (307659) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [160, 24, 28], ⟨areaIndex (1, 2, 4), true, ((mkRat (176497) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [40, 175, 131], ⟨areaIndex (1, 3, 8), true, ((mkRat (18859) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 39, 176], ⟨areaIndex (3, 4, 7), true, ((mkRat (399261) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [39, 124, 172], ⟨areaIndex (3, 5, 7), true, ((mkRat (80863) 250000))⟩⟩,
    ⟨.relation (.contact 0), [180], ⟨areaIndex (0, 1, 3), true, ((mkRat (6379) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 2, true⟩, [49, 28, 14, 3, 177, 51], ⟨areaIndex (0, 2, 6), false, ((mkRat (148803) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 5, true⟩, [49, 28, 14, 3, 178, 146], ⟨areaIndex (0, 5, 6), false, ((mkRat (17709) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [49, 28, 14, 3, 180, 186], ⟨areaIndex (2, 4, 6), true, ((mkRat (7037) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [49, 28, 14, 3, 8, 161], ⟨areaIndex (3, 4, 6), true, ((mkRat (122421) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 4, 7, true⟩, [49, 28, 14, 3, 182, 29], ⟨areaIndex (4, 6, 7), true, ((mkRat (111847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [51, 165, 157, 5, 80, 34, 36], ⟨areaIndex (3, 5, 9), true, ((mkRat (109923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [191, 35, 17, 5, 8, 77, 194], ⟨areaIndex (3, 4, 5), true, ((mkRat (278387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 4, 9, true⟩, [191, 35, 17, 5, 103, 166, 163], ⟨areaIndex (4, 5, 9), true, ((mkRat (181909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [53, 197, 157, 136, 53], ⟨areaIndex (0, 4, 5), false, ((mkRat (139357) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [54, 189, 18, 136, 8, 182], ⟨areaIndex (0, 4, 5), true, ((mkRat (5249) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [54, 189, 18, 136, 12, 164], ⟨areaIndex (0, 5, 8), true, ((mkRat (51541) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 4, 6, false⟩, [54, 189, 18, 136, 14, 194, 195], ⟨areaIndex (4, 5, 6), true, ((mkRat (113643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [54, 39, 185, 80, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (425391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 4, true⟩, [54, 39, 185, 80, 1, 161, 29], ⟨areaIndex (1, 4, 9), true, ((mkRat (40441) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [54, 39, 185, 80, 155, 187, 32], ⟨areaIndex (1, 8, 9), true, ((mkRat (219687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 39, 185, 80, 183, 153, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (216307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 4, false⟩, [137, 198, 19, 200, 49, 63], ⟨areaIndex (1, 4, 5), false, ((mkRat (242651) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [137, 198, 19, 200, 4, 77, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (103839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 1, true⟩, [104, 172, 19, 18, 154, 179], ⟨areaIndex (0, 1, 5), true, ((mkRat (59933) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [61, 39, 174, 175, 1, 53, 56], ⟨areaIndex (0, 4, 9), false, ((mkRat (838143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [207, 202, 31, 28, 141, 77, 208], ⟨areaIndex (2, 3, 6), true, ((mkRat (122513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [66, 176, 39, 36, 4, 180, 181], ⟨areaIndex (0, 2, 9), true, ((mkRat (169603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 5, false⟩, [66, 176, 39, 36, 169, 152, 170], ⟨areaIndex (1, 5, 9), true, ((mkRat (8561) 50000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 5, 209], ⟨areaIndex (0, 1, 2), true, ((mkRat (152933) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [213, 209, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (192043) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [165, 5, 200], ⟨areaIndex (0, 2, 4), true, ((mkRat (210263) 500000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [201, 19, 173], ⟨areaIndex (0, 8, 9), true, ((mkRat (31923) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [193, 24, 28], ⟨areaIndex (1, 2, 4), true, ((mkRat (14477) 40000))⟩⟩,
    ⟨.relation (.fan (1, 4, 5) 6), [202, 28, 31], ⟨areaIndex (1, 4, 5), true, ((mkRat (299643) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 40, 206], ⟨areaIndex (3, 4, 8), true, ((mkRat (402307) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [11, 1, 182, 190, 53], ⟨areaIndex (0, 1, 7), true, ((mkRat (178163) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [12, 1, 183, 190, 53], ⟨areaIndex (0, 1, 8), true, ((mkRat (298879) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 9⟩), [221, 19, 215, 18, 104], ⟨areaIndex (0, 1, 5), true, ((mkRat (128951) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 9⟩), [181, 19, 212, 18, 104], ⟨areaIndex (0, 2, 5), true, ((mkRat (9351) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [11, 14, 184, 182, 53], ⟨areaIndex (0, 6, 7), true, ((mkRat (8207) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [34, 8, 36, 4, 203], ⟨areaIndex (2, 3, 4), true, ((mkRat (203549) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [218, 14, 28, 216, 49], ⟨areaIndex (2, 4, 6), true, ((mkRat (7233) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [220, 1, 30, 8, 57], ⟨areaIndex (1, 3, 4), true, ((mkRat (230233) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [38, 182, 42, 11, 66], ⟨areaIndex (0, 7, 8), true, ((mkRat (140971) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [218, 136, 219, 4, 23, 8, 48], ⟨areaIndex (2, 4, 5), true, ((mkRat (81049) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 9), [226, 185, 36, 181, 34, 182, 54], ⟨areaIndex (2, 4, 9), true, ((mkRat (80591) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [208, 225, 35, 11, 211, 18, 52], ⟨areaIndex (3, 5, 6), true, ((mkRat (11023) 100000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 8), [220, 214, 183, 141, 12, 218, 53], ⟨areaIndex (1, 2, 8), true, ((mkRat (406031) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 219, 226, 223, 8, 23, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (132053) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [188, 223, 182, 234, 11, 219, 53], ⟨areaIndex (1, 5, 7), true, ((mkRat (313781) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [188, 224, 182, 208, 11, 230, 53], ⟨areaIndex (2, 5, 7), true, ((mkRat (192091) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [18, 36, 185, 197, 19, 188, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (5303) 40000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [201, 36, 217, 197, 19, 220, 53], ⟨areaIndex (5, 8, 9), true, ((mkRat (4283) 31250))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [218, 40, 30, 34, 233, 36, 65], ⟨areaIndex (1, 3, 9), true, ((mkRat (101461) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 46, 220, 185, 183, 39, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (233811) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [24, 191, 69], ⟨areaIndex (0, 1, 2), false, ((mkRat (867437) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [31, 69, 192], ⟨areaIndex (0, 1, 5), false, ((mkRat (566147) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [213, 223, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (393171) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [230, 224, 200], ⟨areaIndex (0, 2, 4), true, ((mkRat (52947) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [236, 224, 18], ⟨areaIndex (0, 2, 7), true, ((mkRat (378601) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [188, 8, 54], ⟨areaIndex (0, 4, 7), true, ((mkRat (411269) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [220, 8, 55], ⟨areaIndex (0, 4, 8), true, ((mkRat (13881) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 8, 203], ⟨areaIndex (0, 4, 9), true, ((mkRat (252833) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [232, 136, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (179383) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [18, 19, 237], ⟨areaIndex (0, 7, 9), true, ((mkRat (12743) 40000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [227, 24, 28], ⟨areaIndex (1, 2, 4), true, ((mkRat (14673) 40000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [40, 239, 205], ⟨areaIndex (1, 3, 8), true, ((mkRat (103537) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 39, 240], ⟨areaIndex (3, 4, 7), true, ((mkRat (419811) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [39, 196, 237], ⟨areaIndex (3, 5, 7), true, ((mkRat (167749) 500000))⟩⟩,
    ⟨.relation (.contact 0), [244], ⟨areaIndex (0, 1, 3), true, ((mkRat (52947) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 2, true⟩, [49, 28, 14, 3, 241, 51], ⟨areaIndex (0, 2, 6), false, ((mkRat (92283) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 5, true⟩, [49, 28, 14, 3, 242, 199], ⟨areaIndex (0, 5, 6), false, ((mkRat (86659) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [49, 28, 14, 3, 244, 251], ⟨areaIndex (2, 4, 6), true, ((mkRat (91331) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [49, 28, 14, 3, 8, 228], ⟨areaIndex (3, 4, 6), true, ((mkRat (246883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 4, 7, true⟩, [49, 28, 14, 3, 246, 29], ⟨areaIndex (4, 6, 7), true, ((mkRat (116537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 4, 9, true⟩, [49, 28, 14, 3, 248, 204], ⟨areaIndex (4, 6, 9), true, ((mkRat (154243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [51, 230, 200, 224, 80, 34, 36], ⟨areaIndex (3, 5, 9), true, ((mkRat (6887) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [256, 35, 17, 224, 8, 226, 259], ⟨areaIndex (3, 4, 5), true, ((mkRat (288967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 4, 9, true⟩, [256, 35, 17, 224, 248, 231, 261], ⟨areaIndex (4, 5, 9), true, ((mkRat (99693) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [54, 254, 18, 136, 8, 246], ⟨areaIndex (0, 4, 5), true, ((mkRat (171789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [54, 254, 18, 136, 12, 229], ⟨areaIndex (0, 5, 8), true, ((mkRat (26169) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 4, 6, false⟩, [54, 254, 18, 136, 14, 259, 260], ⟨areaIndex (4, 5, 6), true, ((mkRat (28689) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [54, 39, 250, 80, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (16579) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 4, true⟩, [54, 39, 250, 80, 1, 228, 29], ⟨areaIndex (1, 4, 9), true, ((mkRat (83433) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [54, 39, 250, 80, 222, 252, 32], ⟨areaIndex (1, 8, 9), true, ((mkRat (7501) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 39, 250, 80, 247, 220, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (14567) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 4, false⟩, [210, 264, 19, 265, 49, 63], ⟨areaIndex (1, 4, 5), false, ((mkRat (481329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [210, 264, 19, 265, 4, 226, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (52633) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 1, true⟩, [104, 237, 19, 18, 221, 243], ⟨areaIndex (0, 1, 5), true, ((mkRat (130533) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 2, false⟩, [104, 237, 19, 18, 245, 212], ⟨areaIndex (0, 2, 5), true, ((mkRat (3819) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 4, false⟩, [62, 40, 270, 239, 1, 53, 57], ⟨areaIndex (0, 4, 9), false, ((mkRat (418819) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [272, 267, 31, 28, 141, 226, 273], ⟨areaIndex (2, 3, 6), true, ((mkRat (6299) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [66, 240, 39, 36, 4, 244, 245], ⟨areaIndex (0, 2, 9), true, ((mkRat (8653) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 5, false⟩, [66, 240, 39, 36, 234, 219, 235], ⟨areaIndex (1, 5, 9), true, ((mkRat (1109) 6250))⟩⟩,
    ⟨.support (.pentagon ⟨(3, 2, 0, 1, 4), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (66) 125)), ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 2) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 1, 4) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 4) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 2, 3) true .box), ((mkRat (90232919711) 113375000000))⟩, ⟨.seed (.cost (1, 3, 4) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 2, 4) true .box), ((mkRat (90232919711) 113375000000))⟩⟩) ⟨areaIndex (2, 3, 4), areaIndex (1, 3, 4), areaIndex (1, 2, 3), (mkRat (1156) 625)⟩, [226, 60], ⟨areaIndex (1, 2, 3), true, ((mkRat (1501) 12500))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 275, 274], ⟨areaIndex (0, 1, 2), true, ((mkRat (9969) 31250))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [279, 274, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (400973) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [230, 275, 265], ⟨areaIndex (0, 2, 4), true, ((mkRat (214681) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 5), [236, 275, 18], ⟨areaIndex (0, 2, 7), true, ((mkRat (190283) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [276, 264, 19], ⟨areaIndex (0, 4, 5), false, ((mkRat (136313) 250000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [266, 19, 238], ⟨areaIndex (0, 8, 9), true, ((mkRat (83683) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [258, 24, 28], ⟨areaIndex (1, 2, 4), true, ((mkRat (184331) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 5) 6), [267, 28, 31], ⟨areaIndex (1, 4, 5), true, ((mkRat (75189) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 40, 271], ⟨areaIndex (3, 4, 8), true, ((mkRat (6548) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [11, 1, 246, 255, 53], ⟨areaIndex (0, 1, 7), true, ((mkRat (185519) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [12, 1, 247, 255, 53], ⟨areaIndex (0, 1, 8), true, ((mkRat (156967) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 9⟩), [290, 19, 282, 18, 104], ⟨areaIndex (0, 1, 5), true, ((mkRat (67227) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 9⟩), [284, 19, 278, 18, 104], ⟨areaIndex (0, 2, 5), true, ((mkRat (4821) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [11, 14, 249, 246, 53], ⟨areaIndex (0, 6, 7), true, ((mkRat (213941) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [34, 8, 36, 4, 268], ⟨areaIndex (2, 3, 4), true, ((mkRat (20891) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [287, 14, 28, 283, 49], ⟨areaIndex (2, 4, 6), true, ((mkRat (23053) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [289, 1, 30, 8, 57], ⟨areaIndex (1, 3, 4), true, ((mkRat (29487) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [38, 246, 42, 11, 66], ⟨areaIndex (0, 7, 8), true, ((mkRat (143607) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [287, 136, 288, 4, 23, 8, 48], ⟨areaIndex (2, 4, 5), true, ((mkRat (163249) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 9), [295, 250, 36, 284, 34, 246, 54], ⟨areaIndex (2, 4, 9), true, ((mkRat (42429) 250000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [273, 294, 35, 11, 277, 18, 52], ⟨areaIndex (3, 5, 6), true, ((mkRat (111973) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 8), [289, 281, 247, 280, 12, 287, 53], ⟨areaIndex (1, 2, 8), true, ((mkRat (106641) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 288, 295, 292, 8, 23, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (66999) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [253, 292, 246, 303, 11, 288, 53], ⟨areaIndex (1, 5, 7), true, ((mkRat (323073) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [253, 293, 246, 273, 11, 299, 53], ⟨areaIndex (2, 5, 7), true, ((mkRat (3106) 15625))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [18, 36, 250, 263, 19, 253, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (17621) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [266, 36, 286, 263, 19, 289, 53], ⟨areaIndex (5, 8, 9), true, ((mkRat (146703) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [287, 40, 30, 34, 302, 36, 65], ⟨areaIndex (1, 3, 9), true, ((mkRat (4187) 40000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 46, 289, 250, 247, 39, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (49289) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [24, 256, 69], ⟨areaIndex (0, 1, 2), false, ((mkRat (430843) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [31, 69, 257], ⟨areaIndex (0, 1, 5), false, ((mkRat (556717) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [279, 292, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (202447) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [299, 293, 265], ⟨areaIndex (0, 2, 4), true, ((mkRat (215729) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [305, 293, 18], ⟨areaIndex (0, 2, 7), true, ((mkRat (97051) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [253, 8, 54], ⟨areaIndex (0, 4, 7), true, ((mkRat (431819) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [289, 8, 55], ⟨areaIndex (0, 4, 8), true, ((mkRat (58877) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 8, 268], ⟨areaIndex (0, 4, 9), true, ((mkRat (258291) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [301, 136, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (360509) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [18, 19, 306], ⟨areaIndex (0, 7, 9), true, ((mkRat (40871) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [296, 24, 28], ⟨areaIndex (1, 2, 4), true, ((mkRat (46303) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [40, 308, 270], ⟨areaIndex (1, 3, 8), true, ((mkRat (437707) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 39, 309], ⟨areaIndex (3, 4, 7), true, ((mkRat (86489) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [39, 262, 306], ⟨areaIndex (3, 5, 7), true, ((mkRat (2151) 6250))⟩⟩,
    ⟨.relation (.contact 0), [313], ⟨areaIndex (0, 1, 3), true, ((mkRat (215729) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [310, 23, 293, 292, 317, 269, 300], ⟨areaIndex (4, 5, 9), true, ((mkRat (102527) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 2, true⟩, [49, 28, 14, 3, 310, 51], ⟨areaIndex (0, 2, 6), false, ((mkRat (147387) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 5, true⟩, [49, 28, 14, 3, 311, 285], ⟨areaIndex (0, 5, 6), false, ((mkRat (42541) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [49, 28, 14, 3, 313, 320], ⟨areaIndex (2, 4, 6), true, ((mkRat (37063) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [49, 28, 14, 3, 8, 297], ⟨areaIndex (3, 4, 6), true, ((mkRat (248191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 4, 7, true⟩, [49, 28, 14, 3, 315, 29], ⟨areaIndex (4, 6, 7), true, ((mkRat (60643) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [51, 299, 265, 293, 80, 34, 36], ⟨areaIndex (3, 5, 9), true, ((mkRat (55157) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [326, 35, 17, 293, 8, 295, 329], ⟨areaIndex (3, 4, 5), true, ((mkRat (146723) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [53, 332, 265, 136, 298, 38, 42], ⟨areaIndex (5, 7, 8), true, ((mkRat (107979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [54, 323, 18, 136, 8, 315], ⟨areaIndex (0, 4, 5), true, ((mkRat (87829) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [54, 323, 18, 136, 12, 298], ⟨areaIndex (0, 5, 8), true, ((mkRat (26293) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 4, 6, false⟩, [54, 323, 18, 136, 14, 329, 330], ⟨areaIndex (4, 5, 6), true, ((mkRat (115797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [54, 39, 319, 80, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (203041) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 4, true⟩, [54, 39, 319, 80, 1, 297, 29], ⟨areaIndex (1, 4, 9), true, ((mkRat (170501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [54, 39, 319, 80, 291, 321, 32], ⟨areaIndex (1, 8, 9), true, ((mkRat (63579) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 39, 319, 80, 316, 289, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (244739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 4, false⟩, [276, 325, 19, 334, 49, 63], ⟨areaIndex (1, 4, 5), false, ((mkRat (239989) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [276, 325, 19, 334, 4, 295, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (105869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 1, true⟩, [104, 306, 19, 18, 290, 312], ⟨areaIndex (0, 1, 5), true, ((mkRat (135137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 2, false⟩, [104, 306, 19, 18, 314, 278], ⟨areaIndex (0, 2, 5), true, ((mkRat (391) 4000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 4, false⟩, [62, 40, 339, 308, 1, 53, 57], ⟨areaIndex (0, 4, 9), false, ((mkRat (837033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [341, 336, 31, 28, 280, 295, 342], ⟨areaIndex (2, 3, 6), true, ((mkRat (64631) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [66, 309, 39, 36, 4, 313, 314], ⟨areaIndex (0, 2, 9), true, ((mkRat (175331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 5, false⟩, [66, 309, 39, 36, 303, 288, 304], ⟨areaIndex (1, 5, 9), true, ((mkRat (180231) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(3, 2, 0, 1, 4), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (66) 125)), ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 2) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 1, 4) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 4) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 2, 3) true .box), ((mkRat (90232919711) 113375000000))⟩, ⟨.seed (.cost (1, 3, 4) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 2, 4) true .box), ((mkRat (90232919711) 113375000000))⟩⟩) ⟨areaIndex (2, 3, 4), areaIndex (1, 3, 4), areaIndex (1, 2, 3), (mkRat (1156) 625)⟩, [295, 60], ⟨areaIndex (1, 2, 3), true, ((mkRat (123243) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 344, 343], ⟨areaIndex (0, 1, 2), true, ((mkRat (325887) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [348, 343, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (25523) 62500))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [299, 344, 334], ⟨areaIndex (0, 2, 4), true, ((mkRat (436657) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 5), [305, 344, 18], ⟨areaIndex (0, 2, 7), true, ((mkRat (194767) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [345, 325, 19], ⟨areaIndex (0, 4, 5), false, ((mkRat (538979) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [335, 19, 307], ⟨areaIndex (0, 8, 9), true, ((mkRat (2759) 8000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [328, 24, 28], ⟨areaIndex (1, 2, 4), true, ((mkRat (74263) 200000))⟩⟩,
    ⟨.relation (.fan (1, 4, 5) 6), [336, 28, 31], ⟨areaIndex (1, 4, 5), true, ((mkRat (301797) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 40, 340], ⟨areaIndex (3, 4, 8), true, ((mkRat (430739) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [39, 331, 306], ⟨areaIndex (3, 5, 7), true, ((mkRat (172141) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [11, 1, 315, 324, 53], ⟨areaIndex (0, 1, 7), true, ((mkRat (95813) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [12, 1, 316, 324, 53], ⟨areaIndex (0, 1, 8), true, ((mkRat (161719) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 9⟩), [360, 19, 351, 18, 104], ⟨areaIndex (0, 1, 5), true, ((mkRat (137869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 9⟩), [353, 19, 347, 18, 104], ⟨areaIndex (0, 2, 5), true, ((mkRat (98377) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [11, 14, 318, 315, 53], ⟨areaIndex (0, 6, 7), true, ((mkRat (222137) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [34, 8, 36, 4, 337], ⟨areaIndex (2, 3, 4), true, ((mkRat (53307) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [356, 14, 28, 352, 49], ⟨areaIndex (2, 4, 6), true, ((mkRat (186723) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [358, 1, 30, 8, 57], ⟨areaIndex (1, 3, 4), true, ((mkRat (59959) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [38, 315, 42, 11, 66], ⟨areaIndex (0, 7, 8), true, ((mkRat (73139) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [356, 136, 357, 4, 23, 8, 48], ⟨areaIndex (2, 4, 5), true, ((mkRat (163759) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 9), [365, 319, 36, 353, 34, 315, 54], ⟨areaIndex (2, 4, 9), true, ((mkRat (176871) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [342, 364, 35, 11, 346, 18, 52], ⟨areaIndex (3, 5, 6), true, ((mkRat (113449) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 8), [358, 350, 316, 349, 12, 356, 53], ⟨areaIndex (1, 2, 8), true, ((mkRat (87627) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 357, 365, 362, 8, 23, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (135403) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [322, 362, 315, 373, 11, 357, 53], ⟨areaIndex (1, 5, 7), true, ((mkRat (66079) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [322, 363, 315, 342, 11, 369, 53], ⟨areaIndex (2, 5, 7), true, ((mkRat (203669) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [18, 36, 319, 332, 19, 322, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (146077) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [335, 36, 355, 332, 19, 358, 53], ⟨areaIndex (5, 8, 9), true, ((mkRat (152359) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [356, 40, 30, 34, 372, 36, 65], ⟨areaIndex (1, 3, 9), true, ((mkRat (106351) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 3 4 8), [8, 333, 358, 18, 316, 359, 55], ⟨areaIndex (4, 5, 7), true, ((mkRat (60219) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 46, 358, 319, 316, 39, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (799) 3125))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [24, 326, 69], ⟨areaIndex (0, 1, 2), false, ((mkRat (860357) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [31, 69, 327], ⟨areaIndex (0, 1, 5), false, ((mkRat (17151) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [348, 362, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (4111) 10000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [369, 363, 334], ⟨areaIndex (0, 2, 4), true, ((mkRat (218897) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [375, 363, 18], ⟨areaIndex (0, 2, 7), true, ((mkRat (197523) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [322, 8, 54], ⟨areaIndex (0, 4, 7), true, ((mkRat (444453) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [358, 8, 55], ⟨areaIndex (0, 4, 8), true, ((mkRat (76513) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 8, 337], ⟨areaIndex (0, 4, 9), true, ((mkRat (20999) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [371, 136, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (72397) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [18, 19, 376], ⟨areaIndex (0, 7, 9), true, ((mkRat (332077) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [366, 24, 28], ⟨areaIndex (1, 2, 4), true, ((mkRat (372723) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [40, 378, 339], ⟨areaIndex (1, 3, 8), true, ((mkRat (453667) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 39, 380], ⟨areaIndex (3, 4, 7), true, ((mkRat (5521) 12500))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [39, 331, 376], ⟨areaIndex (3, 5, 7), true, ((mkRat (349391) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [384], ⟨areaIndex (0, 1, 3), true, ((mkRat (218897) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [381, 23, 363, 362, 388, 338, 370], ⟨areaIndex (4, 5, 9), true, ((mkRat (104919) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 2, true⟩, [49, 28, 14, 3, 381, 51], ⟨areaIndex (0, 2, 6), false, ((mkRat (184157) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 5, true⟩, [49, 28, 14, 3, 382, 354], ⟨areaIndex (0, 5, 6), false, ((mkRat (10493) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [49, 28, 14, 3, 384, 391], ⟨areaIndex (2, 4, 6), true, ((mkRat (187311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [49, 28, 14, 3, 8, 367], ⟨areaIndex (3, 4, 6), true, ((mkRat (124551) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 4, 7, true⟩, [49, 28, 14, 3, 386, 29], ⟨areaIndex (4, 6, 7), true, ((mkRat (62103) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 5, 7, false⟩, [49, 28, 14, 3, 18, 374, 379], ⟨areaIndex (5, 6, 7), true, ((mkRat (45509) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [51, 369, 334, 363, 80, 34, 36], ⟨areaIndex (3, 5, 9), true, ((mkRat (3449) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [397, 35, 17, 363, 8, 365, 400], ⟨areaIndex (3, 4, 5), true, ((mkRat (37113) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [53, 404, 334, 136, 368, 38, 42], ⟨areaIndex (5, 7, 8), true, ((mkRat (27239) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [54, 394, 18, 136, 8, 386], ⟨areaIndex (0, 4, 5), true, ((mkRat (178037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [54, 394, 18, 136, 12, 368], ⟨areaIndex (0, 5, 8), true, ((mkRat (4227) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 4, 6, false⟩, [54, 394, 18, 136, 14, 400, 401], ⟨areaIndex (4, 5, 6), true, ((mkRat (2329) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [54, 39, 390, 80, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (400973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 4, true⟩, [54, 39, 390, 80, 1, 367, 29], ⟨areaIndex (1, 4, 9), true, ((mkRat (172969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [54, 39, 390, 80, 361, 392, 32], ⟨areaIndex (1, 8, 9), true, ((mkRat (131967) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 39, 390, 80, 387, 358, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (252759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 4, false⟩, [345, 396, 19, 406, 49, 63], ⟨areaIndex (1, 4, 5), false, ((mkRat (119703) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [345, 396, 19, 406, 4, 365, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (53179) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 1, true⟩, [104, 376, 19, 18, 360, 383], ⟨areaIndex (0, 1, 5), true, ((mkRat (27669) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 2, false⟩, [104, 376, 19, 18, 385, 347], ⟨areaIndex (0, 2, 5), true, ((mkRat (99337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 4, false⟩, [62, 40, 411, 378, 1, 53, 57], ⟨areaIndex (0, 4, 9), false, ((mkRat (836717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [413, 408, 31, 28, 349, 365, 414], ⟨areaIndex (2, 3, 6), true, ((mkRat (131221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [66, 380, 39, 36, 4, 384, 385], ⟨areaIndex (0, 2, 9), true, ((mkRat (44261) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 5, false⟩, [66, 380, 39, 36, 373, 357, 374], ⟨areaIndex (1, 5, 9), true, ((mkRat (91179) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 5, 6, true⟩, [66, 380, 39, 36, 371, 408, 402], ⟨areaIndex (5, 6, 9), true, ((mkRat (491) 4000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 416, 415], ⟨areaIndex (0, 1, 2), true, ((mkRat (165341) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [420, 415, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (413703) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [369, 416, 406], ⟨areaIndex (0, 2, 4), true, ((mkRat (441133) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 5), [375, 416, 18], ⟨areaIndex (0, 2, 7), true, ((mkRat (198003) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [417, 396, 19], ⟨areaIndex (0, 4, 5), false, ((mkRat (533879) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [19, 17, 421], ⟨areaIndex (0, 6, 9), true, ((mkRat (247) 800))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [407, 19, 377], ⟨areaIndex (0, 8, 9), true, ((mkRat (175517) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [399, 24, 28], ⟨areaIndex (1, 2, 4), true, ((mkRat (373311) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 5) 6), [408, 28, 31], ⟨areaIndex (1, 4, 5), true, ((mkRat (6049) 20000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 40, 412], ⟨areaIndex (3, 4, 8), true, ((mkRat (438759) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [39, 403, 376], ⟨areaIndex (3, 5, 7), true, ((mkRat (69889) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [11, 1, 386, 395, 53], ⟨areaIndex (0, 1, 7), true, ((mkRat (391591) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [12, 1, 387, 395, 53], ⟨areaIndex (0, 1, 8), true, ((mkRat (330471) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 9⟩), [433, 19, 423, 18, 104], ⟨areaIndex (0, 1, 5), true, ((mkRat (561) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 9⟩), [425, 19, 419, 18, 104], ⟨areaIndex (0, 2, 5), true, ((mkRat (99803) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [11, 14, 389, 386, 53], ⟨areaIndex (0, 6, 7), true, ((mkRat (113697) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 5, 6, 7, 9⟩), [18, 427, 19, 437, 104], ⟨areaIndex (0, 5, 6), true, ((mkRat (747) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 9⟩), [34, 395, 378, 4, 409], ⟨areaIndex (1, 2, 3), true, ((mkRat (63103) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [34, 8, 36, 4, 409], ⟨areaIndex (2, 3, 4), true, ((mkRat (43189) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [429, 14, 28, 424, 49], ⟨areaIndex (2, 4, 6), true, ((mkRat (94109) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [431, 1, 30, 8, 57], ⟨areaIndex (1, 3, 4), true, ((mkRat (48509) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [38, 386, 42, 11, 66], ⟨areaIndex (0, 7, 8), true, ((mkRat (147919) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [429, 136, 430, 4, 23, 8, 48], ⟨areaIndex (2, 4, 5), true, ((mkRat (16413) 100000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 9), [440, 390, 36, 425, 34, 386, 54], ⟨areaIndex (2, 4, 9), true, ((mkRat (181433) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [414, 437, 35, 11, 418, 18, 52], ⟨areaIndex (3, 5, 6), true, ((mkRat (114413) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 8), [431, 422, 387, 439, 12, 429, 53], ⟨areaIndex (1, 2, 8), true, ((mkRat (6979) 15625))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 430, 440, 435, 8, 23, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (136353) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [393, 435, 386, 448, 11, 430, 53], ⟨areaIndex (1, 5, 7), true, ((mkRat (83837) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [393, 436, 386, 414, 11, 444, 53], ⟨areaIndex (2, 5, 7), true, ((mkRat (207049) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [18, 36, 390, 404, 19, 393, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (74807) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [407, 36, 428, 404, 19, 431, 53], ⟨areaIndex (5, 8, 9), true, ((mkRat (78103) 500000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [429, 40, 30, 34, 447, 36, 65], ⟨areaIndex (1, 3, 9), true, ((mkRat (107591) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 3 4 8), [8, 405, 431, 18, 387, 432, 55], ⟨areaIndex (4, 5, 7), true, ((mkRat (49663) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 46, 431, 390, 387, 39, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (261859) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [24, 397, 69], ⟨areaIndex (0, 1, 2), false, ((mkRat (17201) 20000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [31, 69, 398], ⟨areaIndex (0, 1, 5), false, ((mkRat (271571) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [420, 435, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (51951) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [444, 436, 406], ⟨areaIndex (0, 2, 4), true, ((mkRat (44197) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [450, 436, 18], ⟨areaIndex (0, 2, 7), true, ((mkRat (99963) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [393, 8, 54], ⟨areaIndex (0, 4, 7), true, ((mkRat (56711) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [431, 8, 55], ⟨areaIndex (0, 4, 8), true, ((mkRat (39259) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 8, 409], ⟨areaIndex (0, 4, 9), true, ((mkRat (132521) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [19, 438, 421], ⟨areaIndex (0, 6, 9), true, ((mkRat (2473) 8000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [18, 19, 451], ⟨areaIndex (0, 7, 9), true, ((mkRat (167807) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [441, 24, 28], ⟨areaIndex (1, 2, 4), true, ((mkRat (187109) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [40, 453, 411], ⟨areaIndex (1, 3, 8), true, ((mkRat (18581) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 39, 455], ⟨areaIndex (3, 4, 7), true, ((mkRat (447859) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [39, 403, 451], ⟨areaIndex (3, 5, 7), true, ((mkRat (176491) 500000))⟩⟩,
    ⟨.relation (.contact 0), [459], ⟨areaIndex (0, 1, 3), true, ((mkRat (44197) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [456, 23, 436, 435, 463, 410, 445], ⟨areaIndex (4, 5, 9), true, ((mkRat (42593) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 2, true⟩, [49, 28, 14, 3, 456, 51], ⟨areaIndex (0, 2, 6), false, ((mkRat (736557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 5, true⟩, [49, 28, 14, 3, 457, 426], ⟨areaIndex (0, 5, 6), false, ((mkRat (415481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [49, 28, 14, 3, 459, 466], ⟨areaIndex (2, 4, 6), true, ((mkRat (188621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [49, 28, 14, 3, 8, 442], ⟨areaIndex (3, 4, 6), true, ((mkRat (3902) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 4, 7, true⟩, [49, 28, 14, 3, 461, 29], ⟨areaIndex (4, 6, 7), true, ((mkRat (6317) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 5, 7, false⟩, [49, 28, 14, 3, 18, 449, 454], ⟨areaIndex (5, 6, 7), true, ((mkRat (1849) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [51, 444, 406, 436, 80, 34, 36], ⟨areaIndex (3, 5, 9), true, ((mkRat (110407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [472, 35, 438, 436, 8, 440, 475], ⟨areaIndex (3, 4, 5), true, ((mkRat (4673) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [53, 479, 406, 136, 443, 38, 42], ⟨areaIndex (5, 7, 8), true, ((mkRat (1712) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [54, 469, 18, 136, 8, 461], ⟨areaIndex (0, 4, 5), true, ((mkRat (2809) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [54, 469, 18, 136, 12, 443], ⟨areaIndex (0, 5, 8), true, ((mkRat (1656) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 4, 6, false⟩, [54, 469, 18, 136, 14, 475, 476], ⟨areaIndex (4, 5, 6), true, ((mkRat (58461) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [54, 39, 465, 80, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (99359) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 4, true⟩, [54, 39, 465, 80, 1, 442, 29], ⟨areaIndex (1, 4, 9), true, ((mkRat (174699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [54, 39, 465, 80, 434, 467, 32], ⟨areaIndex (1, 8, 9), true, ((mkRat (270681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 39, 465, 80, 462, 431, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (129183) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 4, false⟩, [417, 471, 19, 481, 49, 63], ⟨areaIndex (1, 4, 5), false, ((mkRat (23903) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [417, 471, 19, 481, 4, 440, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (21333) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 1, true⟩, [104, 451, 19, 18, 433, 458], ⟨areaIndex (0, 1, 5), true, ((mkRat (70291) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 2, false⟩, [104, 451, 19, 18, 460, 419], ⟨areaIndex (0, 2, 5), true, ((mkRat (12559) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 6, true⟩, [104, 451, 19, 18, 437, 464], ⟨areaIndex (0, 5, 6), true, ((mkRat (292) 3125))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 4, false⟩, [62, 40, 486, 453, 1, 53, 57], ⟨areaIndex (0, 4, 9), false, ((mkRat (209121) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [488, 483, 31, 28, 439, 440, 489], ⟨areaIndex (2, 3, 6), true, ((mkRat (132703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [66, 455, 39, 36, 4, 459, 460], ⟨areaIndex (0, 2, 9), true, ((mkRat (178211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 5, false⟩, [66, 455, 39, 36, 448, 430, 449], ⟨areaIndex (1, 5, 9), true, ((mkRat (183789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 5, 6, true⟩, [66, 455, 39, 36, 446, 483, 477], ⟨areaIndex (5, 6, 9), true, ((mkRat (123897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 7, false⟩, [67, 487, 40, 36, 54, 461, 443], ⟨areaIndex (0, 7, 9), false, ((mkRat (533223) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 491, 490], ⟨areaIndex (0, 1, 2), true, ((mkRat (167027) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [496, 490, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (417371) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [444, 491, 481], ⟨areaIndex (0, 2, 4), true, ((mkRat (222189) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 5), [450, 491, 18], ⟨areaIndex (0, 2, 7), true, ((mkRat (400521) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 6) 5), [446, 136, 492], ⟨areaIndex (0, 3, 6), true, ((mkRat (363389) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [493, 471, 19], ⟨areaIndex (0, 4, 5), false, ((mkRat (530519) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [19, 492, 497], ⟨areaIndex (0, 6, 9), true, ((mkRat (310337) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [482, 19, 452], ⟨areaIndex (0, 8, 9), true, ((mkRat (35519) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [474, 24, 28], ⟨areaIndex (1, 2, 4), true, ((mkRat (374621) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 5) 6), [483, 28, 31], ⟨areaIndex (1, 4, 5), true, ((mkRat (151461) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 40, 487], ⟨areaIndex (3, 4, 8), true, ((mkRat (222183) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [39, 478, 451], ⟨areaIndex (3, 5, 7), true, ((mkRat (353021) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [11, 1, 461, 470, 53], ⟨areaIndex (0, 1, 7), true, ((mkRat (397581) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [12, 1, 462, 470, 53], ⟨areaIndex (0, 1, 8), true, ((mkRat (41917) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 9⟩), [511, 19, 500, 18, 498], ⟨areaIndex (0, 1, 5), true, ((mkRat (17767) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 9⟩), [502, 19, 495, 18, 498], ⟨areaIndex (0, 2, 5), true, ((mkRat (100937) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [11, 14, 503, 461, 53], ⟨areaIndex (0, 6, 7), true, ((mkRat (14463) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [11, 19, 80, 18, 498], ⟨areaIndex (0, 3, 5), true, ((mkRat (155759) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 5, 6, 7, 9⟩), [18, 505, 19, 515, 498], ⟨areaIndex (0, 5, 6), true, ((mkRat (47243) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 9⟩), [34, 470, 453, 4, 484], ⟨areaIndex (1, 2, 3), true, ((mkRat (128597) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [34, 8, 36, 4, 484], ⟨areaIndex (2, 3, 4), true, ((mkRat (217867) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [507, 14, 28, 501, 49], ⟨areaIndex (2, 4, 6), true, ((mkRat (189271) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [509, 1, 30, 8, 57], ⟨areaIndex (1, 3, 4), true, ((mkRat (244439) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [38, 461, 42, 11, 66], ⟨areaIndex (0, 7, 8), true, ((mkRat (149119) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [507, 516, 508, 4, 23, 8, 48], ⟨areaIndex (2, 4, 5), true, ((mkRat (164461) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 9), [519, 465, 36, 502, 34, 461, 54], ⟨areaIndex (2, 4, 9), true, ((mkRat (184687) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [489, 515, 35, 11, 494, 18, 52], ⟨areaIndex (3, 5, 6), true, ((mkRat (115133) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 8), [509, 499, 462, 518, 12, 507, 53], ⟨areaIndex (1, 2, 8), true, ((mkRat (452733) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 508, 519, 513, 8, 23, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (137077) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [468, 513, 461, 527, 11, 508, 53], ⟨areaIndex (1, 5, 7), true, ((mkRat (339007) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [468, 514, 461, 489, 11, 523, 53], ⟨areaIndex (2, 5, 7), true, ((mkRat (104773) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [18, 36, 465, 479, 19, 468, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (151987) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [482, 36, 506, 479, 19, 509, 53], ⟨areaIndex (5, 8, 9), true, ((mkRat (158783) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [507, 40, 30, 34, 526, 36, 65], ⟨areaIndex (1, 3, 9), true, ((mkRat (108461) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 3 4 8), [8, 480, 509, 18, 462, 510, 55], ⟨areaIndex (4, 5, 7), true, ((mkRat (253467) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 46, 509, 465, 462, 39, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (266201) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [24, 472, 69], ⟨areaIndex (0, 1, 2), false, ((mkRat (859979) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [31, 69, 473], ⟨areaIndex (0, 1, 5), false, ((mkRat (538903) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [496, 513, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (16757) 40000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [523, 514, 481], ⟨areaIndex (0, 2, 4), true, ((mkRat (222587) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [529, 514, 18], ⟨areaIndex (0, 2, 7), true, ((mkRat (403483) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [468, 8, 54], ⟨areaIndex (0, 4, 7), true, ((mkRat (459867) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [509, 8, 55], ⟨areaIndex (0, 4, 8), true, ((mkRat (319679) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 8, 484], ⟨areaIndex (0, 4, 9), true, ((mkRat (533621) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [19, 517, 497], ⟨areaIndex (0, 6, 9), true, ((mkRat (311383) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [18, 19, 530], ⟨areaIndex (0, 7, 9), true, ((mkRat (337987) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [520, 24, 28], ⟨areaIndex (1, 2, 4), true, ((mkRat (375271) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [40, 532, 486], ⟨areaIndex (1, 3, 8), true, ((mkRat (236071) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 39, 534], ⟨areaIndex (3, 4, 7), true, ((mkRat (452201) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [39, 478, 530], ⟨areaIndex (3, 5, 7), true, ((mkRat (177697) 500000))⟩⟩,
    ⟨.relation (.contact 0), [538], ⟨areaIndex (0, 1, 3), true, ((mkRat (222587) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [535, 23, 514, 513, 542, 485, 524], ⟨areaIndex (4, 5, 9), true, ((mkRat (53791) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 2, true⟩, [49, 28, 14, 3, 535, 51], ⟨areaIndex (0, 2, 6), false, ((mkRat (36827) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 5, true⟩, [49, 28, 14, 3, 536, 504], ⟨areaIndex (0, 5, 6), false, ((mkRat (16497) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [49, 28, 14, 3, 538, 545], ⟨areaIndex (2, 4, 6), true, ((mkRat (37921) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [49, 28, 14, 3, 8, 521], ⟨areaIndex (3, 4, 6), true, ((mkRat (125083) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 4, 7, true⟩, [49, 28, 14, 3, 540, 29], ⟨areaIndex (4, 6, 7), true, ((mkRat (15971) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 5, 7, false⟩, [49, 28, 14, 3, 18, 528, 533], ⟨areaIndex (5, 6, 7), true, ((mkRat (23367) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [51, 523, 481, 514, 80, 34, 36], ⟨areaIndex (3, 5, 9), true, ((mkRat (110443) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [551, 35, 517, 514, 8, 519, 554], ⟨areaIndex (3, 4, 5), true, ((mkRat (150301) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [53, 558, 481, 516, 522, 38, 42], ⟨areaIndex (5, 7, 8), true, ((mkRat (1719) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [54, 548, 18, 516, 8, 540], ⟨areaIndex (0, 4, 5), true, ((mkRat (181063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [54, 548, 18, 516, 12, 522], ⟨areaIndex (0, 5, 8), true, ((mkRat (106251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 4, 6, false⟩, [54, 548, 18, 516, 14, 554, 555], ⟨areaIndex (4, 5, 6), true, ((mkRat (469) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [54, 39, 544, 80, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (395063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 4, true⟩, [54, 39, 544, 80, 1, 521, 29], ⟨areaIndex (1, 4, 9), true, ((mkRat (175903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [54, 39, 544, 80, 512, 546, 32], ⟨areaIndex (1, 8, 9), true, ((mkRat (275413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 39, 544, 80, 541, 509, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (52457) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 4, false⟩, [493, 550, 19, 560, 49, 63], ⟨areaIndex (1, 4, 5), false, ((mkRat (477529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [493, 550, 19, 560, 4, 519, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (53441) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 1, true⟩, [498, 530, 19, 18, 511, 537], ⟨areaIndex (0, 1, 5), true, ((mkRat (142407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 2, false⟩, [498, 530, 19, 18, 539, 495], ⟨areaIndex (0, 2, 5), true, ((mkRat (101453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 6, true⟩, [498, 530, 19, 18, 515, 543], ⟨areaIndex (0, 5, 6), true, ((mkRat (23667) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 4, 8, false⟩, [105, 531, 19, 561, 57, 71], ⟨areaIndex (4, 5, 8), false, ((mkRat (664563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 4, false⟩, [62, 40, 565, 532, 1, 53, 57], ⟨areaIndex (0, 4, 9), false, ((mkRat (5227) 6250))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [567, 562, 31, 28, 518, 519, 568], ⟨areaIndex (2, 3, 6), true, ((mkRat (33457) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [66, 534, 39, 36, 4, 538, 539], ⟨areaIndex (0, 2, 9), true, ((mkRat (179099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 5, false⟩, [66, 534, 39, 36, 527, 508, 528], ⟨areaIndex (1, 5, 9), true, ((mkRat (92431) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 5, 6, true⟩, [66, 534, 39, 36, 525, 562, 556], ⟨areaIndex (5, 6, 9), true, ((mkRat (124737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 7, false⟩, [67, 566, 40, 36, 54, 540, 522], ⟨areaIndex (0, 7, 9), false, ((mkRat (66533) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 570, 569], ⟨areaIndex (0, 1, 2), true, ((mkRat (16843) 50000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [576, 569, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (420269) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [523, 570, 560], ⟨areaIndex (0, 2, 4), true, ((mkRat (446977) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 5), [529, 570, 18], ⟨areaIndex (0, 2, 7), true, ((mkRat (403999) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 6) 5), [525, 516, 571], ⟨areaIndex (0, 3, 6), true, ((mkRat (9139) 25000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [573, 550, 19], ⟨areaIndex (0, 4, 5), false, ((mkRat (132039) 250000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [19, 571, 577], ⟨areaIndex (0, 6, 9), true, ((mkRat (62481) 200000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [561, 19, 531], ⟨areaIndex (0, 8, 9), true, ((mkRat (179017) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [553, 24, 28], ⟨areaIndex (1, 2, 4), true, ((mkRat (75121) 200000))⟩⟩,
    ⟨.relation (.fan (1, 4, 5) 6), [562, 28, 31], ⟨areaIndex (1, 4, 5), true, ((mkRat (1213) 4000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 40, 566], ⟨areaIndex (3, 4, 8), true, ((mkRat (89657) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [39, 557, 530], ⟨areaIndex (3, 5, 7), true, ((mkRat (35543) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [11, 1, 540, 549, 53], ⟨areaIndex (0, 1, 7), true, ((mkRat (200911) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [12, 1, 541, 549, 53], ⟨areaIndex (0, 1, 8), true, ((mkRat (338869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 9⟩), [591, 19, 580, 18, 578], ⟨areaIndex (0, 1, 5), true, ((mkRat (3591) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 9⟩), [582, 19, 575, 18, 578], ⟨areaIndex (0, 2, 5), true, ((mkRat (101881) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [11, 14, 583, 540, 53], ⟨areaIndex (0, 6, 7), true, ((mkRat (5867) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [11, 19, 80, 18, 578], ⟨areaIndex (0, 3, 5), true, ((mkRat (3901) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 5, 6, 7, 9⟩), [18, 585, 19, 595, 578], ⟨areaIndex (0, 5, 6), true, ((mkRat (95589) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 9⟩), [34, 549, 532, 4, 563], ⟨areaIndex (1, 2, 3), true, ((mkRat (16291) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [34, 8, 36, 4, 563], ⟨areaIndex (2, 3, 4), true, ((mkRat (8767) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [587, 14, 28, 581, 49], ⟨areaIndex (2, 4, 6), true, ((mkRat (190099) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 5, 8⟩), [589, 588, 558, 30, 572], ⟨areaIndex (1, 3, 4), true, ((mkRat (1973) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [38, 540, 42, 11, 66], ⟨areaIndex (0, 7, 8), true, ((mkRat (74961) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [587, 596, 588, 4, 23, 8, 48], ⟨areaIndex (2, 4, 5), true, ((mkRat (659) 4000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 9), [599, 544, 36, 582, 34, 540, 54], ⟨areaIndex (2, 4, 9), true, ((mkRat (37387) 200000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [568, 595, 35, 11, 574, 18, 52], ⟨areaIndex (3, 5, 6), true, ((mkRat (23141) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 8), [589, 579, 541, 598, 12, 587, 53], ⟨areaIndex (1, 2, 8), true, ((mkRat (457297) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 588, 599, 593, 8, 23, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (137623) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [547, 593, 540, 607, 11, 588, 53], ⟨areaIndex (1, 5, 7), true, ((mkRat (85413) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [547, 594, 540, 568, 11, 603, 53], ⟨areaIndex (2, 5, 7), true, ((mkRat (105693) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [18, 36, 544, 558, 19, 547, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (4801) 31250))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [561, 36, 586, 558, 19, 589, 53], ⟨areaIndex (5, 8, 9), true, ((mkRat (80293) 500000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [587, 40, 30, 34, 606, 36, 65], ⟨areaIndex (1, 3, 9), true, ((mkRat (21823) 200000))⟩⟩,
    ⟨.relation (.six 5 7 0 3 4 8), [8, 559, 589, 18, 541, 590, 55], ⟨areaIndex (4, 5, 7), true, ((mkRat (64273) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 46, 589, 544, 541, 39, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (269213) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [24, 551, 69], ⟨areaIndex (0, 1, 2), false, ((mkRat (429981) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [31, 69, 552], ⟨areaIndex (0, 1, 5), false, ((mkRat (535847) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [576, 593, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (210751) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [603, 594, 560], ⟨areaIndex (0, 2, 4), true, ((mkRat (223847) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [609, 594, 18], ⟨areaIndex (0, 2, 7), true, ((mkRat (406267) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [547, 8, 54], ⟨areaIndex (0, 4, 7), true, ((mkRat (464209) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [589, 8, 55], ⟨areaIndex (0, 4, 8), true, ((mkRat (161799) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 8, 563], ⟨areaIndex (0, 4, 9), true, ((mkRat (267997) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [19, 597, 577], ⟨areaIndex (0, 6, 9), true, ((mkRat (156663) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [18, 19, 610], ⟨areaIndex (0, 7, 9), true, ((mkRat (21227) 62500))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [600, 24, 28], ⟨areaIndex (1, 2, 4), true, ((mkRat (376099) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [40, 612, 565], ⟨areaIndex (1, 3, 8), true, ((mkRat (59691) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 39, 614], ⟨areaIndex (3, 4, 7), true, ((mkRat (455213) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [39, 557, 610], ⟨areaIndex (3, 5, 7), true, ((mkRat (14283) 40000))⟩⟩,
    ⟨.relation (.contact 0), [618], ⟨areaIndex (0, 1, 3), true, ((mkRat (223847) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [615, 23, 594, 593, 622, 564, 604], ⟨areaIndex (4, 5, 9), true, ((mkRat (216687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 2, true⟩, [49, 28, 14, 3, 615, 51], ⟨areaIndex (0, 2, 6), false, ((mkRat (92067) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 5, true⟩, [49, 28, 14, 3, 616, 584], ⟨areaIndex (0, 5, 6), false, ((mkRat (82047) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [49, 28, 14, 3, 618, 625], ⟨areaIndex (2, 4, 6), true, ((mkRat (190379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [49, 28, 14, 3, 8, 601], ⟨areaIndex (3, 4, 6), true, ((mkRat (250671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 4, 7, true⟩, [49, 28, 14, 3, 620, 29], ⟨areaIndex (4, 6, 7), true, ((mkRat (128771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 5, 7, false⟩, [49, 28, 14, 3, 18, 608, 613], ⟨areaIndex (5, 6, 7), true, ((mkRat (37677) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [51, 603, 560, 594, 80, 34, 36], ⟨areaIndex (3, 5, 9), true, ((mkRat (110473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [631, 35, 597, 594, 8, 599, 634], ⟨areaIndex (3, 4, 5), true, ((mkRat (12067) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [53, 638, 560, 596, 602, 38, 42], ⟨areaIndex (5, 7, 8), true, ((mkRat (110321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [54, 628, 18, 596, 8, 620], ⟨areaIndex (0, 4, 5), true, ((mkRat (4551) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [54, 628, 18, 596, 12, 602], ⟨areaIndex (0, 5, 8), true, ((mkRat (106453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 4, 6, false⟩, [54, 628, 18, 596, 14, 634, 635], ⟨areaIndex (4, 5, 6), true, ((mkRat (29377) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [54, 39, 624, 80, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (196709) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 4, true⟩, [54, 39, 624, 80, 1, 601, 29], ⟨areaIndex (1, 4, 9), true, ((mkRat (177103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [54, 39, 624, 80, 592, 626, 32], ⟨areaIndex (1, 8, 9), true, ((mkRat (13939) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 39, 624, 80, 621, 589, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (265037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 4, false⟩, [573, 630, 19, 640, 49, 63], ⟨areaIndex (1, 4, 5), false, ((mkRat (477161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [573, 630, 19, 640, 4, 599, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (10703) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 1, true⟩, [578, 610, 19, 18, 591, 617], ⟨areaIndex (0, 1, 5), true, ((mkRat (28771) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 2, false⟩, [578, 610, 19, 18, 619, 575], ⟨areaIndex (0, 2, 5), true, ((mkRat (51139) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 6, true⟩, [578, 610, 19, 18, 595, 623], ⟨areaIndex (0, 5, 6), true, ((mkRat (383) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 4, 8, false⟩, [105, 611, 19, 641, 57, 71], ⟨areaIndex (4, 5, 8), false, ((mkRat (332237) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 4, false⟩, [62, 40, 645, 612, 1, 53, 57], ⟨areaIndex (0, 4, 9), false, ((mkRat (836197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [647, 642, 31, 28, 598, 599, 648], ⟨areaIndex (2, 3, 6), true, ((mkRat (4207) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [66, 614, 39, 36, 4, 618, 619], ⟨areaIndex (0, 2, 9), true, ((mkRat (44947) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 5, false⟩, [66, 614, 39, 36, 607, 588, 608], ⟨areaIndex (1, 5, 9), true, ((mkRat (46413) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 5, 6, true⟩, [66, 614, 39, 36, 605, 642, 636], ⟨areaIndex (5, 6, 9), true, ((mkRat (62691) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 7, false⟩, [67, 646, 40, 36, 54, 620, 602], ⟨areaIndex (0, 7, 9), false, ((mkRat (106319) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 8, false⟩, [67, 646, 40, 36, 55, 621], ⟨areaIndex (0, 8, 9), false, ((mkRat (670517) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 650, 649], ⟨areaIndex (0, 1, 2), true, ((mkRat (339133) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [656, 649, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (422507) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [603, 650, 640], ⟨areaIndex (0, 2, 4), true, ((mkRat (112267) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 5), [609, 650, 18], ⟨areaIndex (0, 2, 7), true, ((mkRat (50833) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 6) 5), [605, 596, 651], ⟨areaIndex (0, 3, 6), true, ((mkRat (73499) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [653, 630, 19], ⟨areaIndex (0, 4, 5), false, ((mkRat (52651) 100000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [19, 651, 657], ⟨areaIndex (0, 6, 9), true, ((mkRat (78533) 250000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [641, 19, 611], ⟨areaIndex (0, 8, 9), true, ((mkRat (360039) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [633, 24, 28], ⟨areaIndex (1, 2, 4), true, ((mkRat (376379) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 5) 6), [642, 28, 31], ⟨areaIndex (1, 4, 5), true, ((mkRat (75877) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 40, 646], ⟨areaIndex (3, 4, 8), true, ((mkRat (451037) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [39, 637, 610], ⟨areaIndex (3, 5, 7), true, ((mkRat (71421) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [11, 1, 620, 629, 53], ⟨areaIndex (0, 1, 7), true, ((mkRat (50619) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [12, 1, 621, 629, 53], ⟨areaIndex (0, 1, 8), true, ((mkRat (85363) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 9⟩), [672, 19, 661, 18, 658], ⟨areaIndex (0, 1, 5), true, ((mkRat (144759) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 9⟩), [663, 19, 655, 18, 658], ⟨areaIndex (0, 2, 5), true, ((mkRat (25649) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [11, 14, 664, 620, 53], ⟨areaIndex (0, 6, 7), true, ((mkRat (237187) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [11, 19, 80, 18, 658], ⟨areaIndex (0, 3, 5), true, ((mkRat (39059) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 5, 6, 7, 9⟩), [18, 666, 19, 676, 658], ⟨areaIndex (0, 5, 6), true, ((mkRat (1929) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 9⟩), [34, 629, 612, 4, 643], ⟨areaIndex (1, 2, 3), true, ((mkRat (131623) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [34, 8, 36, 4, 643], ⟨areaIndex (2, 3, 4), true, ((mkRat (55023) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [668, 14, 28, 662, 49], ⟨areaIndex (2, 4, 6), true, ((mkRat (190761) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 5, 8⟩), [670, 669, 638, 30, 652], ⟨areaIndex (1, 3, 4), true, ((mkRat (3103) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [38, 620, 42, 11, 66], ⟨areaIndex (0, 7, 8), true, ((mkRat (75243) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [668, 677, 669, 4, 23, 8, 48], ⟨areaIndex (2, 4, 5), true, ((mkRat (164969) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 9), [680, 624, 36, 663, 34, 620, 54], ⟨areaIndex (2, 4, 9), true, ((mkRat (188537) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [648, 676, 35, 11, 654, 18, 52], ⟨areaIndex (3, 5, 6), true, ((mkRat (116133) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 8), [670, 660, 621, 679, 12, 668, 53], ⟨areaIndex (1, 2, 8), true, ((mkRat (230373) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 669, 680, 674, 8, 23, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (5521) 40000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [627, 674, 620, 688, 11, 669, 53], ⟨areaIndex (1, 5, 7), true, ((mkRat (171787) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [627, 675, 620, 648, 11, 684, 53], ⟨areaIndex (2, 5, 7), true, ((mkRat (42543) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [670, 675, 621, 648, 12, 684, 53], ⟨areaIndex (2, 5, 8), true, ((mkRat (98551) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [18, 36, 624, 638, 19, 627, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (7739) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [641, 36, 667, 638, 19, 670, 53], ⟨areaIndex (5, 8, 9), true, ((mkRat (161861) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [668, 40, 30, 34, 687, 36, 65], ⟨areaIndex (1, 3, 9), true, ((mkRat (109613) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 3 4 8), [8, 639, 670, 18, 621, 671, 55], ⟨areaIndex (4, 5, 7), true, ((mkRat (259633) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 46, 670, 624, 621, 39, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (271329) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [24, 631, 69], ⟨areaIndex (0, 1, 2), false, ((mkRat (429979) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [31, 69, 632], ⟨areaIndex (0, 1, 5), false, ((mkRat (533657) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [656, 674, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (423411) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [684, 675, 640], ⟨areaIndex (0, 2, 4), true, ((mkRat (89921) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [690, 675, 18], ⟨areaIndex (0, 2, 7), true, ((mkRat (408311) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [627, 8, 54], ⟨areaIndex (0, 4, 7), true, ((mkRat (467221) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [670, 8, 55], ⟨areaIndex (0, 4, 8), true, ((mkRat (6527) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 8, 643], ⟨areaIndex (0, 4, 9), true, ((mkRat (537639) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [19, 678, 657], ⟨areaIndex (0, 6, 9), true, ((mkRat (19677) 62500))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [18, 19, 692], ⟨areaIndex (0, 7, 9), true, ((mkRat (17039) 50000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [681, 24, 28], ⟨areaIndex (1, 2, 4), true, ((mkRat (376761) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [40, 694, 645], ⟨areaIndex (1, 3, 8), true, ((mkRat (481393) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 39, 696], ⟨areaIndex (3, 4, 7), true, ((mkRat (457329) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [39, 637, 692], ⟨areaIndex (3, 5, 7), true, ((mkRat (358253) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [700], ⟨areaIndex (0, 1, 3), true, ((mkRat (89921) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [697, 23, 675, 674, 704, 644, 685], ⟨areaIndex (4, 5, 9), true, ((mkRat (218017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 2, true⟩, [49, 28, 14, 3, 697, 51], ⟨areaIndex (0, 2, 6), false, ((mkRat (147307) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 5, true⟩, [49, 28, 14, 3, 698, 665], ⟨areaIndex (0, 5, 6), false, ((mkRat (408677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [49, 28, 14, 3, 700, 707], ⟨areaIndex (2, 4, 6), true, ((mkRat (95487) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [49, 28, 14, 3, 8, 682], ⟨areaIndex (3, 4, 6), true, ((mkRat (62761) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 4, 7, true⟩, [49, 28, 14, 3, 702, 29], ⟨areaIndex (4, 6, 7), true, ((mkRat (129467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 5, 7, false⟩, [49, 28, 14, 3, 18, 689, 695], ⟨areaIndex (5, 6, 7), true, ((mkRat (189417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [51, 684, 640, 675, 80, 34, 36], ⟨areaIndex (3, 5, 9), true, ((mkRat (3453) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [713, 35, 678, 675, 8, 680, 716], ⟨areaIndex (3, 4, 5), true, ((mkRat (9451) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [54, 710, 18, 677, 8, 702], ⟨areaIndex (0, 4, 5), true, ((mkRat (571) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [54, 710, 18, 677, 12, 683], ⟨areaIndex (0, 5, 8), true, ((mkRat (21319) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 4, 6, false⟩, [54, 710, 18, 677, 14, 716, 717], ⟨areaIndex (4, 5, 6), true, ((mkRat (11769) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [54, 39, 706, 80, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (39227) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [54, 39, 706, 80, 673, 708, 32], ⟨areaIndex (1, 8, 9), true, ((mkRat (703) 2500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 39, 706, 80, 703, 670, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (8343) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [653, 712, 19, 721, 4, 680, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (53567) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 1, true⟩, [658, 692, 19, 18, 672, 699], ⟨areaIndex (0, 1, 5), true, ((mkRat (72459) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 2, false⟩, [658, 692, 19, 18, 701, 655], ⟨areaIndex (0, 2, 5), true, ((mkRat (20577) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 6, true⟩, [658, 692, 19, 18, 676, 705], ⟨areaIndex (0, 5, 6), true, ((mkRat (96573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 4, 8, false⟩, [659, 693, 19, 722, 57, 71], ⟨areaIndex (4, 5, 8), false, ((mkRat (664371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [66, 696, 39, 36, 4, 700, 701], ⟨areaIndex (0, 2, 9), true, ((mkRat (90151) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 5, false⟩, [66, 696, 39, 36, 688, 669, 689], ⟨areaIndex (1, 5, 9), true, ((mkRat (186233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 5, 6, true⟩, [66, 696, 39, 36, 686, 723, 718], ⟨areaIndex (5, 6, 9), true, ((mkRat (125857) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 7, false⟩, [67, 726, 40, 36, 54, 702, 683], ⟨areaIndex (0, 7, 9), false, ((mkRat (531131) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 729, 728], ⟨areaIndex (0, 1, 2), true, ((mkRat (340803) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [733, 728, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (424151) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [684, 729, 721], ⟨areaIndex (0, 2, 4), true, ((mkRat (225287) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 5), [690, 729, 18], ⟨areaIndex (0, 2, 7), true, ((mkRat (2043) 5000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [691, 729, 722], ⟨areaIndex (0, 2, 8), true, ((mkRat (203291) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 6) 5), [686, 677, 730], ⟨areaIndex (0, 3, 6), true, ((mkRat (184471) 500000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [19, 730, 734], ⟨areaIndex (0, 6, 9), true, ((mkRat (31543) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [715, 24, 28], ⟨areaIndex (1, 2, 4), true, ((mkRat (188487) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [40, 694, 725], ⟨areaIndex (1, 3, 8), true, ((mkRat (483813) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 5) 6), [723, 28, 31], ⟨areaIndex (1, 4, 5), true, ((mkRat (30369) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 40, 726], ⟨areaIndex (3, 4, 8), true, ((mkRat (28311) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [11, 1, 702, 711, 53], ⟨areaIndex (0, 1, 7), true, ((mkRat (101803) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 9⟩), [747, 19, 737, 18, 735], ⟨areaIndex (0, 1, 5), true, ((mkRat (14557) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 9⟩), [739, 19, 732, 18, 735], ⟨areaIndex (0, 2, 5), true, ((mkRat (20623) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [11, 14, 741, 702, 53], ⟨areaIndex (0, 6, 7), true, ((mkRat (119493) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [11, 19, 80, 18, 735], ⟨areaIndex (0, 3, 5), true, ((mkRat (156373) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 5, 6, 7, 9⟩), [18, 742, 19, 750, 735], ⟨areaIndex (0, 5, 6), true, ((mkRat (97077) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 9⟩), [34, 711, 694, 4, 724], ⟨areaIndex (1, 2, 3), true, ((mkRat (6629) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [34, 8, 36, 4, 724], ⟨areaIndex (2, 3, 4), true, ((mkRat (3449) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [66, 724, 36, 11, 8], ⟨areaIndex (3, 7, 9), false, ((mkRat (258017) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 5, 8⟩), [746, 745, 720, 30, 731], ⟨areaIndex (1, 3, 4), true, ((mkRat (124697) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [38, 702, 42, 11, 66], ⟨areaIndex (0, 7, 8), true, ((mkRat (150877) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [743, 751, 745, 4, 23, 8, 48], ⟨areaIndex (2, 4, 5), true, ((mkRat (165131) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 8), [746, 736, 703, 753, 12, 743, 53], ⟨areaIndex (1, 2, 8), true, ((mkRat (463269) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [709, 749, 702, 727, 11, 758, 53], ⟨areaIndex (2, 5, 7), true, ((mkRat (213661) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [18, 36, 706, 720, 19, 709, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (155589) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [747, 40, 706, 744, 737, 38, 55], ⟨areaIndex (1, 7, 9), true, ((mkRat (125781) 500000))⟩⟩,
    ⟨.relation (.six 3 9 0 2 4 8), [738, 40, 703, 34, 740, 36, 724], ⟨areaIndex (2, 4, 8), true, ((mkRat (280587) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [743, 40, 30, 34, 759, 36, 65], ⟨areaIndex (1, 3, 9), true, ((mkRat (5499) 50000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 46, 746, 706, 703, 39, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (272819) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [23, 749, 748], ⟨areaIndex (0, 1, 2), true, ((mkRat (68337) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [31, 69, 714], ⟨areaIndex (0, 1, 5), false, ((mkRat (532099) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [733, 748, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (424803) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [758, 749, 721], ⟨areaIndex (0, 2, 4), true, ((mkRat (225483) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [35, 749, 752], ⟨areaIndex (0, 2, 6), true, ((mkRat (36649) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [760, 749, 18], ⟨areaIndex (0, 2, 7), true, ((mkRat (25611) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [709, 8, 54], ⟨areaIndex (0, 4, 7), true, ((mkRat (469337) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [746, 8, 55], ⟨areaIndex (0, 4, 8), true, ((mkRat (328289) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [18, 19, 761], ⟨areaIndex (0, 7, 9), true, ((mkRat (341589) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [39, 764, 762], ⟨areaIndex (1, 3, 7), true, ((mkRat (227271) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 39, 765], ⟨areaIndex (3, 4, 7), true, ((mkRat (458819) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [39, 719, 761], ⟨areaIndex (3, 5, 7), true, ((mkRat (71817) 200000))⟩⟩,
    ⟨.relation (.contact 0), [769], ⟨areaIndex (0, 1, 3), true, ((mkRat (225483) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [49, 28, 14, 3, 8, 756], ⟨areaIndex (3, 4, 6), true, ((mkRat (251311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 7, false⟩, [49, 28, 14, 3, 11, 775, 776], ⟨areaIndex (3, 6, 7), true, ((mkRat (510869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 4, 8, true⟩, [49, 28, 14, 3, 773, 30], ⟨areaIndex (4, 6, 8), true, ((mkRat (1217) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [54, 777, 18, 751, 8, 772], ⟨areaIndex (0, 4, 5), true, ((mkRat (91599) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [54, 777, 18, 751, 12, 757], ⟨areaIndex (0, 5, 8), true, ((mkRat (53347) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 4, 8, true⟩, [54, 777, 18, 751, 773, 746, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (7369) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 39, 774, 80, 773, 746, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (268347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 1, true⟩, [735, 761, 19, 18, 747, 768], ⟨areaIndex (0, 1, 5), true, ((mkRat (36421) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 4, 0, 2, 3), true, ((mkRat (249) 500), (mkRat (73) 125), (mkRat (38) 125)), ⟨.seed (.floor (0, 4, 7) false), ((mkRat (5631180741) 22675000000))⟩, ⟨.seed (.floor (0, 2, 4) true), ((mkRat (170789) 500000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 4, 7) false .box), ((mkRat (5485672303) 6250000000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (85989841211) 113375000000))⟩⟩) ⟨areaIndex (3, 4, 7), areaIndex (2, 3, 7), areaIndex (2, 4, 7), (mkRat (480249) 250000)⟩, [776, 64], ⟨areaIndex (2, 4, 7), true, ((mkRat (20369) 62500))⟩⟩]⟩,
   ⟨[⟨.endpoint 771 (0, 2, 7) true, [((mkRat (-25611) 62500), []), (1, [1, 9])]⟩,
    ⟨.endpoint 766 (0, 1, 2) false, [((mkRat (-68337) 200000), []), (1, [0, 1])]⟩,
    ⟨.endpoint 11 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 12 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 778 (0, 1, 3) false, [((mkRat (-225483) 500000), []), (1, [0])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-279) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 787 (2, 4, 7) false, [((mkRat (-20369) 62500), []), (-1, [1]), (1, [1, 9]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 763 (2, 4, 8) false, [((mkRat (-280587) 1000000), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 776 (3, 4, 7) false, [((mkRat (-1458819) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 746 (3, 4, 8) false, [((mkRat (-90811) 62500), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 42 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 30 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 786 (0, 1, 5) false, [((mkRat (-36421) 250000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 767 (0, 1, 5) false, [((mkRat (532099) 1000000), []), (-1, [0, 4])]⟩,
    ⟨.endpoint 23 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 777 (3, 5, 7) false, [((mkRat (-71817) 200000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 784 (4, 5, 8) true, [((mkRat (-7369) 31250), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 745 (1, 4, 5) false, [((mkRat (-30369) 100000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 779 (3, 4, 6) true, [((mkRat (748689) 1000000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 770 (0, 2, 6) true, [((mkRat (-36649) 125000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 780 (3, 6, 7) false, [((mkRat (-510869) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 781 (4, 6, 8) true, [((mkRat (-1217) 12500), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 3 (0, 1, 6) false, [((mkRat (-93) 1000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 69 (0, 1, 6) false, [((mkRat (108211) 500000), []), (-1, [0, 6])]⟩,
    ⟨.endpoint 39 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 755 (3, 7, 9) true, [((mkRat (258017) 1000000), []), (1, [2, 8]), (-1, [2, 12]), (-1, [8, 13]), (-1, [9]), (1, [9, 12]), (1, [13])]⟩,
    ⟨.endpoint 785 (4, 8, 9) false, [((mkRat (-268347) 1000000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 36 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 34 (2, 3, 9) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 13]), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 765 (4, 7, 9) false, [((mkRat (-272819) 1000000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 40 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 751 (0, 3, 5) true, [((mkRat (-156373) 1000000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 782 (0, 4, 5) false, [((mkRat (-91599) 500000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 14 (0, 4, 6) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 18 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 19 (0, 5, 9) false, [((mkRat (-93) 1000), []), (-1, [4, 13]), (1, [5, 12])]⟩,
    ⟨.endpoint 112 (0, 3, 6) true, [((mkRat (766901) 1000000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 758 (2, 4, 5) true, [((mkRat (-165131) 1000000), []), (1, [1]), (-1, [1, 5]), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 783 (0, 5, 8) true, [((mkRat (-53347) 500000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 31 (1, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 4]), (1, [0, 6]), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.endpoint 774 (0, 7, 9) false, [((mkRat (-341589) 1000000), []), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (1, 5, 2, 4) [6] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (1, [1]), (-1, [1, 5])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 754 (2, 3, 4) true, [((mkRat (12176) 15625), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 38 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 28 (1, 4, 6) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 46 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩],
    [⟨0, 1, true, ((mkRat (232257) 500000))⟩,
    ⟨0, 9, true, ((mkRat (25611) 62500))⟩,
    ⟨1, 0, true, ((mkRat (68337) 200000))⟩,
    ⟨2, 2, false, ((mkRat (311863) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (75011) 100000))⟩,
    ⟨3, 11, true, ((mkRat (91407) 125000))⟩,
    ⟨4, 0, true, ((mkRat (225483) 500000))⟩,
    ⟨5, 0, true, ((mkRat (693303) 1000000))⟩,
    ⟨5, 3, true, ((mkRat (279) 1000))⟩,
    ⟨6, 8, true, ((mkRat (156691) 250000))⟩,
    ⟨7, 10, true, ((mkRat (559587) 1000000))⟩,
    ⟨8, 2, false, ((mkRat (61449) 250000))⟩,
    ⟨8, 8, true, ((mkRat (439269) 500000))⟩,
    ⟨9, 3, false, ((mkRat (95683) 250000))⟩,
    ⟨9, 10, true, ((mkRat (389211) 500000))⟩,
    ⟨9, 11, true, ((mkRat (217377) 250000))⟩,
    ⟨10, 9, false, ((mkRat (845811) 1000000))⟩,
    ⟨10, 11, true, ((mkRat (451861) 500000))⟩,
    ⟨11, 0, false, ((mkRat (445173) 500000))⟩,
    ⟨12, 4, true, ((mkRat (81813) 500000))⟩,
    ⟨13, 4, false, ((mkRat (153497) 200000))⟩,
    ⟨14, 5, false, ((mkRat (651663) 1000000))⟩,
    ⟨15, 4, false, ((mkRat (8172) 15625))⟩,
    ⟨16, 5, false, ((mkRat (627459) 1000000))⟩,
    ⟨17, 5, false, ((mkRat (318929) 1000000))⟩,
    ⟨18, 6, false, ((mkRat (39263) 62500))⟩,
    ⟨19, 7, true, ((mkRat (36649) 125000))⟩,
    ⟨20, 6, false, ((mkRat (64277) 200000))⟩,
    ⟨21, 7, false, ((mkRat (54267) 62500))⟩,
    ⟨22, 6, true, ((mkRat (104453) 1000000))⟩,
    ⟨23, 6, false, ((mkRat (312161) 1000000))⟩,
    ⟨24, 12, false, ((mkRat (54779) 62500))⟩,
    ⟨25, 12, true, ((mkRat (83779) 250000))⟩,
    ⟨26, 13, false, ((mkRat (277547) 500000))⟩,
    ⟨27, 12, true, ((mkRat (183801) 250000))⟩,
    ⟨27, 13, true, ((mkRat (23587) 62500))⟩,
    ⟨28, 1, false, ((mkRat (3639) 4000))⟩,
    ⟨29, 13, false, ((mkRat (10481) 20000))⟩,
    ⟨30, 12, false, ((mkRat (430257) 500000))⟩,
    ⟨31, 5, true, ((mkRat (17159) 100000))⟩,
    ⟨32, 4, true, ((mkRat (231071) 1000000))⟩,
    ⟨33, 6, false, ((mkRat (59829) 250000))⟩,
    ⟨33, 7, true, ((mkRat (8061) 15625))⟩,
    ⟨34, 4, true, ((mkRat (144091) 500000))⟩,
    ⟨35, 4, false, ((mkRat (480781) 1000000))⟩,
    ⟨35, 5, true, ((mkRat (234461) 1000000))⟩,
    ⟨36, 7, false, ((mkRat (206431) 250000))⟩,
    ⟨37, 1, true, ((mkRat (474929) 1000000))⟩,
    ⟨38, 4, true, ((mkRat (289203) 1000000))⟩,
    ⟨39, 7, true, ((mkRat (635183) 1000000))⟩,
    ⟨40, 9, true, ((mkRat (156451) 200000))⟩,
    ⟨40, 12, true, ((mkRat (397927) 500000))⟩,
    ⟨40, 13, false, ((mkRat (109911) 250000))⟩,
    ⟨41, 1, false, ((mkRat (445173) 500000))⟩,
    ⟨42, 1, true, ((mkRat (477737) 1000000))⟩,
    ⟨43, 2, true, ((mkRat (104453) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (484477) 1000000))⟩,
    ⟨2, 2, false, ((mkRat (108) 625))⟩,
    ⟨2, 9, true, ((mkRat (157153) 200000))⟩,
    ⟨5, 0, true, ((mkRat (728969) 1000000))⟩,
    ⟨5, 3, true, ((mkRat (313361) 1000000))⟩,
    ⟨44, 1, false, ((mkRat (87659) 100000))⟩,
    ⟨45, 8, true, ((mkRat (56927) 62500))⟩,
    ⟨45, 10, false, ((mkRat (174911) 200000))⟩,
    ⟨8, 3, false, ((mkRat (381111) 1000000))⟩,
    ⟨8, 8, true, ((mkRat (188783) 200000))⟩,
    ⟨9, 3, false, ((mkRat (184373) 500000))⟩,
    ⟨9, 10, true, ((mkRat (81917) 100000))⟩,
    ⟨9, 11, true, ((mkRat (231941) 250000))⟩,
    ⟨10, 9, false, ((mkRat (417141) 500000))⟩,
    ⟨10, 11, true, ((mkRat (956819) 1000000))⟩,
    ⟨11, 0, false, ((mkRat (429197) 500000))⟩,
    ⟨14, 1, true, ((mkRat (546933) 1000000))⟩,
    ⟨17, 0, false, ((mkRat (101123) 125000))⟩,
    ⟨17, 3, true, ((mkRat (175309) 500000))⟩,
    ⟨17, 4, true, ((mkRat (89541) 200000))⟩,
    ⟨17, 5, false, ((mkRat (64693) 250000))⟩,
    ⟨46, 6, true, ((mkRat (37839) 250000))⟩,
    ⟨46, 7, false, ((mkRat (170187) 250000))⟩,
    ⟨47, 8, true, ((mkRat (480259) 500000))⟩],
    [((mkRat (728969) 1000000), (mkRat (101123) 125000)), ((mkRat (546933) 1000000), (mkRat (87659) 100000)), ((mkRat (104453) 1000000), (mkRat (108) 625)), ((mkRat (175309) 500000), (mkRat (184373) 500000)), ((mkRat (89541) 200000), (mkRat (480781) 1000000)), ((mkRat (234461) 1000000), (mkRat (64693) 250000)), ((mkRat (37839) 250000), (mkRat (59829) 250000)), ((mkRat (635183) 1000000), (mkRat (170187) 250000)), ((mkRat (480259) 500000), 1), ((mkRat (157153) 200000), (mkRat (417141) 500000)), ((mkRat (81917) 100000), (mkRat (174911) 200000)), ((mkRat (956819) 1000000), 1), ((mkRat (397927) 500000), (mkRat (430257) 500000)), ((mkRat (23587) 62500), (mkRat (109911) 250000))]⟩⟩

def bittt_node_rpmmpmppmEnd : CoordinateLeaf := ⟨bittt_node_rpmmpmppmStage0, 27⟩

def bittt_node_rpmmpmppmStage0Input : Box := [((mkRat (170789) 500000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rpmmpmppmStage0Facts0 : List SFact := (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmmpmppmStage0SignData1 : List SignStep := (bittt_node_rpmmpmppmStage0.signs.drop 0).take 8
def bittt_node_rpmmpmppmStage0Facts1 : List SFact := bittt_node_rpmmpmppmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmppmStage0Facts0
theorem bittt_node_rpmmpmppmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts0 bittt_node_rpmmpmppmStage0SignData1 = some bittt_node_rpmmpmppmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmmpmppmStage0SignData2 : List SignStep := (bittt_node_rpmmpmppmStage0.signs.drop 8).take 8
def bittt_node_rpmmpmppmStage0Facts2 : List SFact := bittt_node_rpmmpmppmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmppmStage0Facts1
theorem bittt_node_rpmmpmppmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts1 bittt_node_rpmmpmppmStage0SignData2 = some bittt_node_rpmmpmppmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmmpmppmStage0SignData3 : List SignStep := (bittt_node_rpmmpmppmStage0.signs.drop 16).take 8
def bittt_node_rpmmpmppmStage0Facts3 : List SFact := bittt_node_rpmmpmppmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmppmStage0Facts2
theorem bittt_node_rpmmpmppmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts2 bittt_node_rpmmpmppmStage0SignData3 = some bittt_node_rpmmpmppmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmmpmppmStage0SignData4 : List SignStep := (bittt_node_rpmmpmppmStage0.signs.drop 24).take 8
def bittt_node_rpmmpmppmStage0Facts4 : List SFact := bittt_node_rpmmpmppmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmppmStage0Facts3
theorem bittt_node_rpmmpmppmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts3 bittt_node_rpmmpmppmStage0SignData4 = some bittt_node_rpmmpmppmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmmpmppmStage0SignData5 : List SignStep := (bittt_node_rpmmpmppmStage0.signs.drop 32).take 8
def bittt_node_rpmmpmppmStage0Facts5 : List SFact := bittt_node_rpmmpmppmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmppmStage0Facts4
theorem bittt_node_rpmmpmppmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts4 bittt_node_rpmmpmppmStage0SignData5 = some bittt_node_rpmmpmppmStage0Facts5 := by
  decide +kernel

def bittt_node_rpmmpmppmStage0SignData6 : List SignStep := (bittt_node_rpmmpmppmStage0.signs.drop 40).take 4
def bittt_node_rpmmpmppmStage0Facts6 : List SFact := bittt_node_rpmmpmppmStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmppmStage0Facts5
theorem bittt_node_rpmmpmppmStage0Signs6_checked :
    replaySigns .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts5 bittt_node_rpmmpmppmStage0SignData6 = some bittt_node_rpmmpmppmStage0Facts6 := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts0 bittt_node_rpmmpmppmStage0.signs = some bittt_node_rpmmpmppmStage0Facts6 := by
  let chunks := bittt_node_rpmmpmppmStage0SignData1 ++ (bittt_node_rpmmpmppmStage0SignData2 ++ (bittt_node_rpmmpmppmStage0SignData3 ++ (bittt_node_rpmmpmppmStage0SignData4 ++ (bittt_node_rpmmpmppmStage0SignData5 ++ (bittt_node_rpmmpmppmStage0SignData6)))))
  have hSteps : chunks = bittt_node_rpmmpmppmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts0 steps = some bittt_node_rpmmpmppmStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rpmmpmppmStage0Signs1_checked (replaySigns_compose bittt_node_rpmmpmppmStage0Signs2_checked (replaySigns_compose bittt_node_rpmmpmppmStage0Signs3_checked (replaySigns_compose bittt_node_rpmmpmppmStage0Signs4_checked (replaySigns_compose bittt_node_rpmmpmppmStage0Signs5_checked (bittt_node_rpmmpmppmStage0Signs6_checked))))))

theorem bittt_node_rpmmpmppmStage0Seeds0_checked :
    (listSlice bittt_node_rpmmpmppmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Seeds1_checked :
    (listSlice bittt_node_rpmmpmppmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Seeds2_checked :
    (listSlice bittt_node_rpmmpmppmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Seeds3_checked :
    (listSlice bittt_node_rpmmpmppmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Seeds4_checked :
    (listSlice bittt_node_rpmmpmppmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Seeds5_checked :
    (listSlice bittt_node_rpmmpmppmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Seeds6_checked :
    (listSlice bittt_node_rpmmpmppmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Seeds7_checked :
    (listSlice bittt_node_rpmmpmppmStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Seeds8_checked :
    (listSlice bittt_node_rpmmpmppmStage0.area.seeds (64,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Seeds_checked : bittt_node_rpmmpmppmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmppmStage0Seeds0_checked, bittt_node_rpmmpmppmStage0Seeds1_checked, bittt_node_rpmmpmppmStage0Seeds2_checked, bittt_node_rpmmpmppmStage0Seeds3_checked, bittt_node_rpmmpmppmStage0Seeds4_checked, bittt_node_rpmmpmppmStage0Seeds5_checked, bittt_node_rpmmpmppmStage0Seeds6_checked, bittt_node_rpmmpmppmStage0Seeds7_checked, bittt_node_rpmmpmppmStage0Seeds8_checked]

def bittt_node_rpmmpmppmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (170789) 500000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨27, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (279) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (5631180741) 22675000000))⟩,
    ⟨48, true, ((mkRat (93) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨139, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, (1)⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨24, false, (1)⟩,
    ⟨27, false, ((mkRat (11027) 12500))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨49, false, ((mkRat (853009567) 1000000000))⟩,
    ⟨79, false, ((mkRat (589124739957) 1000000000000))⟩,
    ⟨134, false, ((mkRat (85989841211) 113375000000))⟩,
    ⟨137, false, ((mkRat (19729) 25000))⟩,
    ⟨138, false, ((mkRat (219426519253) 250000000000))⟩,
    ⟨149, false, ((mkRat (134276060077029) 226750000000000))⟩,
    ⟨237, false, ((mkRat (13912235163) 25000000000))⟩,
    ⟨248, false, ((mkRat (394577) 500000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨368, false, ((mkRat (399543847841) 500000000000))⟩,
    ⟨16, false, ((mkRat (108211) 500000))⟩,
    ⟨39, false, ((mkRat (9081) 20000))⟩,
    ⟨489, false, ((mkRat (529763) 1000000))⟩,
    ⟨17, true, ((mkRat (280883) 1000000))⟩,
    ⟨18, true, ((mkRat (227359) 1000000))⟩,
    ⟨45, true, ((mkRat (122311) 1000000))⟩,
    ⟨49, true, ((mkRat (62203) 200000))⟩,
    ⟨35, true, ((mkRat (31059) 250000))⟩,
    ⟨234, true, ((mkRat (95351) 500000))⟩,
    ⟨347, true, ((mkRat (1569) 5000))⟩,
    ⟨348, true, ((mkRat (1569) 5000))⟩,
    ⟨39, true, ((mkRat (99531) 500000))⟩,
    ⟨134, true, ((mkRat (10017) 50000))⟩,
    ⟨48, true, ((mkRat (13637) 62500))⟩,
    ⟨246, true, ((mkRat (79927) 500000))⟩,
    ⟨78, true, ((mkRat (61219) 500000))⟩,
    ⟨245, true, ((mkRat (34637) 250000))⟩,
    ⟨68, true, ((mkRat (53449) 500000))⟩,
    ⟨249, true, ((mkRat (6189) 50000))⟩,
    ⟨149, true, ((mkRat (121487) 1000000))⟩,
    ⟨135, true, ((mkRat (121621) 1000000))⟩,
    ⟨157, true, ((mkRat (12761) 50000))⟩,
    ⟨159, true, ((mkRat (102903) 1000000))⟩,
    ⟨189, true, ((mkRat (142241) 1000000))⟩,
    ⟨257, true, ((mkRat (74863) 500000))⟩,
    ⟨489, true, ((mkRat (76481) 500000))⟩,
    ⟨356, true, ((mkRat (104323) 1000000))⟩,
    ⟨457, true, ((mkRat (174499) 1000000))⟩,
    ⟨179, true, ((mkRat (33953) 250000))⟩,
    ⟨479, true, ((mkRat (19297) 100000))⟩,
    ⟨19, true, ((mkRat (288903) 1000000))⟩,
    ⟨24, true, ((mkRat (353859) 1000000))⟩,
    ⟨27, true, ((mkRat (167863) 500000))⟩,
    ⟨47, true, ((mkRat (20363) 62500))⟩,
    ⟨49, true, ((mkRat (477007) 1000000))⟩,
    ⟨79, false, ((mkRat (133497) 250000))⟩,
    ⟨89, false, ((mkRat (335341) 500000))⟩,
    ⟨124, true, ((mkRat (172927) 500000))⟩,
    ⟨137, true, ((mkRat (80453) 250000))⟩,
    ⟨138, true, ((mkRat (328241) 1000000))⟩,
    ⟨347, true, ((mkRat (37897) 100000))⟩,
    ⟨348, true, ((mkRat (169481) 500000))⟩,
    ⟨26, false, ((mkRat (768899) 1000000))⟩,
    ⟨36, false, ((mkRat (766901) 1000000))⟩,
    ⟨68, false, ((mkRat (16633) 25000))⟩,
    ⟨236, true, ((mkRat (115579) 1000000))⟩,
    ⟨246, true, ((mkRat (20213) 125000))⟩,
    ⟨346, true, ((mkRat (119987) 500000))⟩,
    ⟨368, true, ((mkRat (83049) 200000))⟩,
    ⟨369, true, ((mkRat (117511) 1000000))⟩,
    ⟨467, true, ((mkRat (96787) 1000000))⟩,
    ⟨469, true, ((mkRat (17289) 125000))⟩,
    ⟨567, true, ((mkRat (149323) 1000000))⟩,
    ⟨678, true, ((mkRat (99803) 1000000))⟩,
    ⟨345, true, ((mkRat (3437) 12500))⟩,
    ⟨359, true, ((mkRat (108793) 1000000))⟩,
    ⟨459, true, ((mkRat (168261) 1000000))⟩,
    ⟨45, true, ((mkRat (17919) 125000))⟩,
    ⟨58, true, ((mkRat (96547) 1000000))⟩,
    ⟨456, true, ((mkRat (27529) 250000))⟩,
    ⟨149, true, ((mkRat (75097) 500000))⟩,
    ⟨179, true, ((mkRat (28063) 200000))⟩,
    ⟨189, true, ((mkRat (187579) 1000000))⟩,
    ⟨489, true, ((mkRat (23771) 125000))⟩,
    ⟨689, true, ((mkRat (207143) 1000000))⟩,
    ⟨235, true, ((mkRat (25913) 250000))⟩,
    ⟨15, true, ((mkRat (49617) 500000))⟩,
    ⟨35, true, ((mkRat (9721) 62500))⟩,
    ⟨49, false, ((mkRat (838273) 1000000))⟩,
    ⟨159, true, ((mkRat (159427) 1000000))⟩,
    ⟨569, true, ((mkRat (55461) 500000))⟩,
    ⟨69, false, ((mkRat (662709) 1000000))⟩,
    ⟨123, true, ((mkRat (112501) 1000000))⟩,
    ⟨12, true, ((mkRat (142617) 500000))⟩,
    ⟨13, true, ((mkRat (376391) 1000000))⟩,
    ⟨19, true, ((mkRat (351661) 1000000))⟩,
    ⟨24, true, ((mkRat (3749) 10000))⟩,
    ⟨45, false, ((mkRat (112171) 200000))⟩,
    ⟨36, true, ((mkRat (352859) 1000000))⟩,
    ⟨56, false, ((mkRat (458787) 1000000))⟩,
    ⟨89, true, ((mkRat (282547) 1000000))⟩,
    ⟨124, true, ((mkRat (43463) 125000))⟩,
    ⟨138, true, ((mkRat (373579) 1000000))⟩,
    ⟨145, true, ((mkRat (74029) 250000))⟩,
    ⟨348, true, ((mkRat (47021) 125000))⟩,
    ⟨17, true, ((mkRat (39877) 125000))⟩,
    ⟨18, true, ((mkRat (278157) 1000000))⟩,
    ⟨15, true, ((mkRat (23361) 200000))⟩,
    ⟨45, true, ((mkRat (77849) 500000))⟩,
    ⟨67, true, ((mkRat (11317) 62500))⟩,
    ⟨58, true, ((mkRat (101187) 1000000))⟩,
    ⟨246, true, ((mkRat (83497) 500000))⟩,
    ⟨134, true, ((mkRat (44281) 200000))⟩,
    ⟨48, true, ((mkRat (48227) 200000))⟩,
    ⟨469, true, ((mkRat (72473) 500000))⟩,
    ⟨78, true, ((mkRat (16563) 125000))⟩,
    ⟨245, true, ((mkRat (79779) 500000))⟩,
    ⟨249, true, ((mkRat (17361) 125000))⟩,
    ⟨356, true, ((mkRat (106623) 1000000))⟩,
    ⟨128, true, ((mkRat (5922) 15625))⟩,
    ⟨135, true, ((mkRat (127753) 1000000))⟩,
    ⟨157, true, ((mkRat (58787) 200000))⟩,
    ⟨257, true, ((mkRat (45329) 250000))⟩,
    ⟨579, true, ((mkRat (121659) 1000000))⟩,
    ⟨589, true, ((mkRat (30787) 250000))⟩,
    ⟨179, true, ((mkRat (21631) 125000))⟩,
    ⟨139, true, ((mkRat (96601) 1000000))⟩,
    ⟨479, true, ((mkRat (213261) 1000000))⟩,
    ⟨12, false, ((mkRat (892321) 1000000))⟩,
    ⟨15, false, ((mkRat (582209) 1000000))⟩,
    ⟨19, true, ((mkRat (23077) 62500))⟩,
    ⟨24, true, ((mkRat (6379) 15625))⟩,
    ⟨27, true, ((mkRat (91829) 250000))⟩,
    ⟨47, true, ((mkRat (195489) 500000))⟩,
    ⟨48, true, ((mkRat (251481) 1000000))⟩,
    ⟨36, true, ((mkRat (355159) 1000000))⟩,
    ⟨79, true, ((mkRat (307659) 1000000))⟩,
    ⟨124, true, ((mkRat (176497) 500000))⟩,
    ⟨138, true, ((mkRat (18859) 50000))⟩,
    ⟨347, true, ((mkRat (399261) 1000000))⟩,
    ⟨357, true, ((mkRat (80863) 250000))⟩,
    ⟨13, true, ((mkRat (6379) 15625))⟩,
    ⟨26, false, ((mkRat (148803) 200000))⟩,
    ⟨56, false, ((mkRat (17709) 40000))⟩,
    ⟨246, true, ((mkRat (7037) 40000))⟩,
    ⟨346, true, ((mkRat (122421) 500000))⟩,
    ⟨467, true, ((mkRat (111847) 1000000))⟩,
    ⟨359, true, ((mkRat (109923) 1000000))⟩,
    ⟨345, true, ((mkRat (278387) 1000000))⟩,
    ⟨459, true, ((mkRat (181909) 1000000))⟩,
    ⟨45, false, ((mkRat (139357) 250000))⟩,
    ⟨45, true, ((mkRat (5249) 31250))⟩,
    ⟨58, true, ((mkRat (51541) 500000))⟩,
    ⟨456, true, ((mkRat (113643) 1000000))⟩,
    ⟨39, false, ((mkRat (425391) 1000000))⟩,
    ⟨149, true, ((mkRat (40441) 250000))⟩,
    ⟨189, true, ((mkRat (219687) 1000000))⟩,
    ⟨489, true, ((mkRat (216307) 1000000))⟩,
    ⟨145, false, ((mkRat (242651) 500000))⟩,
    ⟨235, true, ((mkRat (103839) 1000000))⟩,
    ⟨15, true, ((mkRat (59933) 500000))⟩,
    ⟨49, false, ((mkRat (838143) 1000000))⟩,
    ⟨236, true, ((mkRat (122513) 1000000))⟩,
    ⟨29, true, ((mkRat (169603) 1000000))⟩,
    ⟨159, true, ((mkRat (8561) 50000))⟩,
    ⟨12, true, ((mkRat (152933) 500000))⟩,
    ⟨19, true, ((mkRat (192043) 500000))⟩,
    ⟨24, true, ((mkRat (210263) 500000))⟩,
    ⟨89, true, ((mkRat (31923) 100000))⟩,
    ⟨124, true, ((mkRat (14477) 40000))⟩,
    ⟨145, true, ((mkRat (299643) 1000000))⟩,
    ⟨348, true, ((mkRat (402307) 1000000))⟩,
    ⟨17, true, ((mkRat (178163) 500000))⟩,
    ⟨18, true, ((mkRat (298879) 1000000))⟩,
    ⟨15, true, ((mkRat (128951) 1000000))⟩,
    ⟨25, true, ((mkRat (9351) 100000))⟩,
    ⟨67, true, ((mkRat (8207) 40000))⟩,
    ⟨234, true, ((mkRat (203549) 1000000))⟩,
    ⟨246, true, ((mkRat (7233) 40000))⟩,
    ⟨134, true, ((mkRat (230233) 1000000))⟩,
    ⟨78, true, ((mkRat (140971) 1000000))⟩,
    ⟨245, true, ((mkRat (81049) 500000))⟩,
    ⟨249, true, ((mkRat (80591) 500000))⟩,
    ⟨356, true, ((mkRat (11023) 100000))⟩,
    ⟨128, true, ((mkRat (406031) 1000000))⟩,
    ⟨135, true, ((mkRat (132053) 1000000))⟩,
    ⟨157, true, ((mkRat (313781) 1000000))⟩,
    ⟨257, true, ((mkRat (192091) 1000000))⟩,
    ⟨579, true, ((mkRat (5303) 40000))⟩,
    ⟨589, true, ((mkRat (4283) 31250))⟩,
    ⟨139, true, ((mkRat (101461) 1000000))⟩,
    ⟨479, true, ((mkRat (233811) 1000000))⟩,
    ⟨12, false, ((mkRat (867437) 1000000))⟩,
    ⟨15, false, ((mkRat (566147) 1000000))⟩,
    ⟨19, true, ((mkRat (393171) 1000000))⟩,
    ⟨24, true, ((mkRat (52947) 125000))⟩,
    ⟨27, true, ((mkRat (378601) 1000000))⟩,
    ⟨47, true, ((mkRat (411269) 1000000))⟩,
    ⟨48, true, ((mkRat (13881) 50000))⟩,
    ⟨49, true, ((mkRat (252833) 500000))⟩,
    ⟨36, true, ((mkRat (179383) 500000))⟩,
    ⟨79, true, ((mkRat (12743) 40000))⟩,
    ⟨124, true, ((mkRat (14673) 40000))⟩,
    ⟨138, true, ((mkRat (103537) 250000))⟩,
    ⟨347, true, ((mkRat (419811) 1000000))⟩,
    ⟨357, true, ((mkRat (167749) 500000))⟩,
    ⟨13, true, ((mkRat (52947) 125000))⟩,
    ⟨26, false, ((mkRat (92283) 125000))⟩,
    ⟨56, false, ((mkRat (86659) 200000))⟩,
    ⟨246, true, ((mkRat (91331) 500000))⟩,
    ⟨346, true, ((mkRat (246883) 1000000))⟩,
    ⟨467, true, ((mkRat (116537) 1000000))⟩,
    ⟨469, true, ((mkRat (154243) 1000000))⟩,
    ⟨359, true, ((mkRat (6887) 62500))⟩,
    ⟨345, true, ((mkRat (288967) 1000000))⟩,
    ⟨459, true, ((mkRat (99693) 500000))⟩,
    ⟨45, true, ((mkRat (171789) 1000000))⟩,
    ⟨58, true, ((mkRat (26169) 250000))⟩,
    ⟨456, true, ((mkRat (28689) 250000))⟩,
    ⟨39, false, ((mkRat (16579) 40000))⟩,
    ⟨149, true, ((mkRat (83433) 500000))⟩,
    ⟨189, true, ((mkRat (7501) 31250))⟩,
    ⟨489, true, ((mkRat (14567) 62500))⟩,
    ⟨145, false, ((mkRat (481329) 1000000))⟩,
    ⟨235, true, ((mkRat (52633) 500000))⟩,
    ⟨15, true, ((mkRat (130533) 1000000))⟩,
    ⟨25, true, ((mkRat (3819) 40000))⟩,
    ⟨49, false, ((mkRat (418819) 500000))⟩,
    ⟨236, true, ((mkRat (6299) 50000))⟩,
    ⟨29, true, ((mkRat (8653) 50000))⟩,
    ⟨159, true, ((mkRat (1109) 6250))⟩,
    ⟨123, true, ((mkRat (1501) 12500))⟩,
    ⟨12, true, ((mkRat (9969) 31250))⟩,
    ⟨19, true, ((mkRat (400973) 1000000))⟩,
    ⟨24, true, ((mkRat (214681) 500000))⟩,
    ⟨27, true, ((mkRat (190283) 500000))⟩,
    ⟨45, false, ((mkRat (136313) 250000))⟩,
    ⟨89, true, ((mkRat (83683) 250000))⟩,
    ⟨124, true, ((mkRat (184331) 500000))⟩,
    ⟨145, true, ((mkRat (75189) 250000))⟩,
    ⟨348, true, ((mkRat (6548) 15625))⟩,
    ⟨17, true, ((mkRat (185519) 500000))⟩,
    ⟨18, true, ((mkRat (156967) 500000))⟩,
    ⟨15, true, ((mkRat (67227) 500000))⟩,
    ⟨25, true, ((mkRat (4821) 50000))⟩,
    ⟨67, true, ((mkRat (213941) 1000000))⟩,
    ⟨234, true, ((mkRat (20891) 100000))⟩,
    ⟨246, true, ((mkRat (23053) 125000))⟩,
    ⟨134, true, ((mkRat (29487) 125000))⟩,
    ⟨78, true, ((mkRat (143607) 1000000))⟩,
    ⟨245, true, ((mkRat (163249) 1000000))⟩,
    ⟨249, true, ((mkRat (42429) 250000))⟩,
    ⟨356, true, ((mkRat (111973) 1000000))⟩,
    ⟨128, true, ((mkRat (106641) 250000))⟩,
    ⟨135, true, ((mkRat (66999) 500000))⟩,
    ⟨157, true, ((mkRat (323073) 1000000))⟩,
    ⟨257, true, ((mkRat (3106) 15625))⟩,
    ⟨579, true, ((mkRat (17621) 125000))⟩,
    ⟨589, true, ((mkRat (146703) 1000000))⟩,
    ⟨139, true, ((mkRat (4187) 40000))⟩,
    ⟨479, true, ((mkRat (49289) 200000))⟩,
    ⟨12, false, ((mkRat (430843) 500000))⟩,
    ⟨15, false, ((mkRat (556717) 1000000))⟩,
    ⟨19, true, ((mkRat (202447) 500000))⟩,
    ⟨24, true, ((mkRat (215729) 500000))⟩,
    ⟨27, true, ((mkRat (97051) 250000))⟩,
    ⟨47, true, ((mkRat (431819) 1000000))⟩,
    ⟨48, true, ((mkRat (58877) 200000))⟩,
    ⟨49, true, ((mkRat (258291) 500000))⟩,
    ⟨36, true, ((mkRat (360509) 1000000))⟩,
    ⟨79, true, ((mkRat (40871) 125000))⟩,
    ⟨124, true, ((mkRat (46303) 125000))⟩,
    ⟨138, true, ((mkRat (437707) 1000000))⟩,
    ⟨347, true, ((mkRat (86489) 200000))⟩,
    ⟨357, true, ((mkRat (2151) 6250))⟩,
    ⟨13, true, ((mkRat (215729) 500000))⟩,
    ⟨459, true, ((mkRat (102527) 500000))⟩,
    ⟨26, false, ((mkRat (147387) 200000))⟩,
    ⟨56, false, ((mkRat (42541) 100000))⟩,
    ⟨246, true, ((mkRat (37063) 200000))⟩,
    ⟨346, true, ((mkRat (248191) 1000000))⟩,
    ⟨467, true, ((mkRat (60643) 500000))⟩,
    ⟨359, true, ((mkRat (55157) 500000))⟩,
    ⟨345, true, ((mkRat (146723) 500000))⟩,
    ⟨578, true, ((mkRat (107979) 1000000))⟩,
    ⟨45, true, ((mkRat (87829) 500000))⟩,
    ⟨58, true, ((mkRat (26293) 250000))⟩,
    ⟨456, true, ((mkRat (115797) 1000000))⟩,
    ⟨39, false, ((mkRat (203041) 500000))⟩,
    ⟨149, true, ((mkRat (170501) 1000000))⟩,
    ⟨189, true, ((mkRat (63579) 250000))⟩,
    ⟨489, true, ((mkRat (244739) 1000000))⟩,
    ⟨145, false, ((mkRat (239989) 500000))⟩,
    ⟨235, true, ((mkRat (105869) 1000000))⟩,
    ⟨15, true, ((mkRat (135137) 1000000))⟩,
    ⟨25, true, ((mkRat (391) 4000))⟩,
    ⟨49, false, ((mkRat (837033) 1000000))⟩,
    ⟨236, true, ((mkRat (64631) 500000))⟩,
    ⟨29, true, ((mkRat (175331) 1000000))⟩,
    ⟨159, true, ((mkRat (180231) 1000000))⟩,
    ⟨123, true, ((mkRat (123243) 1000000))⟩,
    ⟨12, true, ((mkRat (325887) 1000000))⟩,
    ⟨19, true, ((mkRat (25523) 62500))⟩,
    ⟨24, true, ((mkRat (436657) 1000000))⟩,
    ⟨27, true, ((mkRat (194767) 500000))⟩,
    ⟨45, false, ((mkRat (538979) 1000000))⟩,
    ⟨89, true, ((mkRat (2759) 8000))⟩,
    ⟨124, true, ((mkRat (74263) 200000))⟩,
    ⟨145, true, ((mkRat (301797) 1000000))⟩,
    ⟨348, true, ((mkRat (430739) 1000000))⟩,
    ⟨357, true, ((mkRat (172141) 500000))⟩,
    ⟨17, true, ((mkRat (95813) 250000))⟩,
    ⟨18, true, ((mkRat (161719) 500000))⟩,
    ⟨15, true, ((mkRat (137869) 1000000))⟩,
    ⟨25, true, ((mkRat (98377) 1000000))⟩,
    ⟨67, true, ((mkRat (222137) 1000000))⟩,
    ⟨234, true, ((mkRat (53307) 250000))⟩,
    ⟨246, true, ((mkRat (186723) 1000000))⟩,
    ⟨134, true, ((mkRat (59959) 250000))⟩,
    ⟨78, true, ((mkRat (73139) 500000))⟩,
    ⟨245, true, ((mkRat (163759) 1000000))⟩,
    ⟨249, true, ((mkRat (176871) 1000000))⟩,
    ⟨356, true, ((mkRat (113449) 1000000))⟩,
    ⟨128, true, ((mkRat (87627) 200000))⟩,
    ⟨135, true, ((mkRat (135403) 1000000))⟩,
    ⟨157, true, ((mkRat (66079) 200000))⟩,
    ⟨257, true, ((mkRat (203669) 1000000))⟩,
    ⟨579, true, ((mkRat (146077) 1000000))⟩,
    ⟨589, true, ((mkRat (152359) 1000000))⟩,
    ⟨139, true, ((mkRat (106351) 1000000))⟩,
    ⟨457, true, ((mkRat (60219) 250000))⟩,
    ⟨479, true, ((mkRat (799) 3125))⟩,
    ⟨12, false, ((mkRat (860357) 1000000))⟩,
    ⟨15, false, ((mkRat (17151) 31250))⟩,
    ⟨19, true, ((mkRat (4111) 10000))⟩,
    ⟨24, true, ((mkRat (218897) 500000))⟩,
    ⟨27, true, ((mkRat (197523) 500000))⟩,
    ⟨47, true, ((mkRat (444453) 1000000))⟩,
    ⟨48, true, ((mkRat (76513) 250000))⟩,
    ⟨49, true, ((mkRat (20999) 40000))⟩,
    ⟨36, true, ((mkRat (72397) 200000))⟩,
    ⟨79, true, ((mkRat (332077) 1000000))⟩,
    ⟨124, true, ((mkRat (372723) 1000000))⟩,
    ⟨138, true, ((mkRat (453667) 1000000))⟩,
    ⟨347, true, ((mkRat (5521) 12500))⟩,
    ⟨357, true, ((mkRat (349391) 1000000))⟩,
    ⟨13, true, ((mkRat (218897) 500000))⟩,
    ⟨459, true, ((mkRat (104919) 500000))⟩,
    ⟨26, false, ((mkRat (184157) 250000))⟩,
    ⟨56, false, ((mkRat (10493) 25000))⟩,
    ⟨246, true, ((mkRat (187311) 1000000))⟩,
    ⟨346, true, ((mkRat (124551) 500000))⟩,
    ⟨467, true, ((mkRat (62103) 500000))⟩,
    ⟨567, true, ((mkRat (45509) 250000))⟩,
    ⟨359, true, ((mkRat (3449) 31250))⟩,
    ⟨345, true, ((mkRat (37113) 125000))⟩,
    ⟨578, true, ((mkRat (27239) 250000))⟩,
    ⟨45, true, ((mkRat (178037) 1000000))⟩,
    ⟨58, true, ((mkRat (4227) 40000))⟩,
    ⟨456, true, ((mkRat (2329) 20000))⟩,
    ⟨39, false, ((mkRat (400973) 1000000))⟩,
    ⟨149, true, ((mkRat (172969) 1000000))⟩,
    ⟨189, true, ((mkRat (131967) 500000))⟩,
    ⟨489, true, ((mkRat (252759) 1000000))⟩,
    ⟨145, false, ((mkRat (119703) 250000))⟩,
    ⟨235, true, ((mkRat (53179) 500000))⟩,
    ⟨15, true, ((mkRat (27669) 200000))⟩,
    ⟨25, true, ((mkRat (99337) 1000000))⟩,
    ⟨49, false, ((mkRat (836717) 1000000))⟩,
    ⟨236, true, ((mkRat (131221) 1000000))⟩,
    ⟨29, true, ((mkRat (44261) 250000))⟩,
    ⟨159, true, ((mkRat (91179) 500000))⟩,
    ⟨569, true, ((mkRat (491) 4000))⟩,
    ⟨12, true, ((mkRat (165341) 500000))⟩,
    ⟨19, true, ((mkRat (413703) 1000000))⟩,
    ⟨24, true, ((mkRat (441133) 1000000))⟩,
    ⟨27, true, ((mkRat (198003) 500000))⟩,
    ⟨45, false, ((mkRat (533879) 1000000))⟩,
    ⟨69, true, ((mkRat (247) 800))⟩,
    ⟨89, true, ((mkRat (175517) 500000))⟩,
    ⟨124, true, ((mkRat (373311) 1000000))⟩,
    ⟨145, true, ((mkRat (6049) 20000))⟩,
    ⟨348, true, ((mkRat (438759) 1000000))⟩,
    ⟨357, true, ((mkRat (69889) 200000))⟩,
    ⟨17, true, ((mkRat (391591) 1000000))⟩,
    ⟨18, true, ((mkRat (330471) 1000000))⟩,
    ⟨15, true, ((mkRat (561) 4000))⟩,
    ⟨25, true, ((mkRat (99803) 1000000))⟩,
    ⟨67, true, ((mkRat (113697) 500000))⟩,
    ⟨56, true, ((mkRat (747) 8000))⟩,
    ⟨123, true, ((mkRat (63103) 500000))⟩,
    ⟨234, true, ((mkRat (43189) 200000))⟩,
    ⟨246, true, ((mkRat (94109) 500000))⟩,
    ⟨134, true, ((mkRat (48509) 200000))⟩,
    ⟨78, true, ((mkRat (147919) 1000000))⟩,
    ⟨245, true, ((mkRat (16413) 100000))⟩,
    ⟨249, true, ((mkRat (181433) 1000000))⟩,
    ⟨356, true, ((mkRat (114413) 1000000))⟩,
    ⟨128, true, ((mkRat (6979) 15625))⟩,
    ⟨135, true, ((mkRat (136353) 1000000))⟩,
    ⟨157, true, ((mkRat (83837) 250000))⟩,
    ⟨257, true, ((mkRat (207049) 1000000))⟩,
    ⟨579, true, ((mkRat (74807) 500000))⟩,
    ⟨589, true, ((mkRat (78103) 500000))⟩,
    ⟨139, true, ((mkRat (107591) 1000000))⟩,
    ⟨457, true, ((mkRat (49663) 200000))⟩,
    ⟨479, true, ((mkRat (261859) 1000000))⟩,
    ⟨12, false, ((mkRat (17201) 20000))⟩,
    ⟨15, false, ((mkRat (271571) 500000))⟩,
    ⟨19, true, ((mkRat (51951) 125000))⟩,
    ⟨24, true, ((mkRat (44197) 100000))⟩,
    ⟨27, true, ((mkRat (99963) 250000))⟩,
    ⟨47, true, ((mkRat (56711) 125000))⟩,
    ⟨48, true, ((mkRat (39259) 125000))⟩,
    ⟨49, true, ((mkRat (132521) 250000))⟩,
    ⟨69, true, ((mkRat (2473) 8000))⟩,
    ⟨79, true, ((mkRat (167807) 500000))⟩,
    ⟨124, true, ((mkRat (187109) 500000))⟩,
    ⟨138, true, ((mkRat (18581) 40000))⟩,
    ⟨347, true, ((mkRat (447859) 1000000))⟩,
    ⟨357, true, ((mkRat (176491) 500000))⟩,
    ⟨13, true, ((mkRat (44197) 100000))⟩,
    ⟨459, true, ((mkRat (42593) 200000))⟩,
    ⟨26, false, ((mkRat (736557) 1000000))⟩,
    ⟨56, false, ((mkRat (415481) 1000000))⟩,
    ⟨246, true, ((mkRat (188621) 1000000))⟩,
    ⟨346, true, ((mkRat (3902) 15625))⟩,
    ⟨467, true, ((mkRat (6317) 50000))⟩,
    ⟨567, true, ((mkRat (1849) 10000))⟩,
    ⟨359, true, ((mkRat (110407) 1000000))⟩,
    ⟨345, true, ((mkRat (4673) 15625))⟩,
    ⟨578, true, ((mkRat (1712) 15625))⟩,
    ⟨45, true, ((mkRat (2809) 15625))⟩,
    ⟨58, true, ((mkRat (1656) 15625))⟩,
    ⟨456, true, ((mkRat (58461) 500000))⟩,
    ⟨39, false, ((mkRat (99359) 250000))⟩,
    ⟨149, true, ((mkRat (174699) 1000000))⟩,
    ⟨189, true, ((mkRat (270681) 1000000))⟩,
    ⟨489, true, ((mkRat (129183) 500000))⟩,
    ⟨145, false, ((mkRat (23903) 50000))⟩,
    ⟨235, true, ((mkRat (21333) 200000))⟩,
    ⟨15, true, ((mkRat (70291) 500000))⟩,
    ⟨25, true, ((mkRat (12559) 125000))⟩,
    ⟨56, true, ((mkRat (292) 3125))⟩,
    ⟨49, false, ((mkRat (209121) 250000))⟩,
    ⟨236, true, ((mkRat (132703) 1000000))⟩,
    ⟨29, true, ((mkRat (178211) 1000000))⟩,
    ⟨159, true, ((mkRat (183789) 1000000))⟩,
    ⟨569, true, ((mkRat (123897) 1000000))⟩,
    ⟨79, false, ((mkRat (533223) 1000000))⟩,
    ⟨12, true, ((mkRat (167027) 500000))⟩,
    ⟨19, true, ((mkRat (417371) 1000000))⟩,
    ⟨24, true, ((mkRat (222189) 500000))⟩,
    ⟨27, true, ((mkRat (400521) 1000000))⟩,
    ⟨36, true, ((mkRat (363389) 1000000))⟩,
    ⟨45, false, ((mkRat (530519) 1000000))⟩,
    ⟨69, true, ((mkRat (310337) 1000000))⟩,
    ⟨89, true, ((mkRat (35519) 100000))⟩,
    ⟨124, true, ((mkRat (374621) 1000000))⟩,
    ⟨145, true, ((mkRat (151461) 500000))⟩,
    ⟨348, true, ((mkRat (222183) 500000))⟩,
    ⟨357, true, ((mkRat (353021) 1000000))⟩,
    ⟨17, true, ((mkRat (397581) 1000000))⟩,
    ⟨18, true, ((mkRat (41917) 125000))⟩,
    ⟨15, true, ((mkRat (17767) 125000))⟩,
    ⟨25, true, ((mkRat (100937) 1000000))⟩,
    ⟨67, true, ((mkRat (14463) 62500))⟩,
    ⟨35, true, ((mkRat (155759) 1000000))⟩,
    ⟨56, true, ((mkRat (47243) 500000))⟩,
    ⟨123, true, ((mkRat (128597) 1000000))⟩,
    ⟨234, true, ((mkRat (217867) 1000000))⟩,
    ⟨246, true, ((mkRat (189271) 1000000))⟩,
    ⟨134, true, ((mkRat (244439) 1000000))⟩,
    ⟨78, true, ((mkRat (149119) 1000000))⟩,
    ⟨245, true, ((mkRat (164461) 1000000))⟩,
    ⟨249, true, ((mkRat (184687) 1000000))⟩,
    ⟨356, true, ((mkRat (115133) 1000000))⟩,
    ⟨128, true, ((mkRat (452733) 1000000))⟩,
    ⟨135, true, ((mkRat (137077) 1000000))⟩,
    ⟨157, true, ((mkRat (339007) 1000000))⟩,
    ⟨257, true, ((mkRat (104773) 500000))⟩,
    ⟨579, true, ((mkRat (151987) 1000000))⟩,
    ⟨589, true, ((mkRat (158783) 1000000))⟩,
    ⟨139, true, ((mkRat (108461) 1000000))⟩,
    ⟨457, true, ((mkRat (253467) 1000000))⟩,
    ⟨479, true, ((mkRat (266201) 1000000))⟩,
    ⟨12, false, ((mkRat (859979) 1000000))⟩,
    ⟨15, false, ((mkRat (538903) 1000000))⟩,
    ⟨19, true, ((mkRat (16757) 40000))⟩,
    ⟨24, true, ((mkRat (222587) 500000))⟩,
    ⟨27, true, ((mkRat (403483) 1000000))⟩,
    ⟨47, true, ((mkRat (459867) 1000000))⟩,
    ⟨48, true, ((mkRat (319679) 1000000))⟩,
    ⟨49, true, ((mkRat (533621) 1000000))⟩,
    ⟨69, true, ((mkRat (311383) 1000000))⟩,
    ⟨79, true, ((mkRat (337987) 1000000))⟩,
    ⟨124, true, ((mkRat (375271) 1000000))⟩,
    ⟨138, true, ((mkRat (236071) 500000))⟩,
    ⟨347, true, ((mkRat (452201) 1000000))⟩,
    ⟨357, true, ((mkRat (177697) 500000))⟩,
    ⟨13, true, ((mkRat (222587) 500000))⟩,
    ⟨459, true, ((mkRat (53791) 250000))⟩,
    ⟨26, false, ((mkRat (36827) 50000))⟩,
    ⟨56, false, ((mkRat (16497) 40000))⟩,
    ⟨246, true, ((mkRat (37921) 200000))⟩,
    ⟨346, true, ((mkRat (125083) 500000))⟩,
    ⟨467, true, ((mkRat (15971) 125000))⟩,
    ⟨567, true, ((mkRat (23367) 125000))⟩,
    ⟨359, true, ((mkRat (110443) 1000000))⟩,
    ⟨345, true, ((mkRat (150301) 500000))⟩,
    ⟨578, true, ((mkRat (1719) 15625))⟩,
    ⟨45, true, ((mkRat (181063) 1000000))⟩,
    ⟨58, true, ((mkRat (106251) 1000000))⟩,
    ⟨456, true, ((mkRat (469) 4000))⟩,
    ⟨39, false, ((mkRat (395063) 1000000))⟩,
    ⟨149, true, ((mkRat (175903) 1000000))⟩,
    ⟨189, true, ((mkRat (275413) 1000000))⟩,
    ⟨489, true, ((mkRat (52457) 200000))⟩,
    ⟨145, false, ((mkRat (477529) 1000000))⟩,
    ⟨235, true, ((mkRat (53441) 500000))⟩,
    ⟨15, true, ((mkRat (142407) 1000000))⟩,
    ⟨25, true, ((mkRat (101453) 1000000))⟩,
    ⟨56, true, ((mkRat (23667) 250000))⟩,
    ⟨458, false, ((mkRat (664563) 1000000))⟩,
    ⟨49, false, ((mkRat (5227) 6250))⟩,
    ⟨236, true, ((mkRat (33457) 250000))⟩,
    ⟨29, true, ((mkRat (179099) 1000000))⟩,
    ⟨159, true, ((mkRat (92431) 500000))⟩,
    ⟨569, true, ((mkRat (124737) 1000000))⟩,
    ⟨79, false, ((mkRat (66533) 125000))⟩,
    ⟨12, true, ((mkRat (16843) 50000))⟩,
    ⟨19, true, ((mkRat (420269) 1000000))⟩,
    ⟨24, true, ((mkRat (446977) 1000000))⟩,
    ⟨27, true, ((mkRat (403999) 1000000))⟩,
    ⟨36, true, ((mkRat (9139) 25000))⟩,
    ⟨45, false, ((mkRat (132039) 250000))⟩,
    ⟨69, true, ((mkRat (62481) 200000))⟩,
    ⟨89, true, ((mkRat (179017) 500000))⟩,
    ⟨124, true, ((mkRat (75121) 200000))⟩,
    ⟨145, true, ((mkRat (1213) 4000))⟩,
    ⟨348, true, ((mkRat (89657) 200000))⟩,
    ⟨357, true, ((mkRat (35543) 100000))⟩,
    ⟨17, true, ((mkRat (200911) 500000))⟩,
    ⟨18, true, ((mkRat (338869) 1000000))⟩,
    ⟨15, true, ((mkRat (3591) 25000))⟩,
    ⟨25, true, ((mkRat (101881) 1000000))⟩,
    ⟨67, true, ((mkRat (5867) 25000))⟩,
    ⟨35, true, ((mkRat (3901) 25000))⟩,
    ⟨56, true, ((mkRat (95589) 1000000))⟩,
    ⟨123, true, ((mkRat (16291) 125000))⟩,
    ⟨234, true, ((mkRat (8767) 40000))⟩,
    ⟨246, true, ((mkRat (190099) 1000000))⟩,
    ⟨134, true, ((mkRat (1973) 8000))⟩,
    ⟨78, true, ((mkRat (74961) 500000))⟩,
    ⟨245, true, ((mkRat (659) 4000))⟩,
    ⟨249, true, ((mkRat (37387) 200000))⟩,
    ⟨356, true, ((mkRat (23141) 200000))⟩,
    ⟨128, true, ((mkRat (457297) 1000000))⟩,
    ⟨135, true, ((mkRat (137623) 1000000))⟩,
    ⟨157, true, ((mkRat (85413) 250000))⟩,
    ⟨257, true, ((mkRat (105693) 500000))⟩,
    ⟨579, true, ((mkRat (4801) 31250))⟩,
    ⟨589, true, ((mkRat (80293) 500000))⟩,
    ⟨139, true, ((mkRat (21823) 200000))⟩,
    ⟨457, true, ((mkRat (64273) 250000))⟩,
    ⟨479, true, ((mkRat (269213) 1000000))⟩,
    ⟨12, false, ((mkRat (429981) 500000))⟩,
    ⟨15, false, ((mkRat (535847) 1000000))⟩,
    ⟨19, true, ((mkRat (210751) 500000))⟩,
    ⟨24, true, ((mkRat (223847) 500000))⟩,
    ⟨27, true, ((mkRat (406267) 1000000))⟩,
    ⟨47, true, ((mkRat (464209) 1000000))⟩,
    ⟨48, true, ((mkRat (161799) 500000))⟩,
    ⟨49, true, ((mkRat (267997) 500000))⟩,
    ⟨69, true, ((mkRat (156663) 500000))⟩,
    ⟨79, true, ((mkRat (21227) 62500))⟩,
    ⟨124, true, ((mkRat (376099) 1000000))⟩,
    ⟨138, true, ((mkRat (59691) 125000))⟩,
    ⟨347, true, ((mkRat (455213) 1000000))⟩,
    ⟨357, true, ((mkRat (14283) 40000))⟩,
    ⟨13, true, ((mkRat (223847) 500000))⟩,
    ⟨459, true, ((mkRat (216687) 1000000))⟩,
    ⟨26, false, ((mkRat (92067) 125000))⟩,
    ⟨56, false, ((mkRat (82047) 200000))⟩,
    ⟨246, true, ((mkRat (190379) 1000000))⟩,
    ⟨346, true, ((mkRat (250671) 1000000))⟩,
    ⟨467, true, ((mkRat (128771) 1000000))⟩,
    ⟨567, true, ((mkRat (37677) 200000))⟩,
    ⟨359, true, ((mkRat (110473) 1000000))⟩,
    ⟨345, true, ((mkRat (12067) 40000))⟩,
    ⟨578, true, ((mkRat (110321) 1000000))⟩,
    ⟨45, true, ((mkRat (4551) 25000))⟩,
    ⟨58, true, ((mkRat (106453) 1000000))⟩,
    ⟨456, true, ((mkRat (29377) 250000))⟩,
    ⟨39, false, ((mkRat (196709) 500000))⟩,
    ⟨149, true, ((mkRat (177103) 1000000))⟩,
    ⟨189, true, ((mkRat (13939) 50000))⟩,
    ⟨489, true, ((mkRat (265037) 1000000))⟩,
    ⟨145, false, ((mkRat (477161) 1000000))⟩,
    ⟨235, true, ((mkRat (10703) 100000))⟩,
    ⟨15, true, ((mkRat (28771) 200000))⟩,
    ⟨25, true, ((mkRat (51139) 500000))⟩,
    ⟨56, true, ((mkRat (383) 4000))⟩,
    ⟨458, false, ((mkRat (332237) 500000))⟩,
    ⟨49, false, ((mkRat (836197) 1000000))⟩,
    ⟨236, true, ((mkRat (4207) 31250))⟩,
    ⟨29, true, ((mkRat (44947) 250000))⟩,
    ⟨159, true, ((mkRat (46413) 250000))⟩,
    ⟨569, true, ((mkRat (62691) 500000))⟩,
    ⟨79, false, ((mkRat (106319) 200000))⟩,
    ⟨89, false, ((mkRat (670517) 1000000))⟩,
    ⟨12, true, ((mkRat (339133) 1000000))⟩,
    ⟨19, true, ((mkRat (422507) 1000000))⟩,
    ⟨24, true, ((mkRat (112267) 250000))⟩,
    ⟨27, true, ((mkRat (50833) 125000))⟩,
    ⟨36, true, ((mkRat (73499) 200000))⟩,
    ⟨45, false, ((mkRat (52651) 100000))⟩,
    ⟨69, true, ((mkRat (78533) 250000))⟩,
    ⟨89, true, ((mkRat (360039) 1000000))⟩,
    ⟨124, true, ((mkRat (376379) 1000000))⟩,
    ⟨145, true, ((mkRat (75877) 250000))⟩,
    ⟨348, true, ((mkRat (451037) 1000000))⟩,
    ⟨357, true, ((mkRat (71421) 200000))⟩,
    ⟨17, true, ((mkRat (50619) 125000))⟩,
    ⟨18, true, ((mkRat (85363) 250000))⟩,
    ⟨15, true, ((mkRat (144759) 1000000))⟩,
    ⟨25, true, ((mkRat (25649) 250000))⟩,
    ⟨67, true, ((mkRat (237187) 1000000))⟩,
    ⟨35, true, ((mkRat (39059) 250000))⟩,
    ⟨56, true, ((mkRat (1929) 20000))⟩,
    ⟨123, true, ((mkRat (131623) 1000000))⟩,
    ⟨234, true, ((mkRat (55023) 250000))⟩,
    ⟨246, true, ((mkRat (190761) 1000000))⟩,
    ⟨134, true, ((mkRat (3103) 12500))⟩,
    ⟨78, true, ((mkRat (75243) 500000))⟩,
    ⟨245, true, ((mkRat (164969) 1000000))⟩,
    ⟨249, true, ((mkRat (188537) 1000000))⟩,
    ⟨356, true, ((mkRat (116133) 1000000))⟩,
    ⟨128, true, ((mkRat (230373) 500000))⟩,
    ⟨135, true, ((mkRat (5521) 40000))⟩,
    ⟨157, true, ((mkRat (171787) 500000))⟩,
    ⟨257, true, ((mkRat (42543) 200000))⟩,
    ⟨258, true, ((mkRat (98551) 500000))⟩,
    ⟨579, true, ((mkRat (7739) 50000))⟩,
    ⟨589, true, ((mkRat (161861) 1000000))⟩,
    ⟨139, true, ((mkRat (109613) 1000000))⟩,
    ⟨457, true, ((mkRat (259633) 1000000))⟩,
    ⟨479, true, ((mkRat (271329) 1000000))⟩,
    ⟨12, false, ((mkRat (429979) 500000))⟩,
    ⟨15, false, ((mkRat (533657) 1000000))⟩,
    ⟨19, true, ((mkRat (423411) 1000000))⟩,
    ⟨24, true, ((mkRat (89921) 200000))⟩,
    ⟨27, true, ((mkRat (408311) 1000000))⟩,
    ⟨47, true, ((mkRat (467221) 1000000))⟩,
    ⟨48, true, ((mkRat (6527) 20000))⟩,
    ⟨49, true, ((mkRat (537639) 1000000))⟩,
    ⟨69, true, ((mkRat (19677) 62500))⟩,
    ⟨79, true, ((mkRat (17039) 50000))⟩,
    ⟨124, true, ((mkRat (376761) 1000000))⟩,
    ⟨138, true, ((mkRat (481393) 1000000))⟩,
    ⟨347, true, ((mkRat (457329) 1000000))⟩,
    ⟨357, true, ((mkRat (358253) 1000000))⟩,
    ⟨13, true, ((mkRat (89921) 200000))⟩,
    ⟨459, true, ((mkRat (218017) 1000000))⟩,
    ⟨26, false, ((mkRat (147307) 200000))⟩,
    ⟨56, false, ((mkRat (408677) 1000000))⟩,
    ⟨246, true, ((mkRat (95487) 500000))⟩,
    ⟨346, true, ((mkRat (62761) 250000))⟩,
    ⟨467, true, ((mkRat (129467) 1000000))⟩,
    ⟨567, true, ((mkRat (189417) 1000000))⟩,
    ⟨359, true, ((mkRat (3453) 31250))⟩,
    ⟨345, true, ((mkRat (9451) 31250))⟩,
    ⟨45, true, ((mkRat (571) 3125))⟩,
    ⟨58, true, ((mkRat (21319) 200000))⟩,
    ⟨456, true, ((mkRat (11769) 100000))⟩,
    ⟨39, false, ((mkRat (39227) 100000))⟩,
    ⟨189, true, ((mkRat (703) 2500))⟩,
    ⟨489, true, ((mkRat (8343) 31250))⟩,
    ⟨235, true, ((mkRat (53567) 500000))⟩,
    ⟨15, true, ((mkRat (72459) 500000))⟩,
    ⟨25, true, ((mkRat (20577) 200000))⟩,
    ⟨56, true, ((mkRat (96573) 1000000))⟩,
    ⟨458, false, ((mkRat (664371) 1000000))⟩,
    ⟨29, true, ((mkRat (90151) 500000))⟩,
    ⟨159, true, ((mkRat (186233) 1000000))⟩,
    ⟨569, true, ((mkRat (125857) 1000000))⟩,
    ⟨79, false, ((mkRat (531131) 1000000))⟩,
    ⟨12, true, ((mkRat (340803) 1000000))⟩,
    ⟨19, true, ((mkRat (424151) 1000000))⟩,
    ⟨24, true, ((mkRat (225287) 500000))⟩,
    ⟨27, true, ((mkRat (2043) 5000))⟩,
    ⟨28, true, ((mkRat (203291) 500000))⟩,
    ⟨36, true, ((mkRat (184471) 500000))⟩,
    ⟨69, true, ((mkRat (31543) 100000))⟩,
    ⟨124, true, ((mkRat (188487) 500000))⟩,
    ⟨138, true, ((mkRat (483813) 1000000))⟩,
    ⟨145, true, ((mkRat (30369) 100000))⟩,
    ⟨348, true, ((mkRat (28311) 62500))⟩,
    ⟨17, true, ((mkRat (101803) 250000))⟩,
    ⟨15, true, ((mkRat (14557) 100000))⟩,
    ⟨25, true, ((mkRat (20623) 200000))⟩,
    ⟨67, true, ((mkRat (119493) 500000))⟩,
    ⟨35, true, ((mkRat (156373) 1000000))⟩,
    ⟨56, true, ((mkRat (97077) 1000000))⟩,
    ⟨123, true, ((mkRat (6629) 50000))⟩,
    ⟨234, true, ((mkRat (3449) 15625))⟩,
    ⟨379, false, ((mkRat (258017) 1000000))⟩,
    ⟨134, true, ((mkRat (124697) 500000))⟩,
    ⟨78, true, ((mkRat (150877) 1000000))⟩,
    ⟨245, true, ((mkRat (165131) 1000000))⟩,
    ⟨128, true, ((mkRat (463269) 1000000))⟩,
    ⟨257, true, ((mkRat (213661) 1000000))⟩,
    ⟨579, true, ((mkRat (155589) 1000000))⟩,
    ⟨179, true, ((mkRat (125781) 500000))⟩,
    ⟨248, true, ((mkRat (280587) 1000000))⟩,
    ⟨139, true, ((mkRat (5499) 50000))⟩,
    ⟨479, true, ((mkRat (272819) 1000000))⟩,
    ⟨12, true, ((mkRat (68337) 200000))⟩,
    ⟨15, false, ((mkRat (532099) 1000000))⟩,
    ⟨19, true, ((mkRat (424803) 1000000))⟩,
    ⟨24, true, ((mkRat (225483) 500000))⟩,
    ⟨26, true, ((mkRat (36649) 125000))⟩,
    ⟨27, true, ((mkRat (25611) 62500))⟩,
    ⟨47, true, ((mkRat (469337) 1000000))⟩,
    ⟨48, true, ((mkRat (328289) 1000000))⟩,
    ⟨79, true, ((mkRat (341589) 1000000))⟩,
    ⟨137, true, ((mkRat (227271) 500000))⟩,
    ⟨347, true, ((mkRat (458819) 1000000))⟩,
    ⟨357, true, ((mkRat (71817) 200000))⟩,
    ⟨13, true, ((mkRat (225483) 500000))⟩,
    ⟨346, true, ((mkRat (251311) 1000000))⟩,
    ⟨367, true, ((mkRat (510869) 1000000))⟩,
    ⟨468, true, ((mkRat (1217) 12500))⟩,
    ⟨45, true, ((mkRat (91599) 500000))⟩,
    ⟨58, true, ((mkRat (53347) 500000))⟩,
    ⟨458, true, ((mkRat (7369) 31250))⟩,
    ⟨489, true, ((mkRat (268347) 1000000))⟩,
    ⟨15, true, ((mkRat (36421) 250000))⟩,
    ⟨247, true, ((mkRat (20369) 62500))⟩]
theorem bittt_node_rpmmpmppmStage0Records_eq : bittt_node_rpmmpmppmStage0Records = bittt_node_rpmmpmppmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmppmStage0Area0_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area1_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area2_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area3_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area4_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area5_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area6_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area7_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area8_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area9_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area10_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area11_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area12_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area13_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area14_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area15_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area16_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area17_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area18_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area19_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area20_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area21_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area22_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area23_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area24_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area25_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area26_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area27_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area28_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area29_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area30_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area31_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area32_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area33_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area34_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area35_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area36_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area37_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area38_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area39_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area40_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area41_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area42_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (504,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area43_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (516,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area44_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (528,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area45_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (540,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area46_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (552,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area47_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (564,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area48_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (576,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area49_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (588,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area50_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (600,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area51_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (612,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area52_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (624,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area53_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (636,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area54_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (648,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area55_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (660,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area56_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (672,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area57_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (684,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area58_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (696,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area59_checked :
    bittt_node_rpmmpmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records (708,11) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Area_checked :
    bittt_node_rpmmpmppmStage0.area.check .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmppmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12), (564, 12), (576, 12), (588, 12), (600, 12), (612, 12), (624, 12), (636, 12), (648, 12), (660, 12), (672, 12), (684, 12), (696, 12), (708, 11)] bittt_node_rpmmpmppmStage0Records_eq (by decide +kernel) bittt_node_rpmmpmppmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmppmStage0Area0_checked, bittt_node_rpmmpmppmStage0Area1_checked, bittt_node_rpmmpmppmStage0Area2_checked, bittt_node_rpmmpmppmStage0Area3_checked, bittt_node_rpmmpmppmStage0Area4_checked, bittt_node_rpmmpmppmStage0Area5_checked, bittt_node_rpmmpmppmStage0Area6_checked, bittt_node_rpmmpmppmStage0Area7_checked, bittt_node_rpmmpmppmStage0Area8_checked, bittt_node_rpmmpmppmStage0Area9_checked, bittt_node_rpmmpmppmStage0Area10_checked, bittt_node_rpmmpmppmStage0Area11_checked, bittt_node_rpmmpmppmStage0Area12_checked, bittt_node_rpmmpmppmStage0Area13_checked, bittt_node_rpmmpmppmStage0Area14_checked, bittt_node_rpmmpmppmStage0Area15_checked, bittt_node_rpmmpmppmStage0Area16_checked, bittt_node_rpmmpmppmStage0Area17_checked, bittt_node_rpmmpmppmStage0Area18_checked, bittt_node_rpmmpmppmStage0Area19_checked, bittt_node_rpmmpmppmStage0Area20_checked, bittt_node_rpmmpmppmStage0Area21_checked, bittt_node_rpmmpmppmStage0Area22_checked, bittt_node_rpmmpmppmStage0Area23_checked, bittt_node_rpmmpmppmStage0Area24_checked, bittt_node_rpmmpmppmStage0Area25_checked, bittt_node_rpmmpmppmStage0Area26_checked, bittt_node_rpmmpmppmStage0Area27_checked, bittt_node_rpmmpmppmStage0Area28_checked, bittt_node_rpmmpmppmStage0Area29_checked, bittt_node_rpmmpmppmStage0Area30_checked, bittt_node_rpmmpmppmStage0Area31_checked, bittt_node_rpmmpmppmStage0Area32_checked, bittt_node_rpmmpmppmStage0Area33_checked, bittt_node_rpmmpmppmStage0Area34_checked, bittt_node_rpmmpmppmStage0Area35_checked, bittt_node_rpmmpmppmStage0Area36_checked, bittt_node_rpmmpmppmStage0Area37_checked, bittt_node_rpmmpmppmStage0Area38_checked, bittt_node_rpmmpmppmStage0Area39_checked, bittt_node_rpmmpmppmStage0Area40_checked, bittt_node_rpmmpmppmStage0Area41_checked, bittt_node_rpmmpmppmStage0Area42_checked, bittt_node_rpmmpmppmStage0Area43_checked, bittt_node_rpmmpmppmStage0Area44_checked, bittt_node_rpmmpmppmStage0Area45_checked, bittt_node_rpmmpmppmStage0Area46_checked, bittt_node_rpmmpmppmStage0Area47_checked, bittt_node_rpmmpmppmStage0Area48_checked, bittt_node_rpmmpmppmStage0Area49_checked, bittt_node_rpmmpmppmStage0Area50_checked, bittt_node_rpmmpmppmStage0Area51_checked, bittt_node_rpmmpmppmStage0Area52_checked, bittt_node_rpmmpmppmStage0Area53_checked, bittt_node_rpmmpmppmStage0Area54_checked, bittt_node_rpmmpmppmStage0Area55_checked, bittt_node_rpmmpmppmStage0Area56_checked, bittt_node_rpmmpmppmStage0Area57_checked, bittt_node_rpmmpmppmStage0Area58_checked, bittt_node_rpmmpmppmStage0Area59_checked]

theorem bittt_node_rpmmpmppmStage0Factors0_checked :
    (listSlice bittt_node_rpmmpmppmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Factors1_checked :
    (listSlice bittt_node_rpmmpmppmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Factors2_checked :
    (listSlice bittt_node_rpmmpmppmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Factors3_checked :
    (listSlice bittt_node_rpmmpmppmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Factors4_checked :
    (listSlice bittt_node_rpmmpmppmStage0.coordinate.factors (32,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Factors5_checked :
    (listSlice bittt_node_rpmmpmppmStage0.coordinate.factors (40,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Factors_checked : bittt_node_rpmmpmppmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmppmStage0Factors0_checked, bittt_node_rpmmpmppmStage0Factors1_checked, bittt_node_rpmmpmppmStage0Factors2_checked, bittt_node_rpmmpmppmStage0Factors3_checked, bittt_node_rpmmpmppmStage0Factors4_checked, bittt_node_rpmmpmppmStage0Factors5_checked]

def bittt_node_rpmmpmppmStage0CutData1 : List Cut := (bittt_node_rpmmpmppmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmmpmppmStage0CutBox1 : Box := [((mkRat (68337) 200000), 1), ((mkRat (232257) 500000), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmppmStage0Cut1_checked : fastRefineBox (bittt_node_rpmmpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0CutData1 = some bittt_node_rpmmpmppmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmmpmppmStage0CutData2 : List Cut := (bittt_node_rpmmpmppmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmmpmppmStage0CutBox2 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (232257) 500000), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (156691) 250000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmppmStage0Cut2_checked : fastRefineBox (bittt_node_rpmmpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppmStage0CutBox1 bittt_node_rpmmpmppmStage0CutData2 = some bittt_node_rpmmpmppmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmmpmppmStage0CutData3 : List Cut := (bittt_node_rpmmpmppmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmmpmppmStage0CutBox3 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (232257) 500000), 1), ((mkRat (93) 1000), (mkRat (61449) 250000)), ((mkRat (279) 1000), (mkRat (95683) 250000)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (439269) 500000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (389211) 500000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmppmStage0Cut3_checked : fastRefineBox (bittt_node_rpmmpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppmStage0CutBox2 bittt_node_rpmmpmppmStage0CutData3 = some bittt_node_rpmmpmppmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmmpmppmStage0CutData4 : List Cut := (bittt_node_rpmmpmppmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmmpmppmStage0CutBox4 : Box := [((mkRat (693303) 1000000), (mkRat (445173) 500000)), ((mkRat (232257) 500000), 1), ((mkRat (93) 1000), (mkRat (61449) 250000)), ((mkRat (279) 1000), (mkRat (95683) 250000)), ((mkRat (81813) 500000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (439269) 500000), 1), ((mkRat (75011) 100000), (mkRat (845811) 1000000)), ((mkRat (389211) 500000), (mkRat (441077) 500000)), ((mkRat (451861) 500000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmppmStage0Cut4_checked : fastRefineBox (bittt_node_rpmmpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppmStage0CutBox3 bittt_node_rpmmpmppmStage0CutData4 = some bittt_node_rpmmpmppmStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmmpmppmStage0CutData5 : List Cut := (bittt_node_rpmmpmppmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmmpmppmStage0CutBox5 : Box := [((mkRat (693303) 1000000), (mkRat (445173) 500000)), ((mkRat (232257) 500000), 1), ((mkRat (93) 1000), (mkRat (61449) 250000)), ((mkRat (279) 1000), (mkRat (95683) 250000)), ((mkRat (81813) 500000), (mkRat (8172) 15625)), ((mkRat (51761) 500000), (mkRat (318929) 1000000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (439269) 500000), 1), ((mkRat (75011) 100000), (mkRat (845811) 1000000)), ((mkRat (389211) 500000), (mkRat (441077) 500000)), ((mkRat (451861) 500000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmppmStage0Cut5_checked : fastRefineBox (bittt_node_rpmmpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppmStage0CutBox4 bittt_node_rpmmpmppmStage0CutData5 = some bittt_node_rpmmpmppmStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmmpmppmStage0CutData6 : List Cut := (bittt_node_rpmmpmppmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmmpmppmStage0CutBox6 : Box := [((mkRat (693303) 1000000), (mkRat (445173) 500000)), ((mkRat (232257) 500000), 1), ((mkRat (93) 1000), (mkRat (61449) 250000)), ((mkRat (279) 1000), (mkRat (95683) 250000)), ((mkRat (81813) 500000), (mkRat (8172) 15625)), ((mkRat (51761) 500000), (mkRat (318929) 1000000)), ((mkRat (104453) 1000000), (mkRat (64277) 200000)), ((mkRat (36649) 125000), (mkRat (54267) 62500)), ((mkRat (439269) 500000), 1), ((mkRat (75011) 100000), (mkRat (845811) 1000000)), ((mkRat (389211) 500000), (mkRat (441077) 500000)), ((mkRat (451861) 500000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmppmStage0Cut6_checked : fastRefineBox (bittt_node_rpmmpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppmStage0CutBox5 bittt_node_rpmmpmppmStage0CutData6 = some bittt_node_rpmmpmppmStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmmpmppmStage0CutData7 : List Cut := (bittt_node_rpmmpmppmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmmpmppmStage0CutBox7 : Box := [((mkRat (693303) 1000000), (mkRat (445173) 500000)), ((mkRat (232257) 500000), 1), ((mkRat (93) 1000), (mkRat (61449) 250000)), ((mkRat (279) 1000), (mkRat (95683) 250000)), ((mkRat (81813) 500000), (mkRat (8172) 15625)), ((mkRat (51761) 500000), (mkRat (318929) 1000000)), ((mkRat (104453) 1000000), (mkRat (312161) 1000000)), ((mkRat (36649) 125000), (mkRat (54267) 62500)), ((mkRat (439269) 500000), 1), ((mkRat (75011) 100000), (mkRat (845811) 1000000)), ((mkRat (389211) 500000), (mkRat (441077) 500000)), ((mkRat (451861) 500000), 1), ((mkRat (183801) 250000), (mkRat (54779) 62500)), ((mkRat (313381) 1000000), (mkRat (277547) 500000))]
theorem bittt_node_rpmmpmppmStage0Cut7_checked : fastRefineBox (bittt_node_rpmmpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppmStage0CutBox6 bittt_node_rpmmpmppmStage0CutData7 = some bittt_node_rpmmpmppmStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmmpmppmStage0CutData8 : List Cut := (bittt_node_rpmmpmppmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmmpmppmStage0CutBox8 : Box := [((mkRat (693303) 1000000), (mkRat (445173) 500000)), ((mkRat (232257) 500000), (mkRat (3639) 4000)), ((mkRat (93) 1000), (mkRat (61449) 250000)), ((mkRat (279) 1000), (mkRat (95683) 250000)), ((mkRat (81813) 500000), (mkRat (8172) 15625)), ((mkRat (17159) 100000), (mkRat (318929) 1000000)), ((mkRat (104453) 1000000), (mkRat (312161) 1000000)), ((mkRat (36649) 125000), (mkRat (54267) 62500)), ((mkRat (439269) 500000), 1), ((mkRat (75011) 100000), (mkRat (845811) 1000000)), ((mkRat (389211) 500000), (mkRat (441077) 500000)), ((mkRat (451861) 500000), 1), ((mkRat (183801) 250000), (mkRat (430257) 500000)), ((mkRat (23587) 62500), (mkRat (10481) 20000))]
theorem bittt_node_rpmmpmppmStage0Cut8_checked : fastRefineBox (bittt_node_rpmmpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppmStage0CutBox7 bittt_node_rpmmpmppmStage0CutData8 = some bittt_node_rpmmpmppmStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmmpmppmStage0CutData9 : List Cut := (bittt_node_rpmmpmppmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmmpmppmStage0CutBox9 : Box := [((mkRat (693303) 1000000), (mkRat (445173) 500000)), ((mkRat (232257) 500000), (mkRat (3639) 4000)), ((mkRat (93) 1000), (mkRat (61449) 250000)), ((mkRat (279) 1000), (mkRat (95683) 250000)), ((mkRat (144091) 500000), (mkRat (480781) 1000000)), ((mkRat (17159) 100000), (mkRat (318929) 1000000)), ((mkRat (104453) 1000000), (mkRat (59829) 250000)), ((mkRat (8061) 15625), (mkRat (54267) 62500)), ((mkRat (439269) 500000), 1), ((mkRat (75011) 100000), (mkRat (845811) 1000000)), ((mkRat (389211) 500000), (mkRat (441077) 500000)), ((mkRat (451861) 500000), 1), ((mkRat (183801) 250000), (mkRat (430257) 500000)), ((mkRat (23587) 62500), (mkRat (10481) 20000))]
theorem bittt_node_rpmmpmppmStage0Cut9_checked : fastRefineBox (bittt_node_rpmmpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppmStage0CutBox8 bittt_node_rpmmpmppmStage0CutData9 = some bittt_node_rpmmpmppmStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmmpmppmStage0CutData10 : List Cut := (bittt_node_rpmmpmppmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmmpmppmStage0CutBox10 : Box := [((mkRat (693303) 1000000), (mkRat (445173) 500000)), ((mkRat (474929) 1000000), (mkRat (3639) 4000)), ((mkRat (93) 1000), (mkRat (61449) 250000)), ((mkRat (279) 1000), (mkRat (95683) 250000)), ((mkRat (289203) 1000000), (mkRat (480781) 1000000)), ((mkRat (234461) 1000000), (mkRat (318929) 1000000)), ((mkRat (104453) 1000000), (mkRat (59829) 250000)), ((mkRat (635183) 1000000), (mkRat (206431) 250000)), ((mkRat (439269) 500000), 1), ((mkRat (75011) 100000), (mkRat (845811) 1000000)), ((mkRat (389211) 500000), (mkRat (441077) 500000)), ((mkRat (451861) 500000), 1), ((mkRat (183801) 250000), (mkRat (430257) 500000)), ((mkRat (23587) 62500), (mkRat (10481) 20000))]
theorem bittt_node_rpmmpmppmStage0Cut10_checked : fastRefineBox (bittt_node_rpmmpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppmStage0CutBox9 bittt_node_rpmmpmppmStage0CutData10 = some bittt_node_rpmmpmppmStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmmpmppmStage0CutData11 : List Cut := (bittt_node_rpmmpmppmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmmpmppmStage0CutBox11 : Box := [((mkRat (693303) 1000000), (mkRat (445173) 500000)), ((mkRat (477737) 1000000), (mkRat (445173) 500000)), ((mkRat (93) 1000), (mkRat (61449) 250000)), ((mkRat (279) 1000), (mkRat (95683) 250000)), ((mkRat (289203) 1000000), (mkRat (480781) 1000000)), ((mkRat (234461) 1000000), (mkRat (318929) 1000000)), ((mkRat (104453) 1000000), (mkRat (59829) 250000)), ((mkRat (635183) 1000000), (mkRat (206431) 250000)), ((mkRat (439269) 500000), 1), ((mkRat (156451) 200000), (mkRat (845811) 1000000)), ((mkRat (389211) 500000), (mkRat (441077) 500000)), ((mkRat (451861) 500000), 1), ((mkRat (397927) 500000), (mkRat (430257) 500000)), ((mkRat (23587) 62500), (mkRat (109911) 250000))]
theorem bittt_node_rpmmpmppmStage0Cut11_checked : fastRefineBox (bittt_node_rpmmpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppmStage0CutBox10 bittt_node_rpmmpmppmStage0CutData11 = some bittt_node_rpmmpmppmStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmmpmppmStage0CutData12 : List Cut := (bittt_node_rpmmpmppmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmmpmppmStage0CutBox12 : Box := [((mkRat (728969) 1000000), (mkRat (445173) 500000)), ((mkRat (484477) 1000000), (mkRat (445173) 500000)), ((mkRat (104453) 1000000), (mkRat (108) 625)), ((mkRat (279) 1000), (mkRat (95683) 250000)), ((mkRat (289203) 1000000), (mkRat (480781) 1000000)), ((mkRat (234461) 1000000), (mkRat (318929) 1000000)), ((mkRat (104453) 1000000), (mkRat (59829) 250000)), ((mkRat (635183) 1000000), (mkRat (206431) 250000)), ((mkRat (439269) 500000), 1), ((mkRat (157153) 200000), (mkRat (845811) 1000000)), ((mkRat (389211) 500000), (mkRat (441077) 500000)), ((mkRat (451861) 500000), 1), ((mkRat (397927) 500000), (mkRat (430257) 500000)), ((mkRat (23587) 62500), (mkRat (109911) 250000))]
theorem bittt_node_rpmmpmppmStage0Cut12_checked : fastRefineBox (bittt_node_rpmmpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppmStage0CutBox11 bittt_node_rpmmpmppmStage0CutData12 = some bittt_node_rpmmpmppmStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmmpmppmStage0CutData13 : List Cut := (bittt_node_rpmmpmppmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmmpmppmStage0CutBox13 : Box := [((mkRat (728969) 1000000), (mkRat (445173) 500000)), ((mkRat (484477) 1000000), (mkRat (87659) 100000)), ((mkRat (104453) 1000000), (mkRat (108) 625)), ((mkRat (313361) 1000000), (mkRat (381111) 1000000)), ((mkRat (289203) 1000000), (mkRat (480781) 1000000)), ((mkRat (234461) 1000000), (mkRat (318929) 1000000)), ((mkRat (104453) 1000000), (mkRat (59829) 250000)), ((mkRat (635183) 1000000), (mkRat (206431) 250000)), ((mkRat (56927) 62500), 1), ((mkRat (157153) 200000), (mkRat (845811) 1000000)), ((mkRat (389211) 500000), (mkRat (174911) 200000)), ((mkRat (451861) 500000), 1), ((mkRat (397927) 500000), (mkRat (430257) 500000)), ((mkRat (23587) 62500), (mkRat (109911) 250000))]
theorem bittt_node_rpmmpmppmStage0Cut13_checked : fastRefineBox (bittt_node_rpmmpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppmStage0CutBox12 bittt_node_rpmmpmppmStage0CutData13 = some bittt_node_rpmmpmppmStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmmpmppmStage0CutData14 : List Cut := (bittt_node_rpmmpmppmStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmmpmppmStage0CutBox14 : Box := [((mkRat (728969) 1000000), (mkRat (445173) 500000)), ((mkRat (484477) 1000000), (mkRat (87659) 100000)), ((mkRat (104453) 1000000), (mkRat (108) 625)), ((mkRat (313361) 1000000), (mkRat (184373) 500000)), ((mkRat (289203) 1000000), (mkRat (480781) 1000000)), ((mkRat (234461) 1000000), (mkRat (318929) 1000000)), ((mkRat (104453) 1000000), (mkRat (59829) 250000)), ((mkRat (635183) 1000000), (mkRat (206431) 250000)), ((mkRat (188783) 200000), 1), ((mkRat (157153) 200000), (mkRat (417141) 500000)), ((mkRat (81917) 100000), (mkRat (174911) 200000)), ((mkRat (231941) 250000), 1), ((mkRat (397927) 500000), (mkRat (430257) 500000)), ((mkRat (23587) 62500), (mkRat (109911) 250000))]
theorem bittt_node_rpmmpmppmStage0Cut14_checked : fastRefineBox (bittt_node_rpmmpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppmStage0CutBox13 bittt_node_rpmmpmppmStage0CutData14 = some bittt_node_rpmmpmppmStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmmpmppmStage0CutData15 : List Cut := (bittt_node_rpmmpmppmStage0.coordinate.updates.drop 70).take 5
def bittt_node_rpmmpmppmStage0CutBox15 : Box := [((mkRat (728969) 1000000), (mkRat (101123) 125000)), ((mkRat (546933) 1000000), (mkRat (87659) 100000)), ((mkRat (104453) 1000000), (mkRat (108) 625)), ((mkRat (175309) 500000), (mkRat (184373) 500000)), ((mkRat (289203) 1000000), (mkRat (480781) 1000000)), ((mkRat (234461) 1000000), (mkRat (318929) 1000000)), ((mkRat (104453) 1000000), (mkRat (59829) 250000)), ((mkRat (635183) 1000000), (mkRat (206431) 250000)), ((mkRat (188783) 200000), 1), ((mkRat (157153) 200000), (mkRat (417141) 500000)), ((mkRat (81917) 100000), (mkRat (174911) 200000)), ((mkRat (956819) 1000000), 1), ((mkRat (397927) 500000), (mkRat (430257) 500000)), ((mkRat (23587) 62500), (mkRat (109911) 250000))]
theorem bittt_node_rpmmpmppmStage0Cut15_checked : fastRefineBox (bittt_node_rpmmpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppmStage0CutBox14 bittt_node_rpmmpmppmStage0CutData15 = some bittt_node_rpmmpmppmStage0CutBox15 := by
  decide +kernel

def bittt_node_rpmmpmppmStage0CutData16 : List Cut := (bittt_node_rpmmpmppmStage0.coordinate.updates.drop 75).take 5
def bittt_node_rpmmpmppmStage0CutBox16 : Box := [((mkRat (728969) 1000000), (mkRat (101123) 125000)), ((mkRat (546933) 1000000), (mkRat (87659) 100000)), ((mkRat (104453) 1000000), (mkRat (108) 625)), ((mkRat (175309) 500000), (mkRat (184373) 500000)), ((mkRat (89541) 200000), (mkRat (480781) 1000000)), ((mkRat (234461) 1000000), (mkRat (64693) 250000)), ((mkRat (37839) 250000), (mkRat (59829) 250000)), ((mkRat (635183) 1000000), (mkRat (170187) 250000)), ((mkRat (480259) 500000), 1), ((mkRat (157153) 200000), (mkRat (417141) 500000)), ((mkRat (81917) 100000), (mkRat (174911) 200000)), ((mkRat (956819) 1000000), 1), ((mkRat (397927) 500000), (mkRat (430257) 500000)), ((mkRat (23587) 62500), (mkRat (109911) 250000))]
theorem bittt_node_rpmmpmppmStage0Cut16_checked : fastRefineBox (bittt_node_rpmmpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppmStage0CutBox15 bittt_node_rpmmpmppmStage0CutData16 = some bittt_node_rpmmpmppmStage0CutBox16 := by
  decide +kernel

theorem bittt_node_rpmmpmppmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0.coordinate.updates = some bittt_node_rpmmpmppmStage0.coordinate.final := by
  let chunks := bittt_node_rpmmpmppmStage0CutData1 ++ (bittt_node_rpmmpmppmStage0CutData2 ++ (bittt_node_rpmmpmppmStage0CutData3 ++ (bittt_node_rpmmpmppmStage0CutData4 ++ (bittt_node_rpmmpmppmStage0CutData5 ++ (bittt_node_rpmmpmppmStage0CutData6 ++ (bittt_node_rpmmpmppmStage0CutData7 ++ (bittt_node_rpmmpmppmStage0CutData8 ++ (bittt_node_rpmmpmppmStage0CutData9 ++ (bittt_node_rpmmpmppmStage0CutData10 ++ (bittt_node_rpmmpmppmStage0CutData11 ++ (bittt_node_rpmmpmppmStage0CutData12 ++ (bittt_node_rpmmpmppmStage0CutData13 ++ (bittt_node_rpmmpmppmStage0CutData14 ++ (bittt_node_rpmmpmppmStage0CutData15 ++ (bittt_node_rpmmpmppmStage0CutData16)))))))))))))))
  have hUpdates : chunks = bittt_node_rpmmpmppmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmmpmppmStage0CutBox16 = bittt_node_rpmmpmppmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmmpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppmStage0Input updates = some bittt_node_rpmmpmppmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmmpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmmpmppmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmmpmppmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmmpmppmStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmmpmppmStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmmpmppmStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmmpmppmStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmmpmppmStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmmpmppmStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmmpmppmStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmmpmppmStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmmpmppmStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmmpmppmStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmmpmppmStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmmpmppmStage0Cut14_checked (fastRefineBox_compose bittt_node_rpmmpmppmStage0Cut15_checked (bittt_node_rpmmpmppmStage0Cut16_checked)))))))))))))))))

theorem bittt_node_rpmmpmppmStage0Coordinate_checked :
    bittt_node_rpmmpmppmStage0.coordinate.check .bittt bittt_node_rpmmpmppmStage0Input bittt_node_rpmmpmppmStage0Facts6 bittt_node_rpmmpmppmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmppmStage0Factors_checked bittt_node_rpmmpmppmStage0Cuts_checked

theorem bittt_node_rpmmpmppmStage0_checked : bittt_node_rpmmpmppmStage0.check .bittt bittt_node_rpmmpmppmStage0Input (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmppmStage0Signs_checked bittt_node_rpmmpmppmStage0Area_checked (bittt_node_rpmmpmppmStage0Records_eq ▸ bittt_node_rpmmpmppmStage0Coordinate_checked)

theorem bittt_node_rpmmpmppmEnd_checked : bittt_node_rpmmpmppmEnd.check .bittt [((mkRat (170789) 500000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))] (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  apply CoordinateLeaf.check_of_parts bittt_node_rpmmpmppmStage0_checked
  decide +kernel

def bittt_node_rpmmpmppm : Branch :=
  .coordinateEnd bittt_node_rpmmpmppmEnd

theorem bittt_node_rpmmpmppm_checked : bittt_node_rpmmpmppm.check .bittt [((mkRat (170789) 500000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))] (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  change bittt_node_rpmmpmppmEnd.check .bittt [((mkRat (170789) 500000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))] (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true
  rw [bittt_node_rpmmpmppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
