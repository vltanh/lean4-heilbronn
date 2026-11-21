module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmmpmmppmmmpmm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmmpmmppmmmpmmStage0 : Stage :=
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
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 2, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨5, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .plucker ⟨2, 0, 4, 6, 9⟩ ((2, 6, 9), false)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (120409) 250000))),
    (.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (118428671) 500000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .unit, (1)),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 5) true .box, ((mkRat (96423) 250000))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (101769149) 125000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (38532959) 50000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (66356153) 113375000))),
    (.cap (1, 2, 4) true .box, ((mkRat (66356153) 113375000))),
    (.cap (1, 2, 8) true .box, ((mkRat (229553719) 250000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (124226149) 226750000))),
    (.cap (1, 3, 8) true .box, ((mkRat (418087277) 500000000))),
    (.cap (1, 4, 5) false .box, ((mkRat (10622190697) 22675000000))),
    (.cap (1, 5, 8) true .box, ((mkRat (19302852751) 25000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (96157317857) 226750000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (9557524661) 12500000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (17267873251) 25000000000)))], #[⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 16, 5, 11, 61], ⟨areaIndex (0, 2, 8), true, ((mkRat (512011) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [11, 18, 9, 22, 62], ⟨areaIndex (0, 5, 8), true, ((mkRat (13893) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 6⟩), [27, 1, 29, 0, 64], ⟨areaIndex (0, 1, 6), true, ((mkRat (93403) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 5, 8⟩), [30, 31, 28, 33, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (6721) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [79, 9, 28, 8, 55], ⟨areaIndex (3, 4, 5), true, ((mkRat (246319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [37, 8, 42, 4, 62], ⟨areaIndex (2, 3, 4), true, ((mkRat (319) 2500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [81, 17, 44, 5, 61], ⟨areaIndex (2, 4, 9), true, ((mkRat (12627) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [39, 14, 48, 5, 63], ⟨areaIndex (2, 4, 6), true, ((mkRat (94971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 5, 8⟩), [43, 31, 80, 33, 75], ⟨areaIndex (1, 3, 4), true, ((mkRat (145861) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [25, 9, 31, 4, 26, 8, 55], ⟨areaIndex (2, 4, 5), true, ((mkRat (129833) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 4 5 6), [48, 1, 35, 8, 32, 9, 69], ⟨areaIndex (0, 3, 6), true, ((mkRat (64523) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [24, 20, 29, 76, 27, 11, 57], ⟨areaIndex (2, 3, 6), true, ((mkRat (31311) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 5 6), [28, 20, 35, 11, 29, 77, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (57147) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [13, 27, 48, 0, 14, 26, 65], ⟨areaIndex (0, 5, 6), true, ((mkRat (135641) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [42, 78, 15, 29, 10, 32, 61], ⟨areaIndex (1, 6, 7), true, ((mkRat (35963) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [42, 6, 15, 36, 10, 85, 61], ⟨areaIndex (2, 5, 7), true, ((mkRat (127817) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [43, 6, 16, 36, 11, 85, 61], ⟨areaIndex (2, 5, 8), true, ((mkRat (35809) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [42, 7, 15, 87, 10, 83, 61], ⟨areaIndex (2, 6, 7), true, ((mkRat (42969) 200000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 6), [29, 16, 86, 33, 78, 43, 55], ⟨areaIndex (4, 6, 8), true, ((mkRat (108069) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [88, 9, 89], ⟨areaIndex (0, 3, 6), true, ((mkRat (68587) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [48, 14, 89], ⟨areaIndex (0, 4, 5), true, ((mkRat (321641) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [94, 14, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (294069) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [87, 27, 29], ⟨areaIndex (1, 2, 3), true, ((mkRat (68511) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [93, 27, 90], ⟨areaIndex (1, 2, 7), true, ((mkRat (451697) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [88, 29, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (150147) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [82, 41, 50], ⟨areaIndex (2, 4, 7), true, ((mkRat (35877) 125000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 4, 1) true)) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (1023) 1000)⟩, [98, 65], ⟨areaIndex (2, 3, 4), true, ((mkRat (146571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [55, 100, 9, 3, 2, 61], ⟨areaIndex (0, 4, 5), false, ((mkRat (59281) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [55, 100, 9, 3, 56, 67], ⟨areaIndex (1, 4, 5), false, ((mkRat (28327) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [55, 100, 9, 3, 8, 84], ⟨areaIndex (3, 4, 5), true, ((mkRat (66307) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [55, 100, 9, 3, 17, 34, 44], ⟨areaIndex (4, 5, 9), true, ((mkRat (74427) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [55, 29, 95, 78, 97, 33, 43], ⟨areaIndex (4, 6, 8), true, ((mkRat (29289) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [55, 29, 95, 78, 17, 34, 44], ⟨areaIndex (4, 6, 9), true, ((mkRat (55149) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [59, 85, 96, 6, 12, 38, 44], ⟨areaIndex (3, 5, 9), true, ((mkRat (29287) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [61, 105, 96, 9, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (47639) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 3, false⟩, [61, 105, 96, 9, 55, 84], ⟨areaIndex (1, 3, 5), false, ((mkRat (568059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [61, 105, 96, 9, 61], ⟨areaIndex (3, 4, 5), false, ((mkRat (57671) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [103, 48, 89, 14, 5, 85], ⟨areaIndex (2, 4, 6), true, ((mkRat (64621) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [103, 48, 89, 14, 12, 44, 109], ⟨areaIndex (3, 6, 9), true, ((mkRat (7873) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 0, 2, true⟩, [64, 87, 29, 27, 54, 58], ⟨areaIndex (0, 2, 6), false, ((mkRat (186537) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 0, 3, true⟩, [64, 87, 29, 27, 55, 4], ⟨areaIndex (0, 3, 6), false, ((mkRat (667427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 3, 8, true⟩, [64, 87, 29, 27, 68, 71], ⟨areaIndex (3, 6, 8), false, ((mkRat (25513) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [104, 48, 35, 32, 1, 8, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (369201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 7, false⟩, [104, 48, 35, 32, 99, 101, 91], ⟨areaIndex (2, 6, 7), true, ((mkRat (226941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 5, true⟩, [104, 48, 35, 32, 100, 105], ⟨areaIndex (3, 5, 6), true, ((mkRat (116041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [72, 50, 46, 44, 29, 32, 90], ⟨areaIndex (1, 6, 9), true, ((mkRat (99607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [72, 50, 46, 44, 87, 113, 119], ⟨areaIndex (2, 6, 9), true, ((mkRat (36371) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [73, 51, 47, 44, 36, 85, 92], ⟨areaIndex (2, 5, 9), true, ((mkRat (13039) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [117, 53, 47, 114, 84, 32, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (100707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [74, 52, 50, 106, 102, 36, 37], ⟨areaIndex (2, 3, 9), true, ((mkRat (19903) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [98, 65], ⟨areaIndex (2, 3, 4), true, ((mkRat (37439) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 5), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 5, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 5) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 3, 5) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (3, 4, 5) true .box), ((mkRat (73181995571) 113375000000))⟩⟩) ⟨areaIndex (1, 4, 5), areaIndex (1, 3, 5), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [31, 111], ⟨areaIndex (1, 3, 4), true, ((mkRat (156187) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [109, 9, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (75787) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [107, 14, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (66489) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [108, 14, 21], ⟨areaIndex (0, 4, 9), true, ((mkRat (148149) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [113, 27, 32], ⟨areaIndex (1, 2, 4), true, ((mkRat (157621) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [122, 27, 121], ⟨areaIndex (1, 2, 9), true, ((mkRat (338091) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [120, 29, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (302041) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 129, 5, 11, 61], ⟨areaIndex (0, 2, 8), true, ((mkRat (20681) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [127, 9, 133, 8, 55], ⟨areaIndex (3, 4, 5), true, ((mkRat (267653) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [126, 130, 44, 5, 61], ⟨areaIndex (2, 4, 9), true, ((mkRat (60527) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [135, 14, 48, 8, 103], ⟨areaIndex (3, 4, 6), true, ((mkRat (173463) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [48, 4, 40, 8, 113, 9, 116], ⟨areaIndex (2, 4, 5), true, ((mkRat (147743) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [98, 20, 29, 134, 27, 11, 57], ⟨areaIndex (2, 3, 6), true, ((mkRat (20473) 125000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [96, 27, 48, 0, 14, 26, 65], ⟨areaIndex (0, 5, 6), true, ((mkRat (8901) 62500))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [135, 27, 48, 98, 137, 26, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (124523) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [8, 35, 96, 29, 9, 32, 112], ⟨areaIndex (0, 1, 6), true, ((mkRat (202009) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [43, 142, 129, 29, 11, 32, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (19143) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [43, 110, 129, 36, 11, 138, 61], ⟨areaIndex (2, 5, 8), true, ((mkRat (161429) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [48, 14, 140], ⟨areaIndex (0, 4, 5), true, ((mkRat (10263) 31250))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [139, 27, 29], ⟨areaIndex (1, 2, 3), true, ((mkRat (43723) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [141, 29, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (310523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [55, 147, 9, 3, 2, 61], ⟨areaIndex (0, 4, 5), false, ((mkRat (58267) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [55, 147, 9, 3, 56, 67], ⟨areaIndex (1, 4, 5), false, ((mkRat (90349) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [55, 147, 9, 3, 8, 127], ⟨areaIndex (3, 4, 5), true, ((mkRat (274761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [55, 147, 9, 3, 130, 124, 44], ⟨areaIndex (4, 5, 9), true, ((mkRat (31369) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [55, 29, 118, 142, 129, 33, 43], ⟨areaIndex (4, 6, 8), true, ((mkRat (76421) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [55, 29, 118, 142, 130, 124, 44], ⟨areaIndex (4, 6, 9), true, ((mkRat (1793) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [115, 40, 140, 110, 128, 125, 114], ⟨areaIndex (3, 5, 9), true, ((mkRat (128273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [61, 150, 145, 9, 1, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (238633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [61, 150, 145, 9, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (47957) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [61, 150, 145, 9, 61], ⟨areaIndex (3, 4, 5), false, ((mkRat (113987) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [148, 48, 140, 14, 59, 60], ⟨areaIndex (0, 2, 6), false, ((mkRat (742341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [148, 48, 140, 14, 5, 138], ⟨areaIndex (2, 4, 6), true, ((mkRat (2687) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [148, 48, 140, 14, 128, 44, 154], ⟨areaIndex (3, 6, 9), true, ((mkRat (132171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [149, 48, 35, 32, 1, 8, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (37011) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [149, 48, 35, 32, 146, 126, 36], ⟨areaIndex (2, 3, 6), true, ((mkRat (33051) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 9, false⟩, [149, 48, 35, 32, 132, 136, 123], ⟨areaIndex (2, 6, 9), true, ((mkRat (77943) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [73, 51, 47, 44, 29, 32, 143], ⟨areaIndex (1, 6, 9), true, ((mkRat (50407) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [73, 51, 47, 44, 36, 138, 144], ⟨areaIndex (2, 5, 9), true, ((mkRat (109003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [117, 53, 47, 160, 127, 32, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (102213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [74, 52, 50, 151, 126, 36, 37], ⟨areaIndex (2, 3, 9), true, ((mkRat (104457) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [146, 65], ⟨areaIndex (2, 3, 4), true, ((mkRat (95573) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [131, 64], ⟨areaIndex (1, 3, 4), true, ((mkRat (172269) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [154, 9, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (314273) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [152, 14, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (169421) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [153, 14, 21], ⟨areaIndex (0, 4, 9), true, ((mkRat (18797) 62500))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [162, 27, 29], ⟨areaIndex (1, 2, 3), true, ((mkRat (70251) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [159, 27, 32], ⟨areaIndex (1, 2, 4), true, ((mkRat (6407) 20000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [163, 27, 164], ⟨areaIndex (1, 2, 9), true, ((mkRat (3497) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [169, 9, 147, 8, 55], ⟨areaIndex (3, 4, 5), true, ((mkRat (276257) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [168, 172, 44, 5, 61], ⟨areaIndex (2, 4, 9), true, ((mkRat (61547) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [176, 14, 48, 8, 148], ⟨areaIndex (3, 4, 6), true, ((mkRat (35571) 200000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [48, 4, 40, 8, 159, 9, 116], ⟨areaIndex (2, 4, 5), true, ((mkRat (74227) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [145, 27, 48, 0, 14, 26, 65], ⟨areaIndex (0, 5, 6), true, ((mkRat (143493) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [20, 175, 53, 0, 23, 27, 66], ⟨areaIndex (0, 6, 9), true, ((mkRat (93619) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [176, 27, 48, 173, 178, 26, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (127971) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [8, 35, 145, 29, 9, 32, 157], ⟨areaIndex (0, 1, 6), true, ((mkRat (51379) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [43, 183, 171, 29, 11, 32, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (154731) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [43, 156, 171, 36, 11, 179, 61], ⟨areaIndex (2, 5, 8), true, ((mkRat (81353) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [48, 14, 180], ⟨areaIndex (0, 4, 5), true, ((mkRat (329493) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [153, 14, 181], ⟨areaIndex (0, 4, 9), true, ((mkRat (301371) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [182, 29, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (313971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [55, 188, 9, 155, 2, 61], ⟨areaIndex (0, 4, 5), false, ((mkRat (579251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [55, 188, 9, 155, 56, 67], ⟨areaIndex (1, 4, 5), false, ((mkRat (451243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [55, 188, 9, 155, 8, 169], ⟨areaIndex (3, 4, 5), true, ((mkRat (139573) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [55, 188, 9, 155, 187, 166, 44], ⟨areaIndex (4, 5, 9), true, ((mkRat (159279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [55, 29, 161, 183, 171, 33, 43], ⟨areaIndex (4, 6, 8), true, ((mkRat (154089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [55, 29, 161, 183, 187, 166, 44], ⟨areaIndex (4, 6, 9), true, ((mkRat (28947) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [158, 40, 180, 156, 170, 167, 160], ⟨areaIndex (3, 5, 9), true, ((mkRat (134323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [61, 191, 186, 9, 1, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (239387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [61, 191, 186, 9, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (19203) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [61, 191, 186, 9, 61], ⟨areaIndex (3, 4, 5), false, ((mkRat (284429) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [189, 48, 180, 14, 59, 60], ⟨areaIndex (0, 2, 6), false, ((mkRat (37041) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [189, 48, 180, 14, 5, 179], ⟨areaIndex (2, 4, 6), true, ((mkRat (135257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [189, 48, 180, 14, 170, 44, 195], ⟨areaIndex (3, 6, 9), true, ((mkRat (3379) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [190, 48, 35, 32, 1, 8, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (185209) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [190, 48, 35, 32, 173, 168, 36], ⟨areaIndex (2, 3, 6), true, ((mkRat (166453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 9, false⟩, [190, 48, 35, 32, 175, 177, 165], ⟨areaIndex (2, 6, 9), true, ((mkRat (80757) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [73, 51, 47, 44, 29, 32, 184], ⟨areaIndex (1, 6, 9), true, ((mkRat (5051) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [73, 51, 47, 44, 36, 179, 185], ⟨areaIndex (2, 5, 9), true, ((mkRat (54631) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [117, 53, 47, 201, 169, 32, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (52279) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [74, 52, 50, 192, 168, 36, 37], ⟨areaIndex (2, 3, 9), true, ((mkRat (104937) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [173, 65], ⟨areaIndex (2, 3, 4), true, ((mkRat (191949) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [174, 64], ⟨areaIndex (1, 3, 4), true, ((mkRat (175061) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [195, 9, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (320323) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [193, 14, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (340089) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [194, 14, 181], ⟨areaIndex (0, 4, 9), true, ((mkRat (302407) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [203, 27, 29], ⟨areaIndex (1, 2, 3), true, ((mkRat (352453) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [200, 27, 32], ⟨areaIndex (1, 2, 4), true, ((mkRat (321257) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [204, 27, 205], ⟨areaIndex (1, 2, 9), true, ((mkRat (177767) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [210, 9, 188, 8, 55], ⟨areaIndex (3, 4, 5), true, ((mkRat (139703) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [209, 213, 44, 5, 61], ⟨areaIndex (2, 4, 9), true, ((mkRat (61829) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [217, 14, 48, 8, 189], ⟨areaIndex (3, 4, 6), true, ((mkRat (179411) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [48, 4, 40, 8, 200, 9, 116], ⟨areaIndex (2, 4, 5), true, ((mkRat (148581) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [186, 27, 48, 0, 14, 26, 65], ⟨areaIndex (0, 5, 6), true, ((mkRat (8979) 62500))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [20, 216, 53, 0, 23, 27, 66], ⟨areaIndex (0, 6, 9), true, ((mkRat (9421) 100000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [217, 27, 48, 214, 219, 26, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (128909) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [8, 35, 186, 29, 9, 32, 198], ⟨areaIndex (0, 1, 6), true, ((mkRat (206081) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [43, 224, 212, 29, 11, 32, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (155007) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [43, 197, 212, 36, 11, 220, 61], ⟨areaIndex (2, 5, 8), true, ((mkRat (8147) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [48, 14, 221], ⟨areaIndex (0, 4, 5), true, ((mkRat (5151) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [194, 14, 222], ⟨areaIndex (0, 4, 9), true, ((mkRat (151499) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [223, 29, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (314909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [55, 229, 9, 196, 2, 61], ⟨areaIndex (0, 4, 5), false, ((mkRat (289161) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [55, 229, 9, 196, 56, 67], ⟨areaIndex (1, 4, 5), false, ((mkRat (451107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [55, 229, 9, 196, 8, 210], ⟨areaIndex (3, 4, 5), true, ((mkRat (4378) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [55, 229, 9, 196, 228, 207, 44], ⟨areaIndex (4, 5, 9), true, ((mkRat (32041) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [55, 29, 202, 224, 212, 33, 43], ⟨areaIndex (4, 6, 8), true, ((mkRat (15431) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [55, 29, 202, 224, 228, 207, 44], ⟨areaIndex (4, 6, 9), true, ((mkRat (116811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [199, 40, 221, 197, 211, 208, 201], ⟨areaIndex (3, 5, 9), true, ((mkRat (33973) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [61, 232, 227, 9, 1, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (239507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [61, 232, 227, 9, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (96031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [61, 232, 227, 9, 61], ⟨areaIndex (3, 4, 5), false, ((mkRat (568687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [230, 48, 221, 14, 59, 60], ⟨areaIndex (0, 2, 6), false, ((mkRat (185101) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [230, 48, 221, 14, 5, 220], ⟨areaIndex (2, 4, 6), true, ((mkRat (27099) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [230, 48, 221, 14, 211, 44, 236], ⟨areaIndex (3, 6, 9), true, ((mkRat (136453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [231, 48, 35, 32, 1, 8, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (185251) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [231, 48, 35, 32, 214, 209, 36], ⟨areaIndex (2, 3, 6), true, ((mkRat (166887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 9, false⟩, [231, 48, 35, 32, 216, 218, 206], ⟨areaIndex (2, 6, 9), true, ((mkRat (163001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [73, 51, 47, 44, 29, 32, 225], ⟨areaIndex (1, 6, 9), true, ((mkRat (1579) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [73, 51, 47, 44, 36, 220, 226], ⟨areaIndex (2, 5, 9), true, ((mkRat (109309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [117, 53, 47, 242, 210, 32, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (20993) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [74, 52, 50, 233, 209, 36, 37], ⟨areaIndex (2, 3, 9), true, ((mkRat (21007) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [214, 65], ⟨areaIndex (2, 3, 4), true, ((mkRat (48151) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [215, 64], ⟨areaIndex (1, 3, 4), true, ((mkRat (43889) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [236, 9, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (80473) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [234, 14, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (34031) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [235, 14, 222], ⟨areaIndex (0, 4, 9), true, ((mkRat (304021) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [244, 27, 29], ⟨areaIndex (1, 2, 3), true, ((mkRat (352887) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [241, 27, 32], ⟨areaIndex (1, 2, 4), true, ((mkRat (64299) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [245, 27, 246], ⟨areaIndex (1, 2, 9), true, ((mkRat (357057) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [251, 9, 229, 8, 55], ⟨areaIndex (3, 4, 5), true, ((mkRat (140119) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [250, 254, 44, 5, 61], ⟨areaIndex (2, 4, 9), true, ((mkRat (124171) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [258, 14, 48, 8, 230], ⟨areaIndex (3, 4, 6), true, ((mkRat (179833) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [48, 4, 40, 8, 241, 9, 116], ⟨areaIndex (2, 4, 5), true, ((mkRat (74307) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [227, 27, 48, 0, 14, 26, 65], ⟨areaIndex (0, 5, 6), true, ((mkRat (143691) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [20, 257, 53, 0, 23, 27, 66], ⟨areaIndex (0, 6, 9), true, ((mkRat (18873) 200000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [258, 27, 48, 255, 260, 26, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (129177) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [8, 35, 227, 29, 9, 32, 239], ⟨areaIndex (0, 1, 6), true, ((mkRat (206171) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [43, 265, 253, 29, 11, 32, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (155053) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [43, 238, 253, 36, 11, 261, 61], ⟨areaIndex (2, 5, 8), true, ((mkRat (162989) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [48, 14, 262], ⟨areaIndex (0, 4, 5), true, ((mkRat (329691) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [235, 14, 263], ⟨areaIndex (0, 4, 9), true, ((mkRat (19011) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [264, 29, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (315177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [55, 270, 9, 237, 2, 61], ⟨areaIndex (0, 4, 5), false, ((mkRat (72257) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [55, 270, 9, 237, 56, 67], ⟨areaIndex (1, 4, 5), false, ((mkRat (112767) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [55, 270, 9, 237, 8, 251], ⟨areaIndex (3, 4, 5), true, ((mkRat (280463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [55, 270, 9, 237, 269, 248, 44], ⟨areaIndex (4, 5, 9), true, ((mkRat (16067) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [55, 29, 243, 265, 253, 33, 43], ⟨areaIndex (4, 6, 8), true, ((mkRat (154347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [55, 29, 243, 265, 269, 248, 44], ⟨areaIndex (4, 6, 9), true, ((mkRat (7317) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [240, 40, 262, 238, 252, 249, 242], ⟨areaIndex (3, 5, 9), true, ((mkRat (34087) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [61, 273, 268, 9, 1, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (119763) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [61, 273, 268, 9, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (96033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [61, 273, 268, 9, 61], ⟨areaIndex (3, 4, 5), false, ((mkRat (28433) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [271, 48, 262, 14, 59, 60], ⟨areaIndex (0, 2, 6), false, ((mkRat (185071) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [271, 48, 262, 14, 5, 261], ⟨areaIndex (2, 4, 6), true, ((mkRat (135563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [271, 48, 262, 14, 252, 44, 277], ⟨areaIndex (3, 6, 9), true, ((mkRat (136799) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [272, 48, 35, 32, 1, 8, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (185263) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [272, 48, 35, 32, 255, 250, 36], ⟨areaIndex (2, 3, 6), true, ((mkRat (83559) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 9, false⟩, [272, 48, 35, 32, 257, 259, 247], ⟨areaIndex (2, 6, 9), true, ((mkRat (163453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [73, 51, 47, 44, 29, 32, 266], ⟨areaIndex (1, 6, 9), true, ((mkRat (50531) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [73, 51, 47, 44, 36, 261, 267], ⟨areaIndex (2, 5, 9), true, ((mkRat (109319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [117, 53, 47, 283, 251, 32, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (105037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [74, 52, 50, 274, 250, 36, 37], ⟨areaIndex (2, 3, 9), true, ((mkRat (21023) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [255, 65], ⟨areaIndex (2, 3, 4), true, ((mkRat (192841) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [256, 64], ⟨areaIndex (1, 3, 4), true, ((mkRat (87843) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [277, 9, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (80587) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [275, 14, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (340347) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [276, 14, 263], ⟨areaIndex (0, 4, 9), true, ((mkRat (304437) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [285, 27, 29], ⟨areaIndex (1, 2, 3), true, ((mkRat (176559) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [282, 27, 32], ⟨areaIndex (1, 2, 4), true, ((mkRat (321563) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [286, 27, 287], ⟨areaIndex (1, 2, 9), true, ((mkRat (71503) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [292, 9, 270, 8, 55], ⟨areaIndex (3, 4, 5), true, ((mkRat (11219) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [291, 295, 44, 5, 61], ⟨areaIndex (2, 4, 9), true, ((mkRat (4973) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [299, 14, 48, 8, 271], ⟨areaIndex (3, 4, 6), true, ((mkRat (89977) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [48, 4, 40, 8, 282, 9, 116], ⟨areaIndex (2, 4, 5), true, ((mkRat (9289) 62500))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [268, 27, 48, 0, 14, 26, 65], ⟨areaIndex (0, 5, 6), true, ((mkRat (28739) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [20, 298, 53, 0, 23, 27, 66], ⟨areaIndex (0, 6, 9), true, ((mkRat (94411) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [299, 27, 48, 296, 301, 26, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (129271) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [8, 35, 268, 29, 9, 32, 280], ⟨areaIndex (0, 1, 6), true, ((mkRat (41237) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [43, 306, 294, 29, 11, 32, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (155061) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [43, 279, 294, 36, 11, 302, 61], ⟨areaIndex (2, 5, 8), true, ((mkRat (163) 1000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [48, 14, 303], ⟨areaIndex (0, 4, 5), true, ((mkRat (65939) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [276, 14, 304], ⟨areaIndex (0, 4, 9), true, ((mkRat (304483) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [305, 29, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (315271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [55, 311, 9, 278, 2, 61], ⟨areaIndex (0, 4, 5), false, ((mkRat (577963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [55, 311, 9, 278, 56, 67], ⟨areaIndex (1, 4, 5), false, ((mkRat (225527) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [55, 311, 9, 278, 8, 292], ⟨areaIndex (3, 4, 5), true, ((mkRat (280553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [55, 311, 9, 278, 310, 289, 44], ⟨areaIndex (4, 5, 9), true, ((mkRat (160793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [55, 29, 284, 306, 294, 33, 43], ⟨areaIndex (4, 6, 8), true, ((mkRat (154353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [55, 29, 284, 306, 310, 289, 44], ⟨areaIndex (4, 6, 9), true, ((mkRat (117127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [281, 40, 303, 279, 293, 290, 283], ⟨areaIndex (3, 5, 9), true, ((mkRat (27303) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [61, 314, 309, 9, 1, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (239529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [61, 314, 309, 9, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (48017) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [61, 314, 309, 9, 61], ⟨areaIndex (3, 4, 5), false, ((mkRat (35541) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [312, 48, 303, 14, 59, 60], ⟨areaIndex (0, 2, 6), false, ((mkRat (370121) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [312, 48, 303, 14, 5, 302], ⟨areaIndex (2, 4, 6), true, ((mkRat (67793) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [312, 48, 303, 14, 293, 44, 318], ⟨areaIndex (3, 6, 9), true, ((mkRat (68453) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [313, 48, 35, 32, 1, 8, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (74107) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [313, 48, 35, 32, 296, 291, 36], ⟨areaIndex (2, 3, 6), true, ((mkRat (167217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 9, false⟩, [313, 48, 35, 32, 298, 300, 288], ⟨areaIndex (2, 6, 9), true, ((mkRat (81793) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [73, 51, 47, 44, 29, 32, 307], ⟨areaIndex (1, 6, 9), true, ((mkRat (101063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [73, 51, 47, 44, 36, 302, 308], ⟨areaIndex (2, 5, 9), true, ((mkRat (54661) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [117, 53, 47, 324, 292, 32, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (3283) 31250))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [74, 52, 50, 315, 291, 36, 37], ⟨areaIndex (2, 3, 9), true, ((mkRat (105143) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [296, 65], ⟨areaIndex (2, 3, 4), true, ((mkRat (192967) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [297, 64], ⟨areaIndex (1, 3, 4), true, ((mkRat (43931) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [318, 9, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (64503) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [316, 14, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (340353) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [317, 14, 304], ⟨areaIndex (0, 4, 9), true, ((mkRat (152269) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [326, 27, 29], ⟨areaIndex (1, 2, 3), true, ((mkRat (353217) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [323, 27, 32], ⟨areaIndex (1, 2, 4), true, ((mkRat (160793) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [327, 27, 328], ⟨areaIndex (1, 2, 9), true, ((mkRat (357649) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [333, 9, 311, 8, 55], ⟨areaIndex (3, 4, 5), true, ((mkRat (280557) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [332, 336, 44, 5, 61], ⟨areaIndex (2, 4, 9), true, ((mkRat (124383) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [340, 14, 48, 8, 312], ⟨areaIndex (3, 4, 6), true, ((mkRat (44999) 250000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [48, 4, 40, 8, 323, 9, 116], ⟨areaIndex (2, 4, 5), true, ((mkRat (148627) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [309, 27, 48, 0, 14, 26, 65], ⟨areaIndex (0, 5, 6), true, ((mkRat (8981) 62500))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [20, 339, 53, 0, 23, 27, 66], ⟨areaIndex (0, 6, 9), true, ((mkRat (3777) 40000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [340, 27, 48, 337, 342, 26, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (64653) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [8, 35, 309, 29, 9, 32, 321], ⟨areaIndex (0, 1, 6), true, ((mkRat (206187) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [43, 347, 335, 29, 11, 32, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (77531) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [43, 320, 335, 36, 11, 343, 61], ⟨areaIndex (2, 5, 8), true, ((mkRat (163003) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [48, 14, 344], ⟨areaIndex (0, 4, 5), true, ((mkRat (10303) 31250))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [317, 14, 345], ⟨areaIndex (0, 4, 9), true, ((mkRat (38069) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [346, 29, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (157653) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [55, 352, 9, 319, 2, 61], ⟨areaIndex (0, 4, 5), false, ((mkRat (72241) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [55, 352, 9, 319, 56, 67], ⟨areaIndex (1, 4, 5), false, ((mkRat (451049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [55, 352, 9, 319, 8, 333], ⟨areaIndex (3, 4, 5), true, ((mkRat (140293) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [55, 352, 9, 319, 351, 330, 44], ⟨areaIndex (4, 5, 9), true, ((mkRat (20103) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [55, 29, 325, 347, 335, 33, 43], ⟨areaIndex (4, 6, 8), true, ((mkRat (77177) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [55, 29, 325, 347, 351, 330, 44], ⟨areaIndex (4, 6, 9), true, ((mkRat (117141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [322, 40, 344, 320, 334, 331, 324], ⟨areaIndex (3, 5, 9), true, ((mkRat (136573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [61, 355, 350, 9, 61], ⟨areaIndex (3, 4, 5), false, ((mkRat (113731) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [353, 48, 344, 14, 59, 60], ⟨areaIndex (0, 2, 6), false, ((mkRat (740227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [353, 48, 344, 14, 5, 343], ⟨areaIndex (2, 4, 6), true, ((mkRat (27119) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [353, 48, 344, 14, 8, 355], ⟨areaIndex (3, 4, 6), true, ((mkRat (180011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [353, 48, 344, 14, 334, 44, 359], ⟨areaIndex (3, 6, 9), true, ((mkRat (27389) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [354, 48, 35, 32, 1, 8, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (185269) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [354, 48, 35, 32, 337, 332, 36], ⟨areaIndex (2, 3, 6), true, ((mkRat (5227) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 9, false⟩, [354, 48, 35, 32, 339, 341, 329], ⟨areaIndex (2, 6, 9), true, ((mkRat (40907) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [73, 51, 47, 44, 36, 343, 349], ⟨areaIndex (2, 5, 9), true, ((mkRat (109323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [117, 53, 47, 364, 333, 32, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (105061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [74, 52, 50, 356, 332, 36, 37], ⟨areaIndex (2, 3, 9), true, ((mkRat (105159) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [337, 65], ⟨areaIndex (2, 3, 4), true, ((mkRat (96511) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [338, 64], ⟨areaIndex (1, 3, 4), true, ((mkRat (21967) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [359, 9, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (322573) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [357, 14, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (170177) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [358, 14, 345], ⟨areaIndex (0, 4, 9), true, ((mkRat (152283) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [366, 27, 29], ⟨areaIndex (1, 2, 3), true, ((mkRat (22079) 62500))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [362, 27, 32], ⟨areaIndex (1, 2, 4), true, ((mkRat (64319) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [367, 27, 328], ⟨areaIndex (1, 2, 9), true, ((mkRat (357691) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [372, 9, 352, 8, 55], ⟨areaIndex (3, 4, 5), true, ((mkRat (280587) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [371, 375, 44, 5, 61], ⟨areaIndex (2, 4, 9), true, ((mkRat (24881) 200000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [48, 4, 40, 8, 362, 9, 116], ⟨areaIndex (2, 4, 5), true, ((mkRat (37157) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [20, 378, 53, 0, 23, 27, 66], ⟨areaIndex (0, 6, 9), true, ((mkRat (94429) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [379, 27, 48, 376, 363, 26, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (129321) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [8, 35, 350, 29, 9, 32, 360], ⟨areaIndex (0, 1, 6), true, ((mkRat (51547) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [348, 384, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (1817) 4000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [358, 14, 382], ⟨areaIndex (0, 4, 9), true, ((mkRat (30457) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [383, 29, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (315321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [55, 387, 9, 319, 2, 61], ⟨areaIndex (0, 4, 5), false, ((mkRat (577913) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [55, 387, 9, 319, 56, 67], ⟨areaIndex (1, 4, 5), false, ((mkRat (451047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [55, 387, 9, 319, 8, 372], ⟨areaIndex (3, 4, 5), true, ((mkRat (1403) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [55, 387, 9, 319, 386, 369, 44], ⟨areaIndex (4, 5, 9), true, ((mkRat (80417) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [55, 29, 365, 384, 386, 369, 44], ⟨areaIndex (4, 6, 9), true, ((mkRat (23429) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [361, 40, 344, 320, 373, 370, 364], ⟨areaIndex (3, 5, 9), true, ((mkRat (68299) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [388, 48, 344, 14, 59, 60], ⟨areaIndex (0, 2, 6), false, ((mkRat (37011) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [388, 48, 344, 14, 5, 381], ⟨areaIndex (2, 4, 6), true, ((mkRat (67799) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [388, 48, 344, 14, 8, 390], ⟨areaIndex (3, 4, 6), true, ((mkRat (90009) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [388, 48, 344, 14, 373, 44, 393], ⟨areaIndex (3, 6, 9), true, ((mkRat (136959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [389, 48, 35, 32, 376, 371, 36], ⟨areaIndex (2, 3, 6), true, ((mkRat (83643) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 9, false⟩, [389, 48, 35, 32, 378, 380, 368], ⟨areaIndex (2, 6, 9), true, ((mkRat (81821) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [74, 52, 50, 391, 371, 36, 37], ⟨areaIndex (2, 3, 9), true, ((mkRat (21033) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [376, 65], ⟨areaIndex (2, 3, 4), true, ((mkRat (193047) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [377, 64], ⟨areaIndex (1, 3, 4), true, ((mkRat (175741) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [393, 9, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (161299) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [392, 14, 382], ⟨areaIndex (0, 4, 9), true, ((mkRat (152287) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [398, 27, 29], ⟨areaIndex (1, 2, 3), true, ((mkRat (176643) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [395, 27, 32], ⟨areaIndex (1, 2, 4), true, ((mkRat (160799) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [399, 27, 328], ⟨areaIndex (1, 2, 9), true, ((mkRat (71541) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [401, 404, 44, 5, 61], ⟨areaIndex (2, 4, 9), true, ((mkRat (24883) 200000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [390, 27, 48, 405, 396, 26, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (129327) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [409, 29, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (315327) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [55, 410, 9, 319, 2, 61], ⟨areaIndex (0, 4, 5), false, ((mkRat (577907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [55, 410, 9, 319, 56, 67], ⟨areaIndex (1, 4, 5), false, ((mkRat (225523) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [55, 410, 9, 319, 8, 402], ⟨areaIndex (3, 4, 5), true, ((mkRat (56121) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [394, 40, 344, 320, 403, 400, 397], ⟨areaIndex (3, 5, 9), true, ((mkRat (136607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [411, 48, 344, 14, 8, 413], ⟨areaIndex (3, 4, 6), true, ((mkRat (180021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [412, 48, 35, 32, 1, 8, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (18527) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [412, 48, 35, 32, 405, 401, 36], ⟨areaIndex (2, 3, 6), true, ((mkRat (2614) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 9, false⟩, [412, 48, 35, 32, 407, 408, 368], ⟨areaIndex (2, 6, 9), true, ((mkRat (2557) 15625))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [406, 64], ⟨areaIndex (1, 3, 4), true, ((mkRat (175743) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [414, 9, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (322607) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [417, 27, 29], ⟨areaIndex (1, 2, 3), true, ((mkRat (22081) 62500))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [418, 27, 328], ⟨areaIndex (1, 2, 9), true, ((mkRat (357711) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [419, 9, 410, 8, 55], ⟨areaIndex (3, 4, 5), true, ((mkRat (140303) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [43, 1, 419, 11, 61], ⟨areaIndex (1, 3, 8), true, ((mkRat (63669) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [20, 422, 53, 0, 23, 27, 66], ⟨areaIndex (0, 6, 9), true, ((mkRat (94431) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [423, 27, 48, 421, 415, 26, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (12933) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [328, 384, 425], ⟨areaIndex (0, 1, 9), true, ((mkRat (200841) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [426, 29, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (31533) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [55, 428, 9, 319, 2, 61], ⟨areaIndex (0, 4, 5), false, ((mkRat (36119) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 8, false⟩, [55, 428, 9, 319, 11, 424], ⟨areaIndex (3, 5, 8), true, ((mkRat (49689) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 8, false⟩, [429, 48, 344, 14, 11, 43, 430], ⟨areaIndex (3, 6, 8), true, ((mkRat (5121) 15625))⟩⟩]⟩,
   ⟨[⟨.endpoint 374 (0, 4, 8) false, [((mkRat (-170177) 500000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 385 (0, 1, 8) false, [((mkRat (-1817) 4000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 357 (4, 6, 8) true, [((mkRat (-77177) 500000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 384 (0, 1, 6) false, [((mkRat (-51547) 250000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 427 (0, 1, 9) false, [((mkRat (-200841) 500000), []), (1, [0, 12])]⟩,
    ⟨.endpoint 50 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 429 (0, 4, 5) false, [((mkRat (36119) 62500), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 29 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 416 (0, 3, 6) true, [((mkRat (-18527) 50000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 420 (0, 3, 9) true, [((mkRat (-322607) 1000000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 431 (3, 6, 8) false, [((mkRat (-5121) 15625), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [6, 9] false), [((mkRat (-93) 125), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 9]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 11 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 31 (1, 4, 5) false, [((mkRat (-279) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 48 (4, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [3, 7]), (1, [4]), (-1, [4, 7]), (1, [5, 6]), (-1, [6])]⟩,
    ⟨.endpoint 350 (0, 4, 5) false, [((mkRat (-10303) 31250), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.top .budgetP, [((mkRat (-279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8, 9])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    ⟨.endpoint 15 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 45 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 49 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 46 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 47 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 9 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩],
    [⟨0, 10, true, ((mkRat (10209) 25000))⟩,
    ⟨1, 10, true, ((mkRat (1817) 4000))⟩,
    ⟨2, 7, false, ((mkRat (832099) 1000000))⟩,
    ⟨3, 6, true, ((mkRat (51547) 250000))⟩,
    ⟨4, 12, true, ((mkRat (200841) 500000))⟩,
    ⟨5, 13, false, ((mkRat (10717) 12500))⟩,
    ⟨6, 4, false, ((mkRat (146623) 200000))⟩,
    ⟨7, 7, false, ((mkRat (783787) 1000000))⟩,
    ⟨8, 7, true, ((mkRat (77943) 200000))⟩,
    ⟨9, 13, true, ((mkRat (359963) 1000000))⟩,
    ⟨10, 6, false, ((mkRat (600099) 1000000))⟩,
    ⟨11, 5, false, ((mkRat (75289) 200000))⟩,
    ⟨12, 11, true, ((mkRat (147249) 200000))⟩,
    ⟨13, 3, true, ((mkRat (96031) 1000000))⟩,
    ⟨5, 13, false, ((mkRat (857277) 1000000))⟩,
    ⟨14, 6, false, ((mkRat (576933) 1000000))⟩,
    ⟨15, 4, true, ((mkRat (170837) 500000))⟩,
    ⟨6, 4, false, ((mkRat (364697) 500000))⟩,
    ⟨16, 2, false, ((mkRat (200209) 500000))⟩,
    ⟨11, 5, false, ((mkRat (187587) 500000))⟩,
    ⟨17, 9, true, ((mkRat (200819) 500000))⟩,
    ⟨18, 9, false, ((mkRat (440849) 500000))⟩,
    ⟨19, 8, true, ((mkRat (732569) 1000000))⟩,
    ⟨20, 10, false, ((mkRat (176417) 200000))⟩,
    ⟨21, 9, false, ((mkRat (110211) 125000))⟩,
    ⟨13, 3, true, ((mkRat (98031) 1000000))⟩,
    ⟨22, 12, false, ((mkRat (882083) 1000000))⟩,
    ⟨5, 13, false, ((mkRat (857063) 1000000))⟩,
    ⟨23, 12, false, ((mkRat (176343) 200000))⟩,
    ⟨14, 6, false, ((mkRat (35809) 62500))⟩,
    ⟨24, 5, true, ((mkRat (4991) 40000))⟩,
    ⟨15, 4, true, ((mkRat (341927) 1000000))⟩,
    ⟨6, 4, false, ((mkRat (364441) 500000))⟩,
    ⟨7, 7, false, ((mkRat (391687) 500000))⟩,
    ⟨16, 2, false, ((mkRat (24943) 62500))⟩,
    ⟨11, 5, false, ((mkRat (93601) 250000))⟩,
    ⟨17, 9, true, ((mkRat (402323) 1000000))⟩,
    ⟨18, 9, false, ((mkRat (440693) 500000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (24943) 62500)), ((mkRat (98031) 1000000), (mkRat (91249) 226750)), ((mkRat (341927) 1000000), (mkRat (364441) 500000)), ((mkRat (4991) 40000), (mkRat (93601) 250000)), ((mkRat (51547) 250000), (mkRat (35809) 62500)), ((mkRat (77943) 200000), (mkRat (391687) 500000)), ((mkRat (732569) 1000000), 1), ((mkRat (402323) 1000000), (mkRat (440693) 500000)), ((mkRat (1817) 4000), (mkRat (176417) 200000)), ((mkRat (147249) 200000), 1), ((mkRat (200841) 500000), (mkRat (176343) 200000)), ((mkRat (359963) 1000000), (mkRat (857063) 1000000))]⟩⟩

def bittt_node_rpmmpmmppmmmpmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-2516561327) 15625000000)),
    .box (0, 3, 9) true ((mkRat (-101014051) 12500000000)),
    .box (0, 4, 9) false ((mkRat (-12875251813) 226750000000)),
    .box (0, 5, 8) true ((mkRat (3140564329) 40000000000)),
    .box (1, 5, 7) true ((mkRat (-2152800701) 100000000000)),
    .box (1, 5, 8) true ((mkRat (-9193071109) 100000000000)),
    .box (1, 6, 8) true ((mkRat (7012505273) 100000000000)),
    .box (2, 5, 7) false ((mkRat (25932059477) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (18842020553) 500000000000)),
    .box (3, 4, 5) true ((mkRat (1978414619) 250000000000)),
    .box (3, 5, 8) false ((mkRat (-2081906491) 100000000000)),
    .box (4, 5, 7) true ((mkRat (-1035887638807) 90700000000000)),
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
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 2, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨5, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .plucker ⟨2, 0, 4, 6, 9⟩ ((2, 6, 9), false)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (120409) 250000))),
    (.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (118648669) 500000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (11895851193) 14171875000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .unit, (1)),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 1, 8) false .box, ((mkRat (176417) 200000))),
    (.cap (0, 2, 3) true .box, ((mkRat (24943) 62500))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 5) true .box, ((mkRat (93601) 250000))),
    (.cap (0, 2, 6) true .box, ((mkRat (391687) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (990883117) 1000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (813257083) 1000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (28666007279) 40000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (18217721) 31250000))),
    (.cap (1, 2, 4) true .box, ((mkRat (66356153) 113375000))),
    (.cap (1, 2, 8) true .box, ((mkRat (91816699) 100000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (124226149) 226750000))),
    (.cap (1, 3, 8) true .box, ((mkRat (167226617) 200000000))),
    (.cap (1, 4, 5) false .box, ((mkRat (25628763509) 56687500000))),
    (.cap (1, 5, 8) true .box, ((mkRat (6176182753) 8000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (100420337) 250000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (355549866017) 500000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (355568489) 500000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (760496337881) 1000000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (13724473243) 20000000000)))], #[⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 16, 5, 11, 61], ⟨areaIndex (0, 2, 8), true, ((mkRat (512253) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [11, 18, 9, 22, 62], ⟨areaIndex (0, 5, 8), true, ((mkRat (111267) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 6⟩), [27, 1, 29, 0, 64], ⟨areaIndex (0, 1, 6), true, ((mkRat (187547) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 5, 8⟩), [30, 31, 28, 33, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (33609) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 5, 6⟩), [39, 6, 40, 5, 60], ⟨areaIndex (2, 4, 5), true, ((mkRat (9343) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [79, 9, 28, 8, 54], ⟨areaIndex (3, 4, 5), true, ((mkRat (123347) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [37, 8, 42, 4, 62], ⟨areaIndex (2, 3, 4), true, ((mkRat (63947) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [82, 17, 44, 5, 61], ⟨areaIndex (2, 4, 9), true, ((mkRat (50573) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [80, 14, 48, 5, 63], ⟨areaIndex (2, 4, 6), true, ((mkRat (20437) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 5, 8⟩), [43, 31, 81, 33, 75], ⟨areaIndex (1, 3, 4), true, ((mkRat (73433) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [25, 9, 31, 4, 26, 8, 54], ⟨areaIndex (2, 4, 5), true, ((mkRat (64979) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 4 5 6), [48, 1, 35, 8, 32, 9, 69], ⟨areaIndex (0, 3, 6), true, ((mkRat (83639) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [24, 20, 29, 76, 27, 11, 56], ⟨areaIndex (2, 3, 6), true, ((mkRat (156593) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 5 6), [28, 20, 35, 11, 29, 77, 56], ⟨areaIndex (3, 5, 6), true, ((mkRat (28579) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [13, 27, 48, 0, 14, 26, 65], ⟨areaIndex (0, 5, 6), true, ((mkRat (135641) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [42, 78, 15, 29, 10, 32, 61], ⟨areaIndex (1, 6, 7), true, ((mkRat (2252) 15625))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [42, 6, 15, 36, 10, 86, 61], ⟨areaIndex (2, 5, 7), true, ((mkRat (127913) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [43, 6, 16, 36, 11, 86, 61], ⟨areaIndex (2, 5, 8), true, ((mkRat (4481) 31250))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [42, 7, 15, 88, 10, 84, 61], ⟨areaIndex (2, 6, 7), true, ((mkRat (54251) 250000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 6), [29, 16, 87, 33, 78, 43, 54], ⟨areaIndex (4, 6, 8), true, ((mkRat (54693) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [40, 6, 90], ⟨areaIndex (0, 2, 6), true, ((mkRat (321641) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [89, 9, 90], ⟨areaIndex (0, 3, 6), true, ((mkRat (342957) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [48, 14, 90], ⟨areaIndex (0, 4, 5), true, ((mkRat (321641) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [95, 14, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (147693) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [88, 27, 29], ⟨areaIndex (1, 2, 3), true, ((mkRat (342593) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [84, 27, 32], ⟨areaIndex (1, 2, 4), true, ((mkRat (57637) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [94, 27, 91], ⟨areaIndex (1, 2, 7), true, ((mkRat (113533) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [89, 29, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (75079) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [83, 41, 49], ⟨areaIndex (2, 4, 7), true, ((mkRat (143573) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 4, 1) true)) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (1023) 1000)⟩, [100, 65], ⟨areaIndex (2, 3, 4), true, ((mkRat (36647) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [54, 103, 9, 3, 2, 61], ⟨areaIndex (0, 4, 5), false, ((mkRat (74063) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [54, 103, 9, 3, 8, 85], ⟨areaIndex (3, 4, 5), true, ((mkRat (265743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [54, 103, 9, 3, 17, 34, 44], ⟨areaIndex (4, 5, 9), true, ((mkRat (74429) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [54, 29, 97, 78, 99, 33, 43], ⟨areaIndex (4, 6, 8), true, ((mkRat (29341) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [54, 29, 97, 78, 17, 34, 44], ⟨areaIndex (4, 6, 9), true, ((mkRat (55149) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [58, 84, 14, 96, 12, 38, 44], ⟨areaIndex (3, 6, 9), true, ((mkRat (56003) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [60, 40, 90, 6, 12, 38, 111], ⟨areaIndex (3, 5, 9), true, ((mkRat (117337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [61, 107, 98, 9, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (95323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [61, 107, 98, 9, 61], ⟨areaIndex (3, 4, 5), false, ((mkRat (576243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [106, 48, 90, 14, 5, 86], ⟨areaIndex (2, 4, 6), true, ((mkRat (129329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [106, 48, 90, 14, 12, 44, 112], ⟨areaIndex (3, 6, 9), true, ((mkRat (63007) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 0, 2, true⟩, [64, 88, 29, 27, 53, 57], ⟨areaIndex (0, 2, 6), false, ((mkRat (744609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 0, 3, true⟩, [64, 88, 29, 27, 54, 4], ⟨areaIndex (0, 3, 6), false, ((mkRat (666107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 3, 8, true⟩, [64, 88, 29, 27, 68, 71], ⟨areaIndex (3, 6, 8), false, ((mkRat (633439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [69, 48, 35, 32, 1, 8, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (74033) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 7, false⟩, [69, 48, 35, 32, 102, 104, 92], ⟨areaIndex (2, 6, 7), true, ((mkRat (56943) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 5, true⟩, [69, 48, 35, 32, 103, 107], ⟨areaIndex (3, 5, 6), true, ((mkRat (2911) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [72, 49, 46, 44, 29, 32, 91], ⟨areaIndex (1, 6, 9), true, ((mkRat (49843) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [72, 49, 46, 44, 88, 115, 121], ⟨areaIndex (2, 6, 9), true, ((mkRat (145769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [73, 50, 47, 44, 36, 86, 93], ⟨areaIndex (2, 5, 9), true, ((mkRat (104423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [119, 52, 47, 116, 85, 32, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (25227) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [74, 51, 49, 108, 105, 36, 37], ⟨areaIndex (2, 3, 9), true, ((mkRat (99553) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (33990254767) 62500000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [100, 65], ⟨areaIndex (2, 3, 4), true, ((mkRat (11701) 62500))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (33990254767) 62500000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [101, 64], ⟨areaIndex (1, 3, 4), true, ((mkRat (79) 500))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [112, 9, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (303337) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [109, 14, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (66541) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [110, 14, 21], ⟨areaIndex (0, 4, 9), true, ((mkRat (148149) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [115, 27, 32], ⟨areaIndex (1, 2, 4), true, ((mkRat (315329) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [124, 27, 123], ⟨areaIndex (1, 2, 9), true, ((mkRat (67691) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [122, 29, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (7561) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 131, 5, 11, 61], ⟨areaIndex (0, 2, 8), true, ((mkRat (517293) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [129, 9, 135, 8, 54], ⟨areaIndex (3, 4, 5), true, ((mkRat (268561) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [128, 132, 44, 5, 61], ⟨areaIndex (2, 4, 9), true, ((mkRat (121117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [137, 14, 48, 8, 106], ⟨areaIndex (3, 4, 6), true, ((mkRat (86953) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [48, 4, 40, 8, 115, 9, 118], ⟨areaIndex (2, 4, 5), true, ((mkRat (29647) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [100, 20, 29, 136, 27, 11, 56], ⟨areaIndex (2, 3, 6), true, ((mkRat (163829) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [98, 27, 48, 0, 14, 26, 65], ⟨areaIndex (0, 5, 6), true, ((mkRat (8901) 62500))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [137, 27, 48, 100, 139, 26, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (15593) 125000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [8, 35, 98, 29, 9, 32, 114], ⟨areaIndex (0, 1, 6), true, ((mkRat (202389) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [43, 144, 131, 29, 11, 32, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (38337) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [43, 113, 131, 36, 11, 140, 61], ⟨areaIndex (2, 5, 8), true, ((mkRat (161887) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [48, 14, 142], ⟨areaIndex (0, 4, 5), true, ((mkRat (10263) 31250))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [141, 27, 29], ⟨areaIndex (1, 2, 3), true, ((mkRat (349829) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [143, 29, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (38843) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [54, 149, 9, 3, 2, 61], ⟨areaIndex (0, 4, 5), false, ((mkRat (145543) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [54, 149, 9, 3, 55, 67], ⟨areaIndex (1, 4, 5), false, ((mkRat (7058) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [54, 149, 9, 3, 8, 129], ⟨areaIndex (3, 4, 5), true, ((mkRat (68883) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [54, 149, 9, 3, 132, 126, 44], ⟨areaIndex (4, 5, 9), true, ((mkRat (156909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [54, 29, 120, 144, 131, 33, 43], ⟨areaIndex (4, 6, 8), true, ((mkRat (19117) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [54, 29, 120, 144, 132, 126, 44], ⟨areaIndex (4, 6, 9), true, ((mkRat (114833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [117, 40, 142, 113, 130, 127, 116], ⟨areaIndex (3, 5, 9), true, ((mkRat (16049) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [61, 152, 147, 9, 1, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (119373) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [61, 152, 147, 9, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (95959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [61, 152, 147, 9, 61], ⟨areaIndex (3, 4, 5), false, ((mkRat (142367) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [150, 48, 142, 14, 58, 59], ⟨areaIndex (0, 2, 6), false, ((mkRat (740317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [150, 48, 142, 14, 5, 140], ⟨areaIndex (2, 4, 6), true, ((mkRat (8409) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [150, 48, 142, 14, 130, 44, 156], ⟨areaIndex (3, 6, 9), true, ((mkRat (66127) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [151, 48, 35, 32, 1, 8, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (185203) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [151, 48, 35, 32, 148, 128, 36], ⟨areaIndex (2, 3, 6), true, ((mkRat (82637) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 9, false⟩, [151, 48, 35, 32, 134, 138, 125], ⟨areaIndex (2, 6, 9), true, ((mkRat (156043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [73, 50, 47, 44, 29, 32, 145], ⟨areaIndex (1, 6, 9), true, ((mkRat (25223) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [73, 50, 47, 44, 36, 140, 146], ⟨areaIndex (2, 5, 9), true, ((mkRat (6827) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [119, 52, 47, 162, 129, 32, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (102543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [74, 51, 49, 153, 128, 36, 37], ⟨areaIndex (2, 3, 9), true, ((mkRat (104521) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (33990254767) 62500000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [148, 65], ⟨areaIndex (2, 3, 4), true, ((mkRat (19117) 100000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (33990254767) 62500000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [133, 64], ⟨areaIndex (1, 3, 4), true, ((mkRat (86441) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [156, 9, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (39299) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [154, 14, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (42367) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [155, 14, 21], ⟨areaIndex (0, 4, 9), true, ((mkRat (300833) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [164, 27, 29], ⟨areaIndex (1, 2, 3), true, ((mkRat (175637) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [161, 27, 32], ⟨areaIndex (1, 2, 4), true, ((mkRat (10017) 31250))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [165, 27, 166], ⟨areaIndex (1, 2, 9), true, ((mkRat (69987) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [171, 9, 149, 8, 54], ⟨areaIndex (3, 4, 5), true, ((mkRat (69229) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [170, 174, 44, 5, 61], ⟨areaIndex (2, 4, 9), true, ((mkRat (4927) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [178, 14, 48, 8, 150], ⟨areaIndex (3, 4, 6), true, ((mkRat (178327) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [48, 4, 40, 8, 161, 9, 118], ⟨areaIndex (2, 4, 5), true, ((mkRat (148963) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [147, 27, 48, 0, 14, 26, 65], ⟨areaIndex (0, 5, 6), true, ((mkRat (143493) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [20, 177, 52, 0, 23, 27, 66], ⟨areaIndex (0, 6, 9), true, ((mkRat (5853) 62500))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [178, 27, 48, 175, 180, 26, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (64077) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [8, 35, 147, 29, 9, 32, 159], ⟨areaIndex (0, 1, 6), true, ((mkRat (12869) 62500))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [43, 185, 173, 29, 11, 32, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (77461) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [43, 158, 173, 36, 11, 181, 61], ⟨areaIndex (2, 5, 8), true, ((mkRat (163161) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [48, 14, 182], ⟨areaIndex (0, 4, 5), true, ((mkRat (329493) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [155, 14, 183], ⟨areaIndex (0, 4, 9), true, ((mkRat (301481) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [184, 29, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (157077) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [54, 190, 9, 157, 2, 61], ⟨areaIndex (0, 4, 5), false, ((mkRat (578793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [54, 190, 9, 157, 55, 67], ⟨areaIndex (1, 4, 5), false, ((mkRat (28201) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [54, 190, 9, 157, 8, 171], ⟨areaIndex (3, 4, 5), true, ((mkRat (139889) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [54, 190, 9, 157, 189, 168, 44], ⟨areaIndex (4, 5, 9), true, ((mkRat (79691) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [54, 29, 163, 185, 173, 33, 43], ⟨areaIndex (4, 6, 8), true, ((mkRat (15417) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [54, 29, 163, 185, 189, 168, 44], ⟨areaIndex (4, 6, 9), true, ((mkRat (115923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [160, 40, 182, 158, 172, 169, 162], ⟨areaIndex (3, 5, 9), true, ((mkRat (1681) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [61, 193, 188, 9, 1, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (479) 2000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [61, 193, 188, 9, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (4803) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [61, 193, 188, 9, 61], ⟨areaIndex (3, 4, 5), false, ((mkRat (568391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [191, 48, 182, 14, 58, 59], ⟨areaIndex (0, 2, 6), false, ((mkRat (738801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [191, 48, 182, 14, 5, 181], ⟨areaIndex (2, 4, 6), true, ((mkRat (67723) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [191, 48, 182, 14, 172, 44, 197], ⟨areaIndex (3, 6, 9), true, ((mkRat (67619) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [192, 48, 35, 32, 1, 8, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (370711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [192, 48, 35, 32, 175, 170, 36], ⟨areaIndex (2, 3, 6), true, ((mkRat (83233) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 9, false⟩, [192, 48, 35, 32, 177, 179, 167], ⟨areaIndex (2, 6, 9), true, ((mkRat (161717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [73, 50, 47, 44, 29, 32, 186], ⟨areaIndex (1, 6, 9), true, ((mkRat (101097) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [73, 50, 47, 44, 36, 181, 187], ⟨areaIndex (2, 5, 9), true, ((mkRat (54747) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [119, 52, 47, 203, 171, 32, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (13091) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [74, 51, 49, 194, 170, 36, 37], ⟨areaIndex (2, 3, 9), true, ((mkRat (21001) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (33990254767) 62500000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [175, 65], ⟨areaIndex (2, 3, 4), true, ((mkRat (4799) 25000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (33990254767) 62500000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [176, 64], ⟨areaIndex (1, 3, 4), true, ((mkRat (175741) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [197, 9, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (2003) 6250))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [195, 14, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (34017) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [196, 14, 183], ⟨areaIndex (0, 4, 9), true, ((mkRat (302571) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [205, 27, 29], ⟨areaIndex (1, 2, 3), true, ((mkRat (176233) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [202, 27, 32], ⟨areaIndex (1, 2, 4), true, ((mkRat (160723) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [206, 27, 207], ⟨areaIndex (1, 2, 9), true, ((mkRat (177907) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [212, 9, 190, 8, 54], ⟨areaIndex (3, 4, 5), true, ((mkRat (70011) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [211, 215, 44, 5, 61], ⟨areaIndex (2, 4, 9), true, ((mkRat (123751) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [219, 14, 48, 8, 191], ⟨areaIndex (3, 4, 6), true, ((mkRat (179871) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [48, 4, 40, 8, 202, 9, 118], ⟨areaIndex (2, 4, 5), true, ((mkRat (149089) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [188, 27, 48, 0, 14, 26, 65], ⟨areaIndex (0, 5, 6), true, ((mkRat (8979) 62500))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [20, 218, 52, 0, 23, 27, 66], ⟨areaIndex (0, 6, 9), true, ((mkRat (23561) 250000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [219, 27, 48, 216, 221, 26, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (25817) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [8, 35, 188, 29, 9, 32, 200], ⟨areaIndex (0, 1, 6), true, ((mkRat (20647) 100000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [43, 226, 214, 29, 11, 32, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (155197) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [43, 199, 214, 36, 11, 222, 61], ⟨areaIndex (2, 5, 8), true, ((mkRat (163393) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [48, 14, 223], ⟨areaIndex (0, 4, 5), true, ((mkRat (5151) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [196, 14, 224], ⟨areaIndex (0, 4, 9), true, ((mkRat (303167) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [225, 29, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (63017) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [54, 231, 9, 198, 2, 61], ⟨areaIndex (0, 4, 5), false, ((mkRat (57787) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [54, 231, 9, 198, 55, 67], ⟨areaIndex (1, 4, 5), false, ((mkRat (451081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [54, 231, 9, 198, 8, 212], ⟨areaIndex (3, 4, 5), true, ((mkRat (11233) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [54, 231, 9, 198, 230, 209, 44], ⟨areaIndex (4, 5, 9), true, ((mkRat (160311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [54, 29, 204, 226, 214, 33, 43], ⟨areaIndex (4, 6, 8), true, ((mkRat (15439) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [54, 29, 204, 226, 230, 209, 44], ⟨areaIndex (4, 6, 9), true, ((mkRat (116893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [201, 40, 223, 199, 213, 210, 203], ⟨areaIndex (3, 5, 9), true, ((mkRat (136059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [61, 234, 229, 9, 1, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (11981) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [61, 234, 229, 9, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (24019) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [61, 234, 229, 9, 61], ⟨areaIndex (3, 4, 5), false, ((mkRat (28411) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [232, 48, 223, 14, 58, 59], ⟨areaIndex (0, 2, 6), false, ((mkRat (46149) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [232, 48, 223, 14, 5, 222], ⟨areaIndex (2, 4, 6), true, ((mkRat (135683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [232, 48, 223, 14, 213, 44, 238], ⟨areaIndex (3, 6, 9), true, ((mkRat (136539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [233, 48, 35, 32, 1, 8, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (74159) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [233, 48, 35, 32, 216, 211, 36], ⟨areaIndex (2, 3, 6), true, ((mkRat (166897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 9, false⟩, [233, 48, 35, 32, 218, 220, 208], ⟨areaIndex (2, 6, 9), true, ((mkRat (163217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [73, 50, 47, 44, 29, 32, 227], ⟨areaIndex (1, 6, 9), true, ((mkRat (101133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [73, 50, 47, 44, 36, 222, 228], ⟨areaIndex (2, 5, 9), true, ((mkRat (5477) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [119, 52, 47, 244, 212, 32, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (105147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [74, 51, 49, 235, 211, 36, 37], ⟨areaIndex (2, 3, 9), true, ((mkRat (105101) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (33990254767) 62500000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [216, 65], ⟨areaIndex (2, 3, 4), true, ((mkRat (192611) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (33990254767) 62500000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [217, 64], ⟨areaIndex (1, 3, 4), true, ((mkRat (44059) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [238, 9, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (322059) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [236, 14, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (34039) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [237, 14, 224], ⟨areaIndex (0, 4, 9), true, ((mkRat (304137) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [246, 27, 29], ⟨areaIndex (1, 2, 3), true, ((mkRat (352897) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [243, 27, 32], ⟨areaIndex (1, 2, 4), true, ((mkRat (321683) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [247, 27, 248], ⟨areaIndex (1, 2, 9), true, ((mkRat (7147) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [253, 9, 231, 8, 54], ⟨areaIndex (3, 4, 5), true, ((mkRat (280871) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [252, 256, 44, 5, 61], ⟨areaIndex (2, 4, 9), true, ((mkRat (62127) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [260, 14, 48, 8, 232], ⟨areaIndex (3, 4, 6), true, ((mkRat (180291) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [48, 4, 40, 8, 243, 9, 118], ⟨areaIndex (2, 4, 5), true, ((mkRat (74561) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [229, 27, 48, 0, 14, 26, 65], ⟨areaIndex (0, 5, 6), true, ((mkRat (143691) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [20, 259, 52, 0, 23, 27, 66], ⟨areaIndex (0, 6, 9), true, ((mkRat (94399) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [260, 27, 48, 257, 262, 26, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (16169) 125000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [8, 35, 229, 29, 9, 32, 241], ⟨areaIndex (0, 1, 6), true, ((mkRat (1291) 6250))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [43, 267, 255, 29, 11, 32, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (155243) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [43, 240, 255, 36, 11, 263, 61], ⟨areaIndex (2, 5, 8), true, ((mkRat (81721) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [48, 14, 264], ⟨areaIndex (0, 4, 5), true, ((mkRat (329691) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [237, 14, 265], ⟨areaIndex (0, 4, 9), true, ((mkRat (76073) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [266, 29, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (39419) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [54, 272, 9, 239, 2, 61], ⟨areaIndex (0, 4, 5), false, ((mkRat (288803) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [54, 272, 9, 239, 55, 67], ⟨areaIndex (1, 4, 5), false, ((mkRat (225521) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [54, 272, 9, 239, 8, 253], ⟨areaIndex (3, 4, 5), true, ((mkRat (56219) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [54, 272, 9, 239, 271, 250, 44], ⟨areaIndex (4, 5, 9), true, ((mkRat (160761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [54, 29, 245, 267, 255, 33, 43], ⟨areaIndex (4, 6, 8), true, ((mkRat (154427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [54, 29, 245, 267, 271, 250, 44], ⟨areaIndex (4, 6, 9), true, ((mkRat (58577) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [242, 40, 264, 240, 254, 251, 244], ⟨areaIndex (3, 5, 9), true, ((mkRat (136517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [61, 275, 270, 9, 1, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (239639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [61, 275, 270, 9, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (96079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [61, 275, 270, 9, 61], ⟨areaIndex (3, 4, 5), false, ((mkRat (568193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [273, 48, 264, 14, 58, 59], ⟨areaIndex (0, 2, 6), false, ((mkRat (92283) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [273, 48, 264, 14, 5, 263], ⟨areaIndex (2, 4, 6), true, ((mkRat (543) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [273, 48, 264, 14, 254, 44, 279], ⟨areaIndex (3, 6, 9), true, ((mkRat (136887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [274, 48, 35, 32, 1, 8, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (370819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [274, 48, 35, 32, 257, 252, 36], ⟨areaIndex (2, 3, 6), true, ((mkRat (83563) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 9, false⟩, [274, 48, 35, 32, 259, 261, 249], ⟨areaIndex (2, 6, 9), true, ((mkRat (163669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [73, 50, 47, 44, 29, 32, 268], ⟨areaIndex (1, 6, 9), true, ((mkRat (101139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [73, 50, 47, 44, 36, 263, 269], ⟨areaIndex (2, 5, 9), true, ((mkRat (109551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [119, 52, 47, 285, 253, 32, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (5261) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [74, 51, 49, 276, 252, 36, 37], ⟨areaIndex (2, 3, 9), true, ((mkRat (105181) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (33990254767) 62500000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [257, 65], ⟨areaIndex (2, 3, 4), true, ((mkRat (192847) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (33990254767) 62500000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [258, 64], ⟨areaIndex (1, 3, 4), true, ((mkRat (88183) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [279, 9, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (322517) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [277, 14, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (340427) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [278, 14, 265], ⟨areaIndex (0, 4, 9), true, ((mkRat (304553) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [287, 27, 29], ⟨areaIndex (1, 2, 3), true, ((mkRat (176563) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [284, 27, 32], ⟨areaIndex (1, 2, 4), true, ((mkRat (1287) 4000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [288, 27, 289], ⟨areaIndex (1, 2, 9), true, ((mkRat (22363) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [294, 9, 272, 8, 54], ⟨areaIndex (3, 4, 5), true, ((mkRat (70277) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [293, 297, 44, 5, 61], ⟨areaIndex (2, 4, 9), true, ((mkRat (15551) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [301, 14, 48, 8, 273], ⟨areaIndex (3, 4, 6), true, ((mkRat (45103) 250000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [48, 4, 40, 8, 284, 9, 118], ⟨areaIndex (2, 4, 5), true, ((mkRat (149131) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [270, 27, 48, 0, 14, 26, 65], ⟨areaIndex (0, 5, 6), true, ((mkRat (28739) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [20, 300, 52, 0, 23, 27, 66], ⟨areaIndex (0, 6, 9), true, ((mkRat (47223) 500000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [301, 27, 48, 298, 303, 26, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (25889) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [8, 35, 270, 29, 9, 32, 282], ⟨areaIndex (0, 1, 6), true, ((mkRat (103287) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [43, 308, 296, 29, 11, 32, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (155251) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [43, 281, 296, 36, 11, 304, 61], ⟨areaIndex (2, 5, 8), true, ((mkRat (40863) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [48, 14, 305], ⟨areaIndex (0, 4, 5), true, ((mkRat (65939) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [278, 14, 306], ⟨areaIndex (0, 4, 9), true, ((mkRat (1523) 5000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [307, 29, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (63089) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [54, 313, 9, 280, 2, 61], ⟨areaIndex (0, 4, 5), false, ((mkRat (577513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [54, 313, 9, 280, 55, 67], ⟨areaIndex (1, 4, 5), false, ((mkRat (451029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [54, 313, 9, 280, 8, 294], ⟨areaIndex (3, 4, 5), true, ((mkRat (140593) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [54, 313, 9, 280, 312, 291, 44], ⟨areaIndex (4, 5, 9), true, ((mkRat (40221) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [54, 29, 286, 308, 296, 33, 43], ⟨areaIndex (4, 6, 8), true, ((mkRat (154433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [54, 29, 286, 308, 312, 291, 44], ⟨areaIndex (4, 6, 9), true, ((mkRat (11721) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [283, 40, 305, 281, 295, 292, 285], ⟨areaIndex (3, 5, 9), true, ((mkRat (27337) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [61, 316, 311, 9, 1, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (119821) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [61, 316, 311, 9, 61], ⟨areaIndex (3, 4, 5), false, ((mkRat (568189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [314, 48, 305, 14, 58, 59], ⟨areaIndex (0, 2, 6), false, ((mkRat (369111) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [314, 48, 305, 14, 5, 304], ⟨areaIndex (2, 4, 6), true, ((mkRat (135773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [314, 48, 305, 14, 295, 44, 320], ⟨areaIndex (3, 6, 9), true, ((mkRat (27399) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [315, 48, 35, 32, 1, 8, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (370827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [315, 48, 35, 32, 298, 293, 36], ⟨areaIndex (2, 3, 6), true, ((mkRat (20903) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 9, false⟩, [315, 48, 35, 32, 300, 302, 290], ⟨areaIndex (2, 6, 9), true, ((mkRat (163803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [73, 50, 47, 44, 29, 32, 309], ⟨areaIndex (1, 6, 9), true, ((mkRat (5057) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [73, 50, 47, 44, 36, 304, 310], ⟨areaIndex (2, 5, 9), true, ((mkRat (54777) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [119, 52, 47, 325, 294, 32, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (105239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [74, 51, 49, 317, 293, 36, 37], ⟨areaIndex (2, 3, 9), true, ((mkRat (10521) 100000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (33990254767) 62500000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [298, 65], ⟨areaIndex (2, 3, 4), true, ((mkRat (48243) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (33990254767) 62500000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [299, 64], ⟨areaIndex (1, 3, 4), true, ((mkRat (176403) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [320, 9, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (64537) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [318, 14, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (340433) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [319, 14, 306], ⟨areaIndex (0, 4, 9), true, ((mkRat (19041) 62500))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [327, 27, 29], ⟨areaIndex (1, 2, 3), true, ((mkRat (44153) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [324, 27, 32], ⟨areaIndex (1, 2, 4), true, ((mkRat (321773) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [328, 27, 329], ⟨areaIndex (1, 2, 9), true, ((mkRat (357943) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [334, 9, 313, 8, 54], ⟨areaIndex (3, 4, 5), true, ((mkRat (281189) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [333, 337, 44, 5, 61], ⟨areaIndex (2, 4, 9), true, ((mkRat (62233) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [341, 14, 48, 8, 314], ⟨areaIndex (3, 4, 6), true, ((mkRat (90227) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [48, 4, 40, 8, 324, 9, 118], ⟨areaIndex (2, 4, 5), true, ((mkRat (29827) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [311, 27, 48, 0, 14, 26, 65], ⟨areaIndex (0, 5, 6), true, ((mkRat (8981) 62500))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [20, 340, 52, 0, 23, 27, 66], ⟨areaIndex (0, 6, 9), true, ((mkRat (94459) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [341, 27, 48, 338, 343, 26, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (3237) 25000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [8, 35, 311, 29, 9, 32, 322], ⟨areaIndex (0, 1, 6), true, ((mkRat (12911) 62500))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [43, 348, 336, 29, 11, 32, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (38813) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [43, 281, 336, 36, 11, 344, 61], ⟨areaIndex (2, 5, 8), true, ((mkRat (2554) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [48, 14, 345], ⟨areaIndex (0, 4, 5), true, ((mkRat (10303) 31250))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [319, 14, 346], ⟨areaIndex (0, 4, 9), true, ((mkRat (304669) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [347, 29, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (7887) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [54, 353, 9, 321, 2, 61], ⟨areaIndex (0, 4, 5), false, ((mkRat (577479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [54, 353, 9, 321, 55, 67], ⟨areaIndex (1, 4, 5), false, ((mkRat (28189) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [54, 353, 9, 321, 8, 334], ⟨areaIndex (3, 4, 5), true, ((mkRat (140609) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [54, 353, 9, 321, 352, 331, 44], ⟨areaIndex (4, 5, 9), true, ((mkRat (32183) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [54, 29, 326, 348, 352, 331, 44], ⟨areaIndex (4, 6, 9), true, ((mkRat (117223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [323, 40, 345, 281, 335, 332, 325], ⟨areaIndex (3, 5, 9), true, ((mkRat (136743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [61, 356, 351, 9, 61], ⟨areaIndex (3, 4, 5), false, ((mkRat (142047) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [354, 48, 345, 14, 58, 59], ⟨areaIndex (0, 2, 6), false, ((mkRat (738207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [354, 48, 345, 14, 5, 344], ⟨areaIndex (2, 4, 6), true, ((mkRat (67891) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [354, 48, 345, 14, 8, 356], ⟨areaIndex (3, 4, 6), true, ((mkRat (180469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [354, 48, 345, 14, 335, 44, 359], ⟨areaIndex (3, 6, 9), true, ((mkRat (68517) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [355, 48, 35, 32, 1, 8, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (37083) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [355, 48, 35, 32, 338, 333, 36], ⟨areaIndex (2, 3, 6), true, ((mkRat (167271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 9, false⟩, [355, 48, 35, 32, 340, 342, 330], ⟨areaIndex (2, 6, 9), true, ((mkRat (32769) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [73, 50, 47, 44, 29, 32, 349], ⟨areaIndex (1, 6, 9), true, ((mkRat (101141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [73, 50, 47, 44, 36, 344, 350], ⟨areaIndex (2, 5, 9), true, ((mkRat (21911) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [119, 52, 47, 364, 334, 32, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (21049) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [74, 51, 49, 357, 333, 36, 37], ⟨areaIndex (2, 3, 9), true, ((mkRat (4209) 40000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (33990254767) 62500000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [338, 65], ⟨areaIndex (2, 3, 4), true, ((mkRat (7721) 40000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (33990254767) 62500000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [339, 64], ⟨areaIndex (1, 3, 4), true, ((mkRat (35283) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [359, 9, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (322743) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [358, 14, 346], ⟨areaIndex (0, 4, 9), true, ((mkRat (152341) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [366, 27, 29], ⟨areaIndex (1, 2, 3), true, ((mkRat (353271) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [362, 27, 32], ⟨areaIndex (1, 2, 4), true, ((mkRat (160891) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [367, 27, 368], ⟨areaIndex (1, 2, 9), true, ((mkRat (178993) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [373, 9, 353, 8, 54], ⟨areaIndex (3, 4, 5), true, ((mkRat (14061) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [372, 375, 44, 5, 61], ⟨areaIndex (2, 4, 9), true, ((mkRat (15561) 125000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [48, 4, 40, 8, 362, 9, 118], ⟨areaIndex (2, 4, 5), true, ((mkRat (9321) 62500))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [20, 378, 52, 0, 23, 27, 66], ⟨areaIndex (0, 6, 9), true, ((mkRat (1476) 15625))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [379, 27, 48, 376, 363, 26, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (25899) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [8, 35, 351, 29, 9, 32, 360], ⟨areaIndex (0, 1, 6), true, ((mkRat (206577) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [349, 384, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (454829) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [358, 14, 382], ⟨areaIndex (0, 4, 9), true, ((mkRat (304687) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [383, 29, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (63099) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [54, 387, 9, 321, 2, 61], ⟨areaIndex (0, 4, 5), false, ((mkRat (72183) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [54, 387, 9, 321, 55, 67], ⟨areaIndex (1, 4, 5), false, ((mkRat (451021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [54, 387, 9, 321, 8, 373], ⟨areaIndex (3, 4, 5), true, ((mkRat (17577) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [54, 387, 9, 321, 386, 370, 44], ⟨areaIndex (4, 5, 9), true, ((mkRat (40231) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [54, 29, 365, 384, 386, 370, 44], ⟨areaIndex (4, 6, 9), true, ((mkRat (117227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [361, 40, 345, 281, 374, 371, 364], ⟨areaIndex (3, 5, 9), true, ((mkRat (2137) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [388, 48, 345, 14, 58, 59], ⟨areaIndex (0, 2, 6), false, ((mkRat (3691) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [388, 48, 345, 14, 5, 381], ⟨areaIndex (2, 4, 6), true, ((mkRat (67893) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [388, 48, 345, 14, 8, 390], ⟨areaIndex (3, 4, 6), true, ((mkRat (45119) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [388, 48, 345, 14, 374, 44, 393], ⟨areaIndex (3, 6, 9), true, ((mkRat (17131) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [389, 48, 35, 32, 376, 372, 36], ⟨areaIndex (2, 3, 6), true, ((mkRat (41823) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 9, false⟩, [389, 48, 35, 32, 378, 380, 369], ⟨areaIndex (2, 6, 9), true, ((mkRat (8193) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [74, 51, 49, 391, 372, 36, 37], ⟨areaIndex (2, 3, 9), true, ((mkRat (105231) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (33990254767) 62500000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [376, 65], ⟨areaIndex (2, 3, 4), true, ((mkRat (193051) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (33990254767) 62500000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [377, 64], ⟨areaIndex (1, 3, 4), true, ((mkRat (8821) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [393, 9, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (20173) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [392, 14, 382], ⟨areaIndex (0, 4, 9), true, ((mkRat (304691) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [398, 27, 29], ⟨areaIndex (1, 2, 3), true, ((mkRat (88323) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [395, 27, 32], ⟨areaIndex (1, 2, 4), true, ((mkRat (160893) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [399, 27, 368], ⟨areaIndex (1, 2, 9), true, ((mkRat (358001) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [402, 9, 387, 8, 54], ⟨areaIndex (3, 4, 5), true, ((mkRat (281233) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [401, 404, 44, 5, 61], ⟨areaIndex (2, 4, 9), true, ((mkRat (124497) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [408, 27, 48, 405, 396, 26, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (64751) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [410, 29, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (157751) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [54, 411, 9, 321, 2, 61], ⟨areaIndex (0, 4, 5), false, ((mkRat (577457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [54, 411, 9, 321, 55, 67], ⟨areaIndex (1, 4, 5), false, ((mkRat (22551) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [54, 411, 9, 321, 8, 402], ⟨areaIndex (3, 4, 5), true, ((mkRat (140619) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [394, 40, 345, 281, 403, 400, 397], ⟨areaIndex (3, 5, 9), true, ((mkRat (136777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [412, 48, 345, 14, 8, 414], ⟨areaIndex (3, 4, 6), true, ((mkRat (180479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [413, 48, 35, 32, 1, 8, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (23177) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [413, 48, 35, 32, 405, 401, 36], ⟨areaIndex (2, 3, 6), true, ((mkRat (83651) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 9, false⟩, [413, 48, 35, 32, 407, 409, 369], ⟨areaIndex (2, 6, 9), true, ((mkRat (32773) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (33990254767) 62500000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [406, 64], ⟨areaIndex (1, 3, 4), true, ((mkRat (88211) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [415, 9, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (322777) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [418, 27, 29], ⟨areaIndex (1, 2, 3), true, ((mkRat (176651) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [419, 27, 368], ⟨areaIndex (1, 2, 9), true, ((mkRat (179003) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [420, 9, 411, 8, 54], ⟨areaIndex (3, 4, 5), true, ((mkRat (281239) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [20, 423, 52, 0, 23, 27, 66], ⟨areaIndex (0, 6, 9), true, ((mkRat (47233) 500000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [424, 27, 48, 422, 416, 26, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (25901) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [368, 384, 425], ⟨areaIndex (0, 1, 9), true, ((mkRat (50273) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [426, 29, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (63101) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [54, 428, 9, 321, 2, 61], ⟨areaIndex (0, 4, 5), false, ((mkRat (288727) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 15 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 385 (0, 1, 8) false, [((mkRat (-454829) 1000000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 45 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 31 (1, 4, 5) false, [((mkRat (-279) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 384 (0, 1, 6) false, [((mkRat (-206577) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 427 (0, 1, 9) false, [((mkRat (-50273) 125000), []), (1, [0, 12])]⟩,
    ⟨.endpoint 49 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 47 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 48 (4, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [3, 7]), (1, [4]), (-1, [4, 7]), (1, [5, 6]), (-1, [6])]⟩,
    ⟨.endpoint 9 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 351 (0, 4, 5) false, [((mkRat (-10303) 31250), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 429 (0, 4, 5) false, [((mkRat (288727) 500000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 29 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 417 (0, 3, 6) true, [((mkRat (-23177) 62500), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 421 (0, 3, 9) true, [((mkRat (-322777) 1000000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [6, 9] false), [((mkRat (-93) 125), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 9]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.top .budgetP, [((mkRat (-279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8, 9])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    ⟨.endpoint 11 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩],
    [⟨0, 8, true, ((mkRat (2292) 3125))⟩,
    ⟨1, 10, true, ((mkRat (454829) 1000000))⟩,
    ⟨2, 10, false, ((mkRat (441019) 500000))⟩,
    ⟨3, 3, true, ((mkRat (12289) 125000))⟩,
    ⟨4, 6, true, ((mkRat (206577) 1000000))⟩,
    ⟨5, 12, true, ((mkRat (50273) 125000))⟩,
    ⟨6, 13, false, ((mkRat (856887) 1000000))⟩,
    ⟨7, 12, false, ((mkRat (880731) 1000000))⟩,
    ⟨8, 6, false, ((mkRat (286117) 500000))⟩,
    ⟨9, 5, true, ((mkRat (124799) 1000000))⟩,
    ⟨10, 4, true, ((mkRat (68393) 200000))⟩,
    ⟨11, 4, false, ((mkRat (728123) 1000000))⟩,
    ⟨12, 7, false, ((mkRat (391433) 500000))⟩,
    ⟨13, 7, true, ((mkRat (390043) 1000000))⟩,
    ⟨14, 13, true, ((mkRat (18009) 50000))⟩,
    ⟨15, 2, false, ((mkRat (398901) 1000000))⟩,
    ⟨16, 5, false, ((mkRat (187009) 500000))⟩,
    ⟨17, 9, true, ((mkRat (402419) 1000000))⟩,
    ⟨18, 9, false, ((mkRat (881337) 1000000))⟩,
    ⟨19, 11, true, ((mkRat (736299) 1000000))⟩,
    ⟨0, 8, true, ((mkRat (366781) 500000))⟩,
    ⟨3, 3, true, ((mkRat (24681) 250000))⟩,
    ⟨6, 13, false, ((mkRat (42843) 50000))⟩,
    ⟨7, 12, false, ((mkRat (440201) 500000))⟩,
    ⟨8, 6, false, ((mkRat (571219) 1000000))⟩,
    ⟨10, 4, true, ((mkRat (5344) 15625))⟩,
    ⟨11, 4, false, ((mkRat (727967) 1000000))⟩,
    ⟨12, 7, false, ((mkRat (782827) 1000000))⟩,
    ⟨15, 2, false, ((mkRat (199313) 500000))⟩,
    ⟨16, 5, false, ((mkRat (373881) 1000000))⟩,
    ⟨17, 9, true, ((mkRat (402561) 1000000))⟩,
    ⟨18, 9, false, ((mkRat (440637) 500000))⟩,
    ⟨0, 8, true, ((mkRat (366871) 500000))⟩,
    ⟨2, 10, false, ((mkRat (882021) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (12351) 125000))⟩,
    ⟨6, 13, false, ((mkRat (214209) 250000))⟩,
    ⟨7, 12, false, ((mkRat (55013) 62500))⟩,
    ⟨8, 6, false, ((mkRat (57103) 100000))⟩,
    ⟨10, 4, true, ((mkRat (342027) 1000000))⟩,
    ⟨11, 4, false, ((mkRat (90989) 125000))⟩,
    ⟨12, 7, false, ((mkRat (78277) 100000))⟩,
    ⟨15, 2, false, ((mkRat (39857) 100000))⟩,
    ⟨16, 5, false, ((mkRat (74763) 200000))⟩,
    ⟨17, 9, true, ((mkRat (402589) 1000000))⟩,
    ⟨18, 9, false, ((mkRat (881259) 1000000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (39857) 100000)), ((mkRat (12351) 125000), (mkRat (91249) 226750)), ((mkRat (342027) 1000000), (mkRat (90989) 125000)), ((mkRat (124799) 1000000), (mkRat (74763) 200000)), ((mkRat (206577) 1000000), (mkRat (57103) 100000)), ((mkRat (390043) 1000000), (mkRat (78277) 100000)), ((mkRat (366871) 500000), 1), ((mkRat (402589) 1000000), (mkRat (881259) 1000000)), ((mkRat (454829) 1000000), (mkRat (882021) 1000000)), ((mkRat (736299) 1000000), 1), ((mkRat (50273) 125000), (mkRat (55013) 62500)), ((mkRat (18009) 50000), (mkRat (214209) 250000))]⟩⟩

def bittt_node_rpmmpmmppmmmpmmEnd : WeightedLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-1624475729) 10000000000)),
    .box (0, 3, 9) true ((mkRat (-58471859) 6250000000)),
    .box (0, 4, 9) false ((mkRat (-3252448459) 56687500000)),
    .box (0, 5, 8) true ((mkRat (38939271021) 500000000000)),
    .box (1, 5, 7) true ((mkRat (-11405809219) 500000000000)),
    .box (1, 5, 8) true ((mkRat (-92855975053) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (69559003647) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (498509867) 20000000000)),
    .box (2, 6, 7) false ((mkRat (3572017133) 100000000000)),
    .box (3, 4, 5) true ((mkRat (157110387) 25000000000)),
    .box (3, 5, 8) false ((mkRat (-21941743947) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-5902906439633) 453500000000000)),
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
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 2, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨5, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .plucker ⟨2, 0, 4, 6, 9⟩ ((2, 6, 9), false)], ⟨[(.floor (0, 1, 2) false, ((mkRat (120409) 250000))),
    (.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (118683369) 500000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (19038088607) 22675000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .unit, (1)),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 1, 8) false .box, ((mkRat (882021) 1000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (39857) 100000))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 5) true .box, ((mkRat (74763) 200000))),
    (.cap (0, 2, 6) true .box, ((mkRat (78277) 100000))),
    (.cap (0, 3, 4) true .box, ((mkRat (123851357) 125000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (406510497) 500000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (89447607551) 125000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (29130379) 50000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (66356153) 113375000))),
    (.cap (1, 2, 8) true .box, ((mkRat (459061287) 500000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (124226149) 226750000))),
    (.cap (1, 3, 8) true .box, ((mkRat (836094621) 1000000000))),
    (.cap (1, 4, 5) false .box, ((mkRat (819564481) 1814000000))),
    (.cap (1, 5, 8) true .box, ((mkRat (771945661221) 1000000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (40132638547) 100000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (88796588091) 125000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (710374191) 1000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (759844072313) 1000000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (685468800813) 1000000000000)))], #[⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 16, 5, 11, 64], ⟨areaIndex (0, 2, 8), true, ((mkRat (51229) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [11, 18, 9, 22, 65], ⟨areaIndex (0, 5, 8), true, ((mkRat (111299) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 6⟩), [28, 1, 30, 0, 67], ⟨areaIndex (0, 1, 6), true, ((mkRat (187663) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 5, 8⟩), [31, 32, 29, 34, 73], ⟨areaIndex (1, 3, 4), true, ((mkRat (134449) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 5, 6⟩), [41, 6, 42, 5, 63], ⟨areaIndex (2, 4, 5), true, ((mkRat (46751) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [82, 9, 29, 8, 57], ⟨areaIndex (3, 4, 5), true, ((mkRat (123377) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [39, 8, 44, 4, 65], ⟨areaIndex (2, 3, 4), true, ((mkRat (25591) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [85, 17, 46, 5, 64], ⟨areaIndex (2, 4, 9), true, ((mkRat (101171) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [83, 14, 50, 5, 66], ⟨areaIndex (2, 4, 6), true, ((mkRat (102347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 5, 8⟩), [45, 32, 84, 34, 78], ⟨areaIndex (1, 3, 4), true, ((mkRat (36759) 250000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [26, 9, 32, 4, 27, 8, 57], ⟨areaIndex (2, 4, 5), true, ((mkRat (129977) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 4 5 6), [50, 1, 36, 8, 33, 9, 72], ⟨areaIndex (0, 3, 6), true, ((mkRat (167413) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [25, 20, 30, 79, 28, 11, 59], ⟨areaIndex (2, 3, 6), true, ((mkRat (2447) 15625))⟩⟩,
    ⟨.relation (.six 0 8 1 3 5 6), [29, 20, 36, 11, 30, 80, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (14291) 125000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [13, 28, 50, 0, 14, 27, 68], ⟨areaIndex (0, 5, 6), true, ((mkRat (135641) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [44, 81, 15, 30, 10, 33, 64], ⟨areaIndex (1, 6, 7), true, ((mkRat (144171) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [44, 6, 15, 38, 10, 89, 64], ⟨areaIndex (2, 5, 7), true, ((mkRat (15991) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [45, 6, 16, 38, 11, 89, 64], ⟨areaIndex (2, 5, 8), true, ((mkRat (28683) 200000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [44, 7, 15, 91, 10, 87, 64], ⟨areaIndex (2, 6, 7), true, ((mkRat (54269) 250000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 6), [30, 16, 90, 34, 81, 45, 57], ⟨areaIndex (4, 6, 8), true, ((mkRat (109443) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [42, 6, 93], ⟨areaIndex (0, 2, 6), true, ((mkRat (321641) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [92, 9, 93], ⟨areaIndex (0, 3, 6), true, ((mkRat (342969) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [50, 14, 93], ⟨areaIndex (0, 4, 5), true, ((mkRat (321641) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [98, 14, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (295443) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [91, 28, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (21413) 62500))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [87, 28, 33], ⟨areaIndex (1, 2, 4), true, ((mkRat (288347) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [97, 28, 94], ⟨areaIndex (1, 2, 7), true, ((mkRat (454247) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [92, 30, 36], ⟨areaIndex (1, 3, 5), true, ((mkRat (37541) 125000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [86, 43, 51], ⟨areaIndex (2, 4, 7), true, ((mkRat (287171) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 4, 1) true)) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (1023) 1000)⟩, [103, 68], ⟨areaIndex (2, 3, 4), true, ((mkRat (73297) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [57, 106, 9, 3, 2, 64], ⟨areaIndex (0, 4, 5), false, ((mkRat (592449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [57, 106, 9, 3, 8, 88], ⟨areaIndex (3, 4, 5), true, ((mkRat (265831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [57, 106, 9, 3, 17, 35, 46], ⟨areaIndex (4, 5, 9), true, ((mkRat (148861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [57, 30, 100, 81, 102, 34, 45], ⟨areaIndex (4, 6, 8), true, ((mkRat (36683) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [57, 30, 100, 81, 17, 35, 46], ⟨areaIndex (4, 6, 9), true, ((mkRat (55149) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [61, 87, 14, 99, 12, 40, 46], ⟨areaIndex (3, 6, 9), true, ((mkRat (28009) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [63, 42, 93, 6, 12, 40, 114], ⟨areaIndex (3, 5, 9), true, ((mkRat (1467) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [64, 110, 101, 9, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (9533) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [64, 110, 101, 9, 64], ⟨areaIndex (3, 4, 5), false, ((mkRat (57617) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [109, 50, 93, 14, 5, 89], ⟨areaIndex (2, 4, 6), true, ((mkRat (2021) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [109, 50, 93, 14, 12, 46, 115], ⟨areaIndex (3, 6, 9), true, ((mkRat (126021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 0, 2, true⟩, [67, 91, 30, 28, 56, 60], ⟨areaIndex (0, 2, 6), false, ((mkRat (744369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 0, 3, true⟩, [67, 91, 30, 28, 57, 4], ⟨areaIndex (0, 3, 6), false, ((mkRat (665901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 3, 8, true⟩, [67, 91, 30, 28, 71, 74], ⟨areaIndex (3, 6, 8), false, ((mkRat (633231) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [72, 50, 36, 33, 1, 8, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (92599) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 7, false⟩, [72, 50, 36, 33, 105, 107, 95], ⟨areaIndex (2, 6, 7), true, ((mkRat (227877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 5, true⟩, [72, 50, 36, 33, 106, 110], ⟨areaIndex (3, 5, 6), true, ((mkRat (5827) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [75, 51, 48, 46, 30, 33, 94], ⟨areaIndex (1, 6, 9), true, ((mkRat (99699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [75, 51, 48, 46, 91, 118, 124], ⟨areaIndex (2, 6, 9), true, ((mkRat (36453) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [76, 52, 49, 46, 38, 89, 96], ⟨areaIndex (2, 5, 9), true, ((mkRat (104441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [122, 54, 49, 119, 88, 33, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (12617) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [77, 53, 51, 111, 108, 38, 39], ⟨areaIndex (2, 3, 9), true, ((mkRat (99559) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (6790320943) 12500000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [103, 68], ⟨areaIndex (2, 3, 4), true, ((mkRat (23403) 125000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (6790320943) 12500000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [104, 67], ⟨areaIndex (1, 3, 4), true, ((mkRat (158169) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [115, 9, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (948) 3125))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [112, 14, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (83183) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [113, 14, 21], ⟨areaIndex (0, 4, 9), true, ((mkRat (148149) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [118, 28, 33], ⟨areaIndex (1, 2, 4), true, ((mkRat (19709) 62500))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [127, 28, 126], ⟨areaIndex (1, 2, 9), true, ((mkRat (338511) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [125, 30, 36], ⟨areaIndex (1, 3, 5), true, ((mkRat (15127) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 134, 5, 11, 64], ⟨areaIndex (0, 2, 8), true, ((mkRat (517333) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [132, 9, 138, 8, 57], ⟨areaIndex (3, 4, 5), true, ((mkRat (67181) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [131, 135, 46, 5, 64], ⟨areaIndex (2, 4, 9), true, ((mkRat (121129) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [140, 14, 50, 8, 109], ⟨areaIndex (3, 4, 6), true, ((mkRat (8699) 50000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [50, 4, 42, 8, 118, 9, 121], ⟨areaIndex (2, 4, 5), true, ((mkRat (18539) 125000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [103, 20, 30, 139, 28, 11, 59], ⟨areaIndex (2, 3, 6), true, ((mkRat (163847) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [101, 28, 50, 0, 14, 27, 68], ⟨areaIndex (0, 5, 6), true, ((mkRat (8901) 62500))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [140, 28, 50, 103, 142, 27, 68], ⟨areaIndex (3, 5, 6), true, ((mkRat (7799) 62500))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [8, 36, 101, 30, 9, 33, 117], ⟨areaIndex (0, 1, 6), true, ((mkRat (202449) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [45, 147, 134, 30, 11, 33, 64], ⟨areaIndex (1, 6, 8), true, ((mkRat (76689) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [45, 116, 134, 38, 11, 143, 64], ⟨areaIndex (2, 5, 8), true, ((mkRat (161957) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [50, 14, 145], ⟨areaIndex (0, 4, 5), true, ((mkRat (10263) 31250))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [144, 28, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (349847) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [146, 30, 36], ⟨areaIndex (1, 3, 5), true, ((mkRat (4856) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [57, 152, 9, 3, 2, 64], ⟨areaIndex (0, 4, 5), false, ((mkRat (582089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [57, 152, 9, 3, 58, 70], ⟨areaIndex (1, 4, 5), false, ((mkRat (451707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [57, 152, 9, 3, 8, 132], ⟨areaIndex (3, 4, 5), true, ((mkRat (137823) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [57, 152, 9, 3, 135, 129, 46], ⟨areaIndex (4, 5, 9), true, ((mkRat (156919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [57, 30, 123, 147, 134, 34, 45], ⟨areaIndex (4, 6, 8), true, ((mkRat (3059) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [57, 30, 123, 147, 135, 129, 46], ⟨areaIndex (4, 6, 9), true, ((mkRat (57423) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [120, 42, 145, 116, 133, 130, 119], ⟨areaIndex (3, 5, 9), true, ((mkRat (12841) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [64, 155, 150, 9, 1, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (238763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [64, 155, 150, 9, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (47983) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [64, 155, 150, 9, 64], ⟨areaIndex (3, 4, 5), false, ((mkRat (113879) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [153, 50, 145, 14, 61, 62], ⟨areaIndex (0, 2, 6), false, ((mkRat (370093) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [153, 50, 145, 14, 5, 143], ⟨areaIndex (2, 4, 6), true, ((mkRat (5383) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [153, 50, 145, 14, 133, 46, 159], ⟨areaIndex (3, 6, 9), true, ((mkRat (66133) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [154, 50, 36, 33, 1, 8, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (92613) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [154, 50, 36, 33, 151, 131, 38], ⟨areaIndex (2, 3, 6), true, ((mkRat (1033) 6250))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 9, false⟩, [154, 50, 36, 33, 137, 141, 128], ⟨areaIndex (2, 6, 9), true, ((mkRat (39017) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [76, 52, 49, 46, 30, 33, 148], ⟨areaIndex (1, 6, 9), true, ((mkRat (12613) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [76, 52, 49, 46, 38, 143, 149], ⟨areaIndex (2, 5, 9), true, ((mkRat (27317) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [122, 54, 49, 165, 132, 33, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (102571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [77, 53, 51, 156, 131, 38, 39], ⟨areaIndex (2, 3, 9), true, ((mkRat (26133) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (6790320943) 12500000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [151, 68], ⟨areaIndex (2, 3, 4), true, ((mkRat (9559) 50000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (6790320943) 12500000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [136, 67], ⟨areaIndex (1, 3, 4), true, ((mkRat (86489) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [159, 9, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (31441) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [157, 14, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (6779) 20000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [158, 14, 21], ⟨areaIndex (0, 4, 9), true, ((mkRat (150423) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [167, 28, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (4391) 12500))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [164, 28, 33], ⟨areaIndex (1, 2, 4), true, ((mkRat (12823) 40000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [168, 28, 169], ⟨areaIndex (1, 2, 9), true, ((mkRat (87493) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [174, 9, 152, 8, 57], ⟨areaIndex (3, 4, 5), true, ((mkRat (277023) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [173, 177, 46, 5, 64], ⟨areaIndex (2, 4, 9), true, ((mkRat (123189) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [181, 14, 50, 8, 153], ⟨areaIndex (3, 4, 6), true, ((mkRat (178403) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [50, 4, 42, 8, 164, 9, 121], ⟨areaIndex (2, 4, 5), true, ((mkRat (149043) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [150, 28, 50, 0, 14, 27, 68], ⟨areaIndex (0, 5, 6), true, ((mkRat (143493) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [20, 180, 54, 0, 24, 28, 69], ⟨areaIndex (0, 6, 9), true, ((mkRat (11707) 125000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [181, 28, 50, 178, 183, 27, 68], ⟨areaIndex (3, 5, 6), true, ((mkRat (16023) 125000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [8, 36, 150, 30, 9, 33, 162], ⟨areaIndex (0, 1, 6), true, ((mkRat (51491) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [45, 188, 176, 30, 11, 33, 64], ⟨areaIndex (1, 6, 8), true, ((mkRat (19369) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [45, 161, 176, 38, 11, 184, 64], ⟨areaIndex (2, 5, 8), true, ((mkRat (5101) 31250))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [50, 14, 185], ⟨areaIndex (0, 4, 5), true, ((mkRat (329493) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [158, 14, 186], ⟨areaIndex (0, 4, 9), true, ((mkRat (150751) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [187, 30, 36], ⟨areaIndex (1, 3, 5), true, ((mkRat (39273) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [57, 193, 9, 160, 2, 64], ⟨areaIndex (0, 4, 5), false, ((mkRat (3617) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [57, 193, 9, 160, 58, 70], ⟨areaIndex (1, 4, 5), false, ((mkRat (112803) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [57, 193, 9, 160, 8, 174], ⟨areaIndex (3, 4, 5), true, ((mkRat (139939) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [57, 193, 9, 160, 192, 171, 46], ⟨areaIndex (4, 5, 9), true, ((mkRat (79699) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [57, 30, 166, 188, 176, 34, 45], ⟨areaIndex (4, 6, 8), true, ((mkRat (77091) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [57, 30, 166, 188, 192, 171, 46], ⟨areaIndex (4, 6, 9), true, ((mkRat (3623) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [163, 42, 185, 161, 175, 172, 165], ⟨areaIndex (3, 5, 9), true, ((mkRat (134497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [64, 196, 191, 9, 1, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (119759) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [64, 196, 191, 9, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (96067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [64, 196, 191, 9, 64], ⟨areaIndex (3, 4, 5), false, ((mkRat (284159) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [194, 50, 185, 14, 61, 62], ⟨areaIndex (0, 2, 6), false, ((mkRat (738673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [194, 50, 185, 14, 5, 184], ⟨areaIndex (2, 4, 6), true, ((mkRat (33869) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [194, 50, 185, 14, 175, 46, 200], ⟨areaIndex (3, 6, 9), true, ((mkRat (135249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [195, 50, 36, 33, 1, 8, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (370757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [195, 50, 36, 33, 178, 173, 38], ⟨areaIndex (2, 3, 6), true, ((mkRat (16647) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 9, false⟩, [195, 50, 36, 33, 180, 182, 170], ⟨areaIndex (2, 6, 9), true, ((mkRat (161749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [76, 52, 49, 46, 30, 33, 189], ⟨areaIndex (1, 6, 9), true, ((mkRat (10111) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [76, 52, 49, 46, 38, 184, 190], ⟨areaIndex (2, 5, 9), true, ((mkRat (109531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [122, 54, 49, 206, 174, 33, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (52373) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [77, 53, 51, 197, 173, 38, 39], ⟨areaIndex (2, 3, 9), true, ((mkRat (13127) 125000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (6790320943) 12500000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [178, 68], ⟨areaIndex (2, 3, 4), true, ((mkRat (191963) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (6790320943) 12500000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [179, 67], ⟨areaIndex (1, 3, 4), true, ((mkRat (21981) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [200, 9, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (320497) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [198, 14, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (170091) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [199, 14, 186], ⟨areaIndex (0, 4, 9), true, ((mkRat (4728) 15625))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [208, 28, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (35247) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [205, 28, 33], ⟨areaIndex (1, 2, 4), true, ((mkRat (80369) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [209, 28, 210], ⟨areaIndex (1, 2, 9), true, ((mkRat (355859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [215, 9, 193, 8, 57], ⟨areaIndex (3, 4, 5), true, ((mkRat (17509) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [214, 218, 46, 5, 64], ⟨areaIndex (2, 4, 9), true, ((mkRat (24753) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [222, 14, 50, 8, 194], ⟨areaIndex (3, 4, 6), true, ((mkRat (179943) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [50, 4, 42, 8, 205, 9, 121], ⟨areaIndex (2, 4, 5), true, ((mkRat (9323) 62500))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [191, 28, 50, 0, 14, 27, 68], ⟨areaIndex (0, 5, 6), true, ((mkRat (8979) 62500))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [20, 221, 54, 0, 24, 28, 69], ⟨areaIndex (0, 6, 9), true, ((mkRat (94253) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [222, 28, 50, 219, 224, 27, 68], ⟨areaIndex (3, 5, 6), true, ((mkRat (129113) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [8, 36, 191, 30, 9, 33, 203], ⟨areaIndex (0, 1, 6), true, ((mkRat (206531) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [45, 229, 217, 30, 11, 33, 64], ⟨areaIndex (1, 6, 8), true, ((mkRat (155227) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [45, 202, 217, 38, 11, 225, 64], ⟨areaIndex (2, 5, 8), true, ((mkRat (20433) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [50, 14, 226], ⟨areaIndex (0, 4, 5), true, ((mkRat (5151) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [199, 14, 227], ⟨areaIndex (0, 4, 9), true, ((mkRat (303189) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [228, 30, 36], ⟨areaIndex (1, 3, 5), true, ((mkRat (315113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [57, 234, 9, 201, 2, 64], ⟨areaIndex (0, 4, 5), false, ((mkRat (2889) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [57, 234, 9, 201, 58, 70], ⟨areaIndex (1, 4, 5), false, ((mkRat (451077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [57, 234, 9, 201, 8, 215], ⟨areaIndex (3, 4, 5), true, ((mkRat (70231) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [57, 234, 9, 201, 233, 212, 46], ⟨areaIndex (4, 5, 9), true, ((mkRat (6413) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [57, 30, 207, 229, 217, 34, 45], ⟨areaIndex (4, 6, 8), true, ((mkRat (77201) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [57, 30, 207, 229, 233, 212, 46], ⟨areaIndex (4, 6, 9), true, ((mkRat (58451) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [204, 42, 226, 202, 216, 213, 206], ⟨areaIndex (3, 5, 9), true, ((mkRat (136077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [64, 237, 232, 9, 1, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (239637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [64, 237, 232, 9, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (96083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [64, 237, 232, 9, 64], ⟨areaIndex (3, 4, 5), false, ((mkRat (568147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [235, 50, 226, 14, 61, 62], ⟨areaIndex (0, 2, 6), false, ((mkRat (738257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [235, 50, 226, 14, 5, 225], ⟨areaIndex (2, 4, 6), true, ((mkRat (4241) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [235, 50, 226, 14, 216, 46, 241], ⟨areaIndex (3, 6, 9), true, ((mkRat (2731) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [236, 50, 36, 33, 1, 8, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (9271) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [236, 50, 36, 33, 219, 214, 38], ⟨areaIndex (2, 3, 6), true, ((mkRat (166899) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 9, false⟩, [236, 50, 36, 33, 221, 223, 211], ⟨areaIndex (2, 6, 9), true, ((mkRat (163251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [76, 52, 49, 46, 30, 33, 230], ⟨areaIndex (1, 6, 9), true, ((mkRat (50573) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [76, 52, 49, 46, 38, 225, 231], ⟨areaIndex (2, 5, 9), true, ((mkRat (54789) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [122, 54, 49, 247, 215, 33, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (105167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [77, 53, 51, 238, 214, 38, 39], ⟨areaIndex (2, 3, 9), true, ((mkRat (13139) 125000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (6790320943) 12500000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [219, 68], ⟨areaIndex (2, 3, 4), true, ((mkRat (192613) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (6790320943) 12500000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [220, 67], ⟨areaIndex (1, 3, 4), true, ((mkRat (88171) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [241, 9, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (322077) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [239, 14, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (170201) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [240, 14, 227], ⟨areaIndex (0, 4, 9), true, ((mkRat (60831) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [249, 28, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (352899) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [246, 28, 33], ⟨areaIndex (1, 2, 4), true, ((mkRat (20107) 62500))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [250, 28, 251], ⟨areaIndex (1, 2, 9), true, ((mkRat (357397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [256, 9, 234, 8, 57], ⟨areaIndex (3, 4, 5), true, ((mkRat (28097) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [255, 259, 46, 5, 64], ⟨areaIndex (2, 4, 9), true, ((mkRat (31067) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [263, 14, 50, 8, 235], ⟨areaIndex (3, 4, 6), true, ((mkRat (90181) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [50, 4, 42, 8, 246, 9, 121], ⟨areaIndex (2, 4, 5), true, ((mkRat (149201) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [232, 28, 50, 0, 14, 27, 68], ⟨areaIndex (0, 5, 6), true, ((mkRat (143691) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [20, 262, 54, 0, 24, 28, 69], ⟨areaIndex (0, 6, 9), true, ((mkRat (94409) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [263, 28, 50, 260, 265, 27, 68], ⟨areaIndex (3, 5, 6), true, ((mkRat (129379) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [8, 36, 232, 30, 9, 33, 244], ⟨areaIndex (0, 1, 6), true, ((mkRat (206621) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [45, 270, 258, 30, 11, 33, 64], ⟨areaIndex (1, 6, 8), true, ((mkRat (155273) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [45, 243, 258, 38, 11, 266, 64], ⟨areaIndex (2, 5, 8), true, ((mkRat (20439) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [50, 14, 267], ⟨areaIndex (0, 4, 5), true, ((mkRat (329691) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [240, 14, 268], ⟨areaIndex (0, 4, 9), true, ((mkRat (304311) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [269, 30, 36], ⟨areaIndex (1, 3, 5), true, ((mkRat (315379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [57, 275, 9, 242, 2, 64], ⟨areaIndex (0, 4, 5), false, ((mkRat (9024) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [57, 275, 9, 242, 58, 70], ⟨areaIndex (1, 4, 5), false, ((mkRat (225519) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [57, 275, 9, 242, 8, 256], ⟨areaIndex (3, 4, 5), true, ((mkRat (140597) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [57, 275, 9, 242, 274, 253, 46], ⟨areaIndex (4, 5, 9), true, ((mkRat (80387) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [57, 30, 248, 270, 258, 34, 45], ⟨areaIndex (4, 6, 8), true, ((mkRat (154439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [57, 30, 248, 270, 274, 253, 46], ⟨areaIndex (4, 6, 9), true, ((mkRat (117163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [245, 42, 267, 243, 257, 254, 247], ⟨areaIndex (3, 5, 9), true, ((mkRat (27307) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [64, 278, 273, 9, 1, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (29957) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [64, 278, 273, 9, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (48043) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [64, 278, 273, 9, 64], ⟨areaIndex (3, 4, 5), false, ((mkRat (14203) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [276, 50, 267, 14, 61, 62], ⟨areaIndex (0, 2, 6), false, ((mkRat (369069) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [276, 50, 267, 14, 5, 266], ⟨areaIndex (2, 4, 6), true, ((mkRat (135779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [276, 50, 267, 14, 257, 46, 282], ⟨areaIndex (3, 6, 9), true, ((mkRat (68449) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [277, 50, 36, 33, 1, 8, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (23179) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [277, 50, 36, 33, 260, 255, 38], ⟨areaIndex (2, 3, 6), true, ((mkRat (20891) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 9, false⟩, [277, 50, 36, 33, 262, 264, 252], ⟨areaIndex (2, 6, 9), true, ((mkRat (32741) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [76, 52, 49, 46, 30, 33, 271], ⟨areaIndex (1, 6, 9), true, ((mkRat (3161) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [76, 52, 49, 46, 38, 266, 272], ⟨areaIndex (2, 5, 9), true, ((mkRat (27397) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [122, 54, 49, 288, 256, 33, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (2631) 25000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [77, 53, 51, 279, 255, 38, 39], ⟨areaIndex (2, 3, 9), true, ((mkRat (105191) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (6790320943) 12500000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [260, 68], ⟨areaIndex (2, 3, 4), true, ((mkRat (12053) 62500))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (6790320943) 12500000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [261, 67], ⟨areaIndex (1, 3, 4), true, ((mkRat (176471) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [282, 9, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (64507) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [280, 14, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (340439) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [281, 14, 268], ⟨areaIndex (0, 4, 9), true, ((mkRat (76143) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [290, 28, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (44141) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [287, 28, 33], ⟨areaIndex (1, 2, 4), true, ((mkRat (321779) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [291, 28, 292], ⟨areaIndex (1, 2, 9), true, ((mkRat (357857) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [297, 9, 275, 8, 57], ⟨areaIndex (3, 4, 5), true, ((mkRat (140603) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [296, 300, 46, 5, 64], ⟨areaIndex (2, 4, 9), true, ((mkRat (124421) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [304, 14, 50, 8, 276], ⟨areaIndex (3, 4, 6), true, ((mkRat (180483) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [50, 4, 42, 8, 287, 9, 121], ⟨areaIndex (2, 4, 5), true, ((mkRat (149211) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [273, 28, 50, 0, 14, 27, 68], ⟨areaIndex (0, 5, 6), true, ((mkRat (28739) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [20, 303, 54, 0, 24, 28, 69], ⟨areaIndex (0, 6, 9), true, ((mkRat (18891) 200000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [304, 28, 50, 301, 306, 27, 68], ⟨areaIndex (3, 5, 6), true, ((mkRat (2023) 15625))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [8, 36, 273, 30, 9, 33, 285], ⟨areaIndex (0, 1, 6), true, ((mkRat (41327) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [45, 311, 299, 30, 11, 33, 64], ⟨areaIndex (1, 6, 8), true, ((mkRat (1941) 12500))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [45, 284, 299, 38, 11, 307, 64], ⟨areaIndex (2, 5, 8), true, ((mkRat (163523) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [50, 14, 308], ⟨areaIndex (0, 4, 5), true, ((mkRat (65939) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [281, 14, 309], ⟨areaIndex (0, 4, 9), true, ((mkRat (152309) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [310, 30, 36], ⟨areaIndex (1, 3, 5), true, ((mkRat (19717) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [57, 316, 9, 283, 2, 64], ⟨areaIndex (0, 4, 5), false, ((mkRat (144361) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [57, 316, 9, 283, 58, 70], ⟨areaIndex (1, 4, 5), false, ((mkRat (18041) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [57, 316, 9, 283, 8, 297], ⟨areaIndex (3, 4, 5), true, ((mkRat (70321) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [57, 316, 9, 283, 315, 294, 46], ⟨areaIndex (4, 5, 9), true, ((mkRat (160897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [57, 30, 289, 311, 299, 34, 45], ⟨areaIndex (4, 6, 8), true, ((mkRat (30889) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [57, 30, 289, 311, 315, 294, 46], ⟨areaIndex (4, 6, 9), true, ((mkRat (117219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [286, 42, 308, 284, 298, 295, 288], ⟨areaIndex (3, 5, 9), true, ((mkRat (68351) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [64, 319, 314, 9, 1, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (239659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [64, 319, 314, 9, 64], ⟨areaIndex (3, 4, 5), false, ((mkRat (142029) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [317, 50, 308, 14, 61, 62], ⟨areaIndex (0, 2, 6), false, ((mkRat (46131) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [317, 50, 308, 14, 5, 307], ⟨areaIndex (2, 4, 6), true, ((mkRat (67901) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [317, 50, 308, 14, 298, 46, 323], ⟨areaIndex (3, 6, 9), true, ((mkRat (68503) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [318, 50, 36, 33, 1, 8, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (46359) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [318, 50, 36, 33, 301, 296, 38], ⟨areaIndex (2, 3, 6), true, ((mkRat (6689) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 9, false⟩, [318, 50, 36, 33, 303, 305, 293], ⟨areaIndex (2, 6, 9), true, ((mkRat (81919) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [76, 52, 49, 46, 30, 33, 312], ⟨areaIndex (1, 6, 9), true, ((mkRat (101153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [76, 52, 49, 46, 38, 307, 313], ⟨areaIndex (2, 5, 9), true, ((mkRat (109591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [122, 54, 49, 328, 297, 33, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (105259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [77, 53, 51, 320, 296, 38, 39], ⟨areaIndex (2, 3, 9), true, ((mkRat (5261) 50000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (6790320943) 12500000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [301, 68], ⟨areaIndex (2, 3, 4), true, ((mkRat (192973) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (6790320943) 12500000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [302, 67], ⟨areaIndex (1, 3, 4), true, ((mkRat (44127) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [323, 9, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (161351) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [321, 14, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (68089) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [322, 14, 309], ⟨areaIndex (0, 4, 9), true, ((mkRat (152337) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [330, 28, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (14129) 40000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [327, 28, 33], ⟨areaIndex (1, 2, 4), true, ((mkRat (160901) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [331, 28, 332], ⟨areaIndex (1, 2, 9), true, ((mkRat (357991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [337, 9, 316, 8, 57], ⟨areaIndex (3, 4, 5), true, ((mkRat (281287) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [336, 340, 46, 5, 64], ⟨areaIndex (2, 4, 9), true, ((mkRat (124479) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [344, 14, 50, 8, 317], ⟨areaIndex (3, 4, 6), true, ((mkRat (7221) 40000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [50, 4, 42, 8, 327, 9, 121], ⟨areaIndex (2, 4, 5), true, ((mkRat (74607) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [314, 28, 50, 0, 14, 27, 68], ⟨areaIndex (0, 5, 6), true, ((mkRat (8981) 62500))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [20, 343, 54, 0, 24, 28, 69], ⟨areaIndex (0, 6, 9), true, ((mkRat (94469) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [344, 28, 50, 341, 346, 27, 68], ⟨areaIndex (3, 5, 6), true, ((mkRat (129507) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [8, 36, 314, 30, 9, 33, 325], ⟨areaIndex (0, 1, 6), true, ((mkRat (206637) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [45, 284, 339, 38, 11, 347, 64], ⟨areaIndex (2, 5, 8), true, ((mkRat (81763) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [50, 14, 348], ⟨areaIndex (0, 4, 5), true, ((mkRat (10303) 31250))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [322, 14, 349], ⟨areaIndex (0, 4, 9), true, ((mkRat (19043) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [350, 30, 36], ⟨areaIndex (1, 3, 5), true, ((mkRat (315507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [57, 355, 9, 324, 2, 64], ⟨areaIndex (0, 4, 5), false, ((mkRat (577409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [57, 355, 9, 324, 58, 70], ⟨areaIndex (1, 4, 5), false, ((mkRat (22551) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [57, 355, 9, 324, 8, 337], ⟨areaIndex (3, 4, 5), true, ((mkRat (281317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [57, 30, 329, 351, 354, 334, 46], ⟨areaIndex (4, 6, 9), true, ((mkRat (117233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [326, 42, 348, 284, 338, 335, 328], ⟨areaIndex (3, 5, 9), true, ((mkRat (3419) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [64, 358, 353, 9, 1, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (11983) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [64, 358, 353, 9, 64], ⟨areaIndex (3, 4, 5), false, ((mkRat (113623) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [356, 50, 348, 14, 5, 347], ⟨areaIndex (2, 4, 6), true, ((mkRat (135811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [356, 50, 348, 14, 338, 46, 360], ⟨areaIndex (3, 6, 9), true, ((mkRat (34261) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [357, 50, 36, 33, 1, 8, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (2967) 8000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [357, 50, 36, 33, 341, 336, 38], ⟨areaIndex (2, 3, 6), true, ((mkRat (20909) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 9, false⟩, [357, 50, 36, 33, 343, 345, 333], ⟨areaIndex (2, 6, 9), true, ((mkRat (4097) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [76, 52, 49, 46, 38, 347, 352], ⟨areaIndex (2, 5, 9), true, ((mkRat (13699) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [122, 54, 49, 364, 337, 33, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (6579) 62500))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (6790320943) 12500000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [341, 68], ⟨areaIndex (2, 3, 4), true, ((mkRat (96513) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (6790320943) 12500000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [342, 67], ⟨areaIndex (1, 3, 4), true, ((mkRat (176521) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [359, 14, 349], ⟨areaIndex (0, 4, 9), true, ((mkRat (152351) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [366, 28, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (44159) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [363, 28, 33], ⟨areaIndex (1, 2, 4), true, ((mkRat (321811) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [367, 28, 332], ⟨areaIndex (1, 2, 9), true, ((mkRat (358033) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [371, 9, 355, 8, 57], ⟨areaIndex (3, 4, 5), true, ((mkRat (140659) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [370, 372, 46, 5, 64], ⟨areaIndex (2, 4, 9), true, ((mkRat (124501) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [376, 14, 50, 8, 356], ⟨areaIndex (3, 4, 6), true, ((mkRat (180541) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [50, 4, 42, 8, 363, 9, 121], ⟨areaIndex (2, 4, 5), true, ((mkRat (29843) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [20, 375, 54, 0, 24, 28, 69], ⟨areaIndex (0, 6, 9), true, ((mkRat (94473) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [376, 28, 50, 373, 378, 27, 68], ⟨areaIndex (3, 5, 6), true, ((mkRat (64761) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [8, 36, 353, 30, 9, 33, 362], ⟨areaIndex (0, 1, 6), true, ((mkRat (103319) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [359, 14, 380], ⟨areaIndex (0, 4, 9), true, ((mkRat (152353) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [381, 30, 36], ⟨areaIndex (1, 3, 5), true, ((mkRat (157761) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [57, 384, 9, 361, 2, 64], ⟨areaIndex (0, 4, 5), false, ((mkRat (288697) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [57, 384, 9, 361, 58, 70], ⟨areaIndex (1, 4, 5), false, ((mkRat (451017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [57, 384, 9, 361, 8, 371], ⟨areaIndex (3, 4, 5), true, ((mkRat (28133) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [57, 30, 365, 382, 383, 369, 46], ⟨areaIndex (4, 6, 9), true, ((mkRat (117237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [385, 50, 348, 14, 5, 379], ⟨areaIndex (2, 4, 6), true, ((mkRat (27163) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [385, 50, 348, 14, 8, 387], ⟨areaIndex (3, 4, 6), true, ((mkRat (180547) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [386, 50, 36, 33, 373, 370, 38], ⟨areaIndex (2, 3, 6), true, ((mkRat (167293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 9, false⟩, [386, 50, 36, 33, 375, 377, 368], ⟨areaIndex (2, 6, 9), true, ((mkRat (81947) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (6790320943) 12500000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [373, 68], ⟨areaIndex (2, 3, 4), true, ((mkRat (48263) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (6790320943) 12500000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [374, 67], ⟨areaIndex (1, 3, 4), true, ((mkRat (88263) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [388, 14, 380], ⟨areaIndex (0, 4, 9), true, ((mkRat (30471) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [391, 28, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (353293) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [389, 28, 33], ⟨areaIndex (1, 2, 4), true, ((mkRat (64363) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [392, 28, 332], ⟨areaIndex (1, 2, 9), true, ((mkRat (358047) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [394, 9, 384, 8, 57], ⟨areaIndex (3, 4, 5), true, ((mkRat (281331) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [393, 395, 46, 5, 64], ⟨areaIndex (2, 4, 9), true, ((mkRat (124511) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [399, 28, 50, 396, 390, 27, 68], ⟨areaIndex (3, 5, 6), true, ((mkRat (129529) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [401, 30, 36], ⟨areaIndex (1, 3, 5), true, ((mkRat (315529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [57, 402, 9, 361, 58, 70], ⟨areaIndex (1, 4, 5), false, ((mkRat (56377) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 9, false⟩, [403, 50, 36, 33, 398, 400, 368], ⟨areaIndex (2, 6, 9), true, ((mkRat (1639) 10000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (6790320943) 12500000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [397, 67], ⟨areaIndex (1, 3, 4), true, ((mkRat (11033) 62500))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [404, 28, 332], ⟨areaIndex (1, 2, 9), true, ((mkRat (358053) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [45, 1, 405, 11, 64], ⟨areaIndex (1, 3, 8), true, ((mkRat (79767) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [20, 406, 54, 0, 24, 28, 69], ⟨areaIndex (0, 6, 9), true, ((mkRat (3779) 40000))⟩⟩]⟩, .unit ⟨[.physical ⟨.order, [(1, [0]), (-1, [1])]⟩,
    .endpoint 1 true,
    .physical ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    .endpoint 0 true,
    .endpoint 2 true,
    .endpoint 4 true,
    .endpoint 5 false,
    .endpoint 6 true,
    .endpoint 7 true,
    .endpoint 11 false,
    .endpoint 13 false,
    .physical ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    .physical ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    .physical ⟨.endpoint 9 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    .endpoint 0 false,
    .endpoint 3 true,
    .endpoint 7 false,
    .endpoint 11 true,
    .physical ⟨.endpoint 11 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    .endpoint 8 false,
    .physical ⟨.endpoint 14 (0, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 7]), (1, [6])]⟩,
    .endpoint 2 false,
    .physical ⟨.endpoint 20 (0, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    .endpoint 3 false,
    .physical ⟨.endpoint 408 (0, 6, 9) false, [((mkRat (-3779) 40000), []), (-1, [6, 13]), (1, [7, 12])]⟩,
    .physical ⟨.endpoint 22 (0, 7, 8) true, [((mkRat (-279) 1000), []), (1, [8, 11]), (-1, [9, 10])]⟩,
    .endpoint 12 true,
    .physical ⟨.endpoint 23 (0, 7, 9) true, [((mkRat (-93) 1000), []), (1, [8, 13]), (-1, [9, 12])]⟩,
    .endpoint 10 false,
    .physical ⟨.endpoint 24 (0, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [10, 13]), (1, [11, 12])]⟩,
    .endpoint 9 false,
    .physical ⟨.endpoint 27 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    .physical ⟨.endpoint 28 (1, 2, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 1]), (1, [0, 6]), (1, [1, 7])]⟩,
    .endpoint 1 false,
    .physical ⟨.endpoint 30 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    .physical ⟨.endpoint 407 (1, 3, 8) true, [((mkRat (-79767) 250000), []), (-1, [0]), (1, [0, 10]), (-1, [2, 10]), (1, [11])]⟩,
    .physical ⟨.endpoint 34 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    .endpoint 4 false,
    .physical ⟨.endpoint 36 (1, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 4]), (1, [0, 6]), (1, [4, 7]), (-1, [5, 6])]⟩,
    .physical ⟨.endpoint 37 (1, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [0, 8]), (1, [0, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    .physical ⟨.endpoint 38 (2, 3, 5) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    .endpoint 6 false,
    .physical ⟨.endpoint 42 (2, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [1, 5]), (1, [1, 7]), (-1, [4, 7]), (1, [5, 6])]⟩,
    .physical ⟨.endpoint 46 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    .physical ⟨.endpoint 47 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    .endpoint 8 true,
    .endpoint 13 true,
    .physical ⟨.endpoint 50 (4, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [3, 7]), (1, [4]), (-1, [4, 7]), (1, [5, 6]), (-1, [6])]⟩,
    .physical ⟨.endpoint 54 (6, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [6, 11]), (1, [6, 13]), (1, [7, 10]), (-1, [7, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    .physical ⟨.endpoint 55 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    .physical ⟨.relation (.quad (0, 9, 8, 1) [6] false), [((mkRat (-449) 1000), []), (1, [0, 10]), (-1, [10, 13]), (1, [11, 12])]⟩,
    .physical ⟨.relation (.quad (0, 3, 7, 8) [5, 9] false), [((mkRat (-93) 125), []), (-1, [2, 8]), (1, [8, 11]), (1, [9]), (-1, [9, 10])]⟩,
    .physical ⟨.relation (.quad (0, 7, 8, 4) [6, 9] false), [((mkRat (-93) 125), []), (-1, [3, 11]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    .physical ⟨.relation (.quad (1, 5, 2, 3) [6] false), [((mkRat (-449) 1000), []), (1, [0]), (-1, [0, 4]), (1, [1, 2]), (-1, [1, 5])]⟩,
    .physical ⟨.relation (.quad (1, 5, 2, 4) [6] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (1, [1]), (-1, [1, 5])]⟩,
    .physical ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    .endpoint 9 true,
    .endpoint 10 true,
    .endpoint 5 true], [(5, [0, 1]), (216, [2]), (119, [2, 3]), (20, [2, 1]), (1, [2, 4]), (8, [2, 5]), (17, [2, 6]), (8, [2, 7]), (28, [2, 8]), (45, [2, 9]), (2, [2, 10]), (1, [11]), (21, [12, 9]), (75, [13, 14]), (145, [13, 15]), (8, [13, 7]), (27, [13, 16]), (7, [13, 17]), (5, [18, 19]), (53, [20, 21]), (34, [22, 4]), (6, [22, 23]), (1, [24, 4]), (9, [25, 26]), (8, [27, 28]), (4, [29, 19]), (1, [29, 30]), (122, [31, 16]), (7, [31, 17]), (1000, [32]), (22, [32, 3]), (15, [32, 33]), (51, [32, 21]), (295, [32, 6]), (798, [34]), (180, [34, 1]), (56, [34, 6]), (6, [35, 19]), (27, [36]), (2, [36, 3]), (56, [36, 33]), (29, [36, 21]), (25, [36, 37]), (11, [36, 28]), (22, [38, 14]), (11, [39, 28]), (39, [40]), (75, [40, 3]), (8, [40, 41]), (7, [40, 9]), (57, [42]), (73, [42, 3]), (53, [42, 21]), (4, [43]), (1, [43, 30]), (1, [44, 14]), (2, [44, 4]), (11, [44, 45]), (1, [44, 30]), (1, [44, 46]), (583, [47]), (198, [47, 3]), (123, [47, 4]), (1, [48, 4]), (20, [49]), (1, [49, 21]), (1, [50, 19]), (11, [51, 19]), (25, [52, 28]), (20, [53, 23]), (254, [54, 16]), (21, [55]), (1, [55, 3]), (2, [55, 21]), (1, [55, 56]), (36, [55, 57]), (3, [14, 14, 37]), (1, [3, 1, 33]), (12, [3, 1, 21]), (16, [3, 1, 6]), (7, [14, 33, 28]), (1, [3, 1, 9]), (8, [3, 4, 23]), (6, [14, 4, 41]), (4, [14, 21, 28]), (15, [3, 23, 6]), (1, [14, 15, 28]), (3, [14, 37, 28]), (1, [14, 37, 17]), (4, [1, 21, 58]), (19, [1, 21, 7]), (13, [1, 21, 16]), (3, [1, 21, 9]), (1, [1, 23, 58]), (4, [1, 15, 9]), (1, [1, 6, 7]), (16, [4, 23, 37]), (11, [4, 23, 6]), (1, [4, 23, 7]), (23, [4, 23, 8]), (3, [21, 23, 28]), (2, [4, 23, 9]), (3, [4, 41, 9]), (6, [4, 8, 28]), (2, [23, 37, 9]), (1, [23, 41, 9]), (1, [23, 8, 28])]⟩⟩

def bittt_node_rpmmpmmppmmmpmmStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (96423) 250000)), ((mkRat (31947) 250000), (mkRat (123587) 200000)), ((mkRat (187033) 500000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (36503) 100000), (mkRat (441077) 500000)), ((mkRat (346531) 1000000), (mkRat (881877) 1000000))]

def bittt_node_rpmmpmmppmmmpmmStage0Facts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))

def bittt_node_rpmmpmmppmmmpmmStage0SignData1 : List SignStep := (bittt_node_rpmmpmmppmmmpmmStage0.signs.drop 0).take 8
def bittt_node_rpmmpmmppmmmpmmStage0Facts1 : List SFact := bittt_node_rpmmpmmppmmmpmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmmStage0Facts0
theorem bittt_node_rpmmpmmppmmmpmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts0 bittt_node_rpmmpmmppmmmpmmStage0SignData1 = some bittt_node_rpmmpmmppmmmpmmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmmStage0SignData2 : List SignStep := (bittt_node_rpmmpmmppmmmpmmStage0.signs.drop 8).take 8
def bittt_node_rpmmpmmppmmmpmmStage0Facts2 : List SFact := bittt_node_rpmmpmmppmmmpmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmmStage0Facts1
theorem bittt_node_rpmmpmmppmmmpmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts1 bittt_node_rpmmpmmppmmmpmmStage0SignData2 = some bittt_node_rpmmpmmppmmmpmmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmmStage0SignData3 : List SignStep := (bittt_node_rpmmpmmppmmmpmmStage0.signs.drop 16).take 8
def bittt_node_rpmmpmmppmmmpmmStage0Facts3 : List SFact := bittt_node_rpmmpmmppmmmpmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmmStage0Facts2
theorem bittt_node_rpmmpmmppmmmpmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts2 bittt_node_rpmmpmmppmmmpmmStage0SignData3 = some bittt_node_rpmmpmmppmmmpmmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmmStage0SignData4 : List SignStep := (bittt_node_rpmmpmmppmmmpmmStage0.signs.drop 24).take 8
def bittt_node_rpmmpmmppmmmpmmStage0Facts4 : List SFact := bittt_node_rpmmpmmppmmmpmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmmStage0Facts3
theorem bittt_node_rpmmpmmppmmmpmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts3 bittt_node_rpmmpmmppmmmpmmStage0SignData4 = some bittt_node_rpmmpmmppmmmpmmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmmStage0SignData5 : List SignStep := (bittt_node_rpmmpmmppmmmpmmStage0.signs.drop 32).take 8
def bittt_node_rpmmpmmppmmmpmmStage0Facts5 : List SFact := bittt_node_rpmmpmmppmmmpmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmmStage0Facts4
theorem bittt_node_rpmmpmmppmmmpmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts4 bittt_node_rpmmpmmppmmmpmmStage0SignData5 = some bittt_node_rpmmpmmppmmmpmmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts0 bittt_node_rpmmpmmppmmmpmmStage0.signs = some bittt_node_rpmmpmmppmmmpmmStage0Facts5 := by
  let chunks := bittt_node_rpmmpmmppmmmpmmStage0SignData1 ++ (bittt_node_rpmmpmmppmmmpmmStage0SignData2 ++ (bittt_node_rpmmpmmppmmmpmmStage0SignData3 ++ (bittt_node_rpmmpmmppmmmpmmStage0SignData4 ++ (bittt_node_rpmmpmmppmmmpmmStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmmpmmppmmmpmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts0 steps = some bittt_node_rpmmpmmppmmmpmmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmmpmmppmmmpmmStage0Signs1_checked (replaySigns_compose bittt_node_rpmmpmmppmmmpmmStage0Signs2_checked (replaySigns_compose bittt_node_rpmmpmmppmmmpmmStage0Signs3_checked (replaySigns_compose bittt_node_rpmmpmmppmmmpmmStage0Signs4_checked (bittt_node_rpmmpmmppmmmpmmStage0Signs5_checked)))))

theorem bittt_node_rpmmpmmppmmmpmmStage0Seeds0_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Seeds1_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Seeds2_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Seeds3_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Seeds4_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Seeds5_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Seeds6_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Seeds7_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Seeds8_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmStage0.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Seeds9_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmStage0.area.seeds (72,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Seeds_checked : bittt_node_rpmmpmmppmmmpmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmpmmStage0Seeds0_checked, bittt_node_rpmmpmmppmmmpmmStage0Seeds1_checked, bittt_node_rpmmpmmppmmmpmmStage0Seeds2_checked, bittt_node_rpmmpmmppmmmpmmStage0Seeds3_checked, bittt_node_rpmmpmmppmmmpmmStage0Seeds4_checked, bittt_node_rpmmpmmppmmmpmmStage0Seeds5_checked, bittt_node_rpmmpmmppmmmpmmStage0Seeds6_checked, bittt_node_rpmmpmmppmmmpmmStage0Seeds7_checked, bittt_node_rpmmpmmppmmmpmmStage0Seeds8_checked, bittt_node_rpmmpmmppmmmpmmStage0Seeds9_checked]

def bittt_node_rpmmpmmppmmmpmmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (120409) 250000))⟩,
    ⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (118428671) 500000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (279) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨245, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨279, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, (1)⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨25, false, ((mkRat (96423) 250000))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (101769149) 125000000))⟩,
    ⟨45, false, ((mkRat (38532959) 50000000))⟩,
    ⟨123, false, ((mkRat (66356153) 113375000))⟩,
    ⟨124, false, ((mkRat (66356153) 113375000))⟩,
    ⟨128, false, ((mkRat (229553719) 250000000))⟩,
    ⟨134, false, ((mkRat (124226149) 226750000))⟩,
    ⟨138, false, ((mkRat (418087277) 500000000))⟩,
    ⟨145, false, ((mkRat (10622190697) 22675000000))⟩,
    ⟨158, false, ((mkRat (19302852751) 25000000000))⟩,
    ⟨238, false, ((mkRat (96157317857) 226750000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨457, false, ((mkRat (9557524661) 12500000000))⟩,
    ⟨458, false, ((mkRat (17267873251) 25000000000))⟩,
    ⟨28, true, ((mkRat (512011) 1000000))⟩,
    ⟨58, true, ((mkRat (13893) 125000))⟩,
    ⟨16, true, ((mkRat (93403) 500000))⟩,
    ⟨134, true, ((mkRat (6721) 50000))⟩,
    ⟨345, true, ((mkRat (246319) 1000000))⟩,
    ⟨234, true, ((mkRat (319) 2500))⟩,
    ⟨249, true, ((mkRat (12627) 125000))⟩,
    ⟨246, true, ((mkRat (94971) 1000000))⟩,
    ⟨134, true, ((mkRat (145861) 1000000))⟩,
    ⟨245, true, ((mkRat (129833) 1000000))⟩,
    ⟨36, true, ((mkRat (64523) 200000))⟩,
    ⟨236, true, ((mkRat (31311) 200000))⟩,
    ⟨356, true, ((mkRat (57147) 500000))⟩,
    ⟨56, true, ((mkRat (135641) 1000000))⟩,
    ⟨167, true, ((mkRat (35963) 250000))⟩,
    ⟨257, true, ((mkRat (127817) 1000000))⟩,
    ⟨258, true, ((mkRat (35809) 250000))⟩,
    ⟨267, true, ((mkRat (42969) 200000))⟩,
    ⟨468, true, ((mkRat (108069) 1000000))⟩,
    ⟨36, true, ((mkRat (68587) 200000))⟩,
    ⟨45, true, ((mkRat (321641) 1000000))⟩,
    ⟨48, true, ((mkRat (294069) 1000000))⟩,
    ⟨123, true, ((mkRat (68511) 200000))⟩,
    ⟨127, true, ((mkRat (451697) 1000000))⟩,
    ⟨135, true, ((mkRat (150147) 500000))⟩,
    ⟨247, true, ((mkRat (35877) 125000))⟩,
    ⟨234, true, ((mkRat (146571) 1000000))⟩,
    ⟨45, false, ((mkRat (59281) 100000))⟩,
    ⟨145, false, ((mkRat (28327) 62500))⟩,
    ⟨345, true, ((mkRat (66307) 250000))⟩,
    ⟨459, true, ((mkRat (74427) 500000))⟩,
    ⟨468, true, ((mkRat (29289) 200000))⟩,
    ⟨469, true, ((mkRat (55149) 500000))⟩,
    ⟨359, true, ((mkRat (29287) 250000))⟩,
    ⟨25, true, ((mkRat (47639) 500000))⟩,
    ⟨135, false, ((mkRat (568059) 1000000))⟩,
    ⟨345, false, ((mkRat (57671) 100000))⟩,
    ⟨246, true, ((mkRat (64621) 500000))⟩,
    ⟨369, true, ((mkRat (7873) 62500))⟩,
    ⟨26, false, ((mkRat (186537) 250000))⟩,
    ⟨36, false, ((mkRat (667427) 1000000))⟩,
    ⟨368, false, ((mkRat (25513) 40000))⟩,
    ⟨36, true, ((mkRat (369201) 1000000))⟩,
    ⟨267, true, ((mkRat (226941) 1000000))⟩,
    ⟨356, true, ((mkRat (116041) 1000000))⟩,
    ⟨169, true, ((mkRat (99607) 1000000))⟩,
    ⟨269, true, ((mkRat (36371) 250000))⟩,
    ⟨259, true, ((mkRat (13039) 125000))⟩,
    ⟨149, true, ((mkRat (100707) 1000000))⟩,
    ⟨239, true, ((mkRat (19903) 200000))⟩,
    ⟨234, true, ((mkRat (37439) 200000))⟩,
    ⟨134, true, ((mkRat (156187) 1000000))⟩,
    ⟨39, true, ((mkRat (75787) 250000))⟩,
    ⟨48, true, ((mkRat (66489) 200000))⟩,
    ⟨49, true, ((mkRat (148149) 500000))⟩,
    ⟨124, true, ((mkRat (157621) 500000))⟩,
    ⟨129, true, ((mkRat (338091) 1000000))⟩,
    ⟨135, true, ((mkRat (302041) 1000000))⟩,
    ⟨28, true, ((mkRat (20681) 40000))⟩,
    ⟨345, true, ((mkRat (267653) 1000000))⟩,
    ⟨249, true, ((mkRat (60527) 500000))⟩,
    ⟨346, true, ((mkRat (173463) 1000000))⟩,
    ⟨245, true, ((mkRat (147743) 1000000))⟩,
    ⟨236, true, ((mkRat (20473) 125000))⟩,
    ⟨56, true, ((mkRat (8901) 62500))⟩,
    ⟨356, true, ((mkRat (124523) 1000000))⟩,
    ⟨16, true, ((mkRat (202009) 1000000))⟩,
    ⟨168, true, ((mkRat (19143) 125000))⟩,
    ⟨258, true, ((mkRat (161429) 1000000))⟩,
    ⟨45, true, ((mkRat (10263) 31250))⟩,
    ⟨123, true, ((mkRat (43723) 125000))⟩,
    ⟨135, true, ((mkRat (310523) 1000000))⟩,
    ⟨45, false, ((mkRat (58267) 100000))⟩,
    ⟨145, false, ((mkRat (90349) 200000))⟩,
    ⟨345, true, ((mkRat (274761) 1000000))⟩,
    ⟨459, true, ((mkRat (31369) 200000))⟩,
    ⟨468, true, ((mkRat (76421) 500000))⟩,
    ⟨469, true, ((mkRat (1793) 15625))⟩,
    ⟨359, true, ((mkRat (128273) 1000000))⟩,
    ⟨15, true, ((mkRat (238633) 1000000))⟩,
    ⟨25, true, ((mkRat (47957) 500000))⟩,
    ⟨345, false, ((mkRat (113987) 200000))⟩,
    ⟨26, false, ((mkRat (742341) 1000000))⟩,
    ⟨246, true, ((mkRat (2687) 20000))⟩,
    ⟨369, true, ((mkRat (132171) 1000000))⟩,
    ⟨36, true, ((mkRat (37011) 100000))⟩,
    ⟨236, true, ((mkRat (33051) 200000))⟩,
    ⟨269, true, ((mkRat (77943) 500000))⟩,
    ⟨169, true, ((mkRat (50407) 500000))⟩,
    ⟨259, true, ((mkRat (109003) 1000000))⟩,
    ⟨149, true, ((mkRat (102213) 1000000))⟩,
    ⟨239, true, ((mkRat (104457) 1000000))⟩,
    ⟨234, true, ((mkRat (95573) 500000))⟩,
    ⟨134, true, ((mkRat (172269) 1000000))⟩,
    ⟨39, true, ((mkRat (314273) 1000000))⟩,
    ⟨48, true, ((mkRat (169421) 500000))⟩,
    ⟨49, true, ((mkRat (18797) 62500))⟩,
    ⟨123, true, ((mkRat (70251) 200000))⟩,
    ⟨124, true, ((mkRat (6407) 20000))⟩,
    ⟨129, true, ((mkRat (3497) 10000))⟩,
    ⟨345, true, ((mkRat (276257) 1000000))⟩,
    ⟨249, true, ((mkRat (61547) 500000))⟩,
    ⟨346, true, ((mkRat (35571) 200000))⟩,
    ⟨245, true, ((mkRat (74227) 500000))⟩,
    ⟨56, true, ((mkRat (143493) 1000000))⟩,
    ⟨69, true, ((mkRat (93619) 1000000))⟩,
    ⟨356, true, ((mkRat (127971) 1000000))⟩,
    ⟨16, true, ((mkRat (51379) 250000))⟩,
    ⟨168, true, ((mkRat (154731) 1000000))⟩,
    ⟨258, true, ((mkRat (81353) 500000))⟩,
    ⟨45, true, ((mkRat (329493) 1000000))⟩,
    ⟨49, true, ((mkRat (301371) 1000000))⟩,
    ⟨135, true, ((mkRat (313971) 1000000))⟩,
    ⟨45, false, ((mkRat (579251) 1000000))⟩,
    ⟨145, false, ((mkRat (451243) 1000000))⟩,
    ⟨345, true, ((mkRat (139573) 500000))⟩,
    ⟨459, true, ((mkRat (159279) 1000000))⟩,
    ⟨468, true, ((mkRat (154089) 1000000))⟩,
    ⟨469, true, ((mkRat (28947) 250000))⟩,
    ⟨359, true, ((mkRat (134323) 1000000))⟩,
    ⟨15, true, ((mkRat (239387) 1000000))⟩,
    ⟨25, true, ((mkRat (19203) 200000))⟩,
    ⟨345, false, ((mkRat (284429) 500000))⟩,
    ⟨26, false, ((mkRat (37041) 50000))⟩,
    ⟨246, true, ((mkRat (135257) 1000000))⟩,
    ⟨369, true, ((mkRat (3379) 25000))⟩,
    ⟨36, true, ((mkRat (185209) 500000))⟩,
    ⟨236, true, ((mkRat (166453) 1000000))⟩,
    ⟨269, true, ((mkRat (80757) 500000))⟩,
    ⟨169, true, ((mkRat (5051) 50000))⟩,
    ⟨259, true, ((mkRat (54631) 500000))⟩,
    ⟨149, true, ((mkRat (52279) 500000))⟩,
    ⟨239, true, ((mkRat (104937) 1000000))⟩,
    ⟨234, true, ((mkRat (191949) 1000000))⟩,
    ⟨134, true, ((mkRat (175061) 1000000))⟩,
    ⟨39, true, ((mkRat (320323) 1000000))⟩,
    ⟨48, true, ((mkRat (340089) 1000000))⟩,
    ⟨49, true, ((mkRat (302407) 1000000))⟩,
    ⟨123, true, ((mkRat (352453) 1000000))⟩,
    ⟨124, true, ((mkRat (321257) 1000000))⟩,
    ⟨129, true, ((mkRat (177767) 500000))⟩,
    ⟨345, true, ((mkRat (139703) 500000))⟩,
    ⟨249, true, ((mkRat (61829) 500000))⟩,
    ⟨346, true, ((mkRat (179411) 1000000))⟩,
    ⟨245, true, ((mkRat (148581) 1000000))⟩,
    ⟨56, true, ((mkRat (8979) 62500))⟩,
    ⟨69, true, ((mkRat (9421) 100000))⟩,
    ⟨356, true, ((mkRat (128909) 1000000))⟩,
    ⟨16, true, ((mkRat (206081) 1000000))⟩,
    ⟨168, true, ((mkRat (155007) 1000000))⟩,
    ⟨258, true, ((mkRat (8147) 50000))⟩,
    ⟨45, true, ((mkRat (5151) 15625))⟩,
    ⟨49, true, ((mkRat (151499) 500000))⟩,
    ⟨135, true, ((mkRat (314909) 1000000))⟩,
    ⟨45, false, ((mkRat (289161) 500000))⟩,
    ⟨145, false, ((mkRat (451107) 1000000))⟩,
    ⟨345, true, ((mkRat (4378) 15625))⟩,
    ⟨459, true, ((mkRat (32041) 200000))⟩,
    ⟨468, true, ((mkRat (15431) 100000))⟩,
    ⟨469, true, ((mkRat (116811) 1000000))⟩,
    ⟨359, true, ((mkRat (33973) 250000))⟩,
    ⟨15, true, ((mkRat (239507) 1000000))⟩,
    ⟨25, true, ((mkRat (96031) 1000000))⟩,
    ⟨345, false, ((mkRat (568687) 1000000))⟩,
    ⟨26, false, ((mkRat (185101) 250000))⟩,
    ⟨246, true, ((mkRat (27099) 200000))⟩,
    ⟨369, true, ((mkRat (136453) 1000000))⟩,
    ⟨36, true, ((mkRat (185251) 500000))⟩,
    ⟨236, true, ((mkRat (166887) 1000000))⟩,
    ⟨269, true, ((mkRat (163001) 1000000))⟩,
    ⟨169, true, ((mkRat (1579) 15625))⟩,
    ⟨259, true, ((mkRat (109309) 1000000))⟩,
    ⟨149, true, ((mkRat (20993) 200000))⟩,
    ⟨239, true, ((mkRat (21007) 200000))⟩,
    ⟨234, true, ((mkRat (48151) 250000))⟩,
    ⟨134, true, ((mkRat (43889) 250000))⟩,
    ⟨39, true, ((mkRat (80473) 250000))⟩,
    ⟨48, true, ((mkRat (34031) 100000))⟩,
    ⟨49, true, ((mkRat (304021) 1000000))⟩,
    ⟨123, true, ((mkRat (352887) 1000000))⟩,
    ⟨124, true, ((mkRat (64299) 200000))⟩,
    ⟨129, true, ((mkRat (357057) 1000000))⟩,
    ⟨345, true, ((mkRat (140119) 500000))⟩,
    ⟨249, true, ((mkRat (124171) 1000000))⟩,
    ⟨346, true, ((mkRat (179833) 1000000))⟩,
    ⟨245, true, ((mkRat (74307) 500000))⟩,
    ⟨56, true, ((mkRat (143691) 1000000))⟩,
    ⟨69, true, ((mkRat (18873) 200000))⟩,
    ⟨356, true, ((mkRat (129177) 1000000))⟩,
    ⟨16, true, ((mkRat (206171) 1000000))⟩,
    ⟨168, true, ((mkRat (155053) 1000000))⟩,
    ⟨258, true, ((mkRat (162989) 1000000))⟩,
    ⟨45, true, ((mkRat (329691) 1000000))⟩,
    ⟨49, true, ((mkRat (19011) 62500))⟩,
    ⟨135, true, ((mkRat (315177) 1000000))⟩,
    ⟨45, false, ((mkRat (72257) 125000))⟩,
    ⟨145, false, ((mkRat (112767) 250000))⟩,
    ⟨345, true, ((mkRat (280463) 1000000))⟩,
    ⟨459, true, ((mkRat (16067) 100000))⟩,
    ⟨468, true, ((mkRat (154347) 1000000))⟩,
    ⟨469, true, ((mkRat (7317) 62500))⟩,
    ⟨359, true, ((mkRat (34087) 250000))⟩,
    ⟨15, true, ((mkRat (119763) 500000))⟩,
    ⟨25, true, ((mkRat (96033) 1000000))⟩,
    ⟨345, false, ((mkRat (28433) 50000))⟩,
    ⟨26, false, ((mkRat (185071) 250000))⟩,
    ⟨246, true, ((mkRat (135563) 1000000))⟩,
    ⟨369, true, ((mkRat (136799) 1000000))⟩,
    ⟨36, true, ((mkRat (185263) 500000))⟩,
    ⟨236, true, ((mkRat (83559) 500000))⟩,
    ⟨269, true, ((mkRat (163453) 1000000))⟩,
    ⟨169, true, ((mkRat (50531) 500000))⟩,
    ⟨259, true, ((mkRat (109319) 1000000))⟩,
    ⟨149, true, ((mkRat (105037) 1000000))⟩,
    ⟨239, true, ((mkRat (21023) 200000))⟩,
    ⟨234, true, ((mkRat (192841) 1000000))⟩,
    ⟨134, true, ((mkRat (87843) 500000))⟩,
    ⟨39, true, ((mkRat (80587) 250000))⟩,
    ⟨48, true, ((mkRat (340347) 1000000))⟩,
    ⟨49, true, ((mkRat (304437) 1000000))⟩,
    ⟨123, true, ((mkRat (176559) 500000))⟩,
    ⟨124, true, ((mkRat (321563) 1000000))⟩,
    ⟨129, true, ((mkRat (71503) 200000))⟩,
    ⟨345, true, ((mkRat (11219) 40000))⟩,
    ⟨249, true, ((mkRat (4973) 40000))⟩,
    ⟨346, true, ((mkRat (89977) 500000))⟩,
    ⟨245, true, ((mkRat (9289) 62500))⟩,
    ⟨56, true, ((mkRat (28739) 200000))⟩,
    ⟨69, true, ((mkRat (94411) 1000000))⟩,
    ⟨356, true, ((mkRat (129271) 1000000))⟩,
    ⟨16, true, ((mkRat (41237) 200000))⟩,
    ⟨168, true, ((mkRat (155061) 1000000))⟩,
    ⟨258, true, ((mkRat (163) 1000))⟩,
    ⟨45, true, ((mkRat (65939) 200000))⟩,
    ⟨49, true, ((mkRat (304483) 1000000))⟩,
    ⟨135, true, ((mkRat (315271) 1000000))⟩,
    ⟨45, false, ((mkRat (577963) 1000000))⟩,
    ⟨145, false, ((mkRat (225527) 500000))⟩,
    ⟨345, true, ((mkRat (280553) 1000000))⟩,
    ⟨459, true, ((mkRat (160793) 1000000))⟩,
    ⟨468, true, ((mkRat (154353) 1000000))⟩,
    ⟨469, true, ((mkRat (117127) 1000000))⟩,
    ⟨359, true, ((mkRat (27303) 200000))⟩,
    ⟨15, true, ((mkRat (239529) 1000000))⟩,
    ⟨25, true, ((mkRat (48017) 500000))⟩,
    ⟨345, false, ((mkRat (35541) 62500))⟩,
    ⟨26, false, ((mkRat (370121) 500000))⟩,
    ⟨246, true, ((mkRat (67793) 500000))⟩,
    ⟨369, true, ((mkRat (68453) 500000))⟩,
    ⟨36, true, ((mkRat (74107) 200000))⟩,
    ⟨236, true, ((mkRat (167217) 1000000))⟩,
    ⟨269, true, ((mkRat (81793) 500000))⟩,
    ⟨169, true, ((mkRat (101063) 1000000))⟩,
    ⟨259, true, ((mkRat (54661) 500000))⟩,
    ⟨149, true, ((mkRat (3283) 31250))⟩,
    ⟨239, true, ((mkRat (105143) 1000000))⟩,
    ⟨234, true, ((mkRat (192967) 1000000))⟩,
    ⟨134, true, ((mkRat (43931) 250000))⟩,
    ⟨39, true, ((mkRat (64503) 200000))⟩,
    ⟨48, true, ((mkRat (340353) 1000000))⟩,
    ⟨49, true, ((mkRat (152269) 500000))⟩,
    ⟨123, true, ((mkRat (353217) 1000000))⟩,
    ⟨124, true, ((mkRat (160793) 500000))⟩,
    ⟨129, true, ((mkRat (357649) 1000000))⟩,
    ⟨345, true, ((mkRat (280557) 1000000))⟩,
    ⟨249, true, ((mkRat (124383) 1000000))⟩,
    ⟨346, true, ((mkRat (44999) 250000))⟩,
    ⟨245, true, ((mkRat (148627) 1000000))⟩,
    ⟨56, true, ((mkRat (8981) 62500))⟩,
    ⟨69, true, ((mkRat (3777) 40000))⟩,
    ⟨356, true, ((mkRat (64653) 500000))⟩,
    ⟨16, true, ((mkRat (206187) 1000000))⟩,
    ⟨168, true, ((mkRat (77531) 500000))⟩,
    ⟨258, true, ((mkRat (163003) 1000000))⟩,
    ⟨45, true, ((mkRat (10303) 31250))⟩,
    ⟨49, true, ((mkRat (38069) 125000))⟩,
    ⟨135, true, ((mkRat (157653) 500000))⟩,
    ⟨45, false, ((mkRat (72241) 125000))⟩,
    ⟨145, false, ((mkRat (451049) 1000000))⟩,
    ⟨345, true, ((mkRat (140293) 500000))⟩,
    ⟨459, true, ((mkRat (20103) 125000))⟩,
    ⟨468, true, ((mkRat (77177) 500000))⟩,
    ⟨469, true, ((mkRat (117141) 1000000))⟩,
    ⟨359, true, ((mkRat (136573) 1000000))⟩,
    ⟨345, false, ((mkRat (113731) 200000))⟩,
    ⟨26, false, ((mkRat (740227) 1000000))⟩,
    ⟨246, true, ((mkRat (27119) 200000))⟩,
    ⟨346, true, ((mkRat (180011) 1000000))⟩,
    ⟨369, true, ((mkRat (27389) 200000))⟩,
    ⟨36, true, ((mkRat (185269) 500000))⟩,
    ⟨236, true, ((mkRat (5227) 31250))⟩,
    ⟨269, true, ((mkRat (40907) 250000))⟩,
    ⟨259, true, ((mkRat (109323) 1000000))⟩,
    ⟨149, true, ((mkRat (105061) 1000000))⟩,
    ⟨239, true, ((mkRat (105159) 1000000))⟩,
    ⟨234, true, ((mkRat (96511) 500000))⟩,
    ⟨134, true, ((mkRat (21967) 125000))⟩,
    ⟨39, true, ((mkRat (322573) 1000000))⟩,
    ⟨48, true, ((mkRat (170177) 500000))⟩,
    ⟨49, true, ((mkRat (152283) 500000))⟩,
    ⟨123, true, ((mkRat (22079) 62500))⟩,
    ⟨124, true, ((mkRat (64319) 200000))⟩,
    ⟨129, true, ((mkRat (357691) 1000000))⟩,
    ⟨345, true, ((mkRat (280587) 1000000))⟩,
    ⟨249, true, ((mkRat (24881) 200000))⟩,
    ⟨245, true, ((mkRat (37157) 250000))⟩,
    ⟨69, true, ((mkRat (94429) 1000000))⟩,
    ⟨356, true, ((mkRat (129321) 1000000))⟩,
    ⟨16, true, ((mkRat (51547) 250000))⟩,
    ⟨18, true, ((mkRat (1817) 4000))⟩,
    ⟨49, true, ((mkRat (30457) 100000))⟩,
    ⟨135, true, ((mkRat (315321) 1000000))⟩,
    ⟨45, false, ((mkRat (577913) 1000000))⟩,
    ⟨145, false, ((mkRat (451047) 1000000))⟩,
    ⟨345, true, ((mkRat (1403) 5000))⟩,
    ⟨459, true, ((mkRat (80417) 500000))⟩,
    ⟨469, true, ((mkRat (23429) 200000))⟩,
    ⟨359, true, ((mkRat (68299) 500000))⟩,
    ⟨26, false, ((mkRat (37011) 50000))⟩,
    ⟨246, true, ((mkRat (67799) 500000))⟩,
    ⟨346, true, ((mkRat (90009) 500000))⟩,
    ⟨369, true, ((mkRat (136959) 1000000))⟩,
    ⟨236, true, ((mkRat (83643) 500000))⟩,
    ⟨269, true, ((mkRat (81821) 500000))⟩,
    ⟨239, true, ((mkRat (21033) 200000))⟩,
    ⟨234, true, ((mkRat (193047) 1000000))⟩,
    ⟨134, true, ((mkRat (175741) 1000000))⟩,
    ⟨39, true, ((mkRat (161299) 500000))⟩,
    ⟨49, true, ((mkRat (152287) 500000))⟩,
    ⟨123, true, ((mkRat (176643) 500000))⟩,
    ⟨124, true, ((mkRat (160799) 500000))⟩,
    ⟨129, true, ((mkRat (71541) 200000))⟩,
    ⟨249, true, ((mkRat (24883) 200000))⟩,
    ⟨356, true, ((mkRat (129327) 1000000))⟩,
    ⟨135, true, ((mkRat (315327) 1000000))⟩,
    ⟨45, false, ((mkRat (577907) 1000000))⟩,
    ⟨145, false, ((mkRat (225523) 500000))⟩,
    ⟨345, true, ((mkRat (56121) 200000))⟩,
    ⟨359, true, ((mkRat (136607) 1000000))⟩,
    ⟨346, true, ((mkRat (180021) 1000000))⟩,
    ⟨36, true, ((mkRat (18527) 50000))⟩,
    ⟨236, true, ((mkRat (2614) 15625))⟩,
    ⟨269, true, ((mkRat (2557) 15625))⟩,
    ⟨134, true, ((mkRat (175743) 1000000))⟩,
    ⟨39, true, ((mkRat (322607) 1000000))⟩,
    ⟨123, true, ((mkRat (22081) 62500))⟩,
    ⟨129, true, ((mkRat (357711) 1000000))⟩,
    ⟨345, true, ((mkRat (140303) 500000))⟩,
    ⟨138, true, ((mkRat (63669) 200000))⟩,
    ⟨69, true, ((mkRat (94431) 1000000))⟩,
    ⟨356, true, ((mkRat (12933) 100000))⟩,
    ⟨19, true, ((mkRat (200841) 500000))⟩,
    ⟨135, true, ((mkRat (31533) 100000))⟩,
    ⟨45, false, ((mkRat (36119) 62500))⟩,
    ⟨358, true, ((mkRat (49689) 200000))⟩,
    ⟨368, true, ((mkRat (5121) 15625))⟩]
theorem bittt_node_rpmmpmmppmmmpmmStage0Records_eq : bittt_node_rpmmpmmppmmmpmmStage0Records = bittt_node_rpmmpmmppmmmpmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmmppmmmpmmStage0Area0_checked :
    bittt_node_rpmmpmmppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Area1_checked :
    bittt_node_rpmmpmmppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Area2_checked :
    bittt_node_rpmmpmmppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Area3_checked :
    bittt_node_rpmmpmmppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Area4_checked :
    bittt_node_rpmmpmmppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Area5_checked :
    bittt_node_rpmmpmmppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Area6_checked :
    bittt_node_rpmmpmmppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Area7_checked :
    bittt_node_rpmmpmmppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Area8_checked :
    bittt_node_rpmmpmmppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Area9_checked :
    bittt_node_rpmmpmmppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Area10_checked :
    bittt_node_rpmmpmmppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Area11_checked :
    bittt_node_rpmmpmmppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Area12_checked :
    bittt_node_rpmmpmmppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Area13_checked :
    bittt_node_rpmmpmmppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Area14_checked :
    bittt_node_rpmmpmmppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Area15_checked :
    bittt_node_rpmmpmmppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Area16_checked :
    bittt_node_rpmmpmmppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Area17_checked :
    bittt_node_rpmmpmmppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Area18_checked :
    bittt_node_rpmmpmmppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Area19_checked :
    bittt_node_rpmmpmmppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Area20_checked :
    bittt_node_rpmmpmmppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Area21_checked :
    bittt_node_rpmmpmmppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Area22_checked :
    bittt_node_rpmmpmmppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Area23_checked :
    bittt_node_rpmmpmmppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Area24_checked :
    bittt_node_rpmmpmmppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Area25_checked :
    bittt_node_rpmmpmmppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Area26_checked :
    bittt_node_rpmmpmmppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Area27_checked :
    bittt_node_rpmmpmmppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Area28_checked :
    bittt_node_rpmmpmmppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Area29_checked :
    bittt_node_rpmmpmmppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records (348,8) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Area_checked :
    bittt_node_rpmmpmmppmmmpmmStage0.area.check .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmmppmmmpmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 8)] bittt_node_rpmmpmmppmmmpmmStage0Records_eq (by decide +kernel) bittt_node_rpmmpmmppmmmpmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmpmmStage0Area0_checked, bittt_node_rpmmpmmppmmmpmmStage0Area1_checked, bittt_node_rpmmpmmppmmmpmmStage0Area2_checked, bittt_node_rpmmpmmppmmmpmmStage0Area3_checked, bittt_node_rpmmpmmppmmmpmmStage0Area4_checked, bittt_node_rpmmpmmppmmmpmmStage0Area5_checked, bittt_node_rpmmpmmppmmmpmmStage0Area6_checked, bittt_node_rpmmpmmppmmmpmmStage0Area7_checked, bittt_node_rpmmpmmppmmmpmmStage0Area8_checked, bittt_node_rpmmpmmppmmmpmmStage0Area9_checked, bittt_node_rpmmpmmppmmmpmmStage0Area10_checked, bittt_node_rpmmpmmppmmmpmmStage0Area11_checked, bittt_node_rpmmpmmppmmmpmmStage0Area12_checked, bittt_node_rpmmpmmppmmmpmmStage0Area13_checked, bittt_node_rpmmpmmppmmmpmmStage0Area14_checked, bittt_node_rpmmpmmppmmmpmmStage0Area15_checked, bittt_node_rpmmpmmppmmmpmmStage0Area16_checked, bittt_node_rpmmpmmppmmmpmmStage0Area17_checked, bittt_node_rpmmpmmppmmmpmmStage0Area18_checked, bittt_node_rpmmpmmppmmmpmmStage0Area19_checked, bittt_node_rpmmpmmppmmmpmmStage0Area20_checked, bittt_node_rpmmpmmppmmmpmmStage0Area21_checked, bittt_node_rpmmpmmppmmmpmmStage0Area22_checked, bittt_node_rpmmpmmppmmmpmmStage0Area23_checked, bittt_node_rpmmpmmppmmmpmmStage0Area24_checked, bittt_node_rpmmpmmppmmmpmmStage0Area25_checked, bittt_node_rpmmpmmppmmmpmmStage0Area26_checked, bittt_node_rpmmpmmppmmmpmmStage0Area27_checked, bittt_node_rpmmpmmppmmmpmmStage0Area28_checked, bittt_node_rpmmpmmppmmmpmmStage0Area29_checked]

theorem bittt_node_rpmmpmmppmmmpmmStage0Factors0_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Factors1_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Factors2_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Factors3_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmStage0.coordinate.factors (24,1)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Factors_checked : bittt_node_rpmmpmmppmmmpmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmpmmStage0Factors0_checked, bittt_node_rpmmpmmppmmmpmmStage0Factors1_checked, bittt_node_rpmmpmmppmmmpmmStage0Factors2_checked, bittt_node_rpmmpmmppmmmpmmStage0Factors3_checked]

def bittt_node_rpmmpmmppmmmpmmStage0CutData1 : List Cut := (bittt_node_rpmmpmmppmmmpmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmmpmmppmmmpmmStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (96423) 250000)), ((mkRat (51547) 250000), (mkRat (123587) 200000)), ((mkRat (187033) 500000), (mkRat (832099) 1000000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (1817) 4000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (200841) 500000), (mkRat (441077) 500000)), ((mkRat (346531) 1000000), (mkRat (881877) 1000000))]
theorem bittt_node_rpmmpmmppmmmpmmStage0Cut1_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0CutData1 = some bittt_node_rpmmpmmppmmmpmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmmStage0CutData2 : List Cut := (bittt_node_rpmmpmmppmmmpmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmmpmmppmmmpmmStage0CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (146623) 200000)), ((mkRat (6237) 50000), (mkRat (96423) 250000)), ((mkRat (51547) 250000), (mkRat (123587) 200000)), ((mkRat (77943) 200000), (mkRat (783787) 1000000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (1817) 4000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (200841) 500000), (mkRat (441077) 500000)), ((mkRat (359963) 1000000), (mkRat (10717) 12500))]
theorem bittt_node_rpmmpmmppmmmpmmStage0Cut2_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmmStage0CutBox1 bittt_node_rpmmpmmppmmmpmmStage0CutData2 = some bittt_node_rpmmpmmppmmmpmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmmStage0CutData3 : List Cut := (bittt_node_rpmmpmmppmmmpmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmmpmmppmmmpmmStage0CutBox3 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (96031) 1000000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (146623) 200000)), ((mkRat (6237) 50000), (mkRat (75289) 200000)), ((mkRat (51547) 250000), (mkRat (600099) 1000000)), ((mkRat (77943) 200000), (mkRat (783787) 1000000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (1817) 4000), (mkRat (441077) 500000)), ((mkRat (147249) 200000), 1), ((mkRat (200841) 500000), (mkRat (441077) 500000)), ((mkRat (359963) 1000000), (mkRat (857277) 1000000))]
theorem bittt_node_rpmmpmmppmmmpmmStage0Cut3_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmmStage0CutBox2 bittt_node_rpmmpmmppmmmpmmStage0CutData3 = some bittt_node_rpmmpmmppmmmpmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmmStage0CutData4 : List Cut := (bittt_node_rpmmpmmppmmmpmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmmpmmppmmmpmmStage0CutBox4 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (200209) 500000)), ((mkRat (96031) 1000000), (mkRat (91249) 226750)), ((mkRat (170837) 500000), (mkRat (364697) 500000)), ((mkRat (6237) 50000), (mkRat (187587) 500000)), ((mkRat (51547) 250000), (mkRat (576933) 1000000)), ((mkRat (77943) 200000), (mkRat (783787) 1000000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (1817) 4000), (mkRat (441077) 500000)), ((mkRat (147249) 200000), 1), ((mkRat (200841) 500000), (mkRat (441077) 500000)), ((mkRat (359963) 1000000), (mkRat (857277) 1000000))]
theorem bittt_node_rpmmpmmppmmmpmmStage0Cut4_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmmStage0CutBox3 bittt_node_rpmmpmmppmmmpmmStage0CutData4 = some bittt_node_rpmmpmmppmmmpmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmmStage0CutData5 : List Cut := (bittt_node_rpmmpmmppmmmpmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmmpmmppmmmpmmStage0CutBox5 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (200209) 500000)), ((mkRat (96031) 1000000), (mkRat (91249) 226750)), ((mkRat (170837) 500000), (mkRat (364697) 500000)), ((mkRat (6237) 50000), (mkRat (187587) 500000)), ((mkRat (51547) 250000), (mkRat (576933) 1000000)), ((mkRat (77943) 200000), (mkRat (783787) 1000000)), ((mkRat (732569) 1000000), 1), ((mkRat (200819) 500000), (mkRat (110211) 125000)), ((mkRat (1817) 4000), (mkRat (176417) 200000)), ((mkRat (147249) 200000), 1), ((mkRat (200841) 500000), (mkRat (441077) 500000)), ((mkRat (359963) 1000000), (mkRat (857277) 1000000))]
theorem bittt_node_rpmmpmmppmmmpmmStage0Cut5_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmmStage0CutBox4 bittt_node_rpmmpmmppmmmpmmStage0CutData5 = some bittt_node_rpmmpmmppmmmpmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmmStage0CutData6 : List Cut := (bittt_node_rpmmpmmppmmmpmmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmmpmmppmmmpmmStage0CutBox6 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (200209) 500000)), ((mkRat (98031) 1000000), (mkRat (91249) 226750)), ((mkRat (170837) 500000), (mkRat (364697) 500000)), ((mkRat (6237) 50000), (mkRat (187587) 500000)), ((mkRat (51547) 250000), (mkRat (35809) 62500)), ((mkRat (77943) 200000), (mkRat (783787) 1000000)), ((mkRat (732569) 1000000), 1), ((mkRat (200819) 500000), (mkRat (110211) 125000)), ((mkRat (1817) 4000), (mkRat (176417) 200000)), ((mkRat (147249) 200000), 1), ((mkRat (200841) 500000), (mkRat (176343) 200000)), ((mkRat (359963) 1000000), (mkRat (857063) 1000000))]
theorem bittt_node_rpmmpmmppmmmpmmStage0Cut6_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmmStage0CutBox5 bittt_node_rpmmpmmppmmmpmmStage0CutData6 = some bittt_node_rpmmpmmppmmmpmmStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmmStage0CutData7 : List Cut := (bittt_node_rpmmpmmppmmmpmmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmmpmmppmmmpmmStage0CutBox7 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (24943) 62500)), ((mkRat (98031) 1000000), (mkRat (91249) 226750)), ((mkRat (341927) 1000000), (mkRat (364441) 500000)), ((mkRat (4991) 40000), (mkRat (187587) 500000)), ((mkRat (51547) 250000), (mkRat (35809) 62500)), ((mkRat (77943) 200000), (mkRat (391687) 500000)), ((mkRat (732569) 1000000), 1), ((mkRat (200819) 500000), (mkRat (110211) 125000)), ((mkRat (1817) 4000), (mkRat (176417) 200000)), ((mkRat (147249) 200000), 1), ((mkRat (200841) 500000), (mkRat (176343) 200000)), ((mkRat (359963) 1000000), (mkRat (857063) 1000000))]
theorem bittt_node_rpmmpmmppmmmpmmStage0Cut7_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmmStage0CutBox6 bittt_node_rpmmpmmppmmmpmmStage0CutData7 = some bittt_node_rpmmpmmppmmmpmmStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmmStage0CutData8 : List Cut := (bittt_node_rpmmpmmppmmmpmmStage0.coordinate.updates.drop 35).take 3
def bittt_node_rpmmpmmppmmmpmmStage0CutBox8 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (24943) 62500)), ((mkRat (98031) 1000000), (mkRat (91249) 226750)), ((mkRat (341927) 1000000), (mkRat (364441) 500000)), ((mkRat (4991) 40000), (mkRat (93601) 250000)), ((mkRat (51547) 250000), (mkRat (35809) 62500)), ((mkRat (77943) 200000), (mkRat (391687) 500000)), ((mkRat (732569) 1000000), 1), ((mkRat (402323) 1000000), (mkRat (440693) 500000)), ((mkRat (1817) 4000), (mkRat (176417) 200000)), ((mkRat (147249) 200000), 1), ((mkRat (200841) 500000), (mkRat (176343) 200000)), ((mkRat (359963) 1000000), (mkRat (857063) 1000000))]
theorem bittt_node_rpmmpmmppmmmpmmStage0Cut8_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmmStage0CutBox7 bittt_node_rpmmpmmppmmmpmmStage0CutData8 = some bittt_node_rpmmpmmppmmmpmmStage0CutBox8 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmmppmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0.coordinate.updates = some bittt_node_rpmmpmmppmmmpmmStage0.coordinate.final := by
  let chunks := bittt_node_rpmmpmmppmmmpmmStage0CutData1 ++ (bittt_node_rpmmpmmppmmmpmmStage0CutData2 ++ (bittt_node_rpmmpmmppmmmpmmStage0CutData3 ++ (bittt_node_rpmmpmmppmmmpmmStage0CutData4 ++ (bittt_node_rpmmpmmppmmmpmmStage0CutData5 ++ (bittt_node_rpmmpmmppmmmpmmStage0CutData6 ++ (bittt_node_rpmmpmmppmmmpmmStage0CutData7 ++ (bittt_node_rpmmpmmppmmmpmmStage0CutData8)))))))
  have hUpdates : chunks = bittt_node_rpmmpmmppmmmpmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmmpmmppmmmpmmStage0CutBox8 = bittt_node_rpmmpmmppmmmpmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmmpmmppmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmmStage0Input updates = some bittt_node_rpmmpmmppmmmpmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmmpmmppmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmmStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmmStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmmStage0Cut7_checked (bittt_node_rpmmpmmppmmmpmmStage0Cut8_checked)))))))))

theorem bittt_node_rpmmpmmppmmmpmmStage0Coordinate_checked :
    bittt_node_rpmmpmmppmmmpmmStage0.coordinate.check .bittt bittt_node_rpmmpmmppmmmpmmStage0Input bittt_node_rpmmpmmppmmmpmmStage0Facts5 bittt_node_rpmmpmmppmmmpmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmmppmmmpmmStage0Factors_checked bittt_node_rpmmpmmppmmmpmmStage0Cuts_checked

theorem bittt_node_rpmmpmmppmmmpmmStage0_checked : bittt_node_rpmmpmmppmmmpmmStage0.check .bittt bittt_node_rpmmpmmppmmmpmmStage0Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmmppmmmpmmStage0Signs_checked bittt_node_rpmmpmmppmmmpmmStage0Area_checked (bittt_node_rpmmpmmppmmmpmmStage0Records_eq ▸ bittt_node_rpmmpmmppmmmpmmStage0Coordinate_checked)

def bittt_node_rpmmpmmppmmmpmmStage1Input : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (24943) 62500)), ((mkRat (98031) 1000000), (mkRat (91249) 226750)), ((mkRat (341927) 1000000), (mkRat (364441) 500000)), ((mkRat (4991) 40000), (mkRat (93601) 250000)), ((mkRat (51547) 250000), (mkRat (35809) 62500)), ((mkRat (77943) 200000), (mkRat (391687) 500000)), ((mkRat (732569) 1000000), 1), ((mkRat (402323) 1000000), (mkRat (440693) 500000)), ((mkRat (1817) 4000), (mkRat (176417) 200000)), ((mkRat (147249) 200000), 1), ((mkRat (200841) 500000), (mkRat (176343) 200000)), ((mkRat (359963) 1000000), (mkRat (857063) 1000000))]

def bittt_node_rpmmpmmppmmmpmmStage1Facts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))

def bittt_node_rpmmpmmppmmmpmmStage1SignData1 : List SignStep := (bittt_node_rpmmpmmppmmmpmmStage1.signs.drop 0).take 8
def bittt_node_rpmmpmmppmmmpmmStage1Facts1 : List SFact := bittt_node_rpmmpmmppmmmpmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmmStage1Facts0
theorem bittt_node_rpmmpmmppmmmpmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts0 bittt_node_rpmmpmmppmmmpmmStage1SignData1 = some bittt_node_rpmmpmmppmmmpmmStage1Facts1 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmmStage1SignData2 : List SignStep := (bittt_node_rpmmpmmppmmmpmmStage1.signs.drop 8).take 8
def bittt_node_rpmmpmmppmmmpmmStage1Facts2 : List SFact := bittt_node_rpmmpmmppmmmpmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmmStage1Facts1
theorem bittt_node_rpmmpmmppmmmpmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts1 bittt_node_rpmmpmmppmmmpmmStage1SignData2 = some bittt_node_rpmmpmmppmmmpmmStage1Facts2 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmmStage1SignData3 : List SignStep := (bittt_node_rpmmpmmppmmmpmmStage1.signs.drop 16).take 8
def bittt_node_rpmmpmmppmmmpmmStage1Facts3 : List SFact := bittt_node_rpmmpmmppmmmpmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmmStage1Facts2
theorem bittt_node_rpmmpmmppmmmpmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts2 bittt_node_rpmmpmmppmmmpmmStage1SignData3 = some bittt_node_rpmmpmmppmmmpmmStage1Facts3 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmmStage1SignData4 : List SignStep := (bittt_node_rpmmpmmppmmmpmmStage1.signs.drop 24).take 8
def bittt_node_rpmmpmmppmmmpmmStage1Facts4 : List SFact := bittt_node_rpmmpmmppmmmpmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmmStage1Facts3
theorem bittt_node_rpmmpmmppmmmpmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts3 bittt_node_rpmmpmmppmmmpmmStage1SignData4 = some bittt_node_rpmmpmmppmmmpmmStage1Facts4 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmmStage1SignData5 : List SignStep := (bittt_node_rpmmpmmppmmmpmmStage1.signs.drop 32).take 8
def bittt_node_rpmmpmmppmmmpmmStage1Facts5 : List SFact := bittt_node_rpmmpmmppmmmpmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmmStage1Facts4
theorem bittt_node_rpmmpmmppmmmpmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts4 bittt_node_rpmmpmmppmmmpmmStage1SignData5 = some bittt_node_rpmmpmmppmmmpmmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts0 bittt_node_rpmmpmmppmmmpmmStage1.signs = some bittt_node_rpmmpmmppmmmpmmStage1Facts5 := by
  let chunks := bittt_node_rpmmpmmppmmmpmmStage1SignData1 ++ (bittt_node_rpmmpmmppmmmpmmStage1SignData2 ++ (bittt_node_rpmmpmmppmmmpmmStage1SignData3 ++ (bittt_node_rpmmpmmppmmmpmmStage1SignData4 ++ (bittt_node_rpmmpmmppmmmpmmStage1SignData5))))
  have hSteps : chunks = bittt_node_rpmmpmmppmmmpmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts0 steps = some bittt_node_rpmmpmmppmmmpmmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rpmmpmmppmmmpmmStage1Signs1_checked (replaySigns_compose bittt_node_rpmmpmmppmmmpmmStage1Signs2_checked (replaySigns_compose bittt_node_rpmmpmmppmmmpmmStage1Signs3_checked (replaySigns_compose bittt_node_rpmmpmmppmmmpmmStage1Signs4_checked (bittt_node_rpmmpmmppmmmpmmStage1Signs5_checked)))))

theorem bittt_node_rpmmpmmppmmmpmmStage1Seeds0_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Seeds1_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Seeds2_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Seeds3_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Seeds4_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Seeds5_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Seeds6_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Seeds7_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Seeds8_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmStage1.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Seeds9_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmStage1.area.seeds (72,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Seeds_checked : bittt_node_rpmmpmmppmmmpmmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmpmmStage1Seeds0_checked, bittt_node_rpmmpmmppmmmpmmStage1Seeds1_checked, bittt_node_rpmmpmmppmmmpmmStage1Seeds2_checked, bittt_node_rpmmpmmppmmmpmmStage1Seeds3_checked, bittt_node_rpmmpmmppmmmpmmStage1Seeds4_checked, bittt_node_rpmmpmmppmmmpmmStage1Seeds5_checked, bittt_node_rpmmpmmppmmmpmmStage1Seeds6_checked, bittt_node_rpmmpmmppmmmpmmStage1Seeds7_checked, bittt_node_rpmmpmmppmmmpmmStage1Seeds8_checked, bittt_node_rpmmpmmppmmmpmmStage1Seeds9_checked]

def bittt_node_rpmmpmmppmmmpmmStage1Records : Array Endpoint := #[⟨12, true, ((mkRat (120409) 250000))⟩,
    ⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (118648669) 500000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (11895851193) 14171875000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (279) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨279, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, (1)⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨18, false, ((mkRat (176417) 200000))⟩,
    ⟨23, false, ((mkRat (24943) 62500))⟩,
    ⟨24, false, (1)⟩,
    ⟨25, false, ((mkRat (93601) 250000))⟩,
    ⟨26, false, ((mkRat (391687) 500000))⟩,
    ⟨34, false, ((mkRat (990883117) 1000000000))⟩,
    ⟨37, false, ((mkRat (813257083) 1000000000))⟩,
    ⟨45, false, ((mkRat (28666007279) 40000000000))⟩,
    ⟨123, false, ((mkRat (18217721) 31250000))⟩,
    ⟨124, false, ((mkRat (66356153) 113375000))⟩,
    ⟨128, false, ((mkRat (91816699) 100000000))⟩,
    ⟨134, false, ((mkRat (124226149) 226750000))⟩,
    ⟨138, false, ((mkRat (167226617) 200000000))⟩,
    ⟨145, false, ((mkRat (25628763509) 56687500000))⟩,
    ⟨158, false, ((mkRat (6176182753) 8000000000))⟩,
    ⟨238, false, ((mkRat (100420337) 250000000))⟩,
    ⟨347, false, ((mkRat (355549866017) 500000000000))⟩,
    ⟨348, false, ((mkRat (355568489) 500000000))⟩,
    ⟨457, false, ((mkRat (760496337881) 1000000000000))⟩,
    ⟨458, false, ((mkRat (13724473243) 20000000000))⟩,
    ⟨28, true, ((mkRat (512253) 1000000))⟩,
    ⟨58, true, ((mkRat (111267) 1000000))⟩,
    ⟨16, true, ((mkRat (187547) 1000000))⟩,
    ⟨134, true, ((mkRat (33609) 250000))⟩,
    ⟨245, true, ((mkRat (9343) 100000))⟩,
    ⟨345, true, ((mkRat (123347) 500000))⟩,
    ⟨234, true, ((mkRat (63947) 500000))⟩,
    ⟨249, true, ((mkRat (50573) 500000))⟩,
    ⟨246, true, ((mkRat (20437) 200000))⟩,
    ⟨134, true, ((mkRat (73433) 500000))⟩,
    ⟨245, true, ((mkRat (64979) 500000))⟩,
    ⟨36, true, ((mkRat (83639) 250000))⟩,
    ⟨236, true, ((mkRat (156593) 1000000))⟩,
    ⟨356, true, ((mkRat (28579) 250000))⟩,
    ⟨56, true, ((mkRat (135641) 1000000))⟩,
    ⟨167, true, ((mkRat (2252) 15625))⟩,
    ⟨257, true, ((mkRat (127913) 1000000))⟩,
    ⟨258, true, ((mkRat (4481) 31250))⟩,
    ⟨267, true, ((mkRat (54251) 250000))⟩,
    ⟨468, true, ((mkRat (54693) 500000))⟩,
    ⟨26, true, ((mkRat (321641) 1000000))⟩,
    ⟨36, true, ((mkRat (342957) 1000000))⟩,
    ⟨45, true, ((mkRat (321641) 1000000))⟩,
    ⟨48, true, ((mkRat (147693) 500000))⟩,
    ⟨123, true, ((mkRat (342593) 1000000))⟩,
    ⟨124, true, ((mkRat (57637) 200000))⟩,
    ⟨127, true, ((mkRat (113533) 250000))⟩,
    ⟨135, true, ((mkRat (75079) 250000))⟩,
    ⟨247, true, ((mkRat (143573) 500000))⟩,
    ⟨234, true, ((mkRat (36647) 250000))⟩,
    ⟨45, false, ((mkRat (74063) 125000))⟩,
    ⟨345, true, ((mkRat (265743) 1000000))⟩,
    ⟨459, true, ((mkRat (74429) 500000))⟩,
    ⟨468, true, ((mkRat (29341) 200000))⟩,
    ⟨469, true, ((mkRat (55149) 500000))⟩,
    ⟨369, true, ((mkRat (56003) 500000))⟩,
    ⟨359, true, ((mkRat (117337) 1000000))⟩,
    ⟨25, true, ((mkRat (95323) 1000000))⟩,
    ⟨345, false, ((mkRat (576243) 1000000))⟩,
    ⟨246, true, ((mkRat (129329) 1000000))⟩,
    ⟨369, true, ((mkRat (63007) 500000))⟩,
    ⟨26, false, ((mkRat (744609) 1000000))⟩,
    ⟨36, false, ((mkRat (666107) 1000000))⟩,
    ⟨368, false, ((mkRat (633439) 1000000))⟩,
    ⟨36, true, ((mkRat (74033) 200000))⟩,
    ⟨267, true, ((mkRat (56943) 250000))⟩,
    ⟨356, true, ((mkRat (2911) 25000))⟩,
    ⟨169, true, ((mkRat (49843) 500000))⟩,
    ⟨269, true, ((mkRat (145769) 1000000))⟩,
    ⟨259, true, ((mkRat (104423) 1000000))⟩,
    ⟨149, true, ((mkRat (25227) 250000))⟩,
    ⟨239, true, ((mkRat (99553) 1000000))⟩,
    ⟨234, true, ((mkRat (11701) 62500))⟩,
    ⟨134, true, ((mkRat (79) 500))⟩,
    ⟨39, true, ((mkRat (303337) 1000000))⟩,
    ⟨48, true, ((mkRat (66541) 200000))⟩,
    ⟨49, true, ((mkRat (148149) 500000))⟩,
    ⟨124, true, ((mkRat (315329) 1000000))⟩,
    ⟨129, true, ((mkRat (67691) 200000))⟩,
    ⟨135, true, ((mkRat (7561) 25000))⟩,
    ⟨28, true, ((mkRat (517293) 1000000))⟩,
    ⟨345, true, ((mkRat (268561) 1000000))⟩,
    ⟨249, true, ((mkRat (121117) 1000000))⟩,
    ⟨346, true, ((mkRat (86953) 500000))⟩,
    ⟨245, true, ((mkRat (29647) 200000))⟩,
    ⟨236, true, ((mkRat (163829) 1000000))⟩,
    ⟨56, true, ((mkRat (8901) 62500))⟩,
    ⟨356, true, ((mkRat (15593) 125000))⟩,
    ⟨16, true, ((mkRat (202389) 1000000))⟩,
    ⟨168, true, ((mkRat (38337) 250000))⟩,
    ⟨258, true, ((mkRat (161887) 1000000))⟩,
    ⟨45, true, ((mkRat (10263) 31250))⟩,
    ⟨123, true, ((mkRat (349829) 1000000))⟩,
    ⟨135, true, ((mkRat (38843) 125000))⟩,
    ⟨45, false, ((mkRat (145543) 250000))⟩,
    ⟨145, false, ((mkRat (7058) 15625))⟩,
    ⟨345, true, ((mkRat (68883) 250000))⟩,
    ⟨459, true, ((mkRat (156909) 1000000))⟩,
    ⟨468, true, ((mkRat (19117) 125000))⟩,
    ⟨469, true, ((mkRat (114833) 1000000))⟩,
    ⟨359, true, ((mkRat (16049) 125000))⟩,
    ⟨15, true, ((mkRat (119373) 500000))⟩,
    ⟨25, true, ((mkRat (95959) 1000000))⟩,
    ⟨345, false, ((mkRat (142367) 250000))⟩,
    ⟨26, false, ((mkRat (740317) 1000000))⟩,
    ⟨246, true, ((mkRat (8409) 62500))⟩,
    ⟨369, true, ((mkRat (66127) 500000))⟩,
    ⟨36, true, ((mkRat (185203) 500000))⟩,
    ⟨236, true, ((mkRat (82637) 500000))⟩,
    ⟨269, true, ((mkRat (156043) 1000000))⟩,
    ⟨169, true, ((mkRat (25223) 250000))⟩,
    ⟨259, true, ((mkRat (6827) 62500))⟩,
    ⟨149, true, ((mkRat (102543) 1000000))⟩,
    ⟨239, true, ((mkRat (104521) 1000000))⟩,
    ⟨234, true, ((mkRat (19117) 100000))⟩,
    ⟨134, true, ((mkRat (86441) 500000))⟩,
    ⟨39, true, ((mkRat (39299) 125000))⟩,
    ⟨48, true, ((mkRat (42367) 125000))⟩,
    ⟨49, true, ((mkRat (300833) 1000000))⟩,
    ⟨123, true, ((mkRat (175637) 500000))⟩,
    ⟨124, true, ((mkRat (10017) 31250))⟩,
    ⟨129, true, ((mkRat (69987) 200000))⟩,
    ⟨345, true, ((mkRat (69229) 250000))⟩,
    ⟨249, true, ((mkRat (4927) 40000))⟩,
    ⟨346, true, ((mkRat (178327) 1000000))⟩,
    ⟨245, true, ((mkRat (148963) 1000000))⟩,
    ⟨56, true, ((mkRat (143493) 1000000))⟩,
    ⟨69, true, ((mkRat (5853) 62500))⟩,
    ⟨356, true, ((mkRat (64077) 500000))⟩,
    ⟨16, true, ((mkRat (12869) 62500))⟩,
    ⟨168, true, ((mkRat (77461) 500000))⟩,
    ⟨258, true, ((mkRat (163161) 1000000))⟩,
    ⟨45, true, ((mkRat (329493) 1000000))⟩,
    ⟨49, true, ((mkRat (301481) 1000000))⟩,
    ⟨135, true, ((mkRat (157077) 500000))⟩,
    ⟨45, false, ((mkRat (578793) 1000000))⟩,
    ⟨145, false, ((mkRat (28201) 62500))⟩,
    ⟨345, true, ((mkRat (139889) 500000))⟩,
    ⟨459, true, ((mkRat (79691) 500000))⟩,
    ⟨468, true, ((mkRat (15417) 100000))⟩,
    ⟨469, true, ((mkRat (115923) 1000000))⟩,
    ⟨359, true, ((mkRat (1681) 12500))⟩,
    ⟨15, true, ((mkRat (479) 2000))⟩,
    ⟨25, true, ((mkRat (4803) 50000))⟩,
    ⟨345, false, ((mkRat (568391) 1000000))⟩,
    ⟨26, false, ((mkRat (738801) 1000000))⟩,
    ⟨246, true, ((mkRat (67723) 500000))⟩,
    ⟨369, true, ((mkRat (67619) 500000))⟩,
    ⟨36, true, ((mkRat (370711) 1000000))⟩,
    ⟨236, true, ((mkRat (83233) 500000))⟩,
    ⟨269, true, ((mkRat (161717) 1000000))⟩,
    ⟨169, true, ((mkRat (101097) 1000000))⟩,
    ⟨259, true, ((mkRat (54747) 500000))⟩,
    ⟨149, true, ((mkRat (13091) 125000))⟩,
    ⟨239, true, ((mkRat (21001) 200000))⟩,
    ⟨234, true, ((mkRat (4799) 25000))⟩,
    ⟨134, true, ((mkRat (175741) 1000000))⟩,
    ⟨39, true, ((mkRat (2003) 6250))⟩,
    ⟨48, true, ((mkRat (34017) 100000))⟩,
    ⟨49, true, ((mkRat (302571) 1000000))⟩,
    ⟨123, true, ((mkRat (176233) 500000))⟩,
    ⟨124, true, ((mkRat (160723) 500000))⟩,
    ⟨129, true, ((mkRat (177907) 500000))⟩,
    ⟨345, true, ((mkRat (70011) 250000))⟩,
    ⟨249, true, ((mkRat (123751) 1000000))⟩,
    ⟨346, true, ((mkRat (179871) 1000000))⟩,
    ⟨245, true, ((mkRat (149089) 1000000))⟩,
    ⟨56, true, ((mkRat (8979) 62500))⟩,
    ⟨69, true, ((mkRat (23561) 250000))⟩,
    ⟨356, true, ((mkRat (25817) 200000))⟩,
    ⟨16, true, ((mkRat (20647) 100000))⟩,
    ⟨168, true, ((mkRat (155197) 1000000))⟩,
    ⟨258, true, ((mkRat (163393) 1000000))⟩,
    ⟨45, true, ((mkRat (5151) 15625))⟩,
    ⟨49, true, ((mkRat (303167) 1000000))⟩,
    ⟨135, true, ((mkRat (63017) 200000))⟩,
    ⟨45, false, ((mkRat (57787) 100000))⟩,
    ⟨145, false, ((mkRat (451081) 1000000))⟩,
    ⟨345, true, ((mkRat (11233) 40000))⟩,
    ⟨459, true, ((mkRat (160311) 1000000))⟩,
    ⟨468, true, ((mkRat (15439) 100000))⟩,
    ⟨469, true, ((mkRat (116893) 1000000))⟩,
    ⟨359, true, ((mkRat (136059) 1000000))⟩,
    ⟨15, true, ((mkRat (11981) 50000))⟩,
    ⟨25, true, ((mkRat (24019) 250000))⟩,
    ⟨345, false, ((mkRat (28411) 50000))⟩,
    ⟨26, false, ((mkRat (46149) 62500))⟩,
    ⟨246, true, ((mkRat (135683) 1000000))⟩,
    ⟨369, true, ((mkRat (136539) 1000000))⟩,
    ⟨36, true, ((mkRat (74159) 200000))⟩,
    ⟨236, true, ((mkRat (166897) 1000000))⟩,
    ⟨269, true, ((mkRat (163217) 1000000))⟩,
    ⟨169, true, ((mkRat (101133) 1000000))⟩,
    ⟨259, true, ((mkRat (5477) 50000))⟩,
    ⟨149, true, ((mkRat (105147) 1000000))⟩,
    ⟨239, true, ((mkRat (105101) 1000000))⟩,
    ⟨234, true, ((mkRat (192611) 1000000))⟩,
    ⟨134, true, ((mkRat (44059) 250000))⟩,
    ⟨39, true, ((mkRat (322059) 1000000))⟩,
    ⟨48, true, ((mkRat (34039) 100000))⟩,
    ⟨49, true, ((mkRat (304137) 1000000))⟩,
    ⟨123, true, ((mkRat (352897) 1000000))⟩,
    ⟨124, true, ((mkRat (321683) 1000000))⟩,
    ⟨129, true, ((mkRat (7147) 20000))⟩,
    ⟨345, true, ((mkRat (280871) 1000000))⟩,
    ⟨249, true, ((mkRat (62127) 500000))⟩,
    ⟨346, true, ((mkRat (180291) 1000000))⟩,
    ⟨245, true, ((mkRat (74561) 500000))⟩,
    ⟨56, true, ((mkRat (143691) 1000000))⟩,
    ⟨69, true, ((mkRat (94399) 1000000))⟩,
    ⟨356, true, ((mkRat (16169) 125000))⟩,
    ⟨16, true, ((mkRat (1291) 6250))⟩,
    ⟨168, true, ((mkRat (155243) 1000000))⟩,
    ⟨258, true, ((mkRat (81721) 500000))⟩,
    ⟨45, true, ((mkRat (329691) 1000000))⟩,
    ⟨49, true, ((mkRat (76073) 250000))⟩,
    ⟨135, true, ((mkRat (39419) 125000))⟩,
    ⟨45, false, ((mkRat (288803) 500000))⟩,
    ⟨145, false, ((mkRat (225521) 500000))⟩,
    ⟨345, true, ((mkRat (56219) 200000))⟩,
    ⟨459, true, ((mkRat (160761) 1000000))⟩,
    ⟨468, true, ((mkRat (154427) 1000000))⟩,
    ⟨469, true, ((mkRat (58577) 500000))⟩,
    ⟨359, true, ((mkRat (136517) 1000000))⟩,
    ⟨15, true, ((mkRat (239639) 1000000))⟩,
    ⟨25, true, ((mkRat (96079) 1000000))⟩,
    ⟨345, false, ((mkRat (568193) 1000000))⟩,
    ⟨26, false, ((mkRat (92283) 125000))⟩,
    ⟨246, true, ((mkRat (543) 4000))⟩,
    ⟨369, true, ((mkRat (136887) 1000000))⟩,
    ⟨36, true, ((mkRat (370819) 1000000))⟩,
    ⟨236, true, ((mkRat (83563) 500000))⟩,
    ⟨269, true, ((mkRat (163669) 1000000))⟩,
    ⟨169, true, ((mkRat (101139) 1000000))⟩,
    ⟨259, true, ((mkRat (109551) 1000000))⟩,
    ⟨149, true, ((mkRat (5261) 50000))⟩,
    ⟨239, true, ((mkRat (105181) 1000000))⟩,
    ⟨234, true, ((mkRat (192847) 1000000))⟩,
    ⟨134, true, ((mkRat (88183) 500000))⟩,
    ⟨39, true, ((mkRat (322517) 1000000))⟩,
    ⟨48, true, ((mkRat (340427) 1000000))⟩,
    ⟨49, true, ((mkRat (304553) 1000000))⟩,
    ⟨123, true, ((mkRat (176563) 500000))⟩,
    ⟨124, true, ((mkRat (1287) 4000))⟩,
    ⟨129, true, ((mkRat (22363) 62500))⟩,
    ⟨345, true, ((mkRat (70277) 250000))⟩,
    ⟨249, true, ((mkRat (15551) 125000))⟩,
    ⟨346, true, ((mkRat (45103) 250000))⟩,
    ⟨245, true, ((mkRat (149131) 1000000))⟩,
    ⟨56, true, ((mkRat (28739) 200000))⟩,
    ⟨69, true, ((mkRat (47223) 500000))⟩,
    ⟨356, true, ((mkRat (25889) 200000))⟩,
    ⟨16, true, ((mkRat (103287) 500000))⟩,
    ⟨168, true, ((mkRat (155251) 1000000))⟩,
    ⟨258, true, ((mkRat (40863) 250000))⟩,
    ⟨45, true, ((mkRat (65939) 200000))⟩,
    ⟨49, true, ((mkRat (1523) 5000))⟩,
    ⟨135, true, ((mkRat (63089) 200000))⟩,
    ⟨45, false, ((mkRat (577513) 1000000))⟩,
    ⟨145, false, ((mkRat (451029) 1000000))⟩,
    ⟨345, true, ((mkRat (140593) 500000))⟩,
    ⟨459, true, ((mkRat (40221) 250000))⟩,
    ⟨468, true, ((mkRat (154433) 1000000))⟩,
    ⟨469, true, ((mkRat (11721) 100000))⟩,
    ⟨359, true, ((mkRat (27337) 200000))⟩,
    ⟨15, true, ((mkRat (119821) 500000))⟩,
    ⟨345, false, ((mkRat (568189) 1000000))⟩,
    ⟨26, false, ((mkRat (369111) 500000))⟩,
    ⟨246, true, ((mkRat (135773) 1000000))⟩,
    ⟨369, true, ((mkRat (27399) 200000))⟩,
    ⟨36, true, ((mkRat (370827) 1000000))⟩,
    ⟨236, true, ((mkRat (20903) 125000))⟩,
    ⟨269, true, ((mkRat (163803) 1000000))⟩,
    ⟨169, true, ((mkRat (5057) 50000))⟩,
    ⟨259, true, ((mkRat (54777) 500000))⟩,
    ⟨149, true, ((mkRat (105239) 1000000))⟩,
    ⟨239, true, ((mkRat (10521) 100000))⟩,
    ⟨234, true, ((mkRat (48243) 250000))⟩,
    ⟨134, true, ((mkRat (176403) 1000000))⟩,
    ⟨39, true, ((mkRat (64537) 200000))⟩,
    ⟨48, true, ((mkRat (340433) 1000000))⟩,
    ⟨49, true, ((mkRat (19041) 62500))⟩,
    ⟨123, true, ((mkRat (44153) 125000))⟩,
    ⟨124, true, ((mkRat (321773) 1000000))⟩,
    ⟨129, true, ((mkRat (357943) 1000000))⟩,
    ⟨345, true, ((mkRat (281189) 1000000))⟩,
    ⟨249, true, ((mkRat (62233) 500000))⟩,
    ⟨346, true, ((mkRat (90227) 500000))⟩,
    ⟨245, true, ((mkRat (29827) 200000))⟩,
    ⟨56, true, ((mkRat (8981) 62500))⟩,
    ⟨69, true, ((mkRat (94459) 1000000))⟩,
    ⟨356, true, ((mkRat (3237) 25000))⟩,
    ⟨16, true, ((mkRat (12911) 62500))⟩,
    ⟨168, true, ((mkRat (38813) 250000))⟩,
    ⟨258, true, ((mkRat (2554) 15625))⟩,
    ⟨45, true, ((mkRat (10303) 31250))⟩,
    ⟨49, true, ((mkRat (304669) 1000000))⟩,
    ⟨135, true, ((mkRat (7887) 25000))⟩,
    ⟨45, false, ((mkRat (577479) 1000000))⟩,
    ⟨145, false, ((mkRat (28189) 62500))⟩,
    ⟨345, true, ((mkRat (140609) 500000))⟩,
    ⟨459, true, ((mkRat (32183) 200000))⟩,
    ⟨469, true, ((mkRat (117223) 1000000))⟩,
    ⟨359, true, ((mkRat (136743) 1000000))⟩,
    ⟨345, false, ((mkRat (142047) 250000))⟩,
    ⟨26, false, ((mkRat (738207) 1000000))⟩,
    ⟨246, true, ((mkRat (67891) 500000))⟩,
    ⟨346, true, ((mkRat (180469) 1000000))⟩,
    ⟨369, true, ((mkRat (68517) 500000))⟩,
    ⟨36, true, ((mkRat (37083) 100000))⟩,
    ⟨236, true, ((mkRat (167271) 1000000))⟩,
    ⟨269, true, ((mkRat (32769) 200000))⟩,
    ⟨169, true, ((mkRat (101141) 1000000))⟩,
    ⟨259, true, ((mkRat (21911) 200000))⟩,
    ⟨149, true, ((mkRat (21049) 200000))⟩,
    ⟨239, true, ((mkRat (4209) 40000))⟩,
    ⟨234, true, ((mkRat (7721) 40000))⟩,
    ⟨134, true, ((mkRat (35283) 200000))⟩,
    ⟨39, true, ((mkRat (322743) 1000000))⟩,
    ⟨49, true, ((mkRat (152341) 500000))⟩,
    ⟨123, true, ((mkRat (353271) 1000000))⟩,
    ⟨124, true, ((mkRat (160891) 500000))⟩,
    ⟨129, true, ((mkRat (178993) 500000))⟩,
    ⟨345, true, ((mkRat (14061) 50000))⟩,
    ⟨249, true, ((mkRat (15561) 125000))⟩,
    ⟨245, true, ((mkRat (9321) 62500))⟩,
    ⟨69, true, ((mkRat (1476) 15625))⟩,
    ⟨356, true, ((mkRat (25899) 200000))⟩,
    ⟨16, true, ((mkRat (206577) 1000000))⟩,
    ⟨18, true, ((mkRat (454829) 1000000))⟩,
    ⟨49, true, ((mkRat (304687) 1000000))⟩,
    ⟨135, true, ((mkRat (63099) 200000))⟩,
    ⟨45, false, ((mkRat (72183) 125000))⟩,
    ⟨145, false, ((mkRat (451021) 1000000))⟩,
    ⟨345, true, ((mkRat (17577) 62500))⟩,
    ⟨459, true, ((mkRat (40231) 250000))⟩,
    ⟨469, true, ((mkRat (117227) 1000000))⟩,
    ⟨359, true, ((mkRat (2137) 15625))⟩,
    ⟨26, false, ((mkRat (3691) 5000))⟩,
    ⟨246, true, ((mkRat (67893) 500000))⟩,
    ⟨346, true, ((mkRat (45119) 250000))⟩,
    ⟨369, true, ((mkRat (17131) 125000))⟩,
    ⟨236, true, ((mkRat (41823) 250000))⟩,
    ⟨269, true, ((mkRat (8193) 50000))⟩,
    ⟨239, true, ((mkRat (105231) 1000000))⟩,
    ⟨234, true, ((mkRat (193051) 1000000))⟩,
    ⟨134, true, ((mkRat (8821) 50000))⟩,
    ⟨39, true, ((mkRat (20173) 62500))⟩,
    ⟨49, true, ((mkRat (304691) 1000000))⟩,
    ⟨123, true, ((mkRat (88323) 250000))⟩,
    ⟨124, true, ((mkRat (160893) 500000))⟩,
    ⟨129, true, ((mkRat (358001) 1000000))⟩,
    ⟨345, true, ((mkRat (281233) 1000000))⟩,
    ⟨249, true, ((mkRat (124497) 1000000))⟩,
    ⟨356, true, ((mkRat (64751) 500000))⟩,
    ⟨135, true, ((mkRat (157751) 500000))⟩,
    ⟨45, false, ((mkRat (577457) 1000000))⟩,
    ⟨145, false, ((mkRat (22551) 50000))⟩,
    ⟨345, true, ((mkRat (140619) 500000))⟩,
    ⟨359, true, ((mkRat (136777) 1000000))⟩,
    ⟨346, true, ((mkRat (180479) 1000000))⟩,
    ⟨36, true, ((mkRat (23177) 62500))⟩,
    ⟨236, true, ((mkRat (83651) 500000))⟩,
    ⟨269, true, ((mkRat (32773) 200000))⟩,
    ⟨134, true, ((mkRat (88211) 500000))⟩,
    ⟨39, true, ((mkRat (322777) 1000000))⟩,
    ⟨123, true, ((mkRat (176651) 500000))⟩,
    ⟨129, true, ((mkRat (179003) 500000))⟩,
    ⟨345, true, ((mkRat (281239) 1000000))⟩,
    ⟨69, true, ((mkRat (47233) 500000))⟩,
    ⟨356, true, ((mkRat (25901) 200000))⟩,
    ⟨19, true, ((mkRat (50273) 125000))⟩,
    ⟨135, true, ((mkRat (63101) 200000))⟩,
    ⟨45, false, ((mkRat (288727) 500000))⟩]
theorem bittt_node_rpmmpmmppmmmpmmStage1Records_eq : bittt_node_rpmmpmmppmmmpmmStage1Records = bittt_node_rpmmpmmppmmmpmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmmppmmmpmmStage1Area0_checked :
    bittt_node_rpmmpmmppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Area1_checked :
    bittt_node_rpmmpmmppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Area2_checked :
    bittt_node_rpmmpmmppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Area3_checked :
    bittt_node_rpmmpmmppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Area4_checked :
    bittt_node_rpmmpmmppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Area5_checked :
    bittt_node_rpmmpmmppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Area6_checked :
    bittt_node_rpmmpmmppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Area7_checked :
    bittt_node_rpmmpmmppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Area8_checked :
    bittt_node_rpmmpmmppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Area9_checked :
    bittt_node_rpmmpmmppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Area10_checked :
    bittt_node_rpmmpmmppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Area11_checked :
    bittt_node_rpmmpmmppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Area12_checked :
    bittt_node_rpmmpmmppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Area13_checked :
    bittt_node_rpmmpmmppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Area14_checked :
    bittt_node_rpmmpmmppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Area15_checked :
    bittt_node_rpmmpmmppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Area16_checked :
    bittt_node_rpmmpmmppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Area17_checked :
    bittt_node_rpmmpmmppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Area18_checked :
    bittt_node_rpmmpmmppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Area19_checked :
    bittt_node_rpmmpmmppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Area20_checked :
    bittt_node_rpmmpmmppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Area21_checked :
    bittt_node_rpmmpmmppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Area22_checked :
    bittt_node_rpmmpmmppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Area23_checked :
    bittt_node_rpmmpmmppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Area24_checked :
    bittt_node_rpmmpmmppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Area25_checked :
    bittt_node_rpmmpmmppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Area26_checked :
    bittt_node_rpmmpmmppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Area27_checked :
    bittt_node_rpmmpmmppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Area28_checked :
    bittt_node_rpmmpmmppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Area29_checked :
    bittt_node_rpmmpmmppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records (348,6) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Area_checked :
    bittt_node_rpmmpmmppmmmpmmStage1.area.check .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmmppmmmpmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 6)] bittt_node_rpmmpmmppmmmpmmStage1Records_eq (by decide +kernel) bittt_node_rpmmpmmppmmmpmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmpmmStage1Area0_checked, bittt_node_rpmmpmmppmmmpmmStage1Area1_checked, bittt_node_rpmmpmmppmmmpmmStage1Area2_checked, bittt_node_rpmmpmmppmmmpmmStage1Area3_checked, bittt_node_rpmmpmmppmmmpmmStage1Area4_checked, bittt_node_rpmmpmmppmmmpmmStage1Area5_checked, bittt_node_rpmmpmmppmmmpmmStage1Area6_checked, bittt_node_rpmmpmmppmmmpmmStage1Area7_checked, bittt_node_rpmmpmmppmmmpmmStage1Area8_checked, bittt_node_rpmmpmmppmmmpmmStage1Area9_checked, bittt_node_rpmmpmmppmmmpmmStage1Area10_checked, bittt_node_rpmmpmmppmmmpmmStage1Area11_checked, bittt_node_rpmmpmmppmmmpmmStage1Area12_checked, bittt_node_rpmmpmmppmmmpmmStage1Area13_checked, bittt_node_rpmmpmmppmmmpmmStage1Area14_checked, bittt_node_rpmmpmmppmmmpmmStage1Area15_checked, bittt_node_rpmmpmmppmmmpmmStage1Area16_checked, bittt_node_rpmmpmmppmmmpmmStage1Area17_checked, bittt_node_rpmmpmmppmmmpmmStage1Area18_checked, bittt_node_rpmmpmmppmmmpmmStage1Area19_checked, bittt_node_rpmmpmmppmmmpmmStage1Area20_checked, bittt_node_rpmmpmmppmmmpmmStage1Area21_checked, bittt_node_rpmmpmmppmmmpmmStage1Area22_checked, bittt_node_rpmmpmmppmmmpmmStage1Area23_checked, bittt_node_rpmmpmmppmmmpmmStage1Area24_checked, bittt_node_rpmmpmmppmmmpmmStage1Area25_checked, bittt_node_rpmmpmmppmmmpmmStage1Area26_checked, bittt_node_rpmmpmmppmmmpmmStage1Area27_checked, bittt_node_rpmmpmmppmmmpmmStage1Area28_checked, bittt_node_rpmmpmmppmmmpmmStage1Area29_checked]

theorem bittt_node_rpmmpmmppmmmpmmStage1Factors0_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Factors1_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Factors2_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmStage1.coordinate.factors (16,4)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Factors_checked : bittt_node_rpmmpmmppmmmpmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmpmmStage1Factors0_checked, bittt_node_rpmmpmmppmmmpmmStage1Factors1_checked, bittt_node_rpmmpmmppmmmpmmStage1Factors2_checked]

def bittt_node_rpmmpmmppmmmpmmStage1CutData1 : List Cut := (bittt_node_rpmmpmmppmmmpmmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmmpmmppmmmpmmStage1CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (24943) 62500)), ((mkRat (12289) 125000), (mkRat (91249) 226750)), ((mkRat (341927) 1000000), (mkRat (364441) 500000)), ((mkRat (4991) 40000), (mkRat (93601) 250000)), ((mkRat (206577) 1000000), (mkRat (35809) 62500)), ((mkRat (77943) 200000), (mkRat (391687) 500000)), ((mkRat (2292) 3125), 1), ((mkRat (402323) 1000000), (mkRat (440693) 500000)), ((mkRat (454829) 1000000), (mkRat (441019) 500000)), ((mkRat (147249) 200000), 1), ((mkRat (200841) 500000), (mkRat (176343) 200000)), ((mkRat (359963) 1000000), (mkRat (857063) 1000000))]
theorem bittt_node_rpmmpmmppmmmpmmStage1Cut1_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1CutData1 = some bittt_node_rpmmpmmppmmmpmmStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmmStage1CutData2 : List Cut := (bittt_node_rpmmpmmppmmmpmmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmmpmmppmmmpmmStage1CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (24943) 62500)), ((mkRat (12289) 125000), (mkRat (91249) 226750)), ((mkRat (341927) 1000000), (mkRat (364441) 500000)), ((mkRat (124799) 1000000), (mkRat (93601) 250000)), ((mkRat (206577) 1000000), (mkRat (286117) 500000)), ((mkRat (77943) 200000), (mkRat (391687) 500000)), ((mkRat (2292) 3125), 1), ((mkRat (402323) 1000000), (mkRat (440693) 500000)), ((mkRat (454829) 1000000), (mkRat (441019) 500000)), ((mkRat (147249) 200000), 1), ((mkRat (50273) 125000), (mkRat (880731) 1000000)), ((mkRat (359963) 1000000), (mkRat (856887) 1000000))]
theorem bittt_node_rpmmpmmppmmmpmmStage1Cut2_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmmStage1CutBox1 bittt_node_rpmmpmmppmmmpmmStage1CutData2 = some bittt_node_rpmmpmmppmmmpmmStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmmStage1CutData3 : List Cut := (bittt_node_rpmmpmmppmmmpmmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmmpmmppmmmpmmStage1CutBox3 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (24943) 62500)), ((mkRat (12289) 125000), (mkRat (91249) 226750)), ((mkRat (68393) 200000), (mkRat (728123) 1000000)), ((mkRat (124799) 1000000), (mkRat (93601) 250000)), ((mkRat (206577) 1000000), (mkRat (286117) 500000)), ((mkRat (390043) 1000000), (mkRat (391433) 500000)), ((mkRat (2292) 3125), 1), ((mkRat (402323) 1000000), (mkRat (440693) 500000)), ((mkRat (454829) 1000000), (mkRat (441019) 500000)), ((mkRat (147249) 200000), 1), ((mkRat (50273) 125000), (mkRat (880731) 1000000)), ((mkRat (18009) 50000), (mkRat (856887) 1000000))]
theorem bittt_node_rpmmpmmppmmmpmmStage1Cut3_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmmStage1CutBox2 bittt_node_rpmmpmmppmmmpmmStage1CutData3 = some bittt_node_rpmmpmmppmmmpmmStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmmStage1CutData4 : List Cut := (bittt_node_rpmmpmmppmmmpmmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmmpmmppmmmpmmStage1CutBox4 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (398901) 1000000)), ((mkRat (12289) 125000), (mkRat (91249) 226750)), ((mkRat (68393) 200000), (mkRat (728123) 1000000)), ((mkRat (124799) 1000000), (mkRat (187009) 500000)), ((mkRat (206577) 1000000), (mkRat (286117) 500000)), ((mkRat (390043) 1000000), (mkRat (391433) 500000)), ((mkRat (2292) 3125), 1), ((mkRat (402419) 1000000), (mkRat (881337) 1000000)), ((mkRat (454829) 1000000), (mkRat (441019) 500000)), ((mkRat (736299) 1000000), 1), ((mkRat (50273) 125000), (mkRat (880731) 1000000)), ((mkRat (18009) 50000), (mkRat (856887) 1000000))]
theorem bittt_node_rpmmpmmppmmmpmmStage1Cut4_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmmStage1CutBox3 bittt_node_rpmmpmmppmmmpmmStage1CutData4 = some bittt_node_rpmmpmmppmmmpmmStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmmStage1CutData5 : List Cut := (bittt_node_rpmmpmmppmmmpmmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmmpmmppmmmpmmStage1CutBox5 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (398901) 1000000)), ((mkRat (24681) 250000), (mkRat (91249) 226750)), ((mkRat (68393) 200000), (mkRat (728123) 1000000)), ((mkRat (124799) 1000000), (mkRat (187009) 500000)), ((mkRat (206577) 1000000), (mkRat (571219) 1000000)), ((mkRat (390043) 1000000), (mkRat (391433) 500000)), ((mkRat (366781) 500000), 1), ((mkRat (402419) 1000000), (mkRat (881337) 1000000)), ((mkRat (454829) 1000000), (mkRat (441019) 500000)), ((mkRat (736299) 1000000), 1), ((mkRat (50273) 125000), (mkRat (440201) 500000)), ((mkRat (18009) 50000), (mkRat (42843) 50000))]
theorem bittt_node_rpmmpmmppmmmpmmStage1Cut5_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmmStage1CutBox4 bittt_node_rpmmpmmppmmmpmmStage1CutData5 = some bittt_node_rpmmpmmppmmmpmmStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmmStage1CutData6 : List Cut := (bittt_node_rpmmpmmppmmmpmmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmmpmmppmmmpmmStage1CutBox6 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (199313) 500000)), ((mkRat (24681) 250000), (mkRat (91249) 226750)), ((mkRat (5344) 15625), (mkRat (727967) 1000000)), ((mkRat (124799) 1000000), (mkRat (373881) 1000000)), ((mkRat (206577) 1000000), (mkRat (571219) 1000000)), ((mkRat (390043) 1000000), (mkRat (782827) 1000000)), ((mkRat (366781) 500000), 1), ((mkRat (402419) 1000000), (mkRat (881337) 1000000)), ((mkRat (454829) 1000000), (mkRat (441019) 500000)), ((mkRat (736299) 1000000), 1), ((mkRat (50273) 125000), (mkRat (440201) 500000)), ((mkRat (18009) 50000), (mkRat (42843) 50000))]
theorem bittt_node_rpmmpmmppmmmpmmStage1Cut6_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmmStage1CutBox5 bittt_node_rpmmpmmppmmmpmmStage1CutData6 = some bittt_node_rpmmpmmppmmmpmmStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmmStage1CutData7 : List Cut := (bittt_node_rpmmpmmppmmmpmmStage1.coordinate.updates.drop 30).take 5
def bittt_node_rpmmpmmppmmmpmmStage1CutBox7 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (199313) 500000)), ((mkRat (12351) 125000), (mkRat (91249) 226750)), ((mkRat (5344) 15625), (mkRat (727967) 1000000)), ((mkRat (124799) 1000000), (mkRat (373881) 1000000)), ((mkRat (206577) 1000000), (mkRat (571219) 1000000)), ((mkRat (390043) 1000000), (mkRat (782827) 1000000)), ((mkRat (366871) 500000), 1), ((mkRat (402561) 1000000), (mkRat (440637) 500000)), ((mkRat (454829) 1000000), (mkRat (882021) 1000000)), ((mkRat (736299) 1000000), 1), ((mkRat (50273) 125000), (mkRat (440201) 500000)), ((mkRat (18009) 50000), (mkRat (42843) 50000))]
theorem bittt_node_rpmmpmmppmmmpmmStage1Cut7_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmmStage1CutBox6 bittt_node_rpmmpmmppmmmpmmStage1CutData7 = some bittt_node_rpmmpmmppmmmpmmStage1CutBox7 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmmStage1CutData8 : List Cut := (bittt_node_rpmmpmmppmmmpmmStage1.coordinate.updates.drop 35).take 5
def bittt_node_rpmmpmmppmmmpmmStage1CutBox8 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (199313) 500000)), ((mkRat (12351) 125000), (mkRat (91249) 226750)), ((mkRat (342027) 1000000), (mkRat (90989) 125000)), ((mkRat (124799) 1000000), (mkRat (373881) 1000000)), ((mkRat (206577) 1000000), (mkRat (57103) 100000)), ((mkRat (390043) 1000000), (mkRat (782827) 1000000)), ((mkRat (366871) 500000), 1), ((mkRat (402561) 1000000), (mkRat (440637) 500000)), ((mkRat (454829) 1000000), (mkRat (882021) 1000000)), ((mkRat (736299) 1000000), 1), ((mkRat (50273) 125000), (mkRat (55013) 62500)), ((mkRat (18009) 50000), (mkRat (214209) 250000))]
theorem bittt_node_rpmmpmmppmmmpmmStage1Cut8_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmmStage1CutBox7 bittt_node_rpmmpmmppmmmpmmStage1CutData8 = some bittt_node_rpmmpmmppmmmpmmStage1CutBox8 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmmStage1CutData9 : List Cut := (bittt_node_rpmmpmmppmmmpmmStage1.coordinate.updates.drop 40).take 5
def bittt_node_rpmmpmmppmmmpmmStage1CutBox9 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (39857) 100000)), ((mkRat (12351) 125000), (mkRat (91249) 226750)), ((mkRat (342027) 1000000), (mkRat (90989) 125000)), ((mkRat (124799) 1000000), (mkRat (74763) 200000)), ((mkRat (206577) 1000000), (mkRat (57103) 100000)), ((mkRat (390043) 1000000), (mkRat (78277) 100000)), ((mkRat (366871) 500000), 1), ((mkRat (402589) 1000000), (mkRat (881259) 1000000)), ((mkRat (454829) 1000000), (mkRat (882021) 1000000)), ((mkRat (736299) 1000000), 1), ((mkRat (50273) 125000), (mkRat (55013) 62500)), ((mkRat (18009) 50000), (mkRat (214209) 250000))]
theorem bittt_node_rpmmpmmppmmmpmmStage1Cut9_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmmStage1CutBox8 bittt_node_rpmmpmmppmmmpmmStage1CutData9 = some bittt_node_rpmmpmmppmmmpmmStage1CutBox9 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmmppmmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1.coordinate.updates = some bittt_node_rpmmpmmppmmmpmmStage1.coordinate.final := by
  let chunks := bittt_node_rpmmpmmppmmmpmmStage1CutData1 ++ (bittt_node_rpmmpmmppmmmpmmStage1CutData2 ++ (bittt_node_rpmmpmmppmmmpmmStage1CutData3 ++ (bittt_node_rpmmpmmppmmmpmmStage1CutData4 ++ (bittt_node_rpmmpmmppmmmpmmStage1CutData5 ++ (bittt_node_rpmmpmmppmmmpmmStage1CutData6 ++ (bittt_node_rpmmpmmppmmmpmmStage1CutData7 ++ (bittt_node_rpmmpmmppmmmpmmStage1CutData8 ++ (bittt_node_rpmmpmmppmmmpmmStage1CutData9))))))))
  have hUpdates : chunks = bittt_node_rpmmpmmppmmmpmmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmmpmmppmmmpmmStage1CutBox9 = bittt_node_rpmmpmmppmmmpmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmmpmmppmmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmmStage1Input updates = some bittt_node_rpmmpmmppmmmpmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmmpmmppmmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmmStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmmStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmmStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmmStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmmStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmmStage1Cut6_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmmStage1Cut7_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmmStage1Cut8_checked (bittt_node_rpmmpmmppmmmpmmStage1Cut9_checked))))))))))

theorem bittt_node_rpmmpmmppmmmpmmStage1Coordinate_checked :
    bittt_node_rpmmpmmppmmmpmmStage1.coordinate.check .bittt bittt_node_rpmmpmmppmmmpmmStage1Input bittt_node_rpmmpmmppmmmpmmStage1Facts5 bittt_node_rpmmpmmppmmmpmmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmmppmmmpmmStage1Factors_checked bittt_node_rpmmpmmppmmmpmmStage1Cuts_checked

theorem bittt_node_rpmmpmmppmmmpmmStage1_checked : bittt_node_rpmmpmmppmmmpmmStage1.check .bittt bittt_node_rpmmpmmppmmmpmmStage1Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmmppmmmpmmStage1Signs_checked bittt_node_rpmmpmmppmmmpmmStage1Area_checked (bittt_node_rpmmpmmppmmmpmmStage1Records_eq ▸ bittt_node_rpmmpmmppmmmpmmStage1Coordinate_checked)

def bittt_node_rpmmpmmppmmmpmmEndInput : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (39857) 100000)), ((mkRat (12351) 125000), (mkRat (91249) 226750)), ((mkRat (342027) 1000000), (mkRat (90989) 125000)), ((mkRat (124799) 1000000), (mkRat (74763) 200000)), ((mkRat (206577) 1000000), (mkRat (57103) 100000)), ((mkRat (390043) 1000000), (mkRat (78277) 100000)), ((mkRat (366871) 500000), 1), ((mkRat (402589) 1000000), (mkRat (881259) 1000000)), ((mkRat (454829) 1000000), (mkRat (882021) 1000000)), ((mkRat (736299) 1000000), 1), ((mkRat (50273) 125000), (mkRat (55013) 62500)), ((mkRat (18009) 50000), (mkRat (214209) 250000))]

def bittt_node_rpmmpmmppmmmpmmEndFacts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))

def bittt_node_rpmmpmmppmmmpmmEndSignData1 : List SignStep := (bittt_node_rpmmpmmppmmmpmmEnd.signs.drop 0).take 8
def bittt_node_rpmmpmmppmmmpmmEndFacts1 : List SFact := bittt_node_rpmmpmmppmmmpmmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmmEndFacts0
theorem bittt_node_rpmmpmmppmmmpmmEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts0 bittt_node_rpmmpmmppmmmpmmEndSignData1 = some bittt_node_rpmmpmmppmmmpmmEndFacts1 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmmEndSignData2 : List SignStep := (bittt_node_rpmmpmmppmmmpmmEnd.signs.drop 8).take 8
def bittt_node_rpmmpmmppmmmpmmEndFacts2 : List SFact := bittt_node_rpmmpmmppmmmpmmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmmEndFacts1
theorem bittt_node_rpmmpmmppmmmpmmEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts1 bittt_node_rpmmpmmppmmmpmmEndSignData2 = some bittt_node_rpmmpmmppmmmpmmEndFacts2 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmmEndSignData3 : List SignStep := (bittt_node_rpmmpmmppmmmpmmEnd.signs.drop 16).take 8
def bittt_node_rpmmpmmppmmmpmmEndFacts3 : List SFact := bittt_node_rpmmpmmppmmmpmmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmmEndFacts2
theorem bittt_node_rpmmpmmppmmmpmmEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts2 bittt_node_rpmmpmmppmmmpmmEndSignData3 = some bittt_node_rpmmpmmppmmmpmmEndFacts3 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmmEndSignData4 : List SignStep := (bittt_node_rpmmpmmppmmmpmmEnd.signs.drop 24).take 8
def bittt_node_rpmmpmmppmmmpmmEndFacts4 : List SFact := bittt_node_rpmmpmmppmmmpmmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmmEndFacts3
theorem bittt_node_rpmmpmmppmmmpmmEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts3 bittt_node_rpmmpmmppmmmpmmEndSignData4 = some bittt_node_rpmmpmmppmmmpmmEndFacts4 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmmEndSignData5 : List SignStep := (bittt_node_rpmmpmmppmmmpmmEnd.signs.drop 32).take 8
def bittt_node_rpmmpmmppmmmpmmEndFacts5 : List SFact := bittt_node_rpmmpmmppmmmpmmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmmEndFacts4
theorem bittt_node_rpmmpmmppmmmpmmEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts4 bittt_node_rpmmpmmppmmmpmmEndSignData5 = some bittt_node_rpmmpmmppmmmpmmEndFacts5 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndSigns_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts0 bittt_node_rpmmpmmppmmmpmmEnd.signs = some bittt_node_rpmmpmmppmmmpmmEndFacts5 := by
  let chunks := bittt_node_rpmmpmmppmmmpmmEndSignData1 ++ (bittt_node_rpmmpmmppmmmpmmEndSignData2 ++ (bittt_node_rpmmpmmppmmmpmmEndSignData3 ++ (bittt_node_rpmmpmmppmmmpmmEndSignData4 ++ (bittt_node_rpmmpmmppmmmpmmEndSignData5))))
  have hSteps : chunks = bittt_node_rpmmpmmppmmmpmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts0 steps = some bittt_node_rpmmpmmppmmmpmmEndFacts5)
    hSteps (replaySigns_compose bittt_node_rpmmpmmppmmmpmmEndSigns1_checked (replaySigns_compose bittt_node_rpmmpmmppmmmpmmEndSigns2_checked (replaySigns_compose bittt_node_rpmmpmmppmmmpmmEndSigns3_checked (replaySigns_compose bittt_node_rpmmpmmppmmmpmmEndSigns4_checked (bittt_node_rpmmpmmppmmmpmmEndSigns5_checked)))))

theorem bittt_node_rpmmpmmppmmmpmmEndSeeds0_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndSeeds1_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndSeeds2_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndSeeds3_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndSeeds4_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndSeeds5_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndSeeds6_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndSeeds7_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndSeeds8_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmEnd.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndSeeds9_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmmEnd.area.seeds (72,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndSeeds_checked : bittt_node_rpmmpmmppmmmpmmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmpmmEndSeeds0_checked, bittt_node_rpmmpmmppmmmpmmEndSeeds1_checked, bittt_node_rpmmpmmppmmmpmmEndSeeds2_checked, bittt_node_rpmmpmmppmmmpmmEndSeeds3_checked, bittt_node_rpmmpmmppmmmpmmEndSeeds4_checked, bittt_node_rpmmpmmppmmmpmmEndSeeds5_checked, bittt_node_rpmmpmmppmmmpmmEndSeeds6_checked, bittt_node_rpmmpmmppmmmpmmEndSeeds7_checked, bittt_node_rpmmpmmppmmmpmmEndSeeds8_checked, bittt_node_rpmmpmmppmmmpmmEndSeeds9_checked]

def bittt_node_rpmmpmmppmmmpmmEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (120409) 250000))⟩,
    ⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (118683369) 500000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (19038088607) 22675000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (279) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨279, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, (1)⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨18, false, ((mkRat (882021) 1000000))⟩,
    ⟨23, false, ((mkRat (39857) 100000))⟩,
    ⟨24, false, (1)⟩,
    ⟨25, false, ((mkRat (74763) 200000))⟩,
    ⟨26, false, ((mkRat (78277) 100000))⟩,
    ⟨34, false, ((mkRat (123851357) 125000000))⟩,
    ⟨37, false, ((mkRat (406510497) 500000000))⟩,
    ⟨45, false, ((mkRat (89447607551) 125000000000))⟩,
    ⟨123, false, ((mkRat (29130379) 50000000))⟩,
    ⟨124, false, ((mkRat (66356153) 113375000))⟩,
    ⟨128, false, ((mkRat (459061287) 500000000))⟩,
    ⟨134, false, ((mkRat (124226149) 226750000))⟩,
    ⟨138, false, ((mkRat (836094621) 1000000000))⟩,
    ⟨145, false, ((mkRat (819564481) 1814000000))⟩,
    ⟨158, false, ((mkRat (771945661221) 1000000000000))⟩,
    ⟨238, false, ((mkRat (40132638547) 100000000000))⟩,
    ⟨347, false, ((mkRat (88796588091) 125000000000))⟩,
    ⟨348, false, ((mkRat (710374191) 1000000000))⟩,
    ⟨457, false, ((mkRat (759844072313) 1000000000000))⟩,
    ⟨458, false, ((mkRat (685468800813) 1000000000000))⟩,
    ⟨28, true, ((mkRat (51229) 100000))⟩,
    ⟨58, true, ((mkRat (111299) 1000000))⟩,
    ⟨16, true, ((mkRat (187663) 1000000))⟩,
    ⟨134, true, ((mkRat (134449) 1000000))⟩,
    ⟨245, true, ((mkRat (46751) 500000))⟩,
    ⟨345, true, ((mkRat (123377) 500000))⟩,
    ⟨234, true, ((mkRat (25591) 200000))⟩,
    ⟨249, true, ((mkRat (101171) 1000000))⟩,
    ⟨246, true, ((mkRat (102347) 1000000))⟩,
    ⟨134, true, ((mkRat (36759) 250000))⟩,
    ⟨245, true, ((mkRat (129977) 1000000))⟩,
    ⟨36, true, ((mkRat (167413) 500000))⟩,
    ⟨236, true, ((mkRat (2447) 15625))⟩,
    ⟨356, true, ((mkRat (14291) 125000))⟩,
    ⟨56, true, ((mkRat (135641) 1000000))⟩,
    ⟨167, true, ((mkRat (144171) 1000000))⟩,
    ⟨257, true, ((mkRat (15991) 125000))⟩,
    ⟨258, true, ((mkRat (28683) 200000))⟩,
    ⟨267, true, ((mkRat (54269) 250000))⟩,
    ⟨468, true, ((mkRat (109443) 1000000))⟩,
    ⟨26, true, ((mkRat (321641) 1000000))⟩,
    ⟨36, true, ((mkRat (342969) 1000000))⟩,
    ⟨45, true, ((mkRat (321641) 1000000))⟩,
    ⟨48, true, ((mkRat (295443) 1000000))⟩,
    ⟨123, true, ((mkRat (21413) 62500))⟩,
    ⟨124, true, ((mkRat (288347) 1000000))⟩,
    ⟨127, true, ((mkRat (454247) 1000000))⟩,
    ⟨135, true, ((mkRat (37541) 125000))⟩,
    ⟨247, true, ((mkRat (287171) 1000000))⟩,
    ⟨234, true, ((mkRat (73297) 500000))⟩,
    ⟨45, false, ((mkRat (592449) 1000000))⟩,
    ⟨345, true, ((mkRat (265831) 1000000))⟩,
    ⟨459, true, ((mkRat (148861) 1000000))⟩,
    ⟨468, true, ((mkRat (36683) 250000))⟩,
    ⟨469, true, ((mkRat (55149) 500000))⟩,
    ⟨369, true, ((mkRat (28009) 250000))⟩,
    ⟨359, true, ((mkRat (1467) 12500))⟩,
    ⟨25, true, ((mkRat (9533) 100000))⟩,
    ⟨345, false, ((mkRat (57617) 100000))⟩,
    ⟨246, true, ((mkRat (2021) 15625))⟩,
    ⟨369, true, ((mkRat (126021) 1000000))⟩,
    ⟨26, false, ((mkRat (744369) 1000000))⟩,
    ⟨36, false, ((mkRat (665901) 1000000))⟩,
    ⟨368, false, ((mkRat (633231) 1000000))⟩,
    ⟨36, true, ((mkRat (92599) 250000))⟩,
    ⟨267, true, ((mkRat (227877) 1000000))⟩,
    ⟨356, true, ((mkRat (5827) 50000))⟩,
    ⟨169, true, ((mkRat (99699) 1000000))⟩,
    ⟨269, true, ((mkRat (36453) 250000))⟩,
    ⟨259, true, ((mkRat (104441) 1000000))⟩,
    ⟨149, true, ((mkRat (12617) 125000))⟩,
    ⟨239, true, ((mkRat (99559) 1000000))⟩,
    ⟨234, true, ((mkRat (23403) 125000))⟩,
    ⟨134, true, ((mkRat (158169) 1000000))⟩,
    ⟨39, true, ((mkRat (948) 3125))⟩,
    ⟨48, true, ((mkRat (83183) 250000))⟩,
    ⟨49, true, ((mkRat (148149) 500000))⟩,
    ⟨124, true, ((mkRat (19709) 62500))⟩,
    ⟨129, true, ((mkRat (338511) 1000000))⟩,
    ⟨135, true, ((mkRat (15127) 50000))⟩,
    ⟨28, true, ((mkRat (517333) 1000000))⟩,
    ⟨345, true, ((mkRat (67181) 250000))⟩,
    ⟨249, true, ((mkRat (121129) 1000000))⟩,
    ⟨346, true, ((mkRat (8699) 50000))⟩,
    ⟨245, true, ((mkRat (18539) 125000))⟩,
    ⟨236, true, ((mkRat (163847) 1000000))⟩,
    ⟨56, true, ((mkRat (8901) 62500))⟩,
    ⟨356, true, ((mkRat (7799) 62500))⟩,
    ⟨16, true, ((mkRat (202449) 1000000))⟩,
    ⟨168, true, ((mkRat (76689) 500000))⟩,
    ⟨258, true, ((mkRat (161957) 1000000))⟩,
    ⟨45, true, ((mkRat (10263) 31250))⟩,
    ⟨123, true, ((mkRat (349847) 1000000))⟩,
    ⟨135, true, ((mkRat (4856) 15625))⟩,
    ⟨45, false, ((mkRat (582089) 1000000))⟩,
    ⟨145, false, ((mkRat (451707) 1000000))⟩,
    ⟨345, true, ((mkRat (137823) 500000))⟩,
    ⟨459, true, ((mkRat (156919) 1000000))⟩,
    ⟨468, true, ((mkRat (3059) 20000))⟩,
    ⟨469, true, ((mkRat (57423) 500000))⟩,
    ⟨359, true, ((mkRat (12841) 100000))⟩,
    ⟨15, true, ((mkRat (238763) 1000000))⟩,
    ⟨25, true, ((mkRat (47983) 500000))⟩,
    ⟨345, false, ((mkRat (113879) 200000))⟩,
    ⟨26, false, ((mkRat (370093) 500000))⟩,
    ⟨246, true, ((mkRat (5383) 40000))⟩,
    ⟨369, true, ((mkRat (66133) 500000))⟩,
    ⟨36, true, ((mkRat (92613) 250000))⟩,
    ⟨236, true, ((mkRat (1033) 6250))⟩,
    ⟨269, true, ((mkRat (39017) 250000))⟩,
    ⟨169, true, ((mkRat (12613) 125000))⟩,
    ⟨259, true, ((mkRat (27317) 250000))⟩,
    ⟨149, true, ((mkRat (102571) 1000000))⟩,
    ⟨239, true, ((mkRat (26133) 250000))⟩,
    ⟨234, true, ((mkRat (9559) 50000))⟩,
    ⟨134, true, ((mkRat (86489) 500000))⟩,
    ⟨39, true, ((mkRat (31441) 100000))⟩,
    ⟨48, true, ((mkRat (6779) 20000))⟩,
    ⟨49, true, ((mkRat (150423) 500000))⟩,
    ⟨123, true, ((mkRat (4391) 12500))⟩,
    ⟨124, true, ((mkRat (12823) 40000))⟩,
    ⟨129, true, ((mkRat (87493) 250000))⟩,
    ⟨345, true, ((mkRat (277023) 1000000))⟩,
    ⟨249, true, ((mkRat (123189) 1000000))⟩,
    ⟨346, true, ((mkRat (178403) 1000000))⟩,
    ⟨245, true, ((mkRat (149043) 1000000))⟩,
    ⟨56, true, ((mkRat (143493) 1000000))⟩,
    ⟨69, true, ((mkRat (11707) 125000))⟩,
    ⟨356, true, ((mkRat (16023) 125000))⟩,
    ⟨16, true, ((mkRat (51491) 250000))⟩,
    ⟨168, true, ((mkRat (19369) 125000))⟩,
    ⟨258, true, ((mkRat (5101) 31250))⟩,
    ⟨45, true, ((mkRat (329493) 1000000))⟩,
    ⟨49, true, ((mkRat (150751) 500000))⟩,
    ⟨135, true, ((mkRat (39273) 125000))⟩,
    ⟨45, false, ((mkRat (3617) 6250))⟩,
    ⟨145, false, ((mkRat (112803) 250000))⟩,
    ⟨345, true, ((mkRat (139939) 500000))⟩,
    ⟨459, true, ((mkRat (79699) 500000))⟩,
    ⟨468, true, ((mkRat (77091) 500000))⟩,
    ⟨469, true, ((mkRat (3623) 31250))⟩,
    ⟨359, true, ((mkRat (134497) 1000000))⟩,
    ⟨15, true, ((mkRat (119759) 500000))⟩,
    ⟨25, true, ((mkRat (96067) 1000000))⟩,
    ⟨345, false, ((mkRat (284159) 500000))⟩,
    ⟨26, false, ((mkRat (738673) 1000000))⟩,
    ⟨246, true, ((mkRat (33869) 250000))⟩,
    ⟨369, true, ((mkRat (135249) 1000000))⟩,
    ⟨36, true, ((mkRat (370757) 1000000))⟩,
    ⟨236, true, ((mkRat (16647) 100000))⟩,
    ⟨269, true, ((mkRat (161749) 1000000))⟩,
    ⟨169, true, ((mkRat (10111) 100000))⟩,
    ⟨259, true, ((mkRat (109531) 1000000))⟩,
    ⟨149, true, ((mkRat (52373) 500000))⟩,
    ⟨239, true, ((mkRat (13127) 125000))⟩,
    ⟨234, true, ((mkRat (191963) 1000000))⟩,
    ⟨134, true, ((mkRat (21981) 125000))⟩,
    ⟨39, true, ((mkRat (320497) 1000000))⟩,
    ⟨48, true, ((mkRat (170091) 500000))⟩,
    ⟨49, true, ((mkRat (4728) 15625))⟩,
    ⟨123, true, ((mkRat (35247) 100000))⟩,
    ⟨124, true, ((mkRat (80369) 250000))⟩,
    ⟨129, true, ((mkRat (355859) 1000000))⟩,
    ⟨345, true, ((mkRat (17509) 62500))⟩,
    ⟨249, true, ((mkRat (24753) 200000))⟩,
    ⟨346, true, ((mkRat (179943) 1000000))⟩,
    ⟨245, true, ((mkRat (9323) 62500))⟩,
    ⟨56, true, ((mkRat (8979) 62500))⟩,
    ⟨69, true, ((mkRat (94253) 1000000))⟩,
    ⟨356, true, ((mkRat (129113) 1000000))⟩,
    ⟨16, true, ((mkRat (206531) 1000000))⟩,
    ⟨168, true, ((mkRat (155227) 1000000))⟩,
    ⟨258, true, ((mkRat (20433) 125000))⟩,
    ⟨45, true, ((mkRat (5151) 15625))⟩,
    ⟨49, true, ((mkRat (303189) 1000000))⟩,
    ⟨135, true, ((mkRat (315113) 1000000))⟩,
    ⟨45, false, ((mkRat (2889) 5000))⟩,
    ⟨145, false, ((mkRat (451077) 1000000))⟩,
    ⟨345, true, ((mkRat (70231) 250000))⟩,
    ⟨459, true, ((mkRat (6413) 40000))⟩,
    ⟨468, true, ((mkRat (77201) 500000))⟩,
    ⟨469, true, ((mkRat (58451) 500000))⟩,
    ⟨359, true, ((mkRat (136077) 1000000))⟩,
    ⟨15, true, ((mkRat (239637) 1000000))⟩,
    ⟨25, true, ((mkRat (96083) 1000000))⟩,
    ⟨345, false, ((mkRat (568147) 1000000))⟩,
    ⟨26, false, ((mkRat (738257) 1000000))⟩,
    ⟨246, true, ((mkRat (4241) 31250))⟩,
    ⟨369, true, ((mkRat (2731) 20000))⟩,
    ⟨36, true, ((mkRat (9271) 25000))⟩,
    ⟨236, true, ((mkRat (166899) 1000000))⟩,
    ⟨269, true, ((mkRat (163251) 1000000))⟩,
    ⟨169, true, ((mkRat (50573) 500000))⟩,
    ⟨259, true, ((mkRat (54789) 500000))⟩,
    ⟨149, true, ((mkRat (105167) 1000000))⟩,
    ⟨239, true, ((mkRat (13139) 125000))⟩,
    ⟨234, true, ((mkRat (192613) 1000000))⟩,
    ⟨134, true, ((mkRat (88171) 500000))⟩,
    ⟨39, true, ((mkRat (322077) 1000000))⟩,
    ⟨48, true, ((mkRat (170201) 500000))⟩,
    ⟨49, true, ((mkRat (60831) 200000))⟩,
    ⟨123, true, ((mkRat (352899) 1000000))⟩,
    ⟨124, true, ((mkRat (20107) 62500))⟩,
    ⟨129, true, ((mkRat (357397) 1000000))⟩,
    ⟨345, true, ((mkRat (28097) 100000))⟩,
    ⟨249, true, ((mkRat (31067) 250000))⟩,
    ⟨346, true, ((mkRat (90181) 500000))⟩,
    ⟨245, true, ((mkRat (149201) 1000000))⟩,
    ⟨56, true, ((mkRat (143691) 1000000))⟩,
    ⟨69, true, ((mkRat (94409) 1000000))⟩,
    ⟨356, true, ((mkRat (129379) 1000000))⟩,
    ⟨16, true, ((mkRat (206621) 1000000))⟩,
    ⟨168, true, ((mkRat (155273) 1000000))⟩,
    ⟨258, true, ((mkRat (20439) 125000))⟩,
    ⟨45, true, ((mkRat (329691) 1000000))⟩,
    ⟨49, true, ((mkRat (304311) 1000000))⟩,
    ⟨135, true, ((mkRat (315379) 1000000))⟩,
    ⟨45, false, ((mkRat (9024) 15625))⟩,
    ⟨145, false, ((mkRat (225519) 500000))⟩,
    ⟨345, true, ((mkRat (140597) 500000))⟩,
    ⟨459, true, ((mkRat (80387) 500000))⟩,
    ⟨468, true, ((mkRat (154439) 1000000))⟩,
    ⟨469, true, ((mkRat (117163) 1000000))⟩,
    ⟨359, true, ((mkRat (27307) 200000))⟩,
    ⟨15, true, ((mkRat (29957) 125000))⟩,
    ⟨25, true, ((mkRat (48043) 500000))⟩,
    ⟨345, false, ((mkRat (14203) 25000))⟩,
    ⟨26, false, ((mkRat (369069) 500000))⟩,
    ⟨246, true, ((mkRat (135779) 1000000))⟩,
    ⟨369, true, ((mkRat (68449) 500000))⟩,
    ⟨36, true, ((mkRat (23179) 62500))⟩,
    ⟨236, true, ((mkRat (20891) 125000))⟩,
    ⟨269, true, ((mkRat (32741) 200000))⟩,
    ⟨169, true, ((mkRat (3161) 31250))⟩,
    ⟨259, true, ((mkRat (27397) 250000))⟩,
    ⟨149, true, ((mkRat (2631) 25000))⟩,
    ⟨239, true, ((mkRat (105191) 1000000))⟩,
    ⟨234, true, ((mkRat (12053) 62500))⟩,
    ⟨134, true, ((mkRat (176471) 1000000))⟩,
    ⟨39, true, ((mkRat (64507) 200000))⟩,
    ⟨48, true, ((mkRat (340439) 1000000))⟩,
    ⟨49, true, ((mkRat (76143) 250000))⟩,
    ⟨123, true, ((mkRat (44141) 125000))⟩,
    ⟨124, true, ((mkRat (321779) 1000000))⟩,
    ⟨129, true, ((mkRat (357857) 1000000))⟩,
    ⟨345, true, ((mkRat (140603) 500000))⟩,
    ⟨249, true, ((mkRat (124421) 1000000))⟩,
    ⟨346, true, ((mkRat (180483) 1000000))⟩,
    ⟨245, true, ((mkRat (149211) 1000000))⟩,
    ⟨56, true, ((mkRat (28739) 200000))⟩,
    ⟨69, true, ((mkRat (18891) 200000))⟩,
    ⟨356, true, ((mkRat (2023) 15625))⟩,
    ⟨16, true, ((mkRat (41327) 200000))⟩,
    ⟨168, true, ((mkRat (1941) 12500))⟩,
    ⟨258, true, ((mkRat (163523) 1000000))⟩,
    ⟨45, true, ((mkRat (65939) 200000))⟩,
    ⟨49, true, ((mkRat (152309) 500000))⟩,
    ⟨135, true, ((mkRat (19717) 62500))⟩,
    ⟨45, false, ((mkRat (144361) 250000))⟩,
    ⟨145, false, ((mkRat (18041) 40000))⟩,
    ⟨345, true, ((mkRat (70321) 250000))⟩,
    ⟨459, true, ((mkRat (160897) 1000000))⟩,
    ⟨468, true, ((mkRat (30889) 200000))⟩,
    ⟨469, true, ((mkRat (117219) 1000000))⟩,
    ⟨359, true, ((mkRat (68351) 500000))⟩,
    ⟨15, true, ((mkRat (239659) 1000000))⟩,
    ⟨345, false, ((mkRat (142029) 250000))⟩,
    ⟨26, false, ((mkRat (46131) 62500))⟩,
    ⟨246, true, ((mkRat (67901) 500000))⟩,
    ⟨369, true, ((mkRat (68503) 500000))⟩,
    ⟨36, true, ((mkRat (46359) 125000))⟩,
    ⟨236, true, ((mkRat (6689) 40000))⟩,
    ⟨269, true, ((mkRat (81919) 500000))⟩,
    ⟨169, true, ((mkRat (101153) 1000000))⟩,
    ⟨259, true, ((mkRat (109591) 1000000))⟩,
    ⟨149, true, ((mkRat (105259) 1000000))⟩,
    ⟨239, true, ((mkRat (5261) 50000))⟩,
    ⟨234, true, ((mkRat (192973) 1000000))⟩,
    ⟨134, true, ((mkRat (44127) 250000))⟩,
    ⟨39, true, ((mkRat (161351) 500000))⟩,
    ⟨48, true, ((mkRat (68089) 200000))⟩,
    ⟨49, true, ((mkRat (152337) 500000))⟩,
    ⟨123, true, ((mkRat (14129) 40000))⟩,
    ⟨124, true, ((mkRat (160901) 500000))⟩,
    ⟨129, true, ((mkRat (357991) 1000000))⟩,
    ⟨345, true, ((mkRat (281287) 1000000))⟩,
    ⟨249, true, ((mkRat (124479) 1000000))⟩,
    ⟨346, true, ((mkRat (7221) 40000))⟩,
    ⟨245, true, ((mkRat (74607) 500000))⟩,
    ⟨56, true, ((mkRat (8981) 62500))⟩,
    ⟨69, true, ((mkRat (94469) 1000000))⟩,
    ⟨356, true, ((mkRat (129507) 1000000))⟩,
    ⟨16, true, ((mkRat (206637) 1000000))⟩,
    ⟨258, true, ((mkRat (81763) 500000))⟩,
    ⟨45, true, ((mkRat (10303) 31250))⟩,
    ⟨49, true, ((mkRat (19043) 62500))⟩,
    ⟨135, true, ((mkRat (315507) 1000000))⟩,
    ⟨45, false, ((mkRat (577409) 1000000))⟩,
    ⟨145, false, ((mkRat (22551) 50000))⟩,
    ⟨345, true, ((mkRat (281317) 1000000))⟩,
    ⟨469, true, ((mkRat (117233) 1000000))⟩,
    ⟨359, true, ((mkRat (3419) 25000))⟩,
    ⟨15, true, ((mkRat (11983) 50000))⟩,
    ⟨345, false, ((mkRat (113623) 200000))⟩,
    ⟨246, true, ((mkRat (135811) 1000000))⟩,
    ⟨369, true, ((mkRat (34261) 250000))⟩,
    ⟨36, true, ((mkRat (2967) 8000))⟩,
    ⟨236, true, ((mkRat (20909) 125000))⟩,
    ⟨269, true, ((mkRat (4097) 25000))⟩,
    ⟨259, true, ((mkRat (13699) 125000))⟩,
    ⟨149, true, ((mkRat (6579) 62500))⟩,
    ⟨234, true, ((mkRat (96513) 500000))⟩,
    ⟨134, true, ((mkRat (176521) 1000000))⟩,
    ⟨49, true, ((mkRat (152351) 500000))⟩,
    ⟨123, true, ((mkRat (44159) 125000))⟩,
    ⟨124, true, ((mkRat (321811) 1000000))⟩,
    ⟨129, true, ((mkRat (358033) 1000000))⟩,
    ⟨345, true, ((mkRat (140659) 500000))⟩,
    ⟨249, true, ((mkRat (124501) 1000000))⟩,
    ⟨346, true, ((mkRat (180541) 1000000))⟩,
    ⟨245, true, ((mkRat (29843) 200000))⟩,
    ⟨69, true, ((mkRat (94473) 1000000))⟩,
    ⟨356, true, ((mkRat (64761) 500000))⟩,
    ⟨16, true, ((mkRat (103319) 500000))⟩,
    ⟨49, true, ((mkRat (152353) 500000))⟩,
    ⟨135, true, ((mkRat (157761) 500000))⟩,
    ⟨45, false, ((mkRat (288697) 500000))⟩,
    ⟨145, false, ((mkRat (451017) 1000000))⟩,
    ⟨345, true, ((mkRat (28133) 100000))⟩,
    ⟨469, true, ((mkRat (117237) 1000000))⟩,
    ⟨246, true, ((mkRat (27163) 200000))⟩,
    ⟨346, true, ((mkRat (180547) 1000000))⟩,
    ⟨236, true, ((mkRat (167293) 1000000))⟩,
    ⟨269, true, ((mkRat (81947) 500000))⟩,
    ⟨234, true, ((mkRat (48263) 250000))⟩,
    ⟨134, true, ((mkRat (88263) 500000))⟩,
    ⟨49, true, ((mkRat (30471) 100000))⟩,
    ⟨123, true, ((mkRat (353293) 1000000))⟩,
    ⟨124, true, ((mkRat (64363) 200000))⟩,
    ⟨129, true, ((mkRat (358047) 1000000))⟩,
    ⟨345, true, ((mkRat (281331) 1000000))⟩,
    ⟨249, true, ((mkRat (124511) 1000000))⟩,
    ⟨356, true, ((mkRat (129529) 1000000))⟩,
    ⟨135, true, ((mkRat (315529) 1000000))⟩,
    ⟨145, false, ((mkRat (56377) 125000))⟩,
    ⟨269, true, ((mkRat (1639) 10000))⟩,
    ⟨134, true, ((mkRat (11033) 62500))⟩,
    ⟨129, true, ((mkRat (358053) 1000000))⟩,
    ⟨138, true, ((mkRat (79767) 250000))⟩,
    ⟨69, true, ((mkRat (3779) 40000))⟩]
theorem bittt_node_rpmmpmmppmmmpmmEndRecords_eq : bittt_node_rpmmpmmppmmmpmmEndRecords = bittt_node_rpmmpmmppmmmpmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmmppmmmpmmEndArea0_checked :
    bittt_node_rpmmpmmppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 bittt_node_rpmmpmmppmmmpmmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndArea1_checked :
    bittt_node_rpmmpmmppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 bittt_node_rpmmpmmppmmmpmmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndArea2_checked :
    bittt_node_rpmmpmmppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 bittt_node_rpmmpmmppmmmpmmEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndArea3_checked :
    bittt_node_rpmmpmmppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 bittt_node_rpmmpmmppmmmpmmEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndArea4_checked :
    bittt_node_rpmmpmmppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 bittt_node_rpmmpmmppmmmpmmEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndArea5_checked :
    bittt_node_rpmmpmmppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 bittt_node_rpmmpmmppmmmpmmEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndArea6_checked :
    bittt_node_rpmmpmmppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 bittt_node_rpmmpmmppmmmpmmEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndArea7_checked :
    bittt_node_rpmmpmmppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 bittt_node_rpmmpmmppmmmpmmEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndArea8_checked :
    bittt_node_rpmmpmmppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 bittt_node_rpmmpmmppmmmpmmEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndArea9_checked :
    bittt_node_rpmmpmmppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 bittt_node_rpmmpmmppmmmpmmEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndArea10_checked :
    bittt_node_rpmmpmmppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 bittt_node_rpmmpmmppmmmpmmEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndArea11_checked :
    bittt_node_rpmmpmmppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 bittt_node_rpmmpmmppmmmpmmEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndArea12_checked :
    bittt_node_rpmmpmmppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 bittt_node_rpmmpmmppmmmpmmEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndArea13_checked :
    bittt_node_rpmmpmmppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 bittt_node_rpmmpmmppmmmpmmEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndArea14_checked :
    bittt_node_rpmmpmmppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 bittt_node_rpmmpmmppmmmpmmEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndArea15_checked :
    bittt_node_rpmmpmmppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 bittt_node_rpmmpmmppmmmpmmEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndArea16_checked :
    bittt_node_rpmmpmmppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 bittt_node_rpmmpmmppmmmpmmEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndArea17_checked :
    bittt_node_rpmmpmmppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 bittt_node_rpmmpmmppmmmpmmEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndArea18_checked :
    bittt_node_rpmmpmmppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 bittt_node_rpmmpmmppmmmpmmEndRecords (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndArea19_checked :
    bittt_node_rpmmpmmppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 bittt_node_rpmmpmmppmmmpmmEndRecords (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndArea20_checked :
    bittt_node_rpmmpmmppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 bittt_node_rpmmpmmppmmmpmmEndRecords (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndArea21_checked :
    bittt_node_rpmmpmmppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 bittt_node_rpmmpmmppmmmpmmEndRecords (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndArea22_checked :
    bittt_node_rpmmpmmppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 bittt_node_rpmmpmmppmmmpmmEndRecords (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndArea23_checked :
    bittt_node_rpmmpmmppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 bittt_node_rpmmpmmppmmmpmmEndRecords (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndArea24_checked :
    bittt_node_rpmmpmmppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 bittt_node_rpmmpmmppmmmpmmEndRecords (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndArea25_checked :
    bittt_node_rpmmpmmppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 bittt_node_rpmmpmmppmmmpmmEndRecords (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndArea26_checked :
    bittt_node_rpmmpmmppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 bittt_node_rpmmpmmppmmmpmmEndRecords (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndArea27_checked :
    bittt_node_rpmmpmmppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 bittt_node_rpmmpmmppmmmpmmEndRecords (324,6) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmmEndArea_checked :
    bittt_node_rpmmpmmppmmmpmmEnd.area.check .bittt bittt_node_rpmmpmmppmmmpmmEndInput bittt_node_rpmmpmmppmmmpmmEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmmppmmmpmmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 6)] bittt_node_rpmmpmmppmmmpmmEndRecords_eq (by decide +kernel) bittt_node_rpmmpmmppmmmpmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmpmmEndArea0_checked, bittt_node_rpmmpmmppmmmpmmEndArea1_checked, bittt_node_rpmmpmmppmmmpmmEndArea2_checked, bittt_node_rpmmpmmppmmmpmmEndArea3_checked, bittt_node_rpmmpmmppmmmpmmEndArea4_checked, bittt_node_rpmmpmmppmmmpmmEndArea5_checked, bittt_node_rpmmpmmppmmmpmmEndArea6_checked, bittt_node_rpmmpmmppmmmpmmEndArea7_checked, bittt_node_rpmmpmmppmmmpmmEndArea8_checked, bittt_node_rpmmpmmppmmmpmmEndArea9_checked, bittt_node_rpmmpmmppmmmpmmEndArea10_checked, bittt_node_rpmmpmmppmmmpmmEndArea11_checked, bittt_node_rpmmpmmppmmmpmmEndArea12_checked, bittt_node_rpmmpmmppmmmpmmEndArea13_checked, bittt_node_rpmmpmmppmmmpmmEndArea14_checked, bittt_node_rpmmpmmppmmmpmmEndArea15_checked, bittt_node_rpmmpmmppmmmpmmEndArea16_checked, bittt_node_rpmmpmmppmmmpmmEndArea17_checked, bittt_node_rpmmpmmppmmmpmmEndArea18_checked, bittt_node_rpmmpmmppmmmpmmEndArea19_checked, bittt_node_rpmmpmmppmmmpmmEndArea20_checked, bittt_node_rpmmpmmppmmmpmmEndArea21_checked, bittt_node_rpmmpmmppmmmpmmEndArea22_checked, bittt_node_rpmmpmmppmmmpmmEndArea23_checked, bittt_node_rpmmpmmppmmmpmmEndArea24_checked, bittt_node_rpmmpmmppmmmpmmEndArea25_checked, bittt_node_rpmmpmmppmmmpmmEndArea26_checked, bittt_node_rpmmpmmppmmmpmmEndArea27_checked]

theorem bittt_node_rpmmpmmppmmmpmmEnd_checked : bittt_node_rpmmpmmppmmmpmmEnd.check .bittt bittt_node_rpmmpmmppmmmpmmEndInput (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) = true := by
  apply WeightedLeaf.check_of_parts bittt_node_rpmmpmmppmmmpmmEndSigns_checked bittt_node_rpmmpmmppmmmpmmEndArea_checked
  rw [← bittt_node_rpmmpmmppmmmpmmEndRecords_eq]
  decide +kernel

def bittt_node_rpmmpmmppmmmpmm : Branch :=
  .refine bittt_node_rpmmpmmppmmmpmmStage0 (.refine bittt_node_rpmmpmmppmmmpmmStage1 (.weighted bittt_node_rpmmpmmppmmmpmmEnd))

theorem bittt_node_rpmmpmmppmmmpmm_checked : bittt_node_rpmmpmmppmmmpmm.check .bittt [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (96423) 250000)), ((mkRat (31947) 250000), (mkRat (123587) 200000)), ((mkRat (187033) 500000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (36503) 100000), (mkRat (441077) 500000)), ((mkRat (346531) 1000000), (mkRat (881877) 1000000))] (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) = true := by
  change bittt_node_rpmmpmmppmmmpmmStage0.check .bittt bittt_node_rpmmpmmppmmmpmmStage0Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) && (bittt_node_rpmmpmmppmmmpmmStage1.check .bittt bittt_node_rpmmpmmppmmmpmmStage1Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) && (bittt_node_rpmmpmmppmmmpmmEnd.check .bittt bittt_node_rpmmpmmppmmmpmmEndInput (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))))) = true
  rw [bittt_node_rpmmpmmppmmmpmmStage0_checked, bittt_node_rpmmpmmppmmmpmmStage1_checked, bittt_node_rpmmpmmppmmmpmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
