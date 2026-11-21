module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmmpmmppmmmm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmmpmmppmmmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-12042409837) 113375000000)),
    .box (0, 3, 9) true ((mkRat (731747399) 56687500000)),
    .box (0, 4, 9) false ((mkRat (-2300158127) 226750000000)),
    .support ⟨(0, 1, 5), [], 7, ((1, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 5), [], 7, ((4, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), false)⟩ 3 7 true,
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
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 1, ((1, 8, 9), false)⟩ 4 1 true,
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
    .plucker ⟨6, 0, 7, 8, 9⟩ ((6, 8, 9), false)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (120409) 250000))),
    (.floor (0, 1, 3) false, ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (209360021) 500000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (38532959) 50000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (66356153) 113375000))),
    (.cap (1, 3, 4) true .box, ((mkRat (124226149) 226750000))),
    (.cap (1, 3, 7) true .box, ((mkRat (19729) 25000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000)))], #[⟨.relation (.fan (0, 3, 7) 9), [43, 33, 17], ⟨areaIndex (0, 3, 9), false, ((mkRat (12801) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [26, 7, 30, 4, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (135283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [32, 11, 34, 9, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (9399) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 5⟩), [52, 12, 27, 7, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (115683) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [27, 13, 35, 5, 45], ⟨areaIndex (2, 4, 6), true, ((mkRat (94971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [54, 13, 35, 7, 45], ⟨areaIndex (3, 4, 6), true, ((mkRat (115093) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [32, 3, 25, 9, 49], ⟨areaIndex (0, 7, 8), true, ((mkRat (13113) 100000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [18, 8, 21, 4, 19, 7, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (129833) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [12, 20, 35, 0, 13, 19, 47], ⟨areaIndex (0, 5, 6), true, ((mkRat (135641) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 3 7 9), [53, 14, 17, 29, 11, 37, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (94567) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 35, 52, 59, 7, 28, 41], ⟨areaIndex (3, 5, 6), true, ((mkRat (52469) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 38, 29, 17, 14, 53, 44], ⟨areaIndex (4, 7, 9), true, ((mkRat (16893) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [55, 41, 13], ⟨areaIndex (0, 2, 6), false, ((mkRat (812029) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [61, 8, 59], ⟨areaIndex (0, 3, 6), true, ((mkRat (333579) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [53, 43, 17], ⟨areaIndex (0, 3, 9), false, ((mkRat (31953) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [35, 13, 59], ⟨areaIndex (0, 4, 5), true, ((mkRat (321641) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 53, 62], ⟨areaIndex (3, 4, 7), true, ((mkRat (161067) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 34, 60], ⟨areaIndex (3, 4, 8), true, ((mkRat (280567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [41, 58, 66, 6, 11, 26, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (29287) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [63, 28, 59, 6, 7, 52, 56], ⟨areaIndex (3, 4, 5), true, ((mkRat (40253) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [42, 70, 66, 8, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (47639) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [42, 70, 66, 8, 42], ⟨areaIndex (0, 4, 5), false, ((mkRat (348543) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [42, 70, 66, 8, 57, 32, 37], ⟨areaIndex (5, 7, 8), true, ((mkRat (100741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [42, 56, 13, 64, 57, 32, 37], ⟨areaIndex (6, 7, 8), true, ((mkRat (48713) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [43, 53, 17, 11, 14, 68, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (1691) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [43, 53, 17, 11, 16, 31, 74], ⟨areaIndex (6, 8, 9), true, ((mkRat (23087) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [72, 35, 59, 13, 5, 58], ⟨areaIndex (2, 4, 6), true, ((mkRat (109909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [72, 35, 59, 13, 7, 70], ⟨areaIndex (3, 4, 6), true, ((mkRat (69329) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [72, 35, 59, 13, 11, 30, 69], ⟨areaIndex (3, 6, 9), true, ((mkRat (30259) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 7, 8, false⟩, [72, 35, 59, 13, 57, 37, 73], ⟨areaIndex (6, 7, 8), true, ((mkRat (99119) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [41, 77, 13], ⟨areaIndex (0, 2, 6), false, ((mkRat (797091) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [69, 8, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (75787) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [77, 20, 22], ⟨areaIndex (1, 2, 4), true, ((mkRat (295909) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 34, 75], ⟨areaIndex (3, 4, 8), true, ((mkRat (1004) 3125))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 79, 76], ⟨areaIndex (3, 6, 8), true, ((mkRat (329471) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [7, 57, 9, 14, 44], ⟨areaIndex (0, 4, 7), true, ((mkRat (157633) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [26, 7, 30, 4, 65], ⟨areaIndex (2, 3, 4), true, ((mkRat (135493) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [32, 82, 34, 9, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (96323) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 86, 37, 9, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (65567) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [83, 8, 21, 4, 19, 7, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (26281) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [66, 20, 35, 0, 13, 19, 47], ⟨areaIndex (0, 5, 6), true, ((mkRat (8901) 62500))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 38, 84, 17, 14, 88, 44], ⟨areaIndex (4, 7, 9), true, ((mkRat (2186) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [67, 7, 43], ⟨areaIndex (0, 4, 7), true, ((mkRat (167071) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [88, 43, 17], ⟨areaIndex (0, 3, 9), false, ((mkRat (636727) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [35, 13, 91], ⟨areaIndex (0, 4, 5), true, ((mkRat (10263) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 88, 92], ⟨areaIndex (3, 4, 7), true, ((mkRat (329227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [81, 28, 91, 71, 7, 87, 78], ⟨areaIndex (3, 4, 5), true, ((mkRat (108921) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [81, 28, 91, 71, 82, 26, 79], ⟨areaIndex (3, 5, 9), true, ((mkRat (12087) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [42, 97, 95, 8, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (47957) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [42, 97, 95, 8, 42], ⟨areaIndex (0, 4, 5), false, ((mkRat (680509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [42, 97, 95, 8, 89, 32, 37], ⟨areaIndex (5, 7, 8), true, ((mkRat (101379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [43, 88, 17, 82, 14, 84, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (140389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [43, 88, 17, 82, 16, 85, 80], ⟨areaIndex (6, 8, 9), true, ((mkRat (30467) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [100, 35, 91, 13, 5, 90], ⟨areaIndex (2, 4, 6), true, ((mkRat (112801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [100, 35, 91, 13, 7, 97], ⟨areaIndex (3, 4, 6), true, ((mkRat (144301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [100, 35, 91, 13, 82, 30, 98], ⟨areaIndex (3, 6, 9), true, ((mkRat (15691) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 7, 8, false⟩, [100, 35, 91, 13, 89, 37, 101], ⟨areaIndex (6, 7, 8), true, ((mkRat (24839) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [41, 104, 13], ⟨areaIndex (0, 2, 6), false, ((mkRat (794199) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [98, 8, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (30687) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [104, 20, 22], ⟨areaIndex (1, 2, 4), true, ((mkRat (298801) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 34, 102], ⟨areaIndex (3, 4, 8), true, ((mkRat (326389) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 106, 103], ⟨areaIndex (3, 6, 8), true, ((mkRat (85099) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [26, 7, 30, 4, 94], ⟨areaIndex (2, 3, 4), true, ((mkRat (135989) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [32, 109, 34, 9, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (48341) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 93, 37, 9, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (66793) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [110, 8, 21, 4, 19, 7, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (65837) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [95, 20, 35, 0, 13, 19, 47], ⟨areaIndex (0, 5, 6), true, ((mkRat (143493) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 38, 111, 17, 14, 114, 44], ⟨areaIndex (4, 7, 9), true, ((mkRat (70251) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [96, 7, 43], ⟨areaIndex (0, 4, 7), true, ((mkRat (68247) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [114, 43, 17], ⟨areaIndex (0, 3, 9), false, ((mkRat (39773) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [35, 13, 117], ⟨areaIndex (0, 4, 5), true, ((mkRat (329493) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 114, 118], ⟨areaIndex (3, 4, 7), true, ((mkRat (41273) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [108, 28, 117, 99, 7, 113, 105], ⟨areaIndex (3, 4, 5), true, ((mkRat (54801) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [108, 28, 117, 99, 109, 26, 106], ⟨areaIndex (3, 5, 9), true, ((mkRat (30493) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [42, 123, 121, 8, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (19203) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [42, 123, 121, 8, 42], ⟨areaIndex (0, 4, 5), false, ((mkRat (679147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [42, 123, 121, 8, 115, 32, 37], ⟨areaIndex (5, 7, 8), true, ((mkRat (50987) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [43, 114, 17, 109, 14, 111, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (28209) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [43, 114, 17, 109, 16, 112, 107], ⟨areaIndex (6, 8, 9), true, ((mkRat (61607) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [126, 35, 117, 13, 5, 116], ⟨areaIndex (2, 4, 6), true, ((mkRat (14133) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [126, 35, 117, 13, 7, 123], ⟨areaIndex (3, 4, 6), true, ((mkRat (144777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [126, 35, 117, 13, 109, 30, 124], ⟨areaIndex (3, 6, 9), true, ((mkRat (126253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 7, 8, false⟩, [126, 35, 117, 13, 115, 37, 127], ⟨areaIndex (6, 7, 8), true, ((mkRat (49893) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [41, 130, 13], ⟨areaIndex (0, 2, 6), false, ((mkRat (49621) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [124, 8, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (76993) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [130, 20, 22], ⟨areaIndex (1, 2, 4), true, ((mkRat (37383) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 34, 128], ⟨areaIndex (3, 4, 8), true, ((mkRat (65409) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 132, 129], ⟨areaIndex (3, 6, 8), true, ((mkRat (342467) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [26, 7, 30, 4, 120], ⟨areaIndex (2, 3, 4), true, ((mkRat (68033) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [32, 135, 34, 9, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (96789) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 119, 37, 9, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (33627) 250000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [136, 8, 21, 4, 19, 7, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (131699) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [121, 20, 35, 0, 13, 19, 47], ⟨areaIndex (0, 5, 6), true, ((mkRat (8979) 62500))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 38, 137, 17, 14, 140, 44], ⟨areaIndex (4, 7, 9), true, ((mkRat (35149) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [122, 7, 43], ⟨areaIndex (0, 4, 7), true, ((mkRat (21387) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [140, 43, 17], ⟨areaIndex (0, 3, 9), false, ((mkRat (636261) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [35, 13, 143], ⟨areaIndex (0, 4, 5), true, ((mkRat (5151) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 140, 144], ⟨areaIndex (3, 4, 7), true, ((mkRat (66077) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [134, 28, 143, 125, 7, 139, 131], ⟨areaIndex (3, 4, 5), true, ((mkRat (219349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [134, 28, 143, 125, 135, 26, 132], ⟨areaIndex (3, 5, 9), true, ((mkRat (61101) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [42, 149, 147, 8, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (96031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [42, 149, 147, 8, 42], ⟨areaIndex (0, 4, 5), false, ((mkRat (339501) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [42, 149, 147, 8, 141, 32, 37], ⟨areaIndex (5, 7, 8), true, ((mkRat (12773) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [43, 140, 17, 135, 14, 137, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (141143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [43, 140, 17, 135, 16, 138, 133], ⟨areaIndex (6, 8, 9), true, ((mkRat (3863) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [152, 35, 143, 13, 5, 142], ⟨areaIndex (2, 4, 6), true, ((mkRat (28273) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [152, 35, 143, 13, 7, 149], ⟨areaIndex (3, 4, 6), true, ((mkRat (36207) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [152, 35, 143, 13, 135, 30, 150], ⟨areaIndex (3, 6, 9), true, ((mkRat (126443) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 7, 8, false⟩, [152, 35, 143, 13, 141, 37, 153], ⟨areaIndex (6, 7, 8), true, ((mkRat (99943) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [41, 156, 13], ⟨areaIndex (0, 2, 6), false, ((mkRat (198477) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [150, 8, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (154101) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [156, 20, 22], ⟨areaIndex (1, 2, 4), true, ((mkRat (74773) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 34, 154], ⟨areaIndex (3, 4, 8), true, ((mkRat (327143) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 158, 155], ⟨areaIndex (3, 6, 8), true, ((mkRat (343059) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [26, 7, 30, 4, 146], ⟨areaIndex (2, 3, 4), true, ((mkRat (136089) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [32, 161, 34, 9, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (96811) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 145, 37, 9, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (16829) 125000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [162, 8, 21, 4, 19, 7, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (131701) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [147, 20, 35, 0, 13, 19, 47], ⟨areaIndex (0, 5, 6), true, ((mkRat (143691) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 38, 163, 17, 14, 166, 44], ⟨areaIndex (4, 7, 9), true, ((mkRat (35153) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [148, 7, 43], ⟨areaIndex (0, 4, 7), true, ((mkRat (342393) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [166, 43, 17], ⟨areaIndex (0, 3, 9), false, ((mkRat (636239) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [35, 13, 169], ⟨areaIndex (0, 4, 5), true, ((mkRat (329691) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 166, 170], ⟨areaIndex (3, 4, 7), true, ((mkRat (330423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [160, 28, 169, 151, 7, 165, 157], ⟨areaIndex (3, 4, 5), true, ((mkRat (13711) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [160, 28, 169, 151, 161, 26, 158], ⟨areaIndex (3, 5, 9), true, ((mkRat (61127) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [42, 175, 173, 8, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (96033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [42, 175, 173, 8, 42], ⟨areaIndex (0, 4, 5), false, ((mkRat (27159) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [42, 175, 173, 8, 40, 48], ⟨areaIndex (1, 4, 5), false, ((mkRat (232139) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [42, 175, 173, 8, 167, 32, 37], ⟨areaIndex (5, 7, 8), true, ((mkRat (25553) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [43, 166, 17, 161, 14, 163, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (141159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [43, 166, 17, 161, 16, 164, 159], ⟨areaIndex (6, 8, 9), true, ((mkRat (123743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [178, 35, 169, 13, 5, 168], ⟨areaIndex (2, 4, 6), true, ((mkRat (113097) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [178, 35, 169, 13, 7, 175], ⟨areaIndex (3, 4, 6), true, ((mkRat (144837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [178, 35, 169, 13, 161, 30, 176], ⟨areaIndex (3, 6, 9), true, ((mkRat (126483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 7, 8, false⟩, [178, 35, 169, 13, 167, 37, 180], ⟨areaIndex (6, 7, 8), true, ((mkRat (24991) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [46, 36, 16, 13, 17, 170, 38], ⟨areaIndex (6, 7, 9), true, ((mkRat (2459) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [179, 35, 24, 22, 1, 7, 8], ⟨areaIndex (0, 3, 6), true, ((mkRat (36263) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [41, 183, 13], ⟨areaIndex (0, 2, 6), false, ((mkRat (793903) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [176, 8, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (154127) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [183, 20, 22], ⟨areaIndex (1, 2, 4), true, ((mkRat (299097) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 34, 181], ⟨areaIndex (3, 4, 8), true, ((mkRat (327159) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 185, 182], ⟨areaIndex (3, 6, 8), true, ((mkRat (171613) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [26, 7, 30, 4, 172], ⟨areaIndex (2, 3, 4), true, ((mkRat (68047) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [32, 190, 34, 9, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (6051) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 171, 37, 9, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (67329) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [191, 8, 21, 4, 19, 7, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (65851) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [173, 20, 35, 0, 13, 19, 47], ⟨areaIndex (0, 5, 6), true, ((mkRat (28739) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 38, 192, 17, 14, 195, 44], ⟨areaIndex (4, 7, 9), true, ((mkRat (28123) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [174, 7, 43], ⟨areaIndex (0, 4, 7), true, ((mkRat (342431) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [195, 43, 17], ⟨areaIndex (0, 3, 9), false, ((mkRat (318117) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [35, 13, 198], ⟨areaIndex (0, 4, 5), true, ((mkRat (65939) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 195, 199], ⟨areaIndex (3, 4, 7), true, ((mkRat (330431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [189, 28, 198, 177, 7, 194, 184], ⟨areaIndex (3, 4, 5), true, ((mkRat (219381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [189, 28, 198, 177, 190, 26, 185], ⟨areaIndex (3, 5, 9), true, ((mkRat (24453) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [42, 204, 202, 8, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (48017) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [42, 204, 202, 8, 42], ⟨areaIndex (0, 4, 5), false, ((mkRat (67897) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [42, 204, 202, 8, 196, 32, 37], ⟨areaIndex (5, 7, 8), true, ((mkRat (51109) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [43, 195, 17, 190, 14, 192, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (70581) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [43, 195, 17, 190, 16, 193, 186], ⟨areaIndex (6, 8, 9), true, ((mkRat (12377) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [207, 35, 198, 13, 5, 197], ⟨areaIndex (2, 4, 6), true, ((mkRat (56549) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [207, 35, 198, 13, 7, 204], ⟨areaIndex (3, 4, 6), true, ((mkRat (144839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [207, 35, 198, 13, 190, 30, 205], ⟨areaIndex (3, 6, 9), true, ((mkRat (31623) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 7, 8, false⟩, [207, 35, 198, 13, 196, 37, 208], ⟨areaIndex (6, 7, 8), true, ((mkRat (1562) 15625))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [41, 211, 13], ⟨areaIndex (0, 2, 6), false, ((mkRat (396951) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [205, 8, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (61653) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 34, 209], ⟨areaIndex (3, 4, 8), true, ((mkRat (163581) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 213, 210], ⟨areaIndex (3, 6, 8), true, ((mkRat (171631) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [26, 7, 30, 4, 201], ⟨areaIndex (2, 3, 4), true, ((mkRat (27219) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [32, 216, 34, 9, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (96817) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 200, 37, 9, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (134663) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [202, 20, 35, 0, 13, 19, 47], ⟨areaIndex (0, 5, 6), true, ((mkRat (8981) 62500))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 38, 217, 17, 14, 220, 44], ⟨areaIndex (4, 7, 9), true, ((mkRat (17577) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [203, 7, 43], ⟨areaIndex (0, 4, 7), true, ((mkRat (342439) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [35, 13, 222], ⟨areaIndex (0, 4, 5), true, ((mkRat (10303) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [215, 28, 222, 206, 7, 219, 212], ⟨areaIndex (3, 4, 5), true, ((mkRat (109691) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [215, 28, 222, 206, 216, 26, 213], ⟨areaIndex (3, 5, 9), true, ((mkRat (30567) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [42, 226, 225, 8, 42], ⟨areaIndex (0, 4, 5), false, ((mkRat (678969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [42, 226, 225, 8, 221, 32, 37], ⟨areaIndex (5, 7, 8), true, ((mkRat (102219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [43, 220, 17, 216, 14, 217, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (141163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [43, 220, 17, 216, 16, 218, 214], ⟨areaIndex (6, 8, 9), true, ((mkRat (4951) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [228, 35, 222, 13, 216, 30, 227], ⟨areaIndex (3, 6, 9), true, ((mkRat (63247) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 7, 8, false⟩, [228, 35, 222, 13, 221, 37, 229], ⟨areaIndex (6, 7, 8), true, ((mkRat (99969) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [227, 8, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (77067) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 34, 230], ⟨areaIndex (3, 4, 8), true, ((mkRat (327163) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 232, 231], ⟨areaIndex (3, 6, 8), true, ((mkRat (343269) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 224, 5, 9, 42], ⟨areaIndex (0, 2, 7), true, ((mkRat (258981) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [32, 234, 34, 9, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (48409) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [238, 232, 187], ⟨areaIndex (3, 6, 7), true, ((mkRat (40209) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [43, 238, 17, 234, 16, 236, 233], ⟨areaIndex (6, 8, 9), true, ((mkRat (123777) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 232, 240], ⟨areaIndex (3, 6, 8), true, ((mkRat (343271) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 237 (0, 2, 7) true, [((mkRat (-258981) 500000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 9 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 10 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 235 (3, 4, 8) false, [((mkRat (-1327163) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 37 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 23 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 19 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 239 (3, 6, 7) false, [((mkRat (-40209) 125000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 238 (3, 7, 9) true, [((mkRat (-48409) 500000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 230 (4, 8, 9) false, [((mkRat (-141163) 1000000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 30 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 223 (4, 7, 9) false, [((mkRat (-17577) 125000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 34 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 188 (0, 3, 6) true, [((mkRat (-36263) 100000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 234 (0, 3, 9) true, [((mkRat (-77067) 250000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 241 (3, 6, 8) false, [((mkRat (-343271) 1000000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (1, 5, 9, 4) [6] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 13]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 32 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 25 (1, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [0, 8]), (1, [0, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 8 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 225 (0, 4, 5) false, [((mkRat (-10303) 31250), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 13 (0, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩],
    [⟨0, 9, true, ((mkRat (258981) 500000))⟩,
    ⟨1, 2, false, ((mkRat (311863) 1000000))⟩,
    ⟨1, 9, true, ((mkRat (75011) 100000))⟩,
    ⟨2, 11, true, ((mkRat (91407) 125000))⟩,
    ⟨3, 10, true, ((mkRat (113427) 250000))⟩,
    ⟨4, 10, true, ((mkRat (465163) 1000000))⟩,
    ⟨4, 11, true, ((mkRat (39791) 50000))⟩,
    ⟨5, 0, false, ((mkRat (488709) 500000))⟩,
    ⟨6, 4, false, ((mkRat (77723) 100000))⟩,
    ⟨6, 5, false, ((mkRat (550833) 1000000))⟩,
    ⟨7, 6, false, ((mkRat (592387) 1000000))⟩,
    ⟨8, 12, false, ((mkRat (219329) 250000))⟩,
    ⟨9, 13, false, ((mkRat (410561) 500000))⟩,
    ⟨10, 12, true, ((mkRat (374413) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (202101) 250000))⟩,
    ⟨12, 12, false, ((mkRat (865101) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (374511) 1000000))⟩,
    ⟨14, 13, true, ((mkRat (21443) 62500))⟩,
    ⟨15, 6, false, ((mkRat (116991) 200000))⟩,
    ⟨16, 1, false, ((mkRat (488709) 500000))⟩,
    ⟨17, 12, true, ((mkRat (84711) 200000))⟩,
    ⟨18, 2, true, ((mkRat (23787) 250000))⟩,
    ⟨1, 9, true, ((mkRat (375703) 500000))⟩,
    ⟨19, 3, true, ((mkRat (23787) 250000))⟩,
    ⟨20, 10, false, ((mkRat (110229) 125000))⟩,
    ⟨4, 9, false, ((mkRat (881783) 1000000))⟩,
    ⟨4, 10, true, ((mkRat (469251) 1000000))⟩,
    ⟨4, 11, true, ((mkRat (399089) 500000))⟩,
    ⟨21, 11, true, ((mkRat (32049) 40000))⟩,
    ⟨5, 0, false, ((mkRat (486433) 500000))⟩,
    ⟨6, 4, false, ((mkRat (756501) 1000000))⟩,
    ⟨6, 5, false, ((mkRat (269007) 500000))⟩,
    ⟨11, 13, false, ((mkRat (801693) 1000000))⟩,
    ⟨12, 12, false, ((mkRat (432421) 500000))⟩,
    ⟨22, 5, true, ((mkRat (125473) 1000000))⟩,
    ⟨23, 4, true, ((mkRat (170817) 500000))⟩,
    ⟨24, 6, true, ((mkRat (128633) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (374869) 1000000))⟩,
    ⟨14, 13, true, ((mkRat (43571) 125000))⟩,
    ⟨15, 6, false, ((mkRat (73013) 125000))⟩,
    ⟨16, 1, false, ((mkRat (486433) 500000))⟩,
    ⟨25, 3, false, ((mkRat (401003) 1000000))⟩,
    ⟨17, 12, true, ((mkRat (215989) 500000))⟩,
    ⟨26, 8, true, ((mkRat (1517) 2500))⟩,
    ⟨18, 2, true, ((mkRat (95593) 1000000))⟩,
    ⟨1, 2, false, ((mkRat (61893) 200000))⟩,
    ⟨1, 9, true, ((mkRat (150401) 200000))⟩,
    ⟨19, 3, true, ((mkRat (95593) 1000000))⟩,
    ⟨20, 10, false, ((mkRat (220427) 250000))⟩,
    ⟨4, 9, false, ((mkRat (881697) 1000000))⟩,
    ⟨4, 10, true, ((mkRat (2353) 5000))⟩,
    ⟨21, 11, true, ((mkRat (805207) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (969031) 1000000))⟩,
    ⟨6, 4, false, ((mkRat (30037) 40000))⟩,
    ⟨6, 5, false, ((mkRat (10663) 20000))⟩,
    ⟨11, 13, false, ((mkRat (20013) 25000))⟩,
    ⟨12, 12, false, ((mkRat (864083) 1000000))⟩,
    ⟨22, 5, true, ((mkRat (125657) 1000000))⟩,
    ⟨23, 4, true, ((mkRat (341707) 1000000))⟩,
    ⟨24, 6, true, ((mkRat (64417) 500000))⟩,
    ⟨13, 7, true, ((mkRat (74989) 200000))⟩,
    ⟨14, 13, true, ((mkRat (174781) 500000))⟩,
    ⟨15, 6, false, ((mkRat (583909) 1000000))⟩,
    ⟨16, 1, false, ((mkRat (969031) 1000000))⟩,
    ⟨25, 3, false, ((mkRat (100177) 250000))⟩,
    ⟨17, 12, true, ((mkRat (43369) 100000))⟩,
    ⟨26, 8, true, ((mkRat (151881) 250000))⟩],
    [((mkRat (347) 500), (mkRat (969031) 1000000)), ((mkRat (347) 500), (mkRat (969031) 1000000)), ((mkRat (95593) 1000000), (mkRat (61893) 200000)), ((mkRat (95593) 1000000), (mkRat (100177) 250000)), ((mkRat (341707) 1000000), (mkRat (30037) 40000)), ((mkRat (125657) 1000000), (mkRat (10663) 20000)), ((mkRat (64417) 500000), (mkRat (583909) 1000000)), ((mkRat (74989) 200000), (mkRat (907) 1000)), ((mkRat (151881) 250000), 1), ((mkRat (150401) 200000), (mkRat (881697) 1000000)), ((mkRat (2353) 5000), (mkRat (220427) 250000)), ((mkRat (805207) 1000000), 1), ((mkRat (43369) 100000), (mkRat (864083) 1000000)), ((mkRat (174781) 500000), (mkRat (20013) 25000))]⟩⟩

def bittt_node_rpmmpmmppmmmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-38849120263) 200000000000)),
    .box (0, 3, 9) true ((mkRat (-16431710881) 200000000000)),
    .box (0, 4, 9) false ((mkRat (-705720199) 6250000000)),
    .box (1, 5, 7) true ((mkRat (-50918959797) 500000000000)),
    .box (1, 5, 8) true ((mkRat (-410530307) 5000000000)),
    .box (1, 7, 9) false ((mkRat (42577000197) 500000000000)),
    .box (1, 8, 9) false ((mkRat (7782032099) 125000000000)),
    .box (2, 6, 7) false ((mkRat (3827317939) 100000000000)),
    .box (3, 5, 8) false ((mkRat (8783291) 160000000)),
    .box (4, 5, 7) true ((mkRat (-1939996937) 200000000000)),
    .box (4, 6, 7) true ((mkRat (3674517171) 50000000000)),
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 2, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 4, 8), [], 6, ((1, 6, 8), true)⟩ false ((mkRat (259172037249) 1000000000000)),
    .capacity ⟨(1, 7, 8), [], 6, ((1, 6, 7), true)⟩ true ((mkRat (278702847) 1000000000)),
    .plucker ⟨2, 0, 4, 6, 9⟩ ((2, 6, 9), false),
    .plucker ⟨5, 0, 4, 6, 8⟩ ((5, 6, 8), false),
    .plucker ⟨5, 0, 4, 6, 9⟩ ((5, 6, 9), false),
    .plucker ⟨6, 0, 7, 8, 9⟩ ((6, 8, 9), false)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (120409) 250000))),
    (.floor (0, 1, 3) false, ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (52702707) 125000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43799744939) 50000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (189202333719) 500000000000))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (939021078961) 1000000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (969031) 1000000))),
    (.cap (0, 1, 4) false .box, ((mkRat (97074618487) 250000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (969031) 1000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (59976235683) 200000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (969031) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (990861978351) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (205905489567) 250000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (4775069671) 5000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (738913070399) 1000000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (287307419) 500000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (454214419) 500000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (136446618039) 250000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (98263) 125000))),
    (.cap (1, 4, 5) false .box, ((mkRat (114380659211) 250000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (88869745041) 125000000000)))], #[⟨.relation (.fan (0, 3, 7) 9), [46, 33, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (318811) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 4, 6⟩), [19, 2, 22, 0, 49], ⟨areaIndex (0, 1, 6), true, ((mkRat (93003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 5⟩), [17, 6, 18, 5, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (19273) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [27, 7, 30, 4, 55], ⟨areaIndex (2, 3, 4), true, ((mkRat (35333) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [29, 9, 32, 7, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (288051) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [32, 10, 34, 9, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (94751) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 5⟩), [58, 11, 57, 7, 44], ⟨areaIndex (3, 4, 5), true, ((mkRat (31951) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [57, 12, 35, 5, 48], ⟨areaIndex (2, 4, 6), true, ((mkRat (3979) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [61, 12, 35, 7, 48], ⟨areaIndex (3, 4, 6), true, ((mkRat (63169) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [32, 3, 26, 9, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (131983) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [17, 8, 21, 4, 18, 7, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (137623) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [11, 19, 35, 0, 12, 18, 49], ⟨areaIndex (0, 5, 6), true, ((mkRat (69079) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 7 8), [37, 0, 64, 19, 15, 20, 50], ⟨areaIndex (0, 6, 7), true, ((mkRat (101557) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 3 7 9), [60, 13, 16, 29, 10, 36, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (95103) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 35, 58, 66, 7, 28, 44], ⟨areaIndex (3, 5, 6), true, ((mkRat (56573) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 38, 29, 16, 13, 60, 47], ⟨areaIndex (4, 7, 9), true, ((mkRat (28031) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [62, 44, 12], ⟨areaIndex (0, 2, 6), false, ((mkRat (194139) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [59, 7, 46], ⟨areaIndex (0, 4, 7), true, ((mkRat (340423) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [69, 8, 66], ⟨areaIndex (0, 3, 6), true, ((mkRat (21519) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [60, 46, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (635871) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [35, 12, 66], ⟨areaIndex (0, 4, 5), true, ((mkRat (162079) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 60, 70], ⟨areaIndex (3, 4, 7), true, ((mkRat (163953) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 34, 68], ⟨areaIndex (3, 4, 8), true, ((mkRat (281103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [42, 25, 67, 56, 13, 23, 36], ⟨areaIndex (4, 6, 8), true, ((mkRat (2217) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [44, 65, 75, 6, 10, 27, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (23883) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [71, 28, 66, 6, 7, 58, 63], ⟨areaIndex (3, 4, 5), true, ((mkRat (6837) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [45, 80, 75, 8, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (95561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [45, 80, 75, 8, 45], ⟨areaIndex (0, 4, 5), false, ((mkRat (339539) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [45, 80, 75, 8, 64, 32, 36], ⟨areaIndex (5, 7, 8), true, ((mkRat (101607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [45, 63, 12, 73, 64, 32, 36], ⟨areaIndex (6, 7, 8), true, ((mkRat (9797) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [46, 60, 16, 10, 13, 77, 36], ⟨areaIndex (4, 8, 9), true, ((mkRat (135637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [46, 60, 16, 10, 15, 31, 84], ⟨areaIndex (6, 8, 9), true, ((mkRat (23137) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [82, 35, 66, 12, 5, 65], ⟨areaIndex (2, 4, 6), true, ((mkRat (113891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [82, 35, 66, 12, 7, 80], ⟨areaIndex (3, 4, 6), true, ((mkRat (14993) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [82, 35, 66, 12, 10, 30, 79], ⟨areaIndex (3, 6, 9), true, ((mkRat (12209) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 7, 8, false⟩, [82, 35, 66, 12, 64, 36, 83], ⟨areaIndex (6, 7, 8), true, ((mkRat (99517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [53, 35, 24, 22, 1, 7, 8], ⟨areaIndex (0, 3, 6), true, ((mkRat (187161) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [44, 87, 12], ⟨areaIndex (0, 2, 6), false, ((mkRat (38107) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [79, 8, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (61083) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [78, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (5937) 20000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [87, 19, 22], ⟨areaIndex (1, 2, 4), true, ((mkRat (299891) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 34, 85], ⟨areaIndex (3, 4, 8), true, ((mkRat (321637) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 89, 86], ⟨areaIndex (3, 6, 8), true, ((mkRat (13231) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 6⟩), [91, 2, 12, 1, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (10027) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [9, 15, 91, 64, 47], ⟨areaIndex (0, 6, 7), true, ((mkRat (119313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [27, 7, 30, 4, 74], ⟨areaIndex (2, 3, 4), true, ((mkRat (141721) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [32, 93, 34, 9, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (97323) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 72, 36, 9, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (8457) 62500))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [95, 8, 21, 4, 18, 7, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (34907) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [75, 19, 35, 0, 12, 18, 49], ⟨areaIndex (0, 5, 6), true, ((mkRat (145467) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 38, 96, 16, 94, 101, 47], ⟨areaIndex (4, 7, 9), true, ((mkRat (146877) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [76, 7, 46], ⟨areaIndex (0, 4, 7), true, ((mkRat (190139) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [101, 46, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (633299) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [35, 12, 104], ⟨areaIndex (0, 4, 5), true, ((mkRat (331467) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 101, 105], ⟨areaIndex (3, 4, 7), true, ((mkRat (843) 2500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [42, 25, 99, 98, 94, 23, 36], ⟨areaIndex (4, 6, 8), true, ((mkRat (112563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [44, 103, 108, 81, 93, 27, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (61803) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [92, 28, 104, 81, 7, 100, 88], ⟨areaIndex (3, 4, 5), true, ((mkRat (232349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [45, 112, 108, 8, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (96247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [45, 112, 108, 8, 45], ⟨areaIndex (0, 4, 5), false, ((mkRat (665513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [46, 101, 16, 93, 94, 96, 36], ⟨areaIndex (4, 8, 9), true, ((mkRat (17863) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [46, 101, 16, 93, 15, 97, 90], ⟨areaIndex (6, 8, 9), true, ((mkRat (24453) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [114, 35, 104, 12, 5, 103], ⟨areaIndex (2, 4, 6), true, ((mkRat (29123) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [114, 35, 104, 12, 7, 112], ⟨areaIndex (3, 4, 6), true, ((mkRat (154881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [114, 35, 104, 12, 93, 30, 111], ⟨areaIndex (3, 6, 9), true, ((mkRat (1587) 12500))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [44, 117, 12], ⟨areaIndex (0, 2, 6), false, ((mkRat (759539) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [111, 8, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (154803) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [110, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (298563) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [117, 19, 22], ⟨areaIndex (1, 2, 4), true, ((mkRat (75623) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 34, 115], ⟨areaIndex (3, 4, 8), true, ((mkRat (41113) 125000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 119, 116], ⟨areaIndex (3, 6, 8), true, ((mkRat (13689) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [9, 15, 91, 102, 47], ⟨areaIndex (0, 6, 7), true, ((mkRat (60309) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [27, 7, 30, 4, 107], ⟨areaIndex (2, 3, 4), true, ((mkRat (17787) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [32, 121, 34, 9, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (97731) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 106, 36, 9, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (5621) 40000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [123, 8, 21, 4, 18, 7, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (69939) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [108, 19, 35, 0, 12, 18, 49], ⟨areaIndex (0, 5, 6), true, ((mkRat (2933) 20000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 38, 124, 16, 122, 128, 47], ⟨areaIndex (4, 7, 9), true, ((mkRat (147887) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [109, 7, 46], ⟨areaIndex (0, 4, 7), true, ((mkRat (97393) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [128, 46, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (632891) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [35, 12, 131], ⟨areaIndex (0, 4, 5), true, ((mkRat (6653) 20000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 128, 132], ⟨areaIndex (3, 4, 7), true, ((mkRat (169309) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [42, 25, 126, 98, 122, 23, 36], ⟨areaIndex (4, 6, 8), true, ((mkRat (14091) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [44, 130, 135, 113, 121, 27, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (62133) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [120, 28, 131, 113, 7, 127, 118], ⟨areaIndex (3, 4, 5), true, ((mkRat (116863) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [45, 139, 135, 8, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (48179) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [45, 139, 135, 8, 45], ⟨areaIndex (0, 4, 5), false, ((mkRat (83017) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [45, 139, 135, 8, 41, 51], ⟨areaIndex (1, 4, 5), false, ((mkRat (114353) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [45, 139, 135, 8, 129, 32, 36], ⟨areaIndex (5, 7, 8), true, ((mkRat (10421) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [45, 118, 12, 91, 43, 44], ⟨areaIndex (0, 2, 6), false, ((mkRat (377379) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [45, 118, 12, 91, 129, 32, 36], ⟨areaIndex (6, 7, 8), true, ((mkRat (25107) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [46, 128, 16, 121, 122, 124, 36], ⟨areaIndex (4, 8, 9), true, ((mkRat (144029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [46, 128, 16, 121, 15, 125, 145], ⟨areaIndex (6, 8, 9), true, ((mkRat (123933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [141, 35, 131, 12, 5, 130], ⟨areaIndex (2, 4, 6), true, ((mkRat (116769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [141, 35, 131, 12, 7, 139], ⟨areaIndex (3, 4, 6), true, ((mkRat (31079) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [141, 35, 131, 12, 121, 30, 138], ⟨areaIndex (3, 6, 9), true, ((mkRat (127709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 7, 8, false⟩, [141, 35, 131, 12, 129, 36, 143], ⟨areaIndex (6, 7, 8), true, ((mkRat (12653) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [142, 35, 24, 22, 1, 7, 8], ⟨areaIndex (0, 3, 6), true, ((mkRat (37439) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [138, 8, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (155133) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [137, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (37341) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [148, 19, 22], ⟨areaIndex (1, 2, 4), true, ((mkRat (302769) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 34, 146], ⟨areaIndex (3, 4, 8), true, ((mkRat (330029) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 150, 147], ⟨areaIndex (3, 6, 8), true, ((mkRat (172321) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 6⟩), [152, 2, 12, 1, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (25069) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [9, 15, 152, 129, 47], ⟨areaIndex (0, 6, 7), true, ((mkRat (122671) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [27, 7, 30, 4, 134], ⟨areaIndex (2, 3, 4), true, ((mkRat (35597) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [32, 153, 34, 9, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (24449) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 133, 36, 9, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (141741) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [155, 8, 21, 4, 18, 7, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (2186) 15625))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [135, 19, 35, 0, 12, 18, 49], ⟨areaIndex (0, 5, 6), true, ((mkRat (73421) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 38, 156, 16, 154, 161, 47], ⟨areaIndex (4, 7, 9), true, ((mkRat (74017) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [136, 7, 46], ⟨areaIndex (0, 4, 7), true, ((mkRat (39099) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [161, 46, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (316413) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [35, 12, 164], ⟨areaIndex (0, 4, 5), true, ((mkRat (166421) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 161, 165], ⟨areaIndex (3, 4, 7), true, ((mkRat (33883) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [42, 25, 159, 158, 154, 23, 36], ⟨areaIndex (4, 6, 8), true, ((mkRat (14093) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [44, 163, 168, 140, 153, 27, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (124367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [144, 28, 164, 140, 7, 160, 149], ⟨areaIndex (3, 4, 5), true, ((mkRat (117221) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [45, 172, 168, 8, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (96377) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [45, 172, 168, 8, 45], ⟨areaIndex (0, 4, 5), false, ((mkRat (33171) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [45, 172, 168, 8, 41, 51], ⟨areaIndex (1, 4, 5), false, ((mkRat (228649) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [45, 172, 168, 8, 162, 32, 36], ⟨areaIndex (5, 7, 8), true, ((mkRat (26133) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [45, 149, 12, 152, 43, 44], ⟨areaIndex (0, 2, 6), false, ((mkRat (150851) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [46, 161, 16, 153, 154, 156, 36], ⟨areaIndex (4, 8, 9), true, ((mkRat (2253) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [46, 161, 16, 153, 15, 157, 151], ⟨areaIndex (6, 8, 9), true, ((mkRat (3891) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [174, 35, 164, 12, 5, 163], ⟨areaIndex (2, 4, 6), true, ((mkRat (58449) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [174, 35, 164, 12, 7, 172], ⟨areaIndex (3, 4, 6), true, ((mkRat (9729) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [174, 35, 164, 12, 153, 30, 171], ⟨areaIndex (3, 6, 9), true, ((mkRat (63927) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 7, 8, false⟩, [174, 35, 164, 12, 162, 36, 176], ⟨areaIndex (6, 7, 8), true, ((mkRat (101449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [175, 35, 24, 22, 1, 7, 8], ⟨areaIndex (0, 3, 6), true, ((mkRat (18723) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [171, 8, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (310367) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [170, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (37343) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [180, 19, 22], ⟨areaIndex (1, 2, 4), true, ((mkRat (151449) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 34, 178], ⟨areaIndex (3, 4, 8), true, ((mkRat (20637) 62500))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 182, 179], ⟨areaIndex (3, 6, 8), true, ((mkRat (172683) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 6⟩), [184, 2, 12, 1, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (100283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [9, 15, 184, 162, 47], ⟨areaIndex (0, 6, 7), true, ((mkRat (61579) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [27, 7, 30, 4, 167], ⟨areaIndex (2, 3, 4), true, ((mkRat (142403) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [32, 185, 34, 9, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (48903) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 166, 36, 9, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (70963) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [187, 8, 21, 4, 18, 7, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (139917) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [168, 19, 35, 0, 12, 18, 49], ⟨areaIndex (0, 5, 6), true, ((mkRat (146873) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 38, 188, 16, 186, 193, 47], ⟨areaIndex (4, 7, 9), true, ((mkRat (74027) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [169, 7, 46], ⟨areaIndex (0, 4, 7), true, ((mkRat (195601) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [193, 46, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (39551) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [35, 12, 196], ⟨areaIndex (0, 4, 5), true, ((mkRat (332873) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 193, 197], ⟨areaIndex (3, 4, 7), true, ((mkRat (16943) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [42, 25, 191, 190, 186, 23, 36], ⟨areaIndex (4, 6, 8), true, ((mkRat (22549) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [44, 195, 200, 173, 185, 27, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (24877) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [177, 28, 196, 173, 7, 192, 181], ⟨areaIndex (3, 4, 5), true, ((mkRat (234549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [45, 204, 200, 8, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (96379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [45, 204, 200, 8, 45], ⟨areaIndex (0, 4, 5), false, ((mkRat (663313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [45, 204, 200, 8, 41, 51], ⟨areaIndex (1, 4, 5), false, ((mkRat (457281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [45, 204, 200, 8, 194, 32, 36], ⟨areaIndex (5, 7, 8), true, ((mkRat (104581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [45, 181, 12, 184, 43, 44], ⟨areaIndex (0, 2, 6), false, ((mkRat (94249) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [46, 193, 16, 185, 186, 188, 36], ⟨areaIndex (4, 8, 9), true, ((mkRat (28843) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [46, 193, 16, 185, 15, 189, 183], ⟨areaIndex (6, 8, 9), true, ((mkRat (124679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [206, 35, 196, 12, 5, 195], ⟨areaIndex (2, 4, 6), true, ((mkRat (116919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [206, 35, 196, 12, 7, 204], ⟨areaIndex (3, 4, 6), true, ((mkRat (19463) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [206, 35, 196, 12, 185, 30, 203], ⟨areaIndex (3, 6, 9), true, ((mkRat (31969) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 7, 8, false⟩, [206, 35, 196, 12, 194, 36, 208], ⟨areaIndex (6, 7, 8), true, ((mkRat (101483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [207, 35, 24, 22, 1, 7, 8], ⟨areaIndex (0, 3, 6), true, ((mkRat (374471) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [203, 8, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (62077) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [202, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (59749) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [212, 19, 22], ⟨areaIndex (1, 2, 4), true, ((mkRat (302919) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 34, 210], ⟨areaIndex (3, 4, 8), true, ((mkRat (66043) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 214, 211], ⟨areaIndex (3, 6, 8), true, ((mkRat (69111) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [27, 7, 30, 4, 199], ⟨areaIndex (2, 3, 4), true, ((mkRat (28481) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [32, 217, 34, 9, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (97807) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 198, 36, 9, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (70977) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [219, 8, 21, 4, 18, 7, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (139919) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [200, 19, 35, 0, 12, 18, 49], ⟨areaIndex (0, 5, 6), true, ((mkRat (73439) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 38, 220, 16, 218, 223, 47], ⟨areaIndex (4, 7, 9), true, ((mkRat (148057) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [201, 7, 46], ⟨areaIndex (0, 4, 7), true, ((mkRat (6113) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [35, 12, 226], ⟨areaIndex (0, 4, 5), true, ((mkRat (166439) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 223, 227], ⟨areaIndex (3, 4, 7), true, ((mkRat (21179) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [44, 225, 229, 205, 217, 27, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (31097) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [209, 28, 226, 205, 7, 222, 213], ⟨areaIndex (3, 4, 5), true, ((mkRat (58647) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [45, 232, 229, 8, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (4819) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [45, 232, 229, 8, 45], ⟨areaIndex (0, 4, 5), false, ((mkRat (331637) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [45, 232, 229, 8, 41, 51], ⟨areaIndex (1, 4, 5), false, ((mkRat (18291) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [45, 232, 229, 8, 224, 32, 36], ⟨areaIndex (5, 7, 8), true, ((mkRat (104589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [45, 213, 12, 216, 43, 44], ⟨areaIndex (0, 2, 6), false, ((mkRat (753953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [46, 223, 16, 217, 15, 221, 215], ⟨areaIndex (6, 8, 9), true, ((mkRat (62357) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [234, 35, 226, 12, 7, 232], ⟨areaIndex (3, 4, 6), true, ((mkRat (77859) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [234, 35, 226, 12, 217, 30, 231], ⟨areaIndex (3, 6, 9), true, ((mkRat (127881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 7, 8, false⟩, [234, 35, 226, 12, 224, 36, 236], ⟨areaIndex (6, 7, 8), true, ((mkRat (6343) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [235, 35, 24, 22, 1, 7, 8], ⟨areaIndex (0, 3, 6), true, ((mkRat (14979) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [231, 8, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (77597) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 240, 238], ⟨areaIndex (3, 6, 8), true, ((mkRat (69119) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [32, 243, 34, 9, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (6113) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 228, 36, 9, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (70979) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [230, 7, 46], ⟨areaIndex (0, 4, 7), true, ((mkRat (97809) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [245, 46, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (316407) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [237, 28, 226, 233, 7, 222, 239], ⟨areaIndex (3, 4, 5), true, ((mkRat (46919) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [45, 249, 229, 8, 45], ⟨areaIndex (0, 4, 5), false, ((mkRat (663267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [45, 249, 229, 8, 246, 32, 36], ⟨areaIndex (5, 7, 8), true, ((mkRat (104591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [45, 239, 12, 242, 43, 44], ⟨areaIndex (0, 2, 6), false, ((mkRat (753939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [46, 245, 16, 243, 15, 244, 241], ⟨areaIndex (6, 8, 9), true, ((mkRat (1559) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [250, 35, 226, 12, 7, 249], ⟨areaIndex (3, 4, 6), true, ((mkRat (155721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [250, 35, 226, 12, 243, 30, 231], ⟨areaIndex (3, 6, 9), true, ((mkRat (63941) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 7, 8, false⟩, [250, 35, 226, 12, 246, 36, 251], ⟨areaIndex (6, 7, 8), true, ((mkRat (101489) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 255, 253], ⟨areaIndex (3, 6, 8), true, ((mkRat (172801) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [27, 7, 30, 4, 248], ⟨areaIndex (2, 3, 4), true, ((mkRat (71203) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 247, 36, 9, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (141959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [252, 28, 226, 233, 7, 258, 254], ⟨areaIndex (3, 4, 5), true, ((mkRat (234597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [45, 260, 229, 8, 45], ⟨areaIndex (0, 4, 5), false, ((mkRat (132653) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [46, 245, 16, 243, 15, 257, 256], ⟨areaIndex (6, 8, 9), true, ((mkRat (124721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [261, 35, 226, 12, 5, 225], ⟨areaIndex (2, 4, 6), true, ((mkRat (1827) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 7, 8, false⟩, [261, 35, 226, 12, 259, 36, 251], ⟨areaIndex (6, 7, 8), true, ((mkRat (10149) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [263, 19, 22], ⟨areaIndex (1, 2, 4), true, ((mkRat (18933) 62500))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 255, 262], ⟨areaIndex (3, 6, 8), true, ((mkRat (345603) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [265, 8, 21, 4, 18, 7, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (1749) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [44, 267, 229, 233, 243, 27, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (124389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [46, 245, 16, 243, 15, 266, 264], ⟨areaIndex (6, 8, 9), true, ((mkRat (62361) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [268, 8, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (310389) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 255, 269], ⟨areaIndex (3, 6, 8), true, ((mkRat (86401) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 9 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 32 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 36 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 26 (1, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [0, 8]), (1, [0, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 23 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 18 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 202 (4, 6, 8) true, [((mkRat (-22549) 200000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 227 (4, 7, 9) false, [((mkRat (-148057) 1000000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 34 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 8 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 229 (0, 4, 5) false, [((mkRat (-166439) 500000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 12 (0, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 242 (0, 3, 6) true, [((mkRat (-14979) 40000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 270 (0, 3, 9) true, [((mkRat (-310389) 1000000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 271 (3, 6, 8) false, [((mkRat (-86401) 250000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 25 (1, 6, 7) true, [((mkRat (-93) 1000), []), (-1, [0, 6]), (1, [0, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (1, 5, 9, 4) [6] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 13]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩],
    [⟨0, 2, true, ((mkRat (23993) 250000))⟩,
    ⟨1, 2, false, ((mkRat (61791) 200000))⟩,
    ⟨1, 9, true, ((mkRat (150461) 200000))⟩,
    ⟨2, 3, true, ((mkRat (23993) 250000))⟩,
    ⟨3, 10, false, ((mkRat (440819) 500000))⟩,
    ⟨4, 9, false, ((mkRat (88163) 100000))⟩,
    ⟨4, 10, true, ((mkRat (471433) 1000000))⟩,
    ⟨5, 11, true, ((mkRat (403799) 500000))⟩,
    ⟨6, 0, false, ((mkRat (966933) 1000000))⟩,
    ⟨7, 4, false, ((mkRat (746921) 1000000))⟩,
    ⟨7, 5, false, ((mkRat (264997) 500000))⟩,
    ⟨8, 7, false, ((mkRat (27323) 31250))⟩,
    ⟨9, 13, false, ((mkRat (396003) 500000))⟩,
    ⟨10, 12, false, ((mkRat (431963) 500000))⟩,
    ⟨11, 5, true, ((mkRat (62897) 500000))⟩,
    ⟨12, 4, true, ((mkRat (6899) 20000))⟩,
    ⟨13, 6, true, ((mkRat (16123) 125000))⟩,
    ⟨14, 7, true, ((mkRat (386853) 1000000))⟩,
    ⟨15, 13, true, ((mkRat (352011) 1000000))⟩,
    ⟨16, 6, false, ((mkRat (579623) 1000000))⟩,
    ⟨17, 7, false, ((mkRat (862931) 1000000))⟩,
    ⟨18, 1, false, ((mkRat (966933) 1000000))⟩,
    ⟨19, 3, false, ((mkRat (400457) 1000000))⟩,
    ⟨20, 12, true, ((mkRat (440631) 1000000))⟩,
    ⟨21, 8, true, ((mkRat (121627) 200000))⟩,
    ⟨0, 2, true, ((mkRat (4809) 50000))⟩,
    ⟨1, 2, false, ((mkRat (154267) 500000))⟩,
    ⟨1, 9, true, ((mkRat (75249) 100000))⟩,
    ⟨2, 3, true, ((mkRat (4809) 50000))⟩,
    ⟨3, 10, false, ((mkRat (881597) 1000000))⟩,
    ⟨4, 9, false, ((mkRat (110199) 125000))⟩,
    ⟨4, 10, true, ((mkRat (235961) 500000))⟩,
    ⟨5, 11, true, ((mkRat (808987) 1000000))⟩,
    ⟨6, 0, false, ((mkRat (965691) 1000000))⟩,
    ⟨7, 4, false, ((mkRat (372337) 500000))⟩,
    ⟨7, 5, false, ((mkRat (131251) 250000))⟩,
    ⟨9, 13, false, ((mkRat (395531) 500000))⟩,
    ⟨10, 12, false, ((mkRat (863589) 1000000))⟩,
    ⟨11, 5, true, ((mkRat (126177) 1000000))⟩,
    ⟨12, 4, true, ((mkRat (345013) 1000000))⟩,
    ⟨13, 6, true, ((mkRat (130207) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (193499) 500000))⟩,
    ⟨15, 13, true, ((mkRat (5512) 15625))⟩,
    ⟨16, 6, false, ((mkRat (579521) 1000000))⟩,
    ⟨17, 7, false, ((mkRat (861741) 1000000))⟩,
    ⟨18, 1, false, ((mkRat (965691) 1000000))⟩,
    ⟨19, 3, false, ((mkRat (400319) 1000000))⟩,
    ⟨20, 12, true, ((mkRat (441801) 1000000))⟩,
    ⟨21, 8, true, ((mkRat (76059) 125000))⟩,
    ⟨0, 2, true, ((mkRat (6019) 62500))⟩,
    ⟨1, 2, false, ((mkRat (308301) 1000000))⟩,
    ⟨1, 9, true, ((mkRat (376299) 500000))⟩,
    ⟨2, 3, true, ((mkRat (6019) 62500))⟩,
    ⟨3, 10, false, ((mkRat (881573) 1000000))⟩,
    ⟨4, 9, false, ((mkRat (88157) 100000))⟩,
    ⟨4, 10, true, ((mkRat (47221) 100000))⟩,
    ⟨5, 11, true, ((mkRat (809797) 1000000))⟩,
    ⟨6, 0, false, ((mkRat (964971) 1000000))⟩,
    ⟨7, 4, false, ((mkRat (185761) 250000))⟩,
    ⟨7, 5, false, ((mkRat (65489) 125000))⟩,
    ⟨9, 13, false, ((mkRat (98861) 125000))⟩,
    ⟨10, 12, false, ((mkRat (863481) 1000000))⟩,
    ⟨11, 5, true, ((mkRat (63113) 500000))⟩,
    ⟨12, 4, true, ((mkRat (172517) 500000))⟩,
    ⟨13, 6, true, ((mkRat (130269) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (19351) 50000))⟩,
    ⟨15, 13, true, ((mkRat (44117) 125000))⟩,
    ⟨16, 6, false, ((mkRat (579469) 1000000))⟩,
    ⟨17, 7, false, ((mkRat (861107) 1000000))⟩,
    ⟨18, 1, false, ((mkRat (964971) 1000000))⟩,
    ⟨19, 3, false, ((mkRat (400237) 1000000))⟩,
    ⟨20, 12, true, ((mkRat (442149) 1000000))⟩,
    ⟨21, 8, true, ((mkRat (19021) 31250))⟩],
    [((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (6019) 62500), (mkRat (308301) 1000000)), ((mkRat (6019) 62500), (mkRat (400237) 1000000)), ((mkRat (172517) 500000), (mkRat (185761) 250000)), ((mkRat (63113) 500000), (mkRat (65489) 125000)), ((mkRat (130269) 1000000), (mkRat (579469) 1000000)), ((mkRat (19351) 50000), (mkRat (861107) 1000000)), ((mkRat (19021) 31250), 1), ((mkRat (376299) 500000), (mkRat (88157) 100000)), ((mkRat (47221) 100000), (mkRat (881573) 1000000)), ((mkRat (809797) 1000000), 1), ((mkRat (442149) 1000000), (mkRat (863481) 1000000)), ((mkRat (44117) 125000), (mkRat (98861) 125000))]⟩⟩

def bittt_node_rpmmpmmppmmmmStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (565707) 1000000)), ((mkRat (127763) 1000000), (mkRat (166231) 250000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (36503) 100000), (mkRat (441077) 500000)), ((mkRat (342089) 1000000), (mkRat (881877) 1000000))]

def bittt_node_rpmmpmmppmmmmStage0Facts0 : List SFact := (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))

def bittt_node_rpmmpmmppmmmmStage0SignData1 : List SignStep := (bittt_node_rpmmpmmppmmmmStage0.signs.drop 0).take 8
def bittt_node_rpmmpmmppmmmmStage0Facts1 : List SFact := bittt_node_rpmmpmmppmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmStage0Facts0
theorem bittt_node_rpmmpmmppmmmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts0 bittt_node_rpmmpmmppmmmmStage0SignData1 = some bittt_node_rpmmpmmppmmmmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage0SignData2 : List SignStep := (bittt_node_rpmmpmmppmmmmStage0.signs.drop 8).take 8
def bittt_node_rpmmpmmppmmmmStage0Facts2 : List SFact := bittt_node_rpmmpmmppmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmStage0Facts1
theorem bittt_node_rpmmpmmppmmmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts1 bittt_node_rpmmpmmppmmmmStage0SignData2 = some bittt_node_rpmmpmmppmmmmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage0SignData3 : List SignStep := (bittt_node_rpmmpmmppmmmmStage0.signs.drop 16).take 8
def bittt_node_rpmmpmmppmmmmStage0Facts3 : List SFact := bittt_node_rpmmpmmppmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmStage0Facts2
theorem bittt_node_rpmmpmmppmmmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts2 bittt_node_rpmmpmmppmmmmStage0SignData3 = some bittt_node_rpmmpmmppmmmmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage0SignData4 : List SignStep := (bittt_node_rpmmpmmppmmmmStage0.signs.drop 24).take 8
def bittt_node_rpmmpmmppmmmmStage0Facts4 : List SFact := bittt_node_rpmmpmmppmmmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmStage0Facts3
theorem bittt_node_rpmmpmmppmmmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts3 bittt_node_rpmmpmmppmmmmStage0SignData4 = some bittt_node_rpmmpmmppmmmmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage0SignData5 : List SignStep := (bittt_node_rpmmpmmppmmmmStage0.signs.drop 32).take 6
def bittt_node_rpmmpmmppmmmmStage0Facts5 : List SFact := bittt_node_rpmmpmmppmmmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmStage0Facts4
theorem bittt_node_rpmmpmmppmmmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts4 bittt_node_rpmmpmmppmmmmStage0SignData5 = some bittt_node_rpmmpmmppmmmmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts0 bittt_node_rpmmpmmppmmmmStage0.signs = some bittt_node_rpmmpmmppmmmmStage0Facts5 := by
  let chunks := bittt_node_rpmmpmmppmmmmStage0SignData1 ++ (bittt_node_rpmmpmmppmmmmStage0SignData2 ++ (bittt_node_rpmmpmmppmmmmStage0SignData3 ++ (bittt_node_rpmmpmmppmmmmStage0SignData4 ++ (bittt_node_rpmmpmmppmmmmStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmmpmmppmmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts0 steps = some bittt_node_rpmmpmmppmmmmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmmpmmppmmmmStage0Signs1_checked (replaySigns_compose bittt_node_rpmmpmmppmmmmStage0Signs2_checked (replaySigns_compose bittt_node_rpmmpmmppmmmmStage0Signs3_checked (replaySigns_compose bittt_node_rpmmpmmppmmmmStage0Signs4_checked (bittt_node_rpmmpmmppmmmmStage0Signs5_checked)))))

theorem bittt_node_rpmmpmmppmmmmStage0Seeds0_checked :
    (listSlice bittt_node_rpmmpmmppmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage0Seeds1_checked :
    (listSlice bittt_node_rpmmpmmppmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage0Seeds2_checked :
    (listSlice bittt_node_rpmmpmmppmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage0Seeds3_checked :
    (listSlice bittt_node_rpmmpmmppmmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage0Seeds4_checked :
    (listSlice bittt_node_rpmmpmmppmmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage0Seeds5_checked :
    (listSlice bittt_node_rpmmpmmppmmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage0Seeds6_checked :
    (listSlice bittt_node_rpmmpmmppmmmmStage0.area.seeds (48,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage0Seeds_checked : bittt_node_rpmmpmmppmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmmStage0Seeds0_checked, bittt_node_rpmmpmmppmmmmStage0Seeds1_checked, bittt_node_rpmmpmmppmmmmStage0Seeds2_checked, bittt_node_rpmmpmmppmmmmStage0Seeds3_checked, bittt_node_rpmmpmmppmmmmStage0Seeds4_checked, bittt_node_rpmmpmmppmmmmStage0Seeds5_checked, bittt_node_rpmmpmmppmmmmStage0Seeds6_checked]

def bittt_node_rpmmpmmppmmmmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (120409) 250000))⟩,
    ⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (209360021) 500000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (279) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨245, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨45, false, ((mkRat (38532959) 50000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨124, false, ((mkRat (66356153) 113375000))⟩,
    ⟨134, false, ((mkRat (124226149) 226750000))⟩,
    ⟨137, false, ((mkRat (19729) 25000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨39, false, ((mkRat (12801) 20000))⟩,
    ⟨234, true, ((mkRat (135283) 1000000))⟩,
    ⟨379, true, ((mkRat (9399) 100000))⟩,
    ⟨345, true, ((mkRat (115683) 1000000))⟩,
    ⟨246, true, ((mkRat (94971) 1000000))⟩,
    ⟨346, true, ((mkRat (115093) 1000000))⟩,
    ⟨78, true, ((mkRat (13113) 100000))⟩,
    ⟨245, true, ((mkRat (129833) 1000000))⟩,
    ⟨56, true, ((mkRat (135641) 1000000))⟩,
    ⟨489, true, ((mkRat (94567) 1000000))⟩,
    ⟨356, true, ((mkRat (52469) 500000))⟩,
    ⟨479, true, ((mkRat (16893) 125000))⟩,
    ⟨26, false, ((mkRat (812029) 1000000))⟩,
    ⟨36, true, ((mkRat (333579) 1000000))⟩,
    ⟨39, false, ((mkRat (31953) 50000))⟩,
    ⟨45, true, ((mkRat (321641) 1000000))⟩,
    ⟨347, true, ((mkRat (161067) 500000))⟩,
    ⟨348, true, ((mkRat (280567) 1000000))⟩,
    ⟨359, true, ((mkRat (29287) 250000))⟩,
    ⟨345, true, ((mkRat (40253) 200000))⟩,
    ⟨25, true, ((mkRat (47639) 500000))⟩,
    ⟨45, false, ((mkRat (348543) 500000))⟩,
    ⟨578, true, ((mkRat (100741) 1000000))⟩,
    ⟨678, true, ((mkRat (48713) 500000))⟩,
    ⟨489, true, ((mkRat (1691) 12500))⟩,
    ⟨689, true, ((mkRat (23087) 200000))⟩,
    ⟨246, true, ((mkRat (109909) 1000000))⟩,
    ⟨346, true, ((mkRat (69329) 500000))⟩,
    ⟨369, true, ((mkRat (30259) 250000))⟩,
    ⟨678, true, ((mkRat (99119) 1000000))⟩,
    ⟨26, false, ((mkRat (797091) 1000000))⟩,
    ⟨39, true, ((mkRat (75787) 250000))⟩,
    ⟨124, true, ((mkRat (295909) 1000000))⟩,
    ⟨348, true, ((mkRat (1004) 3125))⟩,
    ⟨368, true, ((mkRat (329471) 1000000))⟩,
    ⟨47, true, ((mkRat (157633) 500000))⟩,
    ⟨234, true, ((mkRat (135493) 1000000))⟩,
    ⟨379, true, ((mkRat (96323) 1000000))⟩,
    ⟨78, true, ((mkRat (65567) 500000))⟩,
    ⟨245, true, ((mkRat (26281) 200000))⟩,
    ⟨56, true, ((mkRat (8901) 62500))⟩,
    ⟨479, true, ((mkRat (2186) 15625))⟩,
    ⟨47, true, ((mkRat (167071) 500000))⟩,
    ⟨39, false, ((mkRat (636727) 1000000))⟩,
    ⟨45, true, ((mkRat (10263) 31250))⟩,
    ⟨347, true, ((mkRat (329227) 1000000))⟩,
    ⟨345, true, ((mkRat (108921) 500000))⟩,
    ⟨359, true, ((mkRat (12087) 100000))⟩,
    ⟨25, true, ((mkRat (47957) 500000))⟩,
    ⟨45, false, ((mkRat (680509) 1000000))⟩,
    ⟨578, true, ((mkRat (101379) 1000000))⟩,
    ⟨489, true, ((mkRat (140389) 1000000))⟩,
    ⟨689, true, ((mkRat (30467) 250000))⟩,
    ⟨246, true, ((mkRat (112801) 1000000))⟩,
    ⟨346, true, ((mkRat (144301) 1000000))⟩,
    ⟨369, true, ((mkRat (15691) 125000))⟩,
    ⟨678, true, ((mkRat (24839) 250000))⟩,
    ⟨26, false, ((mkRat (794199) 1000000))⟩,
    ⟨39, true, ((mkRat (30687) 100000))⟩,
    ⟨124, true, ((mkRat (298801) 1000000))⟩,
    ⟨348, true, ((mkRat (326389) 1000000))⟩,
    ⟨368, true, ((mkRat (85099) 250000))⟩,
    ⟨234, true, ((mkRat (135989) 1000000))⟩,
    ⟨379, true, ((mkRat (48341) 500000))⟩,
    ⟨78, true, ((mkRat (66793) 500000))⟩,
    ⟨245, true, ((mkRat (65837) 500000))⟩,
    ⟨56, true, ((mkRat (143493) 1000000))⟩,
    ⟨479, true, ((mkRat (70251) 500000))⟩,
    ⟨47, true, ((mkRat (68247) 200000))⟩,
    ⟨39, false, ((mkRat (39773) 62500))⟩,
    ⟨45, true, ((mkRat (329493) 1000000))⟩,
    ⟨347, true, ((mkRat (41273) 125000))⟩,
    ⟨345, true, ((mkRat (54801) 250000))⟩,
    ⟨359, true, ((mkRat (30493) 250000))⟩,
    ⟨25, true, ((mkRat (19203) 200000))⟩,
    ⟨45, false, ((mkRat (679147) 1000000))⟩,
    ⟨578, true, ((mkRat (50987) 500000))⟩,
    ⟨489, true, ((mkRat (28209) 200000))⟩,
    ⟨689, true, ((mkRat (61607) 500000))⟩,
    ⟨246, true, ((mkRat (14133) 125000))⟩,
    ⟨346, true, ((mkRat (144777) 1000000))⟩,
    ⟨369, true, ((mkRat (126253) 1000000))⟩,
    ⟨678, true, ((mkRat (49893) 500000))⟩,
    ⟨26, false, ((mkRat (49621) 62500))⟩,
    ⟨39, true, ((mkRat (76993) 250000))⟩,
    ⟨124, true, ((mkRat (37383) 125000))⟩,
    ⟨348, true, ((mkRat (65409) 200000))⟩,
    ⟨368, true, ((mkRat (342467) 1000000))⟩,
    ⟨234, true, ((mkRat (68033) 500000))⟩,
    ⟨379, true, ((mkRat (96789) 1000000))⟩,
    ⟨78, true, ((mkRat (33627) 250000))⟩,
    ⟨245, true, ((mkRat (131699) 1000000))⟩,
    ⟨56, true, ((mkRat (8979) 62500))⟩,
    ⟨479, true, ((mkRat (35149) 250000))⟩,
    ⟨47, true, ((mkRat (21387) 62500))⟩,
    ⟨39, false, ((mkRat (636261) 1000000))⟩,
    ⟨45, true, ((mkRat (5151) 15625))⟩,
    ⟨347, true, ((mkRat (66077) 200000))⟩,
    ⟨345, true, ((mkRat (219349) 1000000))⟩,
    ⟨359, true, ((mkRat (61101) 500000))⟩,
    ⟨25, true, ((mkRat (96031) 1000000))⟩,
    ⟨45, false, ((mkRat (339501) 500000))⟩,
    ⟨578, true, ((mkRat (12773) 125000))⟩,
    ⟨489, true, ((mkRat (141143) 1000000))⟩,
    ⟨689, true, ((mkRat (3863) 31250))⟩,
    ⟨246, true, ((mkRat (28273) 250000))⟩,
    ⟨346, true, ((mkRat (36207) 250000))⟩,
    ⟨369, true, ((mkRat (126443) 1000000))⟩,
    ⟨678, true, ((mkRat (99943) 1000000))⟩,
    ⟨26, false, ((mkRat (198477) 250000))⟩,
    ⟨39, true, ((mkRat (154101) 500000))⟩,
    ⟨124, true, ((mkRat (74773) 250000))⟩,
    ⟨348, true, ((mkRat (327143) 1000000))⟩,
    ⟨368, true, ((mkRat (343059) 1000000))⟩,
    ⟨234, true, ((mkRat (136089) 1000000))⟩,
    ⟨379, true, ((mkRat (96811) 1000000))⟩,
    ⟨78, true, ((mkRat (16829) 125000))⟩,
    ⟨245, true, ((mkRat (131701) 1000000))⟩,
    ⟨56, true, ((mkRat (143691) 1000000))⟩,
    ⟨479, true, ((mkRat (35153) 250000))⟩,
    ⟨47, true, ((mkRat (342393) 1000000))⟩,
    ⟨39, false, ((mkRat (636239) 1000000))⟩,
    ⟨45, true, ((mkRat (329691) 1000000))⟩,
    ⟨347, true, ((mkRat (330423) 1000000))⟩,
    ⟨345, true, ((mkRat (13711) 62500))⟩,
    ⟨359, true, ((mkRat (61127) 500000))⟩,
    ⟨25, true, ((mkRat (96033) 1000000))⟩,
    ⟨45, false, ((mkRat (27159) 40000))⟩,
    ⟨145, false, ((mkRat (232139) 500000))⟩,
    ⟨578, true, ((mkRat (25553) 250000))⟩,
    ⟨489, true, ((mkRat (141159) 1000000))⟩,
    ⟨689, true, ((mkRat (123743) 1000000))⟩,
    ⟨246, true, ((mkRat (113097) 1000000))⟩,
    ⟨346, true, ((mkRat (144837) 1000000))⟩,
    ⟨369, true, ((mkRat (126483) 1000000))⟩,
    ⟨678, true, ((mkRat (24991) 250000))⟩,
    ⟨679, true, ((mkRat (2459) 25000))⟩,
    ⟨36, true, ((mkRat (36263) 100000))⟩,
    ⟨26, false, ((mkRat (793903) 1000000))⟩,
    ⟨39, true, ((mkRat (154127) 500000))⟩,
    ⟨124, true, ((mkRat (299097) 1000000))⟩,
    ⟨348, true, ((mkRat (327159) 1000000))⟩,
    ⟨368, true, ((mkRat (171613) 500000))⟩,
    ⟨234, true, ((mkRat (68047) 500000))⟩,
    ⟨379, true, ((mkRat (6051) 62500))⟩,
    ⟨78, true, ((mkRat (67329) 500000))⟩,
    ⟨245, true, ((mkRat (65851) 500000))⟩,
    ⟨56, true, ((mkRat (28739) 200000))⟩,
    ⟨479, true, ((mkRat (28123) 200000))⟩,
    ⟨47, true, ((mkRat (342431) 1000000))⟩,
    ⟨39, false, ((mkRat (318117) 500000))⟩,
    ⟨45, true, ((mkRat (65939) 200000))⟩,
    ⟨347, true, ((mkRat (330431) 1000000))⟩,
    ⟨345, true, ((mkRat (219381) 1000000))⟩,
    ⟨359, true, ((mkRat (24453) 200000))⟩,
    ⟨25, true, ((mkRat (48017) 500000))⟩,
    ⟨45, false, ((mkRat (67897) 100000))⟩,
    ⟨578, true, ((mkRat (51109) 500000))⟩,
    ⟨489, true, ((mkRat (70581) 500000))⟩,
    ⟨689, true, ((mkRat (12377) 100000))⟩,
    ⟨246, true, ((mkRat (56549) 500000))⟩,
    ⟨346, true, ((mkRat (144839) 1000000))⟩,
    ⟨369, true, ((mkRat (31623) 250000))⟩,
    ⟨678, true, ((mkRat (1562) 15625))⟩,
    ⟨26, false, ((mkRat (396951) 500000))⟩,
    ⟨39, true, ((mkRat (61653) 200000))⟩,
    ⟨348, true, ((mkRat (163581) 500000))⟩,
    ⟨368, true, ((mkRat (171631) 500000))⟩,
    ⟨234, true, ((mkRat (27219) 200000))⟩,
    ⟨379, true, ((mkRat (96817) 1000000))⟩,
    ⟨78, true, ((mkRat (134663) 1000000))⟩,
    ⟨56, true, ((mkRat (8981) 62500))⟩,
    ⟨479, true, ((mkRat (17577) 125000))⟩,
    ⟨47, true, ((mkRat (342439) 1000000))⟩,
    ⟨45, true, ((mkRat (10303) 31250))⟩,
    ⟨345, true, ((mkRat (109691) 500000))⟩,
    ⟨359, true, ((mkRat (30567) 250000))⟩,
    ⟨45, false, ((mkRat (678969) 1000000))⟩,
    ⟨578, true, ((mkRat (102219) 1000000))⟩,
    ⟨489, true, ((mkRat (141163) 1000000))⟩,
    ⟨689, true, ((mkRat (4951) 40000))⟩,
    ⟨369, true, ((mkRat (63247) 500000))⟩,
    ⟨678, true, ((mkRat (99969) 1000000))⟩,
    ⟨39, true, ((mkRat (77067) 250000))⟩,
    ⟨348, true, ((mkRat (327163) 1000000))⟩,
    ⟨368, true, ((mkRat (343269) 1000000))⟩,
    ⟨27, true, ((mkRat (258981) 500000))⟩,
    ⟨379, true, ((mkRat (48409) 500000))⟩,
    ⟨367, true, ((mkRat (40209) 125000))⟩,
    ⟨689, true, ((mkRat (123777) 1000000))⟩,
    ⟨368, true, ((mkRat (343271) 1000000))⟩]
theorem bittt_node_rpmmpmmppmmmmStage0Records_eq : bittt_node_rpmmpmmppmmmmStage0Records = bittt_node_rpmmpmmppmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmmppmmmmStage0Area0_checked :
    bittt_node_rpmmpmmppmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts5 bittt_node_rpmmpmmppmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage0Area1_checked :
    bittt_node_rpmmpmmppmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts5 bittt_node_rpmmpmmppmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage0Area2_checked :
    bittt_node_rpmmpmmppmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts5 bittt_node_rpmmpmmppmmmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage0Area3_checked :
    bittt_node_rpmmpmmppmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts5 bittt_node_rpmmpmmppmmmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage0Area4_checked :
    bittt_node_rpmmpmmppmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts5 bittt_node_rpmmpmmppmmmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage0Area5_checked :
    bittt_node_rpmmpmmppmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts5 bittt_node_rpmmpmmppmmmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage0Area6_checked :
    bittt_node_rpmmpmmppmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts5 bittt_node_rpmmpmmppmmmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage0Area7_checked :
    bittt_node_rpmmpmmppmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts5 bittt_node_rpmmpmmppmmmmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage0Area8_checked :
    bittt_node_rpmmpmmppmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts5 bittt_node_rpmmpmmppmmmmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage0Area9_checked :
    bittt_node_rpmmpmmppmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts5 bittt_node_rpmmpmmppmmmmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage0Area10_checked :
    bittt_node_rpmmpmmppmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts5 bittt_node_rpmmpmmppmmmmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage0Area11_checked :
    bittt_node_rpmmpmmppmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts5 bittt_node_rpmmpmmppmmmmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage0Area12_checked :
    bittt_node_rpmmpmmppmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts5 bittt_node_rpmmpmmppmmmmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage0Area13_checked :
    bittt_node_rpmmpmmppmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts5 bittt_node_rpmmpmmppmmmmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage0Area14_checked :
    bittt_node_rpmmpmmppmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts5 bittt_node_rpmmpmmppmmmmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage0Area15_checked :
    bittt_node_rpmmpmmppmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts5 bittt_node_rpmmpmmppmmmmStage0Records (180,11) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage0Area_checked :
    bittt_node_rpmmpmmppmmmmStage0.area.check .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmmppmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 11)] bittt_node_rpmmpmmppmmmmStage0Records_eq (by decide +kernel) bittt_node_rpmmpmmppmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmmStage0Area0_checked, bittt_node_rpmmpmmppmmmmStage0Area1_checked, bittt_node_rpmmpmmppmmmmStage0Area2_checked, bittt_node_rpmmpmmppmmmmStage0Area3_checked, bittt_node_rpmmpmmppmmmmStage0Area4_checked, bittt_node_rpmmpmmppmmmmStage0Area5_checked, bittt_node_rpmmpmmppmmmmStage0Area6_checked, bittt_node_rpmmpmmppmmmmStage0Area7_checked, bittt_node_rpmmpmmppmmmmStage0Area8_checked, bittt_node_rpmmpmmppmmmmStage0Area9_checked, bittt_node_rpmmpmmppmmmmStage0Area10_checked, bittt_node_rpmmpmmppmmmmStage0Area11_checked, bittt_node_rpmmpmmppmmmmStage0Area12_checked, bittt_node_rpmmpmmppmmmmStage0Area13_checked, bittt_node_rpmmpmmppmmmmStage0Area14_checked, bittt_node_rpmmpmmppmmmmStage0Area15_checked]

theorem bittt_node_rpmmpmmppmmmmStage0Factors0_checked :
    (listSlice bittt_node_rpmmpmmppmmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts5 bittt_node_rpmmpmmppmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage0Factors1_checked :
    (listSlice bittt_node_rpmmpmmppmmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts5 bittt_node_rpmmpmmppmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage0Factors2_checked :
    (listSlice bittt_node_rpmmpmmppmmmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts5 bittt_node_rpmmpmmppmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage0Factors3_checked :
    (listSlice bittt_node_rpmmpmmppmmmmStage0.coordinate.factors (24,3)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts5 bittt_node_rpmmpmmppmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage0Factors_checked : bittt_node_rpmmpmmppmmmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts5 bittt_node_rpmmpmmppmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmmStage0Factors0_checked, bittt_node_rpmmpmmppmmmmStage0Factors1_checked, bittt_node_rpmmpmmppmmmmStage0Factors2_checked, bittt_node_rpmmpmmppmmmmStage0Factors3_checked]

def bittt_node_rpmmpmmppmmmmStage0CutData1 : List Cut := (bittt_node_rpmmpmmppmmmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmmpmmppmmmmStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (565707) 1000000)), ((mkRat (127763) 1000000), (mkRat (166231) 250000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (113427) 250000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (36503) 100000), (mkRat (441077) 500000)), ((mkRat (342089) 1000000), (mkRat (881877) 1000000))]
theorem bittt_node_rpmmpmmppmmmmStage0Cut1_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0CutData1 = some bittt_node_rpmmpmmppmmmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage0CutData2 : List Cut := (bittt_node_rpmmpmmppmmmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmmpmmppmmmmStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (488709) 500000)), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (77723) 100000)), ((mkRat (6237) 50000), (mkRat (550833) 1000000)), ((mkRat (127763) 1000000), (mkRat (166231) 250000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (465163) 1000000), (mkRat (441077) 500000)), ((mkRat (39791) 50000), 1), ((mkRat (36503) 100000), (mkRat (441077) 500000)), ((mkRat (342089) 1000000), (mkRat (881877) 1000000))]
theorem bittt_node_rpmmpmmppmmmmStage0Cut2_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage0CutBox1 bittt_node_rpmmpmmppmmmmStage0CutData2 = some bittt_node_rpmmpmmppmmmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage0CutData3 : List Cut := (bittt_node_rpmmpmmppmmmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmmpmmppmmmmStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (488709) 500000)), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (77723) 100000)), ((mkRat (6237) 50000), (mkRat (550833) 1000000)), ((mkRat (127763) 1000000), (mkRat (592387) 1000000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (465163) 1000000), (mkRat (441077) 500000)), ((mkRat (39791) 50000), 1), ((mkRat (374413) 1000000), (mkRat (219329) 250000)), ((mkRat (342089) 1000000), (mkRat (202101) 250000))]
theorem bittt_node_rpmmpmmppmmmmStage0Cut3_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage0CutBox2 bittt_node_rpmmpmmppmmmmStage0CutData3 = some bittt_node_rpmmpmmppmmmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage0CutData4 : List Cut := (bittt_node_rpmmpmmppmmmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmmpmmppmmmmStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (488709) 500000)), ((mkRat (347) 500), (mkRat (488709) 500000)), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (77723) 100000)), ((mkRat (6237) 50000), (mkRat (550833) 1000000)), ((mkRat (127763) 1000000), (mkRat (116991) 200000)), ((mkRat (374511) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (465163) 1000000), (mkRat (441077) 500000)), ((mkRat (39791) 50000), 1), ((mkRat (374413) 1000000), (mkRat (865101) 1000000)), ((mkRat (21443) 62500), (mkRat (202101) 250000))]
theorem bittt_node_rpmmpmmppmmmmStage0Cut4_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage0CutBox3 bittt_node_rpmmpmmppmmmmStage0CutData4 = some bittt_node_rpmmpmmppmmmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage0CutData5 : List Cut := (bittt_node_rpmmpmmppmmmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmmpmmppmmmmStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (488709) 500000)), ((mkRat (347) 500), (mkRat (488709) 500000)), ((mkRat (23787) 250000), (mkRat (311863) 1000000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (77723) 100000)), ((mkRat (6237) 50000), (mkRat (550833) 1000000)), ((mkRat (127763) 1000000), (mkRat (116991) 200000)), ((mkRat (374511) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (375703) 500000), (mkRat (11027) 12500)), ((mkRat (465163) 1000000), (mkRat (110229) 125000)), ((mkRat (39791) 50000), 1), ((mkRat (84711) 200000), (mkRat (865101) 1000000)), ((mkRat (21443) 62500), (mkRat (202101) 250000))]
theorem bittt_node_rpmmpmmppmmmmStage0Cut5_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage0CutBox4 bittt_node_rpmmpmmppmmmmStage0CutData5 = some bittt_node_rpmmpmmppmmmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage0CutData6 : List Cut := (bittt_node_rpmmpmmppmmmmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmmpmmppmmmmStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (486433) 500000)), ((mkRat (347) 500), (mkRat (488709) 500000)), ((mkRat (23787) 250000), (mkRat (311863) 1000000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (77723) 100000)), ((mkRat (6237) 50000), (mkRat (550833) 1000000)), ((mkRat (127763) 1000000), (mkRat (116991) 200000)), ((mkRat (374511) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (375703) 500000), (mkRat (881783) 1000000)), ((mkRat (469251) 1000000), (mkRat (110229) 125000)), ((mkRat (32049) 40000), 1), ((mkRat (84711) 200000), (mkRat (865101) 1000000)), ((mkRat (21443) 62500), (mkRat (202101) 250000))]
theorem bittt_node_rpmmpmmppmmmmStage0Cut6_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage0CutBox5 bittt_node_rpmmpmmppmmmmStage0CutData6 = some bittt_node_rpmmpmmppmmmmStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage0CutData7 : List Cut := (bittt_node_rpmmpmmppmmmmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmmpmmppmmmmStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (486433) 500000)), ((mkRat (347) 500), (mkRat (488709) 500000)), ((mkRat (23787) 250000), (mkRat (311863) 1000000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (756501) 1000000)), ((mkRat (125473) 1000000), (mkRat (269007) 500000)), ((mkRat (127763) 1000000), (mkRat (116991) 200000)), ((mkRat (374511) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (375703) 500000), (mkRat (881783) 1000000)), ((mkRat (469251) 1000000), (mkRat (110229) 125000)), ((mkRat (32049) 40000), 1), ((mkRat (84711) 200000), (mkRat (432421) 500000)), ((mkRat (21443) 62500), (mkRat (801693) 1000000))]
theorem bittt_node_rpmmpmmppmmmmStage0Cut7_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage0CutBox6 bittt_node_rpmmpmmppmmmmStage0CutData7 = some bittt_node_rpmmpmmppmmmmStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage0CutData8 : List Cut := (bittt_node_rpmmpmmppmmmmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmmpmmppmmmmStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (486433) 500000)), ((mkRat (347) 500), (mkRat (488709) 500000)), ((mkRat (23787) 250000), (mkRat (311863) 1000000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (170817) 500000), (mkRat (756501) 1000000)), ((mkRat (125473) 1000000), (mkRat (269007) 500000)), ((mkRat (128633) 1000000), (mkRat (73013) 125000)), ((mkRat (374869) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (375703) 500000), (mkRat (881783) 1000000)), ((mkRat (469251) 1000000), (mkRat (110229) 125000)), ((mkRat (32049) 40000), 1), ((mkRat (84711) 200000), (mkRat (432421) 500000)), ((mkRat (43571) 125000), (mkRat (801693) 1000000))]
theorem bittt_node_rpmmpmmppmmmmStage0Cut8_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage0CutBox7 bittt_node_rpmmpmmppmmmmStage0CutData8 = some bittt_node_rpmmpmmppmmmmStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage0CutData9 : List Cut := (bittt_node_rpmmpmmppmmmmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmmpmmppmmmmStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (486433) 500000)), ((mkRat (347) 500), (mkRat (486433) 500000)), ((mkRat (95593) 1000000), (mkRat (311863) 1000000)), ((mkRat (23787) 250000), (mkRat (401003) 1000000)), ((mkRat (170817) 500000), (mkRat (756501) 1000000)), ((mkRat (125473) 1000000), (mkRat (269007) 500000)), ((mkRat (128633) 1000000), (mkRat (73013) 125000)), ((mkRat (374869) 1000000), (mkRat (907) 1000)), ((mkRat (1517) 2500), 1), ((mkRat (375703) 500000), (mkRat (881783) 1000000)), ((mkRat (469251) 1000000), (mkRat (110229) 125000)), ((mkRat (32049) 40000), 1), ((mkRat (215989) 500000), (mkRat (432421) 500000)), ((mkRat (43571) 125000), (mkRat (801693) 1000000))]
theorem bittt_node_rpmmpmmppmmmmStage0Cut9_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage0CutBox8 bittt_node_rpmmpmmppmmmmStage0CutData9 = some bittt_node_rpmmpmmppmmmmStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage0CutData10 : List Cut := (bittt_node_rpmmpmmppmmmmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmmpmmppmmmmStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (486433) 500000)), ((mkRat (347) 500), (mkRat (486433) 500000)), ((mkRat (95593) 1000000), (mkRat (61893) 200000)), ((mkRat (95593) 1000000), (mkRat (401003) 1000000)), ((mkRat (170817) 500000), (mkRat (756501) 1000000)), ((mkRat (125473) 1000000), (mkRat (269007) 500000)), ((mkRat (128633) 1000000), (mkRat (73013) 125000)), ((mkRat (374869) 1000000), (mkRat (907) 1000)), ((mkRat (1517) 2500), 1), ((mkRat (150401) 200000), (mkRat (881697) 1000000)), ((mkRat (469251) 1000000), (mkRat (220427) 250000)), ((mkRat (32049) 40000), 1), ((mkRat (215989) 500000), (mkRat (432421) 500000)), ((mkRat (43571) 125000), (mkRat (801693) 1000000))]
theorem bittt_node_rpmmpmmppmmmmStage0Cut10_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage0CutBox9 bittt_node_rpmmpmmppmmmmStage0CutData10 = some bittt_node_rpmmpmmppmmmmStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage0CutData11 : List Cut := (bittt_node_rpmmpmmppmmmmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmmpmmppmmmmStage0CutBox11 : Box := [((mkRat (347) 500), (mkRat (969031) 1000000)), ((mkRat (347) 500), (mkRat (486433) 500000)), ((mkRat (95593) 1000000), (mkRat (61893) 200000)), ((mkRat (95593) 1000000), (mkRat (401003) 1000000)), ((mkRat (170817) 500000), (mkRat (30037) 40000)), ((mkRat (125473) 1000000), (mkRat (10663) 20000)), ((mkRat (128633) 1000000), (mkRat (73013) 125000)), ((mkRat (374869) 1000000), (mkRat (907) 1000)), ((mkRat (1517) 2500), 1), ((mkRat (150401) 200000), (mkRat (881697) 1000000)), ((mkRat (2353) 5000), (mkRat (220427) 250000)), ((mkRat (805207) 1000000), 1), ((mkRat (215989) 500000), (mkRat (432421) 500000)), ((mkRat (43571) 125000), (mkRat (801693) 1000000))]
theorem bittt_node_rpmmpmmppmmmmStage0Cut11_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage0CutBox10 bittt_node_rpmmpmmppmmmmStage0CutData11 = some bittt_node_rpmmpmmppmmmmStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage0CutData12 : List Cut := (bittt_node_rpmmpmmppmmmmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmmpmmppmmmmStage0CutBox12 : Box := [((mkRat (347) 500), (mkRat (969031) 1000000)), ((mkRat (347) 500), (mkRat (486433) 500000)), ((mkRat (95593) 1000000), (mkRat (61893) 200000)), ((mkRat (95593) 1000000), (mkRat (401003) 1000000)), ((mkRat (341707) 1000000), (mkRat (30037) 40000)), ((mkRat (125657) 1000000), (mkRat (10663) 20000)), ((mkRat (64417) 500000), (mkRat (73013) 125000)), ((mkRat (374869) 1000000), (mkRat (907) 1000)), ((mkRat (1517) 2500), 1), ((mkRat (150401) 200000), (mkRat (881697) 1000000)), ((mkRat (2353) 5000), (mkRat (220427) 250000)), ((mkRat (805207) 1000000), 1), ((mkRat (215989) 500000), (mkRat (864083) 1000000)), ((mkRat (43571) 125000), (mkRat (20013) 25000))]
theorem bittt_node_rpmmpmmppmmmmStage0Cut12_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage0CutBox11 bittt_node_rpmmpmmppmmmmStage0CutData12 = some bittt_node_rpmmpmmppmmmmStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage0CutData13 : List Cut := (bittt_node_rpmmpmmppmmmmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmmpmmppmmmmStage0CutBox13 : Box := [((mkRat (347) 500), (mkRat (969031) 1000000)), ((mkRat (347) 500), (mkRat (969031) 1000000)), ((mkRat (95593) 1000000), (mkRat (61893) 200000)), ((mkRat (95593) 1000000), (mkRat (100177) 250000)), ((mkRat (341707) 1000000), (mkRat (30037) 40000)), ((mkRat (125657) 1000000), (mkRat (10663) 20000)), ((mkRat (64417) 500000), (mkRat (583909) 1000000)), ((mkRat (74989) 200000), (mkRat (907) 1000)), ((mkRat (1517) 2500), 1), ((mkRat (150401) 200000), (mkRat (881697) 1000000)), ((mkRat (2353) 5000), (mkRat (220427) 250000)), ((mkRat (805207) 1000000), 1), ((mkRat (215989) 500000), (mkRat (864083) 1000000)), ((mkRat (174781) 500000), (mkRat (20013) 25000))]
theorem bittt_node_rpmmpmmppmmmmStage0Cut13_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage0CutBox12 bittt_node_rpmmpmmppmmmmStage0CutData13 = some bittt_node_rpmmpmmppmmmmStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage0CutData14 : List Cut := (bittt_node_rpmmpmmppmmmmStage0.coordinate.updates.drop 65).take 2
def bittt_node_rpmmpmmppmmmmStage0CutBox14 : Box := [((mkRat (347) 500), (mkRat (969031) 1000000)), ((mkRat (347) 500), (mkRat (969031) 1000000)), ((mkRat (95593) 1000000), (mkRat (61893) 200000)), ((mkRat (95593) 1000000), (mkRat (100177) 250000)), ((mkRat (341707) 1000000), (mkRat (30037) 40000)), ((mkRat (125657) 1000000), (mkRat (10663) 20000)), ((mkRat (64417) 500000), (mkRat (583909) 1000000)), ((mkRat (74989) 200000), (mkRat (907) 1000)), ((mkRat (151881) 250000), 1), ((mkRat (150401) 200000), (mkRat (881697) 1000000)), ((mkRat (2353) 5000), (mkRat (220427) 250000)), ((mkRat (805207) 1000000), 1), ((mkRat (43369) 100000), (mkRat (864083) 1000000)), ((mkRat (174781) 500000), (mkRat (20013) 25000))]
theorem bittt_node_rpmmpmmppmmmmStage0Cut14_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage0CutBox13 bittt_node_rpmmpmmppmmmmStage0CutData14 = some bittt_node_rpmmpmmppmmmmStage0CutBox14 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0.coordinate.updates = some bittt_node_rpmmpmmppmmmmStage0.coordinate.final := by
  let chunks := bittt_node_rpmmpmmppmmmmStage0CutData1 ++ (bittt_node_rpmmpmmppmmmmStage0CutData2 ++ (bittt_node_rpmmpmmppmmmmStage0CutData3 ++ (bittt_node_rpmmpmmppmmmmStage0CutData4 ++ (bittt_node_rpmmpmmppmmmmStage0CutData5 ++ (bittt_node_rpmmpmmppmmmmStage0CutData6 ++ (bittt_node_rpmmpmmppmmmmStage0CutData7 ++ (bittt_node_rpmmpmmppmmmmStage0CutData8 ++ (bittt_node_rpmmpmmppmmmmStage0CutData9 ++ (bittt_node_rpmmpmmppmmmmStage0CutData10 ++ (bittt_node_rpmmpmmppmmmmStage0CutData11 ++ (bittt_node_rpmmpmmppmmmmStage0CutData12 ++ (bittt_node_rpmmpmmppmmmmStage0CutData13 ++ (bittt_node_rpmmpmmppmmmmStage0CutData14)))))))))))))
  have hUpdates : chunks = bittt_node_rpmmpmmppmmmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmmpmmppmmmmStage0CutBox14 = bittt_node_rpmmpmmppmmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmmpmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage0Input updates = some bittt_node_rpmmpmmppmmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmmpmmppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmmpmmppmmmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmStage0Cut13_checked (bittt_node_rpmmpmmppmmmmStage0Cut14_checked)))))))))))))))

theorem bittt_node_rpmmpmmppmmmmStage0Coordinate_checked :
    bittt_node_rpmmpmmppmmmmStage0.coordinate.check .bittt bittt_node_rpmmpmmppmmmmStage0Input bittt_node_rpmmpmmppmmmmStage0Facts5 bittt_node_rpmmpmmppmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmmppmmmmStage0Factors_checked bittt_node_rpmmpmmppmmmmStage0Cuts_checked

theorem bittt_node_rpmmpmmppmmmmStage0_checked : bittt_node_rpmmpmmppmmmmStage0.check .bittt bittt_node_rpmmpmmppmmmmStage0Input (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmmppmmmmStage0Signs_checked bittt_node_rpmmpmmppmmmmStage0Area_checked (bittt_node_rpmmpmmppmmmmStage0Records_eq ▸ bittt_node_rpmmpmmppmmmmStage0Coordinate_checked)

def bittt_node_rpmmpmmppmmmmStage1Input : Box := [((mkRat (347) 500), (mkRat (969031) 1000000)), ((mkRat (347) 500), (mkRat (969031) 1000000)), ((mkRat (95593) 1000000), (mkRat (61893) 200000)), ((mkRat (95593) 1000000), (mkRat (100177) 250000)), ((mkRat (341707) 1000000), (mkRat (30037) 40000)), ((mkRat (125657) 1000000), (mkRat (10663) 20000)), ((mkRat (64417) 500000), (mkRat (583909) 1000000)), ((mkRat (74989) 200000), (mkRat (907) 1000)), ((mkRat (151881) 250000), 1), ((mkRat (150401) 200000), (mkRat (881697) 1000000)), ((mkRat (2353) 5000), (mkRat (220427) 250000)), ((mkRat (805207) 1000000), 1), ((mkRat (43369) 100000), (mkRat (864083) 1000000)), ((mkRat (174781) 500000), (mkRat (20013) 25000))]

def bittt_node_rpmmpmmppmmmmStage1Facts0 : List SFact := (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))

def bittt_node_rpmmpmmppmmmmStage1SignData1 : List SignStep := (bittt_node_rpmmpmmppmmmmStage1.signs.drop 0).take 8
def bittt_node_rpmmpmmppmmmmStage1Facts1 : List SFact := bittt_node_rpmmpmmppmmmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmStage1Facts0
theorem bittt_node_rpmmpmmppmmmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts0 bittt_node_rpmmpmmppmmmmStage1SignData1 = some bittt_node_rpmmpmmppmmmmStage1Facts1 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage1SignData2 : List SignStep := (bittt_node_rpmmpmmppmmmmStage1.signs.drop 8).take 8
def bittt_node_rpmmpmmppmmmmStage1Facts2 : List SFact := bittt_node_rpmmpmmppmmmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmStage1Facts1
theorem bittt_node_rpmmpmmppmmmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts1 bittt_node_rpmmpmmppmmmmStage1SignData2 = some bittt_node_rpmmpmmppmmmmStage1Facts2 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage1SignData3 : List SignStep := (bittt_node_rpmmpmmppmmmmStage1.signs.drop 16).take 8
def bittt_node_rpmmpmmppmmmmStage1Facts3 : List SFact := bittt_node_rpmmpmmppmmmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmStage1Facts2
theorem bittt_node_rpmmpmmppmmmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts2 bittt_node_rpmmpmmppmmmmStage1SignData3 = some bittt_node_rpmmpmmppmmmmStage1Facts3 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage1SignData4 : List SignStep := (bittt_node_rpmmpmmppmmmmStage1.signs.drop 24).take 8
def bittt_node_rpmmpmmppmmmmStage1Facts4 : List SFact := bittt_node_rpmmpmmppmmmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmStage1Facts3
theorem bittt_node_rpmmpmmppmmmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts3 bittt_node_rpmmpmmppmmmmStage1SignData4 = some bittt_node_rpmmpmmppmmmmStage1Facts4 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage1SignData5 : List SignStep := (bittt_node_rpmmpmmppmmmmStage1.signs.drop 32).take 8
def bittt_node_rpmmpmmppmmmmStage1Facts5 : List SFact := bittt_node_rpmmpmmppmmmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmStage1Facts4
theorem bittt_node_rpmmpmmppmmmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts4 bittt_node_rpmmpmmppmmmmStage1SignData5 = some bittt_node_rpmmpmmppmmmmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts0 bittt_node_rpmmpmmppmmmmStage1.signs = some bittt_node_rpmmpmmppmmmmStage1Facts5 := by
  let chunks := bittt_node_rpmmpmmppmmmmStage1SignData1 ++ (bittt_node_rpmmpmmppmmmmStage1SignData2 ++ (bittt_node_rpmmpmmppmmmmStage1SignData3 ++ (bittt_node_rpmmpmmppmmmmStage1SignData4 ++ (bittt_node_rpmmpmmppmmmmStage1SignData5))))
  have hSteps : chunks = bittt_node_rpmmpmmppmmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts0 steps = some bittt_node_rpmmpmmppmmmmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rpmmpmmppmmmmStage1Signs1_checked (replaySigns_compose bittt_node_rpmmpmmppmmmmStage1Signs2_checked (replaySigns_compose bittt_node_rpmmpmmppmmmmStage1Signs3_checked (replaySigns_compose bittt_node_rpmmpmmppmmmmStage1Signs4_checked (bittt_node_rpmmpmmppmmmmStage1Signs5_checked)))))

theorem bittt_node_rpmmpmmppmmmmStage1Seeds0_checked :
    (listSlice bittt_node_rpmmpmmppmmmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage1Seeds1_checked :
    (listSlice bittt_node_rpmmpmmppmmmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage1Seeds2_checked :
    (listSlice bittt_node_rpmmpmmppmmmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage1Seeds3_checked :
    (listSlice bittt_node_rpmmpmmppmmmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage1Seeds4_checked :
    (listSlice bittt_node_rpmmpmmppmmmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage1Seeds5_checked :
    (listSlice bittt_node_rpmmpmmppmmmmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage1Seeds6_checked :
    (listSlice bittt_node_rpmmpmmppmmmmStage1.area.seeds (48,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage1Seeds_checked : bittt_node_rpmmpmmppmmmmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmmStage1Seeds0_checked, bittt_node_rpmmpmmppmmmmStage1Seeds1_checked, bittt_node_rpmmpmmppmmmmStage1Seeds2_checked, bittt_node_rpmmpmmppmmmmStage1Seeds3_checked, bittt_node_rpmmpmmppmmmmStage1Seeds4_checked, bittt_node_rpmmpmmppmmmmStage1Seeds5_checked, bittt_node_rpmmpmmppmmmmStage1Seeds6_checked]

def bittt_node_rpmmpmmppmmmmStage1Records : Array Endpoint := #[⟨12, true, ((mkRat (120409) 250000))⟩,
    ⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (52702707) 125000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43799744939) 50000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (279) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (189202333719) 500000000000))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (939021078961) 1000000000000))⟩,
    ⟨13, false, ((mkRat (969031) 1000000))⟩,
    ⟨14, false, ((mkRat (97074618487) 250000000000))⟩,
    ⟨17, false, ((mkRat (969031) 1000000))⟩,
    ⟨23, false, ((mkRat (59976235683) 200000000000))⟩,
    ⟨24, false, ((mkRat (969031) 1000000))⟩,
    ⟨34, false, ((mkRat (990861978351) 1000000000000))⟩,
    ⟨37, false, ((mkRat (205905489567) 250000000000))⟩,
    ⟨38, false, ((mkRat (4775069671) 5000000000))⟩,
    ⟨45, false, ((mkRat (738913070399) 1000000000000))⟩,
    ⟨124, false, ((mkRat (287307419) 500000000))⟩,
    ⟨128, false, ((mkRat (454214419) 500000000))⟩,
    ⟨134, false, ((mkRat (136446618039) 250000000000))⟩,
    ⟨137, false, ((mkRat (98263) 125000))⟩,
    ⟨145, false, ((mkRat (114380659211) 250000000000))⟩,
    ⟨347, false, ((mkRat (88869745041) 125000000000))⟩,
    ⟨39, false, ((mkRat (318811) 500000))⟩,
    ⟨16, true, ((mkRat (93003) 1000000))⟩,
    ⟨245, true, ((mkRat (19273) 200000))⟩,
    ⟨234, true, ((mkRat (35333) 250000))⟩,
    ⟨347, true, ((mkRat (288051) 1000000))⟩,
    ⟨379, true, ((mkRat (94751) 1000000))⟩,
    ⟨345, true, ((mkRat (31951) 250000))⟩,
    ⟨246, true, ((mkRat (3979) 40000))⟩,
    ⟨346, true, ((mkRat (63169) 500000))⟩,
    ⟨78, true, ((mkRat (131983) 1000000))⟩,
    ⟨245, true, ((mkRat (137623) 1000000))⟩,
    ⟨56, true, ((mkRat (69079) 500000))⟩,
    ⟨67, true, ((mkRat (101557) 1000000))⟩,
    ⟨489, true, ((mkRat (95103) 1000000))⟩,
    ⟨356, true, ((mkRat (56573) 500000))⟩,
    ⟨479, true, ((mkRat (28031) 200000))⟩,
    ⟨26, false, ((mkRat (194139) 250000))⟩,
    ⟨47, true, ((mkRat (340423) 1000000))⟩,
    ⟨36, true, ((mkRat (21519) 62500))⟩,
    ⟨39, false, ((mkRat (635871) 1000000))⟩,
    ⟨45, true, ((mkRat (162079) 500000))⟩,
    ⟨347, true, ((mkRat (163953) 500000))⟩,
    ⟨348, true, ((mkRat (281103) 1000000))⟩,
    ⟨468, true, ((mkRat (2217) 20000))⟩,
    ⟨359, true, ((mkRat (23883) 200000))⟩,
    ⟨345, true, ((mkRat (6837) 31250))⟩,
    ⟨25, true, ((mkRat (95561) 1000000))⟩,
    ⟨45, false, ((mkRat (339539) 500000))⟩,
    ⟨578, true, ((mkRat (101607) 1000000))⟩,
    ⟨678, true, ((mkRat (9797) 100000))⟩,
    ⟨489, true, ((mkRat (135637) 1000000))⟩,
    ⟨689, true, ((mkRat (23137) 200000))⟩,
    ⟨246, true, ((mkRat (113891) 1000000))⟩,
    ⟨346, true, ((mkRat (14993) 100000))⟩,
    ⟨369, true, ((mkRat (12209) 100000))⟩,
    ⟨678, true, ((mkRat (99517) 1000000))⟩,
    ⟨36, true, ((mkRat (187161) 500000))⟩,
    ⟨26, false, ((mkRat (38107) 50000))⟩,
    ⟨39, true, ((mkRat (61083) 200000))⟩,
    ⟨48, true, ((mkRat (5937) 20000))⟩,
    ⟨124, true, ((mkRat (299891) 1000000))⟩,
    ⟨348, true, ((mkRat (321637) 1000000))⟩,
    ⟨368, true, ((mkRat (13231) 40000))⟩,
    ⟨16, true, ((mkRat (10027) 100000))⟩,
    ⟨67, true, ((mkRat (119313) 1000000))⟩,
    ⟨234, true, ((mkRat (141721) 1000000))⟩,
    ⟨379, true, ((mkRat (97323) 1000000))⟩,
    ⟨78, true, ((mkRat (8457) 62500))⟩,
    ⟨245, true, ((mkRat (34907) 250000))⟩,
    ⟨56, true, ((mkRat (145467) 1000000))⟩,
    ⟨479, true, ((mkRat (146877) 1000000))⟩,
    ⟨47, true, ((mkRat (190139) 500000))⟩,
    ⟨39, false, ((mkRat (633299) 1000000))⟩,
    ⟨45, true, ((mkRat (331467) 1000000))⟩,
    ⟨347, true, ((mkRat (843) 2500))⟩,
    ⟨468, true, ((mkRat (112563) 1000000))⟩,
    ⟨359, true, ((mkRat (61803) 500000))⟩,
    ⟨345, true, ((mkRat (232349) 1000000))⟩,
    ⟨25, true, ((mkRat (96247) 1000000))⟩,
    ⟨45, false, ((mkRat (665513) 1000000))⟩,
    ⟨489, true, ((mkRat (17863) 125000))⟩,
    ⟨689, true, ((mkRat (24453) 200000))⟩,
    ⟨246, true, ((mkRat (29123) 250000))⟩,
    ⟨346, true, ((mkRat (154881) 1000000))⟩,
    ⟨369, true, ((mkRat (1587) 12500))⟩,
    ⟨26, false, ((mkRat (759539) 1000000))⟩,
    ⟨39, true, ((mkRat (154803) 500000))⟩,
    ⟨48, true, ((mkRat (298563) 1000000))⟩,
    ⟨124, true, ((mkRat (75623) 250000))⟩,
    ⟨348, true, ((mkRat (41113) 125000))⟩,
    ⟨368, true, ((mkRat (13689) 40000))⟩,
    ⟨67, true, ((mkRat (60309) 500000))⟩,
    ⟨234, true, ((mkRat (17787) 125000))⟩,
    ⟨379, true, ((mkRat (97731) 1000000))⟩,
    ⟨78, true, ((mkRat (5621) 40000))⟩,
    ⟨245, true, ((mkRat (69939) 500000))⟩,
    ⟨56, true, ((mkRat (2933) 20000))⟩,
    ⟨479, true, ((mkRat (147887) 1000000))⟩,
    ⟨47, true, ((mkRat (97393) 250000))⟩,
    ⟨39, false, ((mkRat (632891) 1000000))⟩,
    ⟨45, true, ((mkRat (6653) 20000))⟩,
    ⟨347, true, ((mkRat (169309) 500000))⟩,
    ⟨468, true, ((mkRat (14091) 125000))⟩,
    ⟨359, true, ((mkRat (62133) 500000))⟩,
    ⟨345, true, ((mkRat (116863) 500000))⟩,
    ⟨25, true, ((mkRat (48179) 500000))⟩,
    ⟨45, false, ((mkRat (83017) 125000))⟩,
    ⟨145, false, ((mkRat (114353) 250000))⟩,
    ⟨578, true, ((mkRat (10421) 100000))⟩,
    ⟨26, false, ((mkRat (377379) 500000))⟩,
    ⟨678, true, ((mkRat (25107) 250000))⟩,
    ⟨489, true, ((mkRat (144029) 1000000))⟩,
    ⟨689, true, ((mkRat (123933) 1000000))⟩,
    ⟨246, true, ((mkRat (116769) 1000000))⟩,
    ⟨346, true, ((mkRat (31079) 200000))⟩,
    ⟨369, true, ((mkRat (127709) 1000000))⟩,
    ⟨678, true, ((mkRat (12653) 125000))⟩,
    ⟨36, true, ((mkRat (37439) 100000))⟩,
    ⟨39, true, ((mkRat (155133) 500000))⟩,
    ⟨48, true, ((mkRat (37341) 125000))⟩,
    ⟨124, true, ((mkRat (302769) 1000000))⟩,
    ⟨348, true, ((mkRat (330029) 1000000))⟩,
    ⟨368, true, ((mkRat (172321) 500000))⟩,
    ⟨16, true, ((mkRat (25069) 250000))⟩,
    ⟨67, true, ((mkRat (122671) 1000000))⟩,
    ⟨234, true, ((mkRat (35597) 250000))⟩,
    ⟨379, true, ((mkRat (24449) 250000))⟩,
    ⟨78, true, ((mkRat (141741) 1000000))⟩,
    ⟨245, true, ((mkRat (2186) 15625))⟩,
    ⟨56, true, ((mkRat (73421) 500000))⟩,
    ⟨479, true, ((mkRat (74017) 500000))⟩,
    ⟨47, true, ((mkRat (39099) 100000))⟩,
    ⟨39, false, ((mkRat (316413) 500000))⟩,
    ⟨45, true, ((mkRat (166421) 500000))⟩,
    ⟨347, true, ((mkRat (33883) 100000))⟩,
    ⟨468, true, ((mkRat (14093) 125000))⟩,
    ⟨359, true, ((mkRat (124367) 1000000))⟩,
    ⟨345, true, ((mkRat (117221) 500000))⟩,
    ⟨25, true, ((mkRat (96377) 1000000))⟩,
    ⟨45, false, ((mkRat (33171) 50000))⟩,
    ⟨145, false, ((mkRat (228649) 500000))⟩,
    ⟨578, true, ((mkRat (26133) 250000))⟩,
    ⟨26, false, ((mkRat (150851) 200000))⟩,
    ⟨489, true, ((mkRat (2253) 15625))⟩,
    ⟨689, true, ((mkRat (3891) 31250))⟩,
    ⟨246, true, ((mkRat (58449) 500000))⟩,
    ⟨346, true, ((mkRat (9729) 62500))⟩,
    ⟨369, true, ((mkRat (63927) 500000))⟩,
    ⟨678, true, ((mkRat (101449) 1000000))⟩,
    ⟨36, true, ((mkRat (18723) 50000))⟩,
    ⟨39, true, ((mkRat (310367) 1000000))⟩,
    ⟨48, true, ((mkRat (37343) 125000))⟩,
    ⟨124, true, ((mkRat (151449) 500000))⟩,
    ⟨348, true, ((mkRat (20637) 62500))⟩,
    ⟨368, true, ((mkRat (172683) 500000))⟩,
    ⟨16, true, ((mkRat (100283) 1000000))⟩,
    ⟨67, true, ((mkRat (61579) 500000))⟩,
    ⟨234, true, ((mkRat (142403) 1000000))⟩,
    ⟨379, true, ((mkRat (48903) 500000))⟩,
    ⟨78, true, ((mkRat (70963) 500000))⟩,
    ⟨245, true, ((mkRat (139917) 1000000))⟩,
    ⟨56, true, ((mkRat (146873) 1000000))⟩,
    ⟨479, true, ((mkRat (74027) 500000))⟩,
    ⟨47, true, ((mkRat (195601) 500000))⟩,
    ⟨39, false, ((mkRat (39551) 62500))⟩,
    ⟨45, true, ((mkRat (332873) 1000000))⟩,
    ⟨347, true, ((mkRat (16943) 50000))⟩,
    ⟨468, true, ((mkRat (22549) 200000))⟩,
    ⟨359, true, ((mkRat (24877) 200000))⟩,
    ⟨345, true, ((mkRat (234549) 1000000))⟩,
    ⟨25, true, ((mkRat (96379) 1000000))⟩,
    ⟨45, false, ((mkRat (663313) 1000000))⟩,
    ⟨145, false, ((mkRat (457281) 1000000))⟩,
    ⟨578, true, ((mkRat (104581) 1000000))⟩,
    ⟨26, false, ((mkRat (94249) 125000))⟩,
    ⟨489, true, ((mkRat (28843) 200000))⟩,
    ⟨689, true, ((mkRat (124679) 1000000))⟩,
    ⟨246, true, ((mkRat (116919) 1000000))⟩,
    ⟨346, true, ((mkRat (19463) 125000))⟩,
    ⟨369, true, ((mkRat (31969) 250000))⟩,
    ⟨678, true, ((mkRat (101483) 1000000))⟩,
    ⟨36, true, ((mkRat (374471) 1000000))⟩,
    ⟨39, true, ((mkRat (62077) 200000))⟩,
    ⟨48, true, ((mkRat (59749) 200000))⟩,
    ⟨124, true, ((mkRat (302919) 1000000))⟩,
    ⟨348, true, ((mkRat (66043) 200000))⟩,
    ⟨368, true, ((mkRat (69111) 200000))⟩,
    ⟨234, true, ((mkRat (28481) 200000))⟩,
    ⟨379, true, ((mkRat (97807) 1000000))⟩,
    ⟨78, true, ((mkRat (70977) 500000))⟩,
    ⟨245, true, ((mkRat (139919) 1000000))⟩,
    ⟨56, true, ((mkRat (73439) 500000))⟩,
    ⟨479, true, ((mkRat (148057) 1000000))⟩,
    ⟨47, true, ((mkRat (6113) 15625))⟩,
    ⟨45, true, ((mkRat (166439) 500000))⟩,
    ⟨347, true, ((mkRat (21179) 62500))⟩,
    ⟨359, true, ((mkRat (31097) 250000))⟩,
    ⟨345, true, ((mkRat (58647) 250000))⟩,
    ⟨25, true, ((mkRat (4819) 50000))⟩,
    ⟨45, false, ((mkRat (331637) 500000))⟩,
    ⟨145, false, ((mkRat (18291) 40000))⟩,
    ⟨578, true, ((mkRat (104589) 1000000))⟩,
    ⟨26, false, ((mkRat (753953) 1000000))⟩,
    ⟨689, true, ((mkRat (62357) 500000))⟩,
    ⟨346, true, ((mkRat (77859) 500000))⟩,
    ⟨369, true, ((mkRat (127881) 1000000))⟩,
    ⟨678, true, ((mkRat (6343) 62500))⟩,
    ⟨36, true, ((mkRat (14979) 40000))⟩,
    ⟨39, true, ((mkRat (77597) 250000))⟩,
    ⟨368, true, ((mkRat (69119) 200000))⟩,
    ⟨379, true, ((mkRat (6113) 62500))⟩,
    ⟨78, true, ((mkRat (70979) 500000))⟩,
    ⟨47, true, ((mkRat (97809) 250000))⟩,
    ⟨39, false, ((mkRat (316407) 500000))⟩,
    ⟨345, true, ((mkRat (46919) 200000))⟩,
    ⟨45, false, ((mkRat (663267) 1000000))⟩,
    ⟨578, true, ((mkRat (104591) 1000000))⟩,
    ⟨26, false, ((mkRat (753939) 1000000))⟩,
    ⟨689, true, ((mkRat (1559) 12500))⟩,
    ⟨346, true, ((mkRat (155721) 1000000))⟩,
    ⟨369, true, ((mkRat (63941) 500000))⟩,
    ⟨678, true, ((mkRat (101489) 1000000))⟩,
    ⟨368, true, ((mkRat (172801) 500000))⟩,
    ⟨234, true, ((mkRat (71203) 500000))⟩,
    ⟨78, true, ((mkRat (141959) 1000000))⟩,
    ⟨345, true, ((mkRat (234597) 1000000))⟩,
    ⟨45, false, ((mkRat (132653) 200000))⟩,
    ⟨689, true, ((mkRat (124721) 1000000))⟩,
    ⟨246, true, ((mkRat (1827) 15625))⟩,
    ⟨678, true, ((mkRat (10149) 100000))⟩,
    ⟨124, true, ((mkRat (18933) 62500))⟩,
    ⟨368, true, ((mkRat (345603) 1000000))⟩,
    ⟨245, true, ((mkRat (1749) 12500))⟩,
    ⟨359, true, ((mkRat (124389) 1000000))⟩,
    ⟨689, true, ((mkRat (62361) 500000))⟩,
    ⟨39, true, ((mkRat (310389) 1000000))⟩,
    ⟨368, true, ((mkRat (86401) 250000))⟩]
theorem bittt_node_rpmmpmmppmmmmStage1Records_eq : bittt_node_rpmmpmmppmmmmStage1Records = bittt_node_rpmmpmmppmmmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmmppmmmmStage1Area0_checked :
    bittt_node_rpmmpmmppmmmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts5 bittt_node_rpmmpmmppmmmmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage1Area1_checked :
    bittt_node_rpmmpmmppmmmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts5 bittt_node_rpmmpmmppmmmmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage1Area2_checked :
    bittt_node_rpmmpmmppmmmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts5 bittt_node_rpmmpmmppmmmmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage1Area3_checked :
    bittt_node_rpmmpmmppmmmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts5 bittt_node_rpmmpmmppmmmmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage1Area4_checked :
    bittt_node_rpmmpmmppmmmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts5 bittt_node_rpmmpmmppmmmmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage1Area5_checked :
    bittt_node_rpmmpmmppmmmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts5 bittt_node_rpmmpmmppmmmmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage1Area6_checked :
    bittt_node_rpmmpmmppmmmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts5 bittt_node_rpmmpmmppmmmmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage1Area7_checked :
    bittt_node_rpmmpmmppmmmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts5 bittt_node_rpmmpmmppmmmmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage1Area8_checked :
    bittt_node_rpmmpmmppmmmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts5 bittt_node_rpmmpmmppmmmmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage1Area9_checked :
    bittt_node_rpmmpmmppmmmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts5 bittt_node_rpmmpmmppmmmmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage1Area10_checked :
    bittt_node_rpmmpmmppmmmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts5 bittt_node_rpmmpmmppmmmmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage1Area11_checked :
    bittt_node_rpmmpmmppmmmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts5 bittt_node_rpmmpmmppmmmmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage1Area12_checked :
    bittt_node_rpmmpmmppmmmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts5 bittt_node_rpmmpmmppmmmmStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage1Area13_checked :
    bittt_node_rpmmpmmppmmmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts5 bittt_node_rpmmpmmppmmmmStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage1Area14_checked :
    bittt_node_rpmmpmmppmmmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts5 bittt_node_rpmmpmmppmmmmStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage1Area15_checked :
    bittt_node_rpmmpmmppmmmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts5 bittt_node_rpmmpmmppmmmmStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage1Area16_checked :
    bittt_node_rpmmpmmppmmmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts5 bittt_node_rpmmpmmppmmmmStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage1Area17_checked :
    bittt_node_rpmmpmmppmmmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts5 bittt_node_rpmmpmmppmmmmStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage1Area18_checked :
    bittt_node_rpmmpmmppmmmmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts5 bittt_node_rpmmpmmppmmmmStage1Records (216,1) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage1Area_checked :
    bittt_node_rpmmpmmppmmmmStage1.area.check .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmmppmmmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 1)] bittt_node_rpmmpmmppmmmmStage1Records_eq (by decide +kernel) bittt_node_rpmmpmmppmmmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmmStage1Area0_checked, bittt_node_rpmmpmmppmmmmStage1Area1_checked, bittt_node_rpmmpmmppmmmmStage1Area2_checked, bittt_node_rpmmpmmppmmmmStage1Area3_checked, bittt_node_rpmmpmmppmmmmStage1Area4_checked, bittt_node_rpmmpmmppmmmmStage1Area5_checked, bittt_node_rpmmpmmppmmmmStage1Area6_checked, bittt_node_rpmmpmmppmmmmStage1Area7_checked, bittt_node_rpmmpmmppmmmmStage1Area8_checked, bittt_node_rpmmpmmppmmmmStage1Area9_checked, bittt_node_rpmmpmmppmmmmStage1Area10_checked, bittt_node_rpmmpmmppmmmmStage1Area11_checked, bittt_node_rpmmpmmppmmmmStage1Area12_checked, bittt_node_rpmmpmmppmmmmStage1Area13_checked, bittt_node_rpmmpmmppmmmmStage1Area14_checked, bittt_node_rpmmpmmppmmmmStage1Area15_checked, bittt_node_rpmmpmmppmmmmStage1Area16_checked, bittt_node_rpmmpmmppmmmmStage1Area17_checked, bittt_node_rpmmpmmppmmmmStage1Area18_checked]

theorem bittt_node_rpmmpmmppmmmmStage1Factors0_checked :
    (listSlice bittt_node_rpmmpmmppmmmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts5 bittt_node_rpmmpmmppmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage1Factors1_checked :
    (listSlice bittt_node_rpmmpmmppmmmmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts5 bittt_node_rpmmpmmppmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage1Factors2_checked :
    (listSlice bittt_node_rpmmpmmppmmmmStage1.coordinate.factors (16,6)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts5 bittt_node_rpmmpmmppmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage1Factors_checked : bittt_node_rpmmpmmppmmmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts5 bittt_node_rpmmpmmppmmmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmmStage1Factors0_checked, bittt_node_rpmmpmmppmmmmStage1Factors1_checked, bittt_node_rpmmpmmppmmmmStage1Factors2_checked]

def bittt_node_rpmmpmmppmmmmStage1CutData1 : List Cut := (bittt_node_rpmmpmmppmmmmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmmpmmppmmmmStage1CutBox1 : Box := [((mkRat (347) 500), (mkRat (969031) 1000000)), ((mkRat (347) 500), (mkRat (969031) 1000000)), ((mkRat (23993) 250000), (mkRat (61791) 200000)), ((mkRat (23993) 250000), (mkRat (100177) 250000)), ((mkRat (341707) 1000000), (mkRat (30037) 40000)), ((mkRat (125657) 1000000), (mkRat (10663) 20000)), ((mkRat (64417) 500000), (mkRat (583909) 1000000)), ((mkRat (74989) 200000), (mkRat (907) 1000)), ((mkRat (151881) 250000), 1), ((mkRat (150461) 200000), (mkRat (881697) 1000000)), ((mkRat (2353) 5000), (mkRat (440819) 500000)), ((mkRat (805207) 1000000), 1), ((mkRat (43369) 100000), (mkRat (864083) 1000000)), ((mkRat (174781) 500000), (mkRat (20013) 25000))]
theorem bittt_node_rpmmpmmppmmmmStage1Cut1_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1CutData1 = some bittt_node_rpmmpmmppmmmmStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage1CutData2 : List Cut := (bittt_node_rpmmpmmppmmmmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmmpmmppmmmmStage1CutBox2 : Box := [((mkRat (347) 500), (mkRat (966933) 1000000)), ((mkRat (347) 500), (mkRat (969031) 1000000)), ((mkRat (23993) 250000), (mkRat (61791) 200000)), ((mkRat (23993) 250000), (mkRat (100177) 250000)), ((mkRat (341707) 1000000), (mkRat (746921) 1000000)), ((mkRat (125657) 1000000), (mkRat (10663) 20000)), ((mkRat (64417) 500000), (mkRat (583909) 1000000)), ((mkRat (74989) 200000), (mkRat (907) 1000)), ((mkRat (151881) 250000), 1), ((mkRat (150461) 200000), (mkRat (88163) 100000)), ((mkRat (471433) 1000000), (mkRat (440819) 500000)), ((mkRat (403799) 500000), 1), ((mkRat (43369) 100000), (mkRat (864083) 1000000)), ((mkRat (174781) 500000), (mkRat (20013) 25000))]
theorem bittt_node_rpmmpmmppmmmmStage1Cut2_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage1CutBox1 bittt_node_rpmmpmmppmmmmStage1CutData2 = some bittt_node_rpmmpmmppmmmmStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage1CutData3 : List Cut := (bittt_node_rpmmpmmppmmmmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmmpmmppmmmmStage1CutBox3 : Box := [((mkRat (347) 500), (mkRat (966933) 1000000)), ((mkRat (347) 500), (mkRat (969031) 1000000)), ((mkRat (23993) 250000), (mkRat (61791) 200000)), ((mkRat (23993) 250000), (mkRat (100177) 250000)), ((mkRat (341707) 1000000), (mkRat (746921) 1000000)), ((mkRat (62897) 500000), (mkRat (264997) 500000)), ((mkRat (64417) 500000), (mkRat (583909) 1000000)), ((mkRat (74989) 200000), (mkRat (27323) 31250)), ((mkRat (151881) 250000), 1), ((mkRat (150461) 200000), (mkRat (88163) 100000)), ((mkRat (471433) 1000000), (mkRat (440819) 500000)), ((mkRat (403799) 500000), 1), ((mkRat (43369) 100000), (mkRat (431963) 500000)), ((mkRat (174781) 500000), (mkRat (396003) 500000))]
theorem bittt_node_rpmmpmmppmmmmStage1Cut3_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage1CutBox2 bittt_node_rpmmpmmppmmmmStage1CutData3 = some bittt_node_rpmmpmmppmmmmStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage1CutData4 : List Cut := (bittt_node_rpmmpmmppmmmmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmmpmmppmmmmStage1CutBox4 : Box := [((mkRat (347) 500), (mkRat (966933) 1000000)), ((mkRat (347) 500), (mkRat (969031) 1000000)), ((mkRat (23993) 250000), (mkRat (61791) 200000)), ((mkRat (23993) 250000), (mkRat (100177) 250000)), ((mkRat (6899) 20000), (mkRat (746921) 1000000)), ((mkRat (62897) 500000), (mkRat (264997) 500000)), ((mkRat (16123) 125000), (mkRat (579623) 1000000)), ((mkRat (386853) 1000000), (mkRat (27323) 31250)), ((mkRat (151881) 250000), 1), ((mkRat (150461) 200000), (mkRat (88163) 100000)), ((mkRat (471433) 1000000), (mkRat (440819) 500000)), ((mkRat (403799) 500000), 1), ((mkRat (43369) 100000), (mkRat (431963) 500000)), ((mkRat (352011) 1000000), (mkRat (396003) 500000))]
theorem bittt_node_rpmmpmmppmmmmStage1Cut4_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage1CutBox3 bittt_node_rpmmpmmppmmmmStage1CutData4 = some bittt_node_rpmmpmmppmmmmStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage1CutData5 : List Cut := (bittt_node_rpmmpmmppmmmmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmmpmmppmmmmStage1CutBox5 : Box := [((mkRat (347) 500), (mkRat (966933) 1000000)), ((mkRat (347) 500), (mkRat (966933) 1000000)), ((mkRat (23993) 250000), (mkRat (61791) 200000)), ((mkRat (23993) 250000), (mkRat (400457) 1000000)), ((mkRat (6899) 20000), (mkRat (746921) 1000000)), ((mkRat (62897) 500000), (mkRat (264997) 500000)), ((mkRat (16123) 125000), (mkRat (579623) 1000000)), ((mkRat (386853) 1000000), (mkRat (862931) 1000000)), ((mkRat (121627) 200000), 1), ((mkRat (150461) 200000), (mkRat (88163) 100000)), ((mkRat (471433) 1000000), (mkRat (440819) 500000)), ((mkRat (403799) 500000), 1), ((mkRat (440631) 1000000), (mkRat (431963) 500000)), ((mkRat (352011) 1000000), (mkRat (396003) 500000))]
theorem bittt_node_rpmmpmmppmmmmStage1Cut5_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage1CutBox4 bittt_node_rpmmpmmppmmmmStage1CutData5 = some bittt_node_rpmmpmmppmmmmStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage1CutData6 : List Cut := (bittt_node_rpmmpmmppmmmmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmmpmmppmmmmStage1CutBox6 : Box := [((mkRat (347) 500), (mkRat (966933) 1000000)), ((mkRat (347) 500), (mkRat (966933) 1000000)), ((mkRat (4809) 50000), (mkRat (154267) 500000)), ((mkRat (4809) 50000), (mkRat (400457) 1000000)), ((mkRat (6899) 20000), (mkRat (746921) 1000000)), ((mkRat (62897) 500000), (mkRat (264997) 500000)), ((mkRat (16123) 125000), (mkRat (579623) 1000000)), ((mkRat (386853) 1000000), (mkRat (862931) 1000000)), ((mkRat (121627) 200000), 1), ((mkRat (75249) 100000), (mkRat (88163) 100000)), ((mkRat (471433) 1000000), (mkRat (881597) 1000000)), ((mkRat (403799) 500000), 1), ((mkRat (440631) 1000000), (mkRat (431963) 500000)), ((mkRat (352011) 1000000), (mkRat (396003) 500000))]
theorem bittt_node_rpmmpmmppmmmmStage1Cut6_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage1CutBox5 bittt_node_rpmmpmmppmmmmStage1CutData6 = some bittt_node_rpmmpmmppmmmmStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage1CutData7 : List Cut := (bittt_node_rpmmpmmppmmmmStage1.coordinate.updates.drop 30).take 5
def bittt_node_rpmmpmmppmmmmStage1CutBox7 : Box := [((mkRat (347) 500), (mkRat (965691) 1000000)), ((mkRat (347) 500), (mkRat (966933) 1000000)), ((mkRat (4809) 50000), (mkRat (154267) 500000)), ((mkRat (4809) 50000), (mkRat (400457) 1000000)), ((mkRat (6899) 20000), (mkRat (372337) 500000)), ((mkRat (62897) 500000), (mkRat (264997) 500000)), ((mkRat (16123) 125000), (mkRat (579623) 1000000)), ((mkRat (386853) 1000000), (mkRat (862931) 1000000)), ((mkRat (121627) 200000), 1), ((mkRat (75249) 100000), (mkRat (110199) 125000)), ((mkRat (235961) 500000), (mkRat (881597) 1000000)), ((mkRat (808987) 1000000), 1), ((mkRat (440631) 1000000), (mkRat (431963) 500000)), ((mkRat (352011) 1000000), (mkRat (396003) 500000))]
theorem bittt_node_rpmmpmmppmmmmStage1Cut7_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage1CutBox6 bittt_node_rpmmpmmppmmmmStage1CutData7 = some bittt_node_rpmmpmmppmmmmStage1CutBox7 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage1CutData8 : List Cut := (bittt_node_rpmmpmmppmmmmStage1.coordinate.updates.drop 35).take 5
def bittt_node_rpmmpmmppmmmmStage1CutBox8 : Box := [((mkRat (347) 500), (mkRat (965691) 1000000)), ((mkRat (347) 500), (mkRat (966933) 1000000)), ((mkRat (4809) 50000), (mkRat (154267) 500000)), ((mkRat (4809) 50000), (mkRat (400457) 1000000)), ((mkRat (345013) 1000000), (mkRat (372337) 500000)), ((mkRat (126177) 1000000), (mkRat (131251) 250000)), ((mkRat (16123) 125000), (mkRat (579623) 1000000)), ((mkRat (386853) 1000000), (mkRat (862931) 1000000)), ((mkRat (121627) 200000), 1), ((mkRat (75249) 100000), (mkRat (110199) 125000)), ((mkRat (235961) 500000), (mkRat (881597) 1000000)), ((mkRat (808987) 1000000), 1), ((mkRat (440631) 1000000), (mkRat (863589) 1000000)), ((mkRat (352011) 1000000), (mkRat (395531) 500000))]
theorem bittt_node_rpmmpmmppmmmmStage1Cut8_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage1CutBox7 bittt_node_rpmmpmmppmmmmStage1CutData8 = some bittt_node_rpmmpmmppmmmmStage1CutBox8 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage1CutData9 : List Cut := (bittt_node_rpmmpmmppmmmmStage1.coordinate.updates.drop 40).take 5
def bittt_node_rpmmpmmppmmmmStage1CutBox9 : Box := [((mkRat (347) 500), (mkRat (965691) 1000000)), ((mkRat (347) 500), (mkRat (966933) 1000000)), ((mkRat (4809) 50000), (mkRat (154267) 500000)), ((mkRat (4809) 50000), (mkRat (400457) 1000000)), ((mkRat (345013) 1000000), (mkRat (372337) 500000)), ((mkRat (126177) 1000000), (mkRat (131251) 250000)), ((mkRat (130207) 1000000), (mkRat (579521) 1000000)), ((mkRat (193499) 500000), (mkRat (861741) 1000000)), ((mkRat (121627) 200000), 1), ((mkRat (75249) 100000), (mkRat (110199) 125000)), ((mkRat (235961) 500000), (mkRat (881597) 1000000)), ((mkRat (808987) 1000000), 1), ((mkRat (440631) 1000000), (mkRat (863589) 1000000)), ((mkRat (5512) 15625), (mkRat (395531) 500000))]
theorem bittt_node_rpmmpmmppmmmmStage1Cut9_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage1CutBox8 bittt_node_rpmmpmmppmmmmStage1CutData9 = some bittt_node_rpmmpmmppmmmmStage1CutBox9 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage1CutData10 : List Cut := (bittt_node_rpmmpmmppmmmmStage1.coordinate.updates.drop 45).take 5
def bittt_node_rpmmpmmppmmmmStage1CutBox10 : Box := [((mkRat (347) 500), (mkRat (965691) 1000000)), ((mkRat (347) 500), (mkRat (965691) 1000000)), ((mkRat (6019) 62500), (mkRat (154267) 500000)), ((mkRat (4809) 50000), (mkRat (400319) 1000000)), ((mkRat (345013) 1000000), (mkRat (372337) 500000)), ((mkRat (126177) 1000000), (mkRat (131251) 250000)), ((mkRat (130207) 1000000), (mkRat (579521) 1000000)), ((mkRat (193499) 500000), (mkRat (861741) 1000000)), ((mkRat (76059) 125000), 1), ((mkRat (75249) 100000), (mkRat (110199) 125000)), ((mkRat (235961) 500000), (mkRat (881597) 1000000)), ((mkRat (808987) 1000000), 1), ((mkRat (441801) 1000000), (mkRat (863589) 1000000)), ((mkRat (5512) 15625), (mkRat (395531) 500000))]
theorem bittt_node_rpmmpmmppmmmmStage1Cut10_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage1CutBox9 bittt_node_rpmmpmmppmmmmStage1CutData10 = some bittt_node_rpmmpmmppmmmmStage1CutBox10 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage1CutData11 : List Cut := (bittt_node_rpmmpmmppmmmmStage1.coordinate.updates.drop 50).take 5
def bittt_node_rpmmpmmppmmmmStage1CutBox11 : Box := [((mkRat (347) 500), (mkRat (965691) 1000000)), ((mkRat (347) 500), (mkRat (965691) 1000000)), ((mkRat (6019) 62500), (mkRat (308301) 1000000)), ((mkRat (6019) 62500), (mkRat (400319) 1000000)), ((mkRat (345013) 1000000), (mkRat (372337) 500000)), ((mkRat (126177) 1000000), (mkRat (131251) 250000)), ((mkRat (130207) 1000000), (mkRat (579521) 1000000)), ((mkRat (193499) 500000), (mkRat (861741) 1000000)), ((mkRat (76059) 125000), 1), ((mkRat (376299) 500000), (mkRat (88157) 100000)), ((mkRat (235961) 500000), (mkRat (881573) 1000000)), ((mkRat (808987) 1000000), 1), ((mkRat (441801) 1000000), (mkRat (863589) 1000000)), ((mkRat (5512) 15625), (mkRat (395531) 500000))]
theorem bittt_node_rpmmpmmppmmmmStage1Cut11_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage1CutBox10 bittt_node_rpmmpmmppmmmmStage1CutData11 = some bittt_node_rpmmpmmppmmmmStage1CutBox11 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage1CutData12 : List Cut := (bittt_node_rpmmpmmppmmmmStage1.coordinate.updates.drop 55).take 5
def bittt_node_rpmmpmmppmmmmStage1CutBox12 : Box := [((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (347) 500), (mkRat (965691) 1000000)), ((mkRat (6019) 62500), (mkRat (308301) 1000000)), ((mkRat (6019) 62500), (mkRat (400319) 1000000)), ((mkRat (345013) 1000000), (mkRat (185761) 250000)), ((mkRat (126177) 1000000), (mkRat (65489) 125000)), ((mkRat (130207) 1000000), (mkRat (579521) 1000000)), ((mkRat (193499) 500000), (mkRat (861741) 1000000)), ((mkRat (76059) 125000), 1), ((mkRat (376299) 500000), (mkRat (88157) 100000)), ((mkRat (47221) 100000), (mkRat (881573) 1000000)), ((mkRat (809797) 1000000), 1), ((mkRat (441801) 1000000), (mkRat (863589) 1000000)), ((mkRat (5512) 15625), (mkRat (395531) 500000))]
theorem bittt_node_rpmmpmmppmmmmStage1Cut12_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage1CutBox11 bittt_node_rpmmpmmppmmmmStage1CutData12 = some bittt_node_rpmmpmmppmmmmStage1CutBox12 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage1CutData13 : List Cut := (bittt_node_rpmmpmmppmmmmStage1.coordinate.updates.drop 60).take 5
def bittt_node_rpmmpmmppmmmmStage1CutBox13 : Box := [((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (347) 500), (mkRat (965691) 1000000)), ((mkRat (6019) 62500), (mkRat (308301) 1000000)), ((mkRat (6019) 62500), (mkRat (400319) 1000000)), ((mkRat (172517) 500000), (mkRat (185761) 250000)), ((mkRat (63113) 500000), (mkRat (65489) 125000)), ((mkRat (130269) 1000000), (mkRat (579521) 1000000)), ((mkRat (193499) 500000), (mkRat (861741) 1000000)), ((mkRat (76059) 125000), 1), ((mkRat (376299) 500000), (mkRat (88157) 100000)), ((mkRat (47221) 100000), (mkRat (881573) 1000000)), ((mkRat (809797) 1000000), 1), ((mkRat (441801) 1000000), (mkRat (863481) 1000000)), ((mkRat (5512) 15625), (mkRat (98861) 125000))]
theorem bittt_node_rpmmpmmppmmmmStage1Cut13_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage1CutBox12 bittt_node_rpmmpmmppmmmmStage1CutData13 = some bittt_node_rpmmpmmppmmmmStage1CutBox13 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage1CutData14 : List Cut := (bittt_node_rpmmpmmppmmmmStage1.coordinate.updates.drop 65).take 5
def bittt_node_rpmmpmmppmmmmStage1CutBox14 : Box := [((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (6019) 62500), (mkRat (308301) 1000000)), ((mkRat (6019) 62500), (mkRat (400319) 1000000)), ((mkRat (172517) 500000), (mkRat (185761) 250000)), ((mkRat (63113) 500000), (mkRat (65489) 125000)), ((mkRat (130269) 1000000), (mkRat (579469) 1000000)), ((mkRat (19351) 50000), (mkRat (861107) 1000000)), ((mkRat (76059) 125000), 1), ((mkRat (376299) 500000), (mkRat (88157) 100000)), ((mkRat (47221) 100000), (mkRat (881573) 1000000)), ((mkRat (809797) 1000000), 1), ((mkRat (441801) 1000000), (mkRat (863481) 1000000)), ((mkRat (44117) 125000), (mkRat (98861) 125000))]
theorem bittt_node_rpmmpmmppmmmmStage1Cut14_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage1CutBox13 bittt_node_rpmmpmmppmmmmStage1CutData14 = some bittt_node_rpmmpmmppmmmmStage1CutBox14 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmStage1CutData15 : List Cut := (bittt_node_rpmmpmmppmmmmStage1.coordinate.updates.drop 70).take 3
def bittt_node_rpmmpmmppmmmmStage1CutBox15 : Box := [((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (6019) 62500), (mkRat (308301) 1000000)), ((mkRat (6019) 62500), (mkRat (400237) 1000000)), ((mkRat (172517) 500000), (mkRat (185761) 250000)), ((mkRat (63113) 500000), (mkRat (65489) 125000)), ((mkRat (130269) 1000000), (mkRat (579469) 1000000)), ((mkRat (19351) 50000), (mkRat (861107) 1000000)), ((mkRat (19021) 31250), 1), ((mkRat (376299) 500000), (mkRat (88157) 100000)), ((mkRat (47221) 100000), (mkRat (881573) 1000000)), ((mkRat (809797) 1000000), 1), ((mkRat (442149) 1000000), (mkRat (863481) 1000000)), ((mkRat (44117) 125000), (mkRat (98861) 125000))]
theorem bittt_node_rpmmpmmppmmmmStage1Cut15_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage1CutBox14 bittt_node_rpmmpmmppmmmmStage1CutData15 = some bittt_node_rpmmpmmppmmmmStage1CutBox15 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1.coordinate.updates = some bittt_node_rpmmpmmppmmmmStage1.coordinate.final := by
  let chunks := bittt_node_rpmmpmmppmmmmStage1CutData1 ++ (bittt_node_rpmmpmmppmmmmStage1CutData2 ++ (bittt_node_rpmmpmmppmmmmStage1CutData3 ++ (bittt_node_rpmmpmmppmmmmStage1CutData4 ++ (bittt_node_rpmmpmmppmmmmStage1CutData5 ++ (bittt_node_rpmmpmmppmmmmStage1CutData6 ++ (bittt_node_rpmmpmmppmmmmStage1CutData7 ++ (bittt_node_rpmmpmmppmmmmStage1CutData8 ++ (bittt_node_rpmmpmmppmmmmStage1CutData9 ++ (bittt_node_rpmmpmmppmmmmStage1CutData10 ++ (bittt_node_rpmmpmmppmmmmStage1CutData11 ++ (bittt_node_rpmmpmmppmmmmStage1CutData12 ++ (bittt_node_rpmmpmmppmmmmStage1CutData13 ++ (bittt_node_rpmmpmmppmmmmStage1CutData14 ++ (bittt_node_rpmmpmmppmmmmStage1CutData15))))))))))))))
  have hUpdates : chunks = bittt_node_rpmmpmmppmmmmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmmpmmppmmmmStage1CutBox15 = bittt_node_rpmmpmmppmmmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmmpmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage1Input updates = some bittt_node_rpmmpmmppmmmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmmpmmppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmmpmmppmmmmStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmStage1Cut6_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmStage1Cut7_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmStage1Cut8_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmStage1Cut9_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmStage1Cut10_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmStage1Cut11_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmStage1Cut12_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmStage1Cut13_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmStage1Cut14_checked (bittt_node_rpmmpmmppmmmmStage1Cut15_checked))))))))))))))))

theorem bittt_node_rpmmpmmppmmmmStage1Coordinate_checked :
    bittt_node_rpmmpmmppmmmmStage1.coordinate.check .bittt bittt_node_rpmmpmmppmmmmStage1Input bittt_node_rpmmpmmppmmmmStage1Facts5 bittt_node_rpmmpmmppmmmmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmmppmmmmStage1Factors_checked bittt_node_rpmmpmmppmmmmStage1Cuts_checked

theorem bittt_node_rpmmpmmppmmmmStage1_checked : bittt_node_rpmmpmmppmmmmStage1.check .bittt bittt_node_rpmmpmmppmmmmStage1Input (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmmppmmmmStage1Signs_checked bittt_node_rpmmpmmppmmmmStage1Area_checked (bittt_node_rpmmpmmppmmmmStage1Records_eq ▸ bittt_node_rpmmpmmppmmmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
