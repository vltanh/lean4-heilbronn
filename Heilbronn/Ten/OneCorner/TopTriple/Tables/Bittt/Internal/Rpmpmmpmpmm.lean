module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmpmmpmpmm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpmpmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-1209175371) 9070000000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 5) false ((mkRat (19265129293) 226750000000)),
    .box (0, 4, 9) false ((mkRat (-92729606507) 226750000000)),
    .box (1, 2, 9) true ((mkRat (-1461) 40000)),
    .box (2, 4, 9) false ((mkRat (20313659119) 226750000000)),
    .box (3, 5, 8) false ((mkRat (6955248181) 125000000000)),
    .box (4, 5, 7) true ((mkRat (90622759199) 1000000000000)),
    .support ⟨(0, 1, 5), [], 8, ((1, 5, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 4, ((0, 4, 6), false)⟩ 8 4 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 7), false)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 2, ((2, 6, 7), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (328237163567) 500000000000)),
    .plucker ⟨0, 1, 5, 6, 9⟩ ((0, 6, 9), false),
    .plucker ⟨0, 1, 5, 8, 9⟩ ((0, 8, 9), false),
    .plucker ⟨5, 0, 1, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 0, 1, 3, 9⟩ ((1, 8, 9), false),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [5], ((mkRat (279) 1000))),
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
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (954538903) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (480055499) 500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (813384127) 1000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (853009567) 1000000000))),
    (.cap (0, 8, 9) false .box, ((mkRat (728964279151) 1000000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (127958541107) 181400000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (3, 8, 9) true .box, ((mkRat (112568686337) 500000000000)))], #[⟨.relation (.fan (0, 3, 4) 6), [45, 27, 8], ⟨areaIndex (0, 3, 6), false, ((mkRat (805351) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [46, 34, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (582539) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 14, 5, 10, 46], ⟨areaIndex (0, 4, 5), true, ((mkRat (54417) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [4, 15, 7, 56, 49], ⟨areaIndex (0, 3, 5), true, ((mkRat (20647) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [10, 15, 11, 14, 50], ⟨areaIndex (0, 4, 5), true, ((mkRat (124133) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 4, 30, 1, 55], ⟨areaIndex (2, 3, 4), true, ((mkRat (148639) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [30, 6, 34, 4, 52], ⟨areaIndex (0, 3, 9), true, ((mkRat (99531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [29, 0, 22, 4, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (127721) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 58, 35, 4, 51], ⟨areaIndex (0, 4, 6), true, ((mkRat (15857) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 18, 34, 11, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (31067) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [26, 16, 35, 6, 27, 14, 48], ⟨areaIndex (3, 5, 6), true, ((mkRat (121883) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [31, 2, 16, 23, 6, 25, 54], ⟨areaIndex (2, 5, 8), true, ((mkRat (123099) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 30, 18, 26, 15, 29, 45], ⟨areaIndex (5, 8, 9), true, ((mkRat (113417) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [65, 2, 14], ⟨areaIndex (0, 2, 8), true, ((mkRat (309099) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 45, 62], ⟨areaIndex (0, 3, 6), false, ((mkRat (154299) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [34, 46, 60], ⟨areaIndex (0, 8, 9), false, ((mkRat (662477) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [38, 62, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (39107) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 66], ⟨areaIndex (0, 8, 9), true, ((mkRat (299417) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [27, 64, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (307883) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 34, 63], ⟨areaIndex (3, 4, 8), true, ((mkRat (68267) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [68, 64, 12, 57, 0, 61, 21], ⟨areaIndex (1, 4, 5), true, ((mkRat (19437) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 1, false⟩, [46, 34, 71, 60, 41, 42], ⟨areaIndex (0, 1, 9), false, ((mkRat (175599) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [46, 34, 71, 60, 46], ⟨areaIndex (0, 3, 9), false, ((mkRat (281061) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [46, 34, 71, 60, 16, 31], ⟨areaIndex (6, 8, 9), true, ((mkRat (1509) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [49, 37, 15, 58, 1, 59, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (49533) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 8, 9, true⟩, [49, 37, 15, 58, 71, 63], ⟨areaIndex (5, 8, 9), true, ((mkRat (114867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [69, 79, 15, 14, 70, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (4417) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [69, 79, 15, 14, 45, 73, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (326021) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 8, true⟩, [69, 79, 15, 14, 46, 53], ⟨areaIndex (3, 5, 8), false, ((mkRat (11221) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [81, 35, 64, 27, 4, 80], ⟨areaIndex (0, 4, 6), true, ((mkRat (13969) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [81, 35, 64, 27, 52, 82], ⟨areaIndex (3, 6, 8), false, ((mkRat (615271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [52, 63, 34, 30, 45, 48], ⟨areaIndex (0, 4, 9), false, ((mkRat (41971) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [84, 77, 34, 32, 1, 3, 67], ⟨areaIndex (0, 2, 9), true, ((mkRat (76889) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [84, 77, 34, 32, 46, 16], ⟨areaIndex (0, 8, 9), false, ((mkRat (8149) 12500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [38, 83, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (32569) 100000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [14, 15, 79], ⟨areaIndex (0, 8, 9), true, ((mkRat (300867) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 32, 77], ⟨areaIndex (3, 6, 8), true, ((mkRat (17661) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [6, 15, 60, 14, 87], ⟨areaIndex (0, 3, 5), true, ((mkRat (637) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [88, 15, 11, 14, 87], ⟨areaIndex (0, 4, 5), true, ((mkRat (18183) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 4, 30, 1, 76], ⟨areaIndex (2, 3, 4), true, ((mkRat (77019) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [73, 0, 22, 4, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (2107) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 92, 35, 4, 81], ⟨areaIndex (0, 4, 6), true, ((mkRat (70139) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [28, 95, 27, 9, 45], ⟨areaIndex (4, 6, 7), true, ((mkRat (13073) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [34, 16, 90, 89, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (98127) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 89, 34, 11, 76], ⟨areaIndex (4, 8, 9), true, ((mkRat (32919) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [72, 16, 35, 6, 27, 14, 48], ⟨areaIndex (3, 5, 6), true, ((mkRat (25037) 200000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [19, 15, 74, 86, 20, 11, 75], ⟨areaIndex (2, 4, 5), true, ((mkRat (100383) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [73, 2, 88, 78, 6, 100, 45], ⟨areaIndex (2, 5, 8), true, ((mkRat (134841) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 30, 89, 72, 15, 73, 45], ⟨areaIndex (5, 8, 9), true, ((mkRat (26837) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [101, 2, 14], ⟨areaIndex (0, 2, 8), true, ((mkRat (320841) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 45, 95], ⟨areaIndex (0, 3, 6), false, ((mkRat (758073) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [47, 92, 13], ⟨areaIndex (4, 5, 7), false, ((mkRat (721647) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [38, 95, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (163139) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 102], ⟨areaIndex (0, 8, 9), true, ((mkRat (64037) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [27, 99, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (62237) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 34, 98], ⟨areaIndex (3, 4, 8), true, ((mkRat (70119) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [34, 32, 97], ⟨areaIndex (3, 6, 8), true, ((mkRat (284127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [104, 99, 12, 91, 0, 94, 21], ⟨areaIndex (1, 4, 5), true, ((mkRat (98133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [46, 34, 107, 60, 46], ⟨areaIndex (0, 3, 9), false, ((mkRat (270677) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [46, 34, 107, 60, 16, 110], ⟨areaIndex (6, 8, 9), true, ((mkRat (52183) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [85, 37, 15, 92, 1, 93, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (49881) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [87, 102, 15, 14, 106, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (36387) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [87, 102, 15, 14, 45, 109, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (645227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 8, true⟩, [87, 102, 15, 14, 46, 53], ⟨areaIndex (3, 5, 8), false, ((mkRat (178579) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [116, 35, 99, 27, 4, 115], ⟨areaIndex (0, 4, 6), true, ((mkRat (35443) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [116, 35, 99, 27, 52, 117], ⟨areaIndex (3, 6, 8), false, ((mkRat (153097) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [119, 113, 34, 32, 1, 3, 103], ⟨areaIndex (0, 2, 9), true, ((mkRat (155847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [119, 113, 34, 32, 46, 16], ⟨areaIndex (0, 8, 9), false, ((mkRat (130099) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [105, 39, 96, 35, 52, 117, 33], ⟨areaIndex (3, 6, 8), false, ((mkRat (611327) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [38, 118, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (81943) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 32, 113], ⟨areaIndex (3, 6, 8), true, ((mkRat (145183) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [6, 15, 60, 14, 121], ⟨areaIndex (0, 3, 5), true, ((mkRat (127679) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [123, 15, 11, 14, 121], ⟨areaIndex (0, 4, 5), true, ((mkRat (913) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 4, 30, 1, 112], ⟨areaIndex (2, 3, 4), true, ((mkRat (159947) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [109, 0, 22, 4, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (135907) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 126, 35, 4, 116], ⟨areaIndex (0, 4, 6), true, ((mkRat (17731) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [28, 129, 27, 9, 45], ⟨areaIndex (4, 6, 7), true, ((mkRat (4201) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [34, 16, 124, 107, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (106459) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 107, 34, 11, 112], ⟨areaIndex (4, 8, 9), true, ((mkRat (43557) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [108, 16, 35, 6, 27, 14, 48], ⟨areaIndex (3, 5, 6), true, ((mkRat (125563) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [19, 15, 111, 120, 20, 11, 75], ⟨areaIndex (2, 4, 5), true, ((mkRat (5039) 50000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [109, 2, 123, 114, 6, 134, 45], ⟨areaIndex (2, 5, 8), true, ((mkRat (5457) 40000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 30, 107, 108, 15, 109, 45], ⟨areaIndex (5, 8, 9), true, ((mkRat (3553) 25000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [135, 2, 14], ⟨areaIndex (0, 2, 8), true, ((mkRat (12897) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 45, 129], ⟨areaIndex (0, 3, 6), false, ((mkRat (756503) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [47, 126, 13], ⟨areaIndex (4, 5, 7), false, ((mkRat (721031) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [38, 129, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (40981) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 136], ⟨areaIndex (0, 8, 9), true, ((mkRat (8203) 25000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [27, 133, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (311563) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 34, 132], ⟨areaIndex (3, 4, 8), true, ((mkRat (90057) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [34, 32, 131], ⟨areaIndex (3, 6, 8), true, ((mkRat (292459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [138, 133, 12, 125, 0, 128, 21], ⟨areaIndex (1, 4, 5), true, ((mkRat (49137) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [46, 34, 141, 60, 46], ⟨areaIndex (0, 3, 9), false, ((mkRat (533419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [46, 34, 141, 60, 16, 144], ⟨areaIndex (6, 8, 9), true, ((mkRat (13699) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [85, 37, 15, 126, 1, 127, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (100417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [121, 136, 15, 14, 140, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (146091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [121, 136, 15, 14, 45, 143, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (643091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 8, true⟩, [121, 136, 15, 14, 46, 53], ⟨areaIndex (3, 5, 8), false, ((mkRat (71379) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [150, 35, 133, 27, 4, 149], ⟨areaIndex (0, 4, 6), true, ((mkRat (142321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [122, 147, 34, 32, 1, 3, 137], ⟨areaIndex (0, 2, 9), true, ((mkRat (156197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [122, 147, 34, 32, 46, 16], ⟨areaIndex (0, 8, 9), false, ((mkRat (649967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [139, 39, 130, 35, 52, 151, 33], ⟨areaIndex (3, 6, 8), false, ((mkRat (15279) 25000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [38, 152, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (328321) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 32, 147], ⟨areaIndex (3, 6, 8), true, ((mkRat (36949) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [6, 15, 60, 14, 154], ⟨areaIndex (0, 3, 5), true, ((mkRat (127783) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [156, 15, 11, 14, 154], ⟨areaIndex (0, 4, 5), true, ((mkRat (146277) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 4, 30, 1, 146], ⟨areaIndex (2, 3, 4), true, ((mkRat (162327) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [143, 0, 22, 4, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (8563) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 159, 35, 4, 150], ⟨areaIndex (0, 4, 6), true, ((mkRat (35587) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [28, 162, 27, 9, 45], ⟨areaIndex (4, 6, 7), true, ((mkRat (52583) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [34, 16, 157, 141, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (110669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 141, 34, 11, 146], ⟨areaIndex (4, 8, 9), true, ((mkRat (178203) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [142, 16, 35, 6, 27, 14, 48], ⟨areaIndex (3, 5, 6), true, ((mkRat (62803) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [19, 15, 145, 153, 20, 11, 75], ⟨areaIndex (2, 4, 5), true, ((mkRat (25211) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [143, 2, 156, 148, 6, 167, 45], ⟨areaIndex (2, 5, 8), true, ((mkRat (68823) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 30, 141, 142, 15, 143, 45], ⟨areaIndex (5, 8, 9), true, ((mkRat (145639) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [168, 2, 14], ⟨areaIndex (0, 2, 8), true, ((mkRat (161823) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 45, 162], ⟨areaIndex (0, 3, 6), false, ((mkRat (756003) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [47, 159, 13], ⟨areaIndex (4, 5, 7), false, ((mkRat (360417) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [38, 162, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (82087) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 169], ⟨areaIndex (0, 8, 9), true, ((mkRat (331639) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [27, 166, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (155803) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 34, 165], ⟨areaIndex (3, 4, 8), true, ((mkRat (364203) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [34, 32, 164], ⟨areaIndex (3, 6, 8), true, ((mkRat (296669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [171, 166, 12, 158, 0, 161, 21], ⟨areaIndex (1, 4, 5), true, ((mkRat (98413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [46, 34, 174, 60, 46], ⟨areaIndex (0, 3, 9), false, ((mkRat (5299) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [46, 34, 174, 60, 16, 177], ⟨areaIndex (6, 8, 9), true, ((mkRat (112133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [85, 37, 15, 159, 1, 160, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (2517) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [154, 169, 15, 14, 173, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (146281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [154, 169, 15, 14, 45, 176, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (2007) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 8, true⟩, [154, 169, 15, 14, 46, 53], ⟨areaIndex (3, 5, 8), false, ((mkRat (356797) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [183, 35, 166, 27, 4, 182], ⟨areaIndex (0, 4, 6), true, ((mkRat (142537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [183, 35, 166, 27, 176, 36], ⟨areaIndex (4, 6, 8), true, ((mkRat (93139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [155, 180, 34, 32, 1, 3, 170], ⟨areaIndex (0, 2, 9), true, ((mkRat (391) 2500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [155, 180, 34, 32, 46, 16], ⟨areaIndex (0, 8, 9), false, ((mkRat (162471) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [172, 39, 163, 35, 52, 184, 33], ⟨areaIndex (3, 6, 8), false, ((mkRat (305551) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [186, 185, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (82169) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 32, 180], ⟨areaIndex (3, 6, 8), true, ((mkRat (298133) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [35, 186, 40], ⟨areaIndex (4, 5, 8), true, ((mkRat (279139) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [6, 15, 60, 14, 188], ⟨areaIndex (0, 3, 5), true, ((mkRat (127799) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [190, 15, 11, 14, 188], ⟨areaIndex (0, 4, 5), true, ((mkRat (146347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 4, 30, 1, 179], ⟨areaIndex (2, 3, 4), true, ((mkRat (32681) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [176, 0, 22, 4, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (68731) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 194, 35, 4, 183], ⟨areaIndex (0, 4, 6), true, ((mkRat (142547) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [28, 197, 27, 9, 45], ⟨areaIndex (4, 6, 7), true, ((mkRat (52611) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [176, 35, 27, 192, 183], ⟨areaIndex (4, 6, 8), true, ((mkRat (93159) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [34, 16, 191, 174, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (56321) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 174, 34, 11, 179], ⟨areaIndex (4, 8, 9), true, ((mkRat (45001) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [175, 16, 35, 6, 27, 14, 48], ⟨areaIndex (3, 5, 6), true, ((mkRat (125611) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [19, 15, 178, 187, 20, 11, 75], ⟨areaIndex (2, 4, 5), true, ((mkRat (25223) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [176, 2, 190, 181, 6, 203, 45], ⟨areaIndex (2, 5, 8), true, ((mkRat (2159) 15625))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 30, 174, 175, 15, 176, 45], ⟨areaIndex (5, 8, 9), true, ((mkRat (147133) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [204, 2, 14], ⟨areaIndex (0, 2, 8), true, ((mkRat (20261) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 45, 197], ⟨areaIndex (0, 3, 6), false, ((mkRat (188951) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [47, 194, 13], ⟨areaIndex (4, 5, 7), false, ((mkRat (180191) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [199, 197, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (164353) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 205], ⟨areaIndex (0, 8, 9), true, ((mkRat (333133) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [27, 202, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (311611) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 34, 201], ⟨areaIndex (3, 4, 8), true, ((mkRat (91501) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [34, 32, 200], ⟨areaIndex (3, 6, 8), true, ((mkRat (149321) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [35, 199, 40], ⟨areaIndex (4, 5, 8), true, ((mkRat (279159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [207, 202, 12, 193, 0, 196, 21], ⟨areaIndex (1, 4, 5), true, ((mkRat (9847) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [46, 34, 210, 60, 46], ⟨areaIndex (0, 3, 9), false, ((mkRat (264203) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [46, 34, 210, 60, 16, 213], ⟨areaIndex (6, 8, 9), true, ((mkRat (56643) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [85, 37, 15, 194, 1, 195, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (63) 625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [188, 205, 15, 14, 209, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (146351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [188, 205, 15, 14, 45, 212, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (641937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 8, true⟩, [188, 205, 15, 14, 46, 53], ⟨areaIndex (3, 5, 8), false, ((mkRat (713563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [220, 35, 202, 27, 4, 219], ⟨areaIndex (0, 4, 6), true, ((mkRat (28523) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [220, 35, 202, 27, 212, 214], ⟨areaIndex (4, 6, 8), true, ((mkRat (93467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [189, 217, 34, 32, 1, 3, 206], ⟨areaIndex (0, 2, 9), true, ((mkRat (156487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [189, 217, 34, 32, 46, 16], ⟨areaIndex (0, 8, 9), false, ((mkRat (129971) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [208, 39, 198, 35, 52, 221, 33], ⟨areaIndex (3, 6, 8), false, ((mkRat (38193) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [223, 222, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (164541) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 32, 217], ⟨areaIndex (3, 6, 8), true, ((mkRat (149643) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [35, 223, 40], ⟨areaIndex (4, 5, 8), true, ((mkRat (279467) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [6, 15, 60, 14, 225], ⟨areaIndex (0, 3, 5), true, ((mkRat (25561) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [227, 15, 11, 14, 225], ⟨areaIndex (0, 4, 5), true, ((mkRat (36603) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 4, 30, 1, 216], ⟨areaIndex (2, 3, 4), true, ((mkRat (163867) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [212, 0, 22, 4, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (34417) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 231, 35, 4, 220], ⟨areaIndex (0, 4, 6), true, ((mkRat (4457) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [28, 234, 27, 9, 45], ⟨areaIndex (4, 6, 7), true, ((mkRat (26311) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [212, 35, 27, 229, 220], ⟨areaIndex (4, 6, 8), true, ((mkRat (93511) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [34, 16, 228, 210, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (113511) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 210, 34, 11, 216], ⟨areaIndex (4, 8, 9), true, ((mkRat (22597) 125000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [211, 16, 35, 6, 27, 14, 48], ⟨areaIndex (3, 5, 6), true, ((mkRat (31403) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [19, 15, 215, 224, 20, 11, 75], ⟨areaIndex (2, 4, 5), true, ((mkRat (6307) 62500))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [212, 2, 227, 218, 6, 240, 45], ⟨areaIndex (2, 5, 8), true, ((mkRat (3461) 25000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 30, 210, 211, 15, 212, 45], ⟨areaIndex (5, 8, 9), true, ((mkRat (147773) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [241, 2, 14], ⟨areaIndex (0, 2, 8), true, ((mkRat (8111) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 45, 234], ⟨areaIndex (0, 3, 6), false, ((mkRat (755727) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [47, 231, 13], ⟨areaIndex (4, 5, 7), false, ((mkRat (720699) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [236, 234, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (65827) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 242], ⟨areaIndex (0, 8, 9), true, ((mkRat (333773) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [27, 239, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (77903) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 34, 238], ⟨areaIndex (3, 4, 8), true, ((mkRat (45847) 125000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [34, 32, 237], ⟨areaIndex (3, 6, 8), true, ((mkRat (299511) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [35, 236, 40], ⟨areaIndex (4, 5, 8), true, ((mkRat (279511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [244, 239, 12, 230, 0, 233, 21], ⟨areaIndex (1, 4, 5), true, ((mkRat (1539) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [46, 34, 247, 60, 46], ⟨areaIndex (0, 3, 9), false, ((mkRat (263883) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [46, 34, 247, 60, 16, 250], ⟨areaIndex (6, 8, 9), true, ((mkRat (11379) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [85, 37, 15, 231, 1, 232, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (100851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [225, 242, 15, 14, 246, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (146419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [225, 242, 15, 14, 45, 249, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (641811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 8, true⟩, [225, 242, 15, 14, 46, 53], ⟨areaIndex (3, 5, 8), false, ((mkRat (713553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [257, 35, 239, 27, 4, 256], ⟨areaIndex (0, 4, 6), true, ((mkRat (142653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [257, 35, 239, 27, 249, 251], ⟨areaIndex (4, 6, 8), true, ((mkRat (5853) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [226, 254, 34, 32, 1, 3, 243], ⟨areaIndex (0, 2, 9), true, ((mkRat (156529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [226, 254, 34, 32, 46, 16], ⟨areaIndex (0, 8, 9), false, ((mkRat (81231) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [245, 39, 235, 35, 52, 258, 33], ⟨areaIndex (3, 6, 8), false, ((mkRat (611077) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [260, 259, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (329301) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 32, 254], ⟨areaIndex (3, 6, 8), true, ((mkRat (29979) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [35, 260, 40], ⟨areaIndex (4, 5, 8), true, ((mkRat (8739) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [6, 15, 60, 14, 262], ⟨areaIndex (0, 3, 5), true, ((mkRat (63903) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [264, 15, 11, 14, 262], ⟨areaIndex (0, 4, 5), true, ((mkRat (29289) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 4, 30, 1, 253], ⟨areaIndex (2, 3, 4), true, ((mkRat (32813) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [249, 0, 22, 4, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (137757) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 268, 35, 4, 257], ⟨areaIndex (0, 4, 6), true, ((mkRat (2229) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [28, 271, 27, 9, 45], ⟨areaIndex (4, 6, 7), true, ((mkRat (105253) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [249, 35, 27, 266, 257], ⟨areaIndex (4, 6, 8), true, ((mkRat (23417) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [34, 16, 265, 247, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (3559) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 247, 34, 11, 253], ⟨areaIndex (4, 8, 9), true, ((mkRat (45277) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [19, 15, 252, 261, 20, 11, 75], ⟨areaIndex (2, 4, 5), true, ((mkRat (100921) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [249, 2, 264, 255, 6, 276, 45], ⟨areaIndex (2, 5, 8), true, ((mkRat (69279) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 30, 247, 248, 15, 249, 45], ⟨areaIndex (5, 8, 9), true, ((mkRat (148047) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [277, 2, 14], ⟨areaIndex (0, 2, 8), true, ((mkRat (162279) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 45, 271], ⟨areaIndex (0, 3, 6), false, ((mkRat (151139) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [239, 267, 12], ⟨areaIndex (0, 3, 6), true, ((mkRat (173209) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [47, 268, 13], ⟨areaIndex (4, 5, 7), false, ((mkRat (360333) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [273, 271, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (82331) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 278], ⟨areaIndex (0, 8, 9), true, ((mkRat (334047) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 34, 275], ⟨areaIndex (3, 4, 8), true, ((mkRat (91777) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [34, 32, 274], ⟨areaIndex (3, 6, 8), true, ((mkRat (18743) 62500))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [35, 273, 40], ⟨areaIndex (4, 5, 8), true, ((mkRat (69917) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [45, 27, 271, 281, 43, 44], ⟨areaIndex (0, 2, 6), false, ((mkRat (820197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [280, 239, 12, 267, 0, 270, 21], ⟨areaIndex (1, 4, 5), true, ((mkRat (24627) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [46, 34, 284, 60, 46], ⟨areaIndex (0, 3, 9), false, ((mkRat (131873) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [46, 34, 284, 60, 16, 286], ⟨areaIndex (6, 8, 9), true, ((mkRat (14251) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [85, 37, 15, 268, 1, 269, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (100873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [262, 278, 15, 14, 283, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (9153) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [262, 278, 15, 14, 45, 285, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (4011) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 8, true⟩, [262, 278, 15, 14, 46, 53], ⟨areaIndex (3, 5, 8), false, ((mkRat (14271) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [294, 35, 239, 27, 4, 293], ⟨areaIndex (0, 4, 6), true, ((mkRat (35667) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [294, 35, 239, 27, 285, 287], ⟨areaIndex (4, 6, 8), true, ((mkRat (46863) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [263, 291, 34, 32, 1, 3, 279], ⟨areaIndex (0, 2, 9), true, ((mkRat (39137) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [263, 291, 34, 32, 46, 16], ⟨areaIndex (0, 8, 9), false, ((mkRat (649843) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [282, 39, 272, 35, 52, 295, 33], ⟨areaIndex (3, 6, 8), false, ((mkRat (611071) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [297, 296, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (164697) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 32, 291], ⟨areaIndex (3, 6, 8), true, ((mkRat (37501) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [35, 297, 40], ⟨areaIndex (4, 5, 8), true, ((mkRat (139863) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [6, 15, 60, 14, 299], ⟨areaIndex (0, 3, 5), true, ((mkRat (127807) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [301, 15, 11, 14, 299], ⟨areaIndex (0, 4, 5), true, ((mkRat (146459) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 4, 30, 1, 290], ⟨areaIndex (2, 3, 4), true, ((mkRat (3283) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [285, 0, 22, 4, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (27559) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 305, 35, 4, 294], ⟨areaIndex (0, 4, 6), true, ((mkRat (14267) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [28, 308, 27, 9, 45], ⟨areaIndex (4, 6, 7), true, ((mkRat (105257) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [285, 35, 27, 303, 294], ⟨areaIndex (4, 6, 8), true, ((mkRat (18747) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [34, 16, 302, 284, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (2281) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 284, 34, 11, 290], ⟨areaIndex (4, 8, 9), true, ((mkRat (29) 160))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [19, 15, 289, 298, 20, 11, 75], ⟨areaIndex (2, 4, 5), true, ((mkRat (4037) 40000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [285, 2, 301, 292, 6, 313, 45], ⟨areaIndex (2, 5, 8), true, ((mkRat (8663) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 30, 284, 248, 15, 285, 45], ⟨areaIndex (5, 8, 9), true, ((mkRat (37041) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [314, 2, 14], ⟨areaIndex (0, 2, 8), true, ((mkRat (5072) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 45, 308], ⟨areaIndex (0, 3, 6), false, ((mkRat (755681) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [47, 305, 13], ⟨areaIndex (4, 5, 7), false, ((mkRat (180163) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [310, 308, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (65881) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 315], ⟨areaIndex (0, 8, 9), true, ((mkRat (83541) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 34, 312], ⟨areaIndex (3, 4, 8), true, ((mkRat (1469) 4000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [34, 32, 311], ⟨areaIndex (3, 6, 8), true, ((mkRat (6001) 20000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [35, 310, 40], ⟨areaIndex (4, 5, 8), true, ((mkRat (55947) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [288, 25, 12, 2, 60, 24, 32], ⟨areaIndex (3, 5, 9), true, ((mkRat (52513) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [317, 239, 12, 304, 0, 307, 21], ⟨areaIndex (1, 4, 5), true, ((mkRat (6157) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [46, 34, 320, 60, 46], ⟨areaIndex (0, 3, 9), false, ((mkRat (4219) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [46, 34, 320, 60, 16, 322], ⟨areaIndex (6, 8, 9), true, ((mkRat (57051) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [85, 37, 15, 305, 1, 306, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (50441) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [299, 315, 15, 14, 319, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (146461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [299, 315, 15, 14, 45, 321, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (641737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 8, true⟩, [299, 315, 15, 14, 46, 53], ⟨areaIndex (3, 5, 8), false, ((mkRat (178387) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [330, 35, 239, 27, 4, 329], ⟨areaIndex (0, 4, 6), true, ((mkRat (5707) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [330, 35, 239, 27, 321, 323], ⟨areaIndex (4, 6, 8), true, ((mkRat (293) 3125))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [300, 327, 34, 32, 1, 3, 316], ⟨areaIndex (0, 2, 9), true, ((mkRat (39139) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [300, 327, 34, 32, 46, 16], ⟨areaIndex (0, 8, 9), false, ((mkRat (8123) 12500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [318, 39, 309, 35, 52, 331, 33], ⟨areaIndex (3, 6, 8), false, ((mkRat (611069) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [333, 332, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (65887) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 32, 327], ⟨areaIndex (3, 6, 8), true, ((mkRat (150051) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [35, 333, 40], ⟨areaIndex (4, 5, 8), true, ((mkRat (3497) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [6, 15, 60, 14, 335], ⟨areaIndex (0, 3, 5), true, ((mkRat (1997) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [337, 15, 11, 14, 335], ⟨areaIndex (0, 4, 5), true, ((mkRat (29293) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [321, 0, 22, 4, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (137811) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 341, 35, 4, 330], ⟨areaIndex (0, 4, 6), true, ((mkRat (35669) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [321, 35, 27, 339, 330], ⟨areaIndex (4, 6, 8), true, ((mkRat (23441) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [34, 16, 338, 320, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (2853) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 320, 34, 11, 326], ⟨areaIndex (4, 8, 9), true, ((mkRat (181311) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [19, 15, 325, 334, 20, 11, 75], ⟨areaIndex (2, 4, 5), true, ((mkRat (100927) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [321, 2, 337, 328, 6, 347, 45], ⟨areaIndex (2, 5, 8), true, ((mkRat (13863) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 30, 320, 248, 15, 321, 45], ⟨areaIndex (5, 8, 9), true, ((mkRat (74107) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [348, 2, 14], ⟨areaIndex (0, 2, 8), true, ((mkRat (32463) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 45, 343], ⟨areaIndex (0, 3, 6), false, ((mkRat (30227) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [344, 343, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (2059) 6250))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 349], ⟨areaIndex (0, 8, 9), true, ((mkRat (167107) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 34, 346], ⟨areaIndex (3, 4, 8), true, ((mkRat (367311) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [34, 32, 345], ⟨areaIndex (3, 6, 8), true, ((mkRat (7503) 25000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [35, 344, 40], ⟨areaIndex (4, 5, 8), true, ((mkRat (69941) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [351, 239, 12, 340, 0, 342, 21], ⟨areaIndex (1, 4, 5), true, ((mkRat (49257) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [46, 34, 353, 60, 46], ⟨areaIndex (0, 3, 9), false, ((mkRat (21093) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [46, 34, 353, 60, 16, 355], ⟨areaIndex (6, 8, 9), true, ((mkRat (57071) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [335, 349, 15, 14, 352, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (73233) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [335, 349, 15, 14, 45, 354, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (641727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [361, 35, 239, 27, 4, 360], ⟨areaIndex (0, 4, 6), true, ((mkRat (71339) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [361, 35, 239, 27, 354, 356], ⟨areaIndex (4, 6, 8), true, ((mkRat (3751) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [336, 359, 34, 32, 1, 3, 350], ⟨areaIndex (0, 2, 9), true, ((mkRat (1957) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [336, 359, 34, 32, 46, 16], ⟨areaIndex (0, 8, 9), false, ((mkRat (649839) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [363, 362, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (329453) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 32, 359], ⟨areaIndex (3, 6, 8), true, ((mkRat (150071) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [35, 363, 40], ⟨areaIndex (4, 5, 8), true, ((mkRat (11191) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [366, 15, 11, 14, 365], ⟨areaIndex (0, 4, 5), true, ((mkRat (36617) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [354, 35, 27, 368, 361], ⟨areaIndex (4, 6, 8), true, ((mkRat (5861) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [34, 16, 367, 353, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (2283) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 353, 34, 11, 358], ⟨areaIndex (4, 8, 9), true, ((mkRat (181337) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [19, 15, 357, 364, 20, 11, 75], ⟨areaIndex (2, 4, 5), true, ((mkRat (1577) 15625))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 30, 353, 248, 15, 354, 45], ⟨areaIndex (5, 8, 9), true, ((mkRat (37059) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [373, 2, 369], ⟨areaIndex (0, 2, 4), true, ((mkRat (85099) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 34, 372], ⟨areaIndex (3, 4, 8), true, ((mkRat (367337) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [34, 324, 374], ⟨areaIndex (3, 5, 8), true, ((mkRat (173131) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [34, 32, 371], ⟨areaIndex (3, 6, 8), true, ((mkRat (6003) 20000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [35, 370, 40], ⟨areaIndex (4, 5, 8), true, ((mkRat (8743) 31250))⟩⟩,
    ⟨.relation (.contact 0), [375], ⟨areaIndex (0, 1, 3), true, ((mkRat (85099) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [365, 374, 15, 14, 45, 376, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (320861) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [381, 35, 239, 27, 376, 379], ⟨areaIndex (4, 6, 8), true, ((mkRat (93781) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 375 (0, 2, 4) true, [((mkRat (-85099) 250000), []), (1, [1])]⟩,
    ⟨.endpoint 380 (0, 1, 3) false, [((mkRat (-85099) 250000), []), (1, [0])]⟩,
    ⟨.endpoint 376 (3, 4, 8) false, [((mkRat (-1367337) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 379 (4, 5, 8) true, [((mkRat (-8743) 31250), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 382 (4, 6, 8) true, [((mkRat (-93781) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 372 (4, 8, 9) false, [((mkRat (-181337) 1000000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 35 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 13 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 14 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 15 (0, 5, 9) false, [((mkRat (-93) 1000), []), (-1, [4, 13]), (1, [5, 12])]⟩,
    ⟨.endpoint 377 (3, 5, 8) false, [((mkRat (-173131) 500000), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 378 (3, 6, 8) false, [((mkRat (-6003) 20000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 6 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 17 (0, 6, 9) false, [((mkRat (-279) 1000), []), (-1, [6, 13]), (1, [7, 12])]⟩],
    [⟨0, 1, true, ((mkRat (85099) 250000))⟩,
    ⟨1, 0, true, ((mkRat (85099) 250000))⟩,
    ⟨2, 10, true, ((mkRat (249001) 500000))⟩,
    ⟨3, 5, false, ((mkRat (322737) 500000))⟩,
    ⟨4, 7, false, ((mkRat (906859) 1000000))⟩,
    ⟨5, 13, false, ((mkRat (385107) 500000))⟩,
    ⟨6, 6, true, ((mkRat (106999) 500000))⟩,
    ⟨7, 5, true, ((mkRat (168139) 1000000))⟩,
    ⟨8, 4, true, ((mkRat (176733) 1000000))⟩,
    ⟨9, 5, true, ((mkRat (168207) 1000000))⟩,
    ⟨10, 4, false, ((mkRat (617311) 1000000))⟩,
    ⟨11, 6, false, ((mkRat (630189) 1000000))⟩,
    ⟨12, 11, true, ((mkRat (370157) 500000))⟩,
    ⟨4, 7, false, ((mkRat (906511) 1000000))⟩,
    ⟨6, 6, true, ((mkRat (214217) 1000000))⟩,
    ⟨7, 5, true, ((mkRat (168803) 1000000))⟩,
    ⟨8, 4, true, ((mkRat (22133) 125000))⟩,
    ⟨10, 4, false, ((mkRat (616811) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (39237) 100000))⟩,
    ⟨4, 7, false, ((mkRat (113299) 125000))⟩,
    ⟨6, 6, true, ((mkRat (214353) 1000000))⟩,
    ⟨7, 5, true, ((mkRat (33789) 200000))⟩,
    ⟨8, 4, true, ((mkRat (88567) 500000))⟩,
    ⟨10, 4, false, ((mkRat (616691) 1000000))⟩,
    ⟨11, 6, false, ((mkRat (630177) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (392419) 1000000))⟩],
    [((mkRat (85099) 250000), 1), ((mkRat (85099) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (88567) 500000), (mkRat (616691) 1000000)), ((mkRat (33789) 200000), (mkRat (322737) 500000)), ((mkRat (214353) 1000000), (mkRat (630177) 1000000)), ((mkRat (392419) 1000000), (mkRat (113299) 125000)), ((mkRat (733889) 1000000), 1), ((mkRat (214457) 500000), (mkRat (11027) 12500)), ((mkRat (249001) 500000), (mkRat (441077) 500000)), ((mkRat (370157) 500000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (385107) 500000))]⟩⟩

def bittt_node_rpmpmmpmpmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-31477987177) 226750000000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 5) false ((mkRat (9366861263) 113375000000)),
    .box (0, 4, 9) false ((mkRat (-46845822357) 113375000000)),
    .box (1, 2, 9) true ((mkRat (-1461) 40000)),
    .box (2, 4, 9) false ((mkRat (20313659119) 226750000000)),
    .box (3, 5, 8) false ((mkRat (14609780513) 500000000000)),
    .box (4, 5, 7) true ((mkRat (17965196203) 250000000000)),
    .support ⟨(0, 1, 5), [], 8, ((1, 5, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 4, ((0, 4, 6), false)⟩ 8 4 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 7), false)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 2, ((2, 6, 7), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (65583037747) 100000000000)),
    .plucker ⟨0, 1, 5, 6, 9⟩ ((0, 6, 9), false),
    .plucker ⟨0, 1, 5, 8, 9⟩ ((0, 8, 9), false),
    .plucker ⟨5, 0, 1, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 0, 1, 3, 9⟩ ((1, 8, 9), false),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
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
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (476842907) 500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (480055499) 500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (406652399) 500000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (853009567) 1000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (196599992543) 250000000000))),
    (.cap (0, 8, 9) false .box, ((mkRat (363044817619) 500000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (638065600159) 907000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (3, 8, 9) true .box, ((mkRat (112568686337) 500000000000)))], #[⟨.relation (.fan (0, 3, 4) 6), [48, 28, 8], ⟨areaIndex (0, 3, 6), false, ((mkRat (805351) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [49, 35, 19], ⟨areaIndex (0, 3, 9), false, ((mkRat (290843) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 14, 5, 10, 49], ⟨areaIndex (0, 4, 5), true, ((mkRat (108931) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [4, 15, 7, 60, 52], ⟨areaIndex (0, 3, 5), true, ((mkRat (51623) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [10, 15, 11, 14, 54], ⟨areaIndex (0, 4, 5), true, ((mkRat (997) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [25, 4, 31, 1, 59], ⟨areaIndex (2, 3, 4), true, ((mkRat (148857) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [31, 6, 35, 4, 56], ⟨areaIndex (0, 3, 9), true, ((mkRat (99531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [30, 0, 23, 4, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (127733) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [28, 62, 36, 4, 55], ⟨areaIndex (0, 4, 6), true, ((mkRat (3977) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [31, 19, 35, 11, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (155563) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [27, 16, 36, 6, 28, 14, 51], ⟨areaIndex (3, 5, 6), true, ((mkRat (24379) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [32, 2, 16, 24, 6, 26, 58], ⟨areaIndex (2, 5, 8), true, ((mkRat (123099) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 30, 18, 27, 14, 29, 48], ⟨areaIndex (5, 7, 8), true, ((mkRat (65433) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 31, 19, 27, 15, 30, 48], ⟨areaIndex (5, 8, 9), true, ((mkRat (113417) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [69, 2, 14], ⟨areaIndex (0, 2, 8), true, ((mkRat (309099) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [28, 48, 66], ⟨areaIndex (0, 3, 6), false, ((mkRat (771087) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [35, 49, 64], ⟨areaIndex (0, 8, 9), false, ((mkRat (82703) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [39, 66, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (19579) 62500))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 70], ⟨areaIndex (0, 7, 8), true, ((mkRat (158433) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 71], ⟨areaIndex (0, 8, 9), true, ((mkRat (299417) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [28, 68, 36], ⟨areaIndex (3, 4, 5), true, ((mkRat (61579) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 35, 67], ⟨areaIndex (3, 4, 8), true, ((mkRat (341563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [73, 68, 12, 61, 0, 65, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (97189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 1, false⟩, [49, 35, 77, 64, 44, 45], ⟨areaIndex (0, 1, 9), false, ((mkRat (438943) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [49, 35, 77, 64, 49], ⟨areaIndex (0, 3, 9), false, ((mkRat (561269) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [49, 35, 77, 64, 16, 32], ⟨areaIndex (6, 8, 9), true, ((mkRat (96663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [52, 38, 15, 62, 1, 63, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (99089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [52, 38, 15, 62, 76, 40, 43], ⟨areaIndex (5, 7, 8), true, ((mkRat (166221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 8, 9, true⟩, [52, 38, 15, 62, 77, 67], ⟨areaIndex (5, 8, 9), true, ((mkRat (28723) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [53, 85, 14, 13, 49, 34], ⟨areaIndex (3, 5, 8), false, ((mkRat (358561) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [74, 86, 15, 14, 75, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (8849) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [74, 86, 15, 14, 48, 79, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (651573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [89, 36, 68, 28, 4, 88], ⟨areaIndex (0, 4, 6), true, ((mkRat (5593) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [89, 36, 68, 28, 56, 87], ⟨areaIndex (3, 6, 8), false, ((mkRat (38407) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [56, 67, 35, 31, 48, 51], ⟨areaIndex (0, 4, 9), false, ((mkRat (83941) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [91, 83, 35, 33, 1, 3, 72], ⟨areaIndex (0, 2, 9), true, ((mkRat (153853) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [91, 83, 35, 33, 49, 16], ⟨areaIndex (0, 8, 9), false, ((mkRat (650951) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [39, 90, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (13033) 40000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [14, 15, 86], ⟨areaIndex (0, 8, 9), true, ((mkRat (75223) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [35, 33, 83], ⟨areaIndex (3, 6, 8), true, ((mkRat (282663) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [6, 15, 64, 14, 94], ⟨areaIndex (0, 3, 5), true, ((mkRat (127589) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [95, 15, 11, 14, 94], ⟨areaIndex (0, 4, 5), true, ((mkRat (1457) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [25, 4, 31, 1, 82], ⟨areaIndex (2, 3, 4), true, ((mkRat (4821) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [79, 0, 23, 4, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (134887) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [28, 99, 36, 4, 89], ⟨areaIndex (0, 4, 6), true, ((mkRat (140413) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [29, 102, 28, 9, 48], ⟨areaIndex (4, 6, 7), true, ((mkRat (52311) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [35, 16, 97, 96, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (393) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [31, 96, 35, 11, 82], ⟨areaIndex (4, 8, 9), true, ((mkRat (164849) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [78, 16, 36, 6, 28, 14, 51], ⟨areaIndex (3, 5, 6), true, ((mkRat (125199) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [20, 15, 80, 93, 21, 11, 81], ⟨areaIndex (2, 4, 5), true, ((mkRat (25101) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [79, 2, 95, 84, 6, 107, 48], ⟨areaIndex (2, 5, 8), true, ((mkRat (67449) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 31, 96, 78, 15, 79, 48], ⟨areaIndex (5, 8, 9), true, ((mkRat (67109) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [108, 2, 14], ⟨areaIndex (0, 2, 8), true, ((mkRat (160449) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [28, 48, 102], ⟨areaIndex (0, 3, 6), false, ((mkRat (378969) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [50, 99, 13], ⟨areaIndex (4, 5, 7), false, ((mkRat (721411) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [39, 102, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (326413) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 109], ⟨areaIndex (0, 8, 9), true, ((mkRat (160109) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [28, 106, 36], ⟨areaIndex (3, 4, 5), true, ((mkRat (311199) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 35, 105], ⟨areaIndex (3, 4, 8), true, ((mkRat (350849) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [35, 33, 104], ⟨areaIndex (3, 6, 8), true, ((mkRat (1137) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [111, 106, 12, 98, 0, 101, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (98139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [49, 35, 114, 64, 49], ⟨areaIndex (0, 3, 9), false, ((mkRat (135117) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [49, 35, 114, 64, 16, 117], ⟨areaIndex (6, 8, 9), true, ((mkRat (104511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [92, 38, 15, 99, 1, 100, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (24947) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [94, 109, 15, 14, 113, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (18223) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [94, 109, 15, 14, 48, 116, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (25787) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 8, true⟩, [94, 109, 15, 14, 49, 57], ⟨areaIndex (3, 5, 8), false, ((mkRat (713349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [123, 36, 106, 28, 4, 122], ⟨areaIndex (0, 4, 6), true, ((mkRat (141927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [123, 36, 106, 28, 56, 124], ⟨areaIndex (3, 6, 8), false, ((mkRat (1913) 3125))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [126, 120, 35, 33, 1, 3, 110], ⟨areaIndex (0, 2, 9), true, ((mkRat (155879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [126, 120, 35, 33, 49, 16], ⟨areaIndex (0, 8, 9), false, ((mkRat (162447) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [112, 41, 103, 36, 56, 124, 34], ⟨areaIndex (3, 6, 8), false, ((mkRat (38197) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [39, 125, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (327927) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [35, 33, 120], ⟨areaIndex (3, 6, 8), true, ((mkRat (290511) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [6, 15, 64, 14, 128], ⟨areaIndex (0, 3, 5), true, ((mkRat (63909) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [130, 15, 11, 14, 128], ⟨areaIndex (0, 4, 5), true, ((mkRat (146261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [25, 4, 31, 1, 119], ⟨areaIndex (2, 3, 4), true, ((mkRat (160209) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [116, 0, 23, 4, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (135949) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [28, 133, 36, 4, 123], ⟨areaIndex (0, 4, 6), true, ((mkRat (35499) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [29, 136, 28, 9, 48], ⟨areaIndex (4, 6, 7), true, ((mkRat (105067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [35, 16, 131, 114, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (106613) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [31, 114, 35, 11, 119], ⟨areaIndex (4, 8, 9), true, ((mkRat (174519) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [115, 16, 36, 6, 28, 14, 51], ⟨areaIndex (3, 5, 6), true, ((mkRat (125577) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [20, 15, 118, 127, 21, 11, 81], ⟨areaIndex (2, 4, 5), true, ((mkRat (100797) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [116, 2, 130, 121, 6, 141, 48], ⟨areaIndex (2, 5, 8), true, ((mkRat (27297) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 31, 114, 115, 15, 116, 48], ⟨areaIndex (5, 8, 9), true, ((mkRat (142159) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [142, 2, 14], ⟨areaIndex (0, 2, 8), true, ((mkRat (64497) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [28, 48, 136], ⟨areaIndex (0, 3, 6), false, ((mkRat (151271) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [50, 133, 13], ⟨areaIndex (4, 5, 7), false, ((mkRat (14417) 20000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [39, 136, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (81999) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 143], ⟨areaIndex (0, 8, 9), true, ((mkRat (328159) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [28, 140, 36], ⟨areaIndex (3, 4, 5), true, ((mkRat (311577) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 35, 139], ⟨areaIndex (3, 4, 8), true, ((mkRat (360519) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [35, 33, 138], ⟨areaIndex (3, 6, 8), true, ((mkRat (292613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [145, 140, 12, 132, 0, 135, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (2457) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [49, 35, 148, 64, 49], ⟨areaIndex (0, 3, 9), false, ((mkRat (532527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [49, 35, 148, 64, 16, 151], ⟨areaIndex (6, 8, 9), true, ((mkRat (21951) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [92, 38, 15, 133, 1, 134, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (50223) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [128, 143, 15, 14, 147, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (146271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [128, 143, 15, 14, 48, 150, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (642671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 8, true⟩, [128, 143, 15, 14, 49, 57], ⟨areaIndex (3, 5, 8), false, ((mkRat (712919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [157, 36, 140, 28, 4, 156], ⟨areaIndex (0, 4, 6), true, ((mkRat (3561) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [129, 154, 35, 33, 1, 3, 144], ⟨areaIndex (0, 2, 9), true, ((mkRat (6249) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [129, 154, 35, 33, 49, 16], ⟨areaIndex (0, 8, 9), false, ((mkRat (324643) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [146, 41, 137, 36, 56, 158, 34], ⟨areaIndex (3, 6, 8), false, ((mkRat (611007) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [39, 159, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (8211) 25000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [35, 33, 154], ⟨areaIndex (3, 6, 8), true, ((mkRat (59151) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [6, 15, 64, 14, 161], ⟨areaIndex (0, 3, 5), true, ((mkRat (127917) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [163, 15, 11, 14, 161], ⟨areaIndex (0, 4, 5), true, ((mkRat (9153) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [25, 4, 31, 1, 153], ⟨areaIndex (2, 3, 4), true, ((mkRat (81299) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [150, 0, 23, 4, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (27411) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [28, 166, 36, 4, 157], ⟨areaIndex (0, 4, 6), true, ((mkRat (71233) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [29, 169, 28, 9, 48], ⟨areaIndex (4, 6, 7), true, ((mkRat (105199) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [35, 16, 164, 148, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (27709) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [31, 148, 35, 11, 153], ⟨areaIndex (4, 8, 9), true, ((mkRat (44627) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [149, 16, 36, 6, 28, 14, 51], ⟨areaIndex (3, 5, 6), true, ((mkRat (6281) 50000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [20, 15, 152, 160, 21, 11, 81], ⟨areaIndex (2, 4, 5), true, ((mkRat (100861) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [150, 2, 163, 155, 6, 174, 48], ⟨areaIndex (2, 5, 8), true, ((mkRat (137707) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 31, 148, 149, 15, 150, 48], ⟨areaIndex (5, 8, 9), true, ((mkRat (36421) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [175, 2, 14], ⟨areaIndex (0, 2, 8), true, ((mkRat (323707) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [28, 48, 169], ⟨areaIndex (0, 3, 6), false, ((mkRat (151177) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [50, 166, 13], ⟨areaIndex (4, 5, 7), false, ((mkRat (720663) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [39, 169, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (164233) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 176], ⟨areaIndex (0, 8, 9), true, ((mkRat (82921) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [28, 173, 36], ⟨areaIndex (3, 4, 5), true, ((mkRat (15581) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 35, 172], ⟨areaIndex (3, 4, 8), true, ((mkRat (91127) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [35, 33, 171], ⟨areaIndex (3, 6, 8), true, ((mkRat (74209) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [178, 173, 12, 165, 0, 168, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (4921) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [49, 35, 181, 64, 49], ⟨areaIndex (0, 3, 9), false, ((mkRat (264501) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [49, 35, 181, 64, 16, 184], ⟨areaIndex (6, 8, 9), true, ((mkRat (56153) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [92, 38, 15, 166, 1, 167, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (10071) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [161, 176, 15, 14, 180, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (36613) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [161, 176, 15, 14, 48, 183, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (64183) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 8, true⟩, [161, 176, 15, 14, 49, 57], ⟨areaIndex (3, 5, 8), false, ((mkRat (712733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [190, 36, 173, 28, 4, 189], ⟨areaIndex (0, 4, 6), true, ((mkRat (142653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [190, 36, 173, 28, 183, 37], ⟨areaIndex (4, 6, 8), true, ((mkRat (93243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [162, 187, 35, 33, 1, 3, 177], ⟨areaIndex (0, 2, 9), true, ((mkRat (78213) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [162, 187, 35, 33, 49, 16], ⟨areaIndex (0, 8, 9), false, ((mkRat (324607) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [179, 41, 170, 36, 56, 191, 34], ⟨areaIndex (3, 6, 8), false, ((mkRat (76369) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [193, 192, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (5139) 15625))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [35, 33, 187], ⟨areaIndex (3, 6, 8), true, ((mkRat (149153) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [36, 193, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (279243) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [6, 15, 64, 14, 195], ⟨areaIndex (0, 3, 5), true, ((mkRat (127931) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [197, 15, 11, 14, 195], ⟨areaIndex (0, 4, 5), true, ((mkRat (14653) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [25, 4, 31, 1, 186], ⟨areaIndex (2, 3, 4), true, ((mkRat (81841) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [183, 0, 23, 4, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (137511) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [28, 201, 36, 4, 190], ⟨areaIndex (0, 4, 6), true, ((mkRat (17833) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [29, 204, 28, 9, 48], ⟨areaIndex (4, 6, 7), true, ((mkRat (21051) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [183, 36, 28, 199, 190], ⟨areaIndex (4, 6, 8), true, ((mkRat (46639) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [35, 16, 198, 181, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (112817) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [31, 181, 35, 11, 186], ⟨areaIndex (4, 8, 9), true, ((mkRat (90159) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [182, 16, 36, 6, 28, 14, 51], ⟨areaIndex (3, 5, 6), true, ((mkRat (201) 1600))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [20, 15, 185, 194, 21, 11, 81], ⟨areaIndex (2, 4, 5), true, ((mkRat (25227) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [183, 2, 197, 188, 6, 210, 48], ⟨areaIndex (2, 5, 8), true, ((mkRat (17281) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 31, 181, 182, 15, 183, 48], ⟨areaIndex (5, 8, 9), true, ((mkRat (7359) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [211, 2, 14], ⟨areaIndex (0, 2, 8), true, ((mkRat (40531) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [28, 48, 204], ⟨areaIndex (0, 3, 6), false, ((mkRat (755687) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [50, 201, 13], ⟨areaIndex (4, 5, 7), false, ((mkRat (720581) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [206, 204, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (164471) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 212], ⟨areaIndex (0, 8, 9), true, ((mkRat (16659) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [28, 209, 36], ⟨areaIndex (3, 4, 5), true, ((mkRat (2493) 8000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 35, 208], ⟨areaIndex (3, 4, 8), true, ((mkRat (183159) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [35, 33, 207], ⟨areaIndex (3, 6, 8), true, ((mkRat (298817) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [36, 206, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (139639) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [214, 209, 12, 200, 0, 203, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (98477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [49, 35, 217, 64, 49], ⟨areaIndex (0, 3, 9), false, ((mkRat (263753) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [49, 35, 217, 64, 16, 220], ⟨areaIndex (6, 8, 9), true, ((mkRat (113463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [92, 38, 15, 201, 1, 202, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (100831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [195, 212, 15, 14, 216, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (18317) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [195, 212, 15, 14, 48, 219, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (160383) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 8, true⟩, [195, 212, 15, 14, 49, 57], ⟨areaIndex (3, 5, 8), false, ((mkRat (356353) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [227, 36, 209, 28, 4, 226], ⟨areaIndex (0, 4, 6), true, ((mkRat (35683) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [227, 36, 209, 28, 219, 221], ⟨areaIndex (4, 6, 8), true, ((mkRat (93589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [196, 224, 35, 33, 1, 3, 213], ⟨areaIndex (0, 2, 9), true, ((mkRat (78257) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [196, 224, 35, 33, 49, 16], ⟨areaIndex (0, 8, 9), false, ((mkRat (649187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [215, 41, 205, 36, 56, 228, 34], ⟨areaIndex (3, 6, 8), false, ((mkRat (76367) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [230, 229, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (329321) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [35, 33, 224], ⟨areaIndex (3, 6, 8), true, ((mkRat (299463) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [36, 230, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (279589) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [6, 15, 64, 14, 232], ⟨areaIndex (0, 3, 5), true, ((mkRat (1999) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [234, 15, 11, 14, 232], ⟨areaIndex (0, 4, 5), true, ((mkRat (36649) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [25, 4, 31, 1, 223], ⟨areaIndex (2, 3, 4), true, ((mkRat (82073) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [219, 0, 23, 4, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (68859) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [28, 238, 36, 4, 227], ⟨areaIndex (0, 4, 6), true, ((mkRat (7137) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [29, 241, 28, 9, 48], ⟨areaIndex (4, 6, 7), true, ((mkRat (105277) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [219, 36, 28, 236, 227], ⟨areaIndex (4, 6, 8), true, ((mkRat (46817) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [35, 16, 235, 217, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (113689) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [31, 217, 35, 11, 223], ⟨areaIndex (4, 8, 9), true, ((mkRat (181093) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [20, 15, 222, 231, 21, 11, 81], ⟨areaIndex (2, 4, 5), true, ((mkRat (1577) 15625))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [219, 2, 234, 225, 6, 246, 48], ⟨areaIndex (2, 5, 8), true, ((mkRat (27703) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 31, 217, 218, 15, 219, 48], ⟨areaIndex (5, 8, 9), true, ((mkRat (73911) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [247, 2, 14], ⟨areaIndex (0, 2, 8), true, ((mkRat (64903) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [28, 48, 241], ⟨areaIndex (0, 3, 6), false, ((mkRat (755611) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [50, 238, 13], ⟨areaIndex (4, 5, 7), false, ((mkRat (144103) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [243, 241, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (164687) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 248], ⟨areaIndex (0, 8, 9), true, ((mkRat (166911) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 35, 245], ⟨areaIndex (3, 4, 8), true, ((mkRat (367093) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [35, 33, 244], ⟨areaIndex (3, 6, 8), true, ((mkRat (299689) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [36, 243, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (139817) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [250, 209, 12, 237, 0, 240, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (98503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [49, 35, 253, 64, 49], ⟨areaIndex (0, 3, 9), false, ((mkRat (32929) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [49, 35, 253, 64, 16, 255], ⟨areaIndex (6, 8, 9), true, ((mkRat (11397) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [92, 38, 15, 238, 1, 239, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (50441) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [232, 248, 15, 14, 252, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (36651) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [232, 248, 15, 14, 48, 254, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (320703) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 8, true⟩, [232, 248, 15, 14, 49, 57], ⟨areaIndex (3, 5, 8), false, ((mkRat (89087) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [262, 36, 209, 28, 4, 261], ⟨areaIndex (0, 4, 6), true, ((mkRat (142769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [262, 36, 209, 28, 254, 256], ⟨areaIndex (4, 6, 8), true, ((mkRat (93771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [233, 259, 35, 33, 1, 3, 249], ⟨areaIndex (0, 2, 9), true, ((mkRat (39139) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [233, 259, 35, 33, 49, 16], ⟨areaIndex (0, 8, 9), false, ((mkRat (649179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [251, 41, 242, 36, 56, 263, 34], ⟨areaIndex (3, 6, 8), false, ((mkRat (24437) 40000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [265, 264, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (16477) 50000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [35, 33, 259], ⟨areaIndex (3, 6, 8), true, ((mkRat (29997) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [36, 265, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (279771) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [6, 15, 64, 14, 267], ⟨areaIndex (0, 3, 5), true, ((mkRat (63969) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [269, 15, 11, 14, 267], ⟨areaIndex (0, 4, 5), true, ((mkRat (14663) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [25, 4, 31, 1, 258], ⟨areaIndex (2, 3, 4), true, ((mkRat (82173) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [254, 0, 23, 4, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (68903) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [28, 273, 36, 4, 262], ⟨areaIndex (0, 4, 6), true, ((mkRat (142773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [29, 276, 28, 9, 48], ⟨areaIndex (4, 6, 7), true, ((mkRat (52643) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [254, 36, 28, 271, 262], ⟨areaIndex (4, 6, 8), true, ((mkRat (93791) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [35, 16, 270, 253, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (28517) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [31, 253, 35, 11, 258], ⟨areaIndex (4, 8, 9), true, ((mkRat (181427) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [20, 15, 257, 266, 21, 11, 81], ⟨areaIndex (2, 4, 5), true, ((mkRat (50469) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [254, 2, 269, 260, 6, 281, 48], ⟨areaIndex (2, 5, 8), true, ((mkRat (69317) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 31, 253, 218, 15, 254, 48], ⟨areaIndex (5, 8, 9), true, ((mkRat (2314) 15625))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [282, 2, 14], ⟨areaIndex (0, 2, 8), true, ((mkRat (162317) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [28, 48, 276], ⟨areaIndex (0, 3, 6), false, ((mkRat (377789) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [209, 272, 12], ⟨areaIndex (0, 3, 6), true, ((mkRat (346563) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [50, 273, 13], ⟨areaIndex (4, 5, 7), false, ((mkRat (720481) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [278, 276, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (82391) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 283], ⟨areaIndex (0, 8, 9), true, ((mkRat (20881) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 35, 280], ⟨areaIndex (3, 4, 8), true, ((mkRat (367427) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [35, 33, 279], ⟨areaIndex (3, 6, 8), true, ((mkRat (75017) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [36, 278, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (279791) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [48, 28, 276, 286, 46, 47], ⟨areaIndex (0, 2, 6), false, ((mkRat (820127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [285, 209, 12, 272, 0, 275, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (49257) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [49, 35, 289, 64, 49], ⟨areaIndex (0, 3, 9), false, ((mkRat (52659) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [49, 35, 289, 64, 16, 291], ⟨areaIndex (6, 8, 9), true, ((mkRat (114189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [92, 38, 15, 273, 1, 274, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (12613) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [267, 283, 15, 14, 288, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (146633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [267, 283, 15, 14, 48, 290, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (320677) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 8, true⟩, [267, 283, 15, 14, 49, 57], ⟨areaIndex (3, 5, 8), false, ((mkRat (712693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [299, 36, 209, 28, 4, 298], ⟨areaIndex (0, 4, 6), true, ((mkRat (28557) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [299, 36, 209, 28, 290, 292], ⟨areaIndex (4, 6, 8), true, ((mkRat (1877) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [268, 296, 35, 33, 1, 3, 284], ⟨areaIndex (0, 2, 9), true, ((mkRat (6263) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [268, 296, 35, 33, 49, 16], ⟨areaIndex (0, 8, 9), false, ((mkRat (649173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [287, 41, 277, 36, 56, 300, 34], ⟨areaIndex (3, 6, 8), false, ((mkRat (610919) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [302, 301, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (65927) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [35, 33, 296], ⟨areaIndex (3, 6, 8), true, ((mkRat (300189) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [36, 302, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (5597) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [6, 15, 64, 14, 304], ⟨areaIndex (0, 3, 5), true, ((mkRat (127939) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [306, 15, 11, 14, 304], ⟨areaIndex (0, 4, 5), true, ((mkRat (29329) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [290, 0, 23, 4, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (27569) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [28, 310, 36, 4, 299], ⟨areaIndex (0, 4, 6), true, ((mkRat (142787) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [29, 312, 28, 9, 48], ⟨areaIndex (4, 6, 7), true, ((mkRat (10529) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [290, 36, 28, 308, 299], ⟨areaIndex (4, 6, 8), true, ((mkRat (46929) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [35, 16, 307, 289, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (114231) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [31, 289, 35, 11, 295], ⟨areaIndex (4, 8, 9), true, ((mkRat (181569) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [20, 15, 294, 303, 21, 11, 81], ⟨areaIndex (2, 4, 5), true, ((mkRat (50471) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [290, 2, 306, 297, 6, 317, 48], ⟨areaIndex (2, 5, 8), true, ((mkRat (27737) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 31, 289, 218, 15, 290, 48], ⟨areaIndex (5, 8, 9), true, ((mkRat (74107) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [318, 2, 14], ⟨areaIndex (0, 2, 8), true, ((mkRat (64937) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [28, 48, 312], ⟨areaIndex (0, 3, 6), false, ((mkRat (188891) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [50, 310, 13], ⟨areaIndex (4, 5, 7), false, ((mkRat (360233) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [314, 312, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (65929) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 319], ⟨areaIndex (0, 8, 9), true, ((mkRat (167107) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 35, 316], ⟨areaIndex (3, 4, 8), true, ((mkRat (367569) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [35, 33, 315], ⟨areaIndex (3, 6, 8), true, ((mkRat (300231) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [36, 314, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (139929) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [293, 26, 12, 2, 64, 25, 33], ⟨areaIndex (3, 5, 9), true, ((mkRat (105027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [321, 209, 12, 309, 0, 311, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (98519) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [49, 35, 324, 64, 49], ⟨areaIndex (0, 3, 9), false, ((mkRat (65809) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [49, 35, 324, 64, 16, 326], ⟨areaIndex (6, 8, 9), true, ((mkRat (114283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [304, 319, 15, 14, 323, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (73323) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [304, 319, 15, 14, 48, 325, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (64133) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 8, true⟩, [304, 319, 15, 14, 49, 57], ⟨areaIndex (3, 5, 8), false, ((mkRat (712691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [333, 36, 209, 28, 4, 332], ⟨areaIndex (0, 4, 6), true, ((mkRat (17849) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [333, 36, 209, 28, 325, 327], ⟨areaIndex (4, 6, 8), true, ((mkRat (23471) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [305, 331, 35, 33, 1, 3, 320], ⟨areaIndex (0, 2, 9), true, ((mkRat (19573) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [305, 331, 35, 33, 49, 16], ⟨areaIndex (0, 8, 9), false, ((mkRat (64917) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [322, 41, 313, 36, 56, 334, 34], ⟨areaIndex (3, 6, 8), false, ((mkRat (610917) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [336, 335, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (82419) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [35, 33, 331], ⟨areaIndex (3, 6, 8), true, ((mkRat (300283) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [36, 336, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (69971) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [340, 15, 11, 14, 338], ⟨areaIndex (0, 4, 5), true, ((mkRat (146651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [28, 343, 36, 4, 333], ⟨areaIndex (0, 4, 6), true, ((mkRat (142793) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [325, 36, 28, 342, 333], ⟨areaIndex (4, 6, 8), true, ((mkRat (93887) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [35, 16, 341, 324, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (114301) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [31, 324, 35, 11, 330], ⟨areaIndex (4, 8, 9), true, ((mkRat (181631) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [20, 15, 329, 337, 21, 11, 81], ⟨areaIndex (2, 4, 5), true, ((mkRat (6309) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 31, 324, 218, 15, 325, 48], ⟨areaIndex (5, 8, 9), true, ((mkRat (18533) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [345, 344, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (4121) 12500))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 349], ⟨areaIndex (0, 8, 9), true, ((mkRat (41783) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 35, 347], ⟨areaIndex (3, 4, 8), true, ((mkRat (367631) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [35, 33, 346], ⟨areaIndex (3, 6, 8), true, ((mkRat (300301) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [36, 345, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (279887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [49, 35, 351, 64, 49], ⟨areaIndex (0, 3, 9), false, ((mkRat (263211) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [49, 35, 351, 64, 16, 353], ⟨areaIndex (6, 8, 9), true, ((mkRat (114323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [338, 349, 15, 14, 350, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (36663) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [338, 349, 15, 14, 48, 352, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (16033) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [358, 36, 209, 28, 4, 357], ⟨areaIndex (0, 4, 6), true, ((mkRat (35699) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [358, 36, 209, 28, 352, 354], ⟨areaIndex (4, 6, 8), true, ((mkRat (46949) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [339, 356, 35, 33, 49, 16], ⟨areaIndex (0, 8, 9), false, ((mkRat (649169) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [360, 359, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (164847) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [35, 33, 356], ⟨areaIndex (3, 6, 8), true, ((mkRat (300323) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [36, 360, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (139949) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [362, 15, 11, 14, 361], ⟨areaIndex (0, 4, 5), true, ((mkRat (73327) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [352, 36, 28, 364, 358], ⟨areaIndex (4, 6, 8), true, ((mkRat (939) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [35, 16, 363, 351, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (114331) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [31, 351, 35, 11, 355], ⟨areaIndex (4, 8, 9), true, ((mkRat (181657) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 31, 351, 218, 15, 352, 48], ⟨areaIndex (5, 8, 9), true, ((mkRat (74143) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [348, 2, 365], ⟨areaIndex (0, 2, 4), true, ((mkRat (170299) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 35, 368], ⟨areaIndex (3, 4, 8), true, ((mkRat (367657) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [35, 328, 369], ⟨areaIndex (3, 5, 8), true, ((mkRat (346313) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [35, 33, 367], ⟨areaIndex (3, 6, 8), true, ((mkRat (300331) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [36, 366, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (2799) 10000))⟩⟩,
    ⟨.relation (.contact 0), [370], ⟨areaIndex (0, 1, 3), true, ((mkRat (170299) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [361, 369, 15, 14, 48, 371, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (160329) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [376, 36, 209, 28, 371, 374], ⟨areaIndex (4, 6, 8), true, ((mkRat (18781) 200000))⟩⟩]⟩,
   ⟨[⟨.endpoint 370 (0, 2, 4) true, [((mkRat (-170299) 500000), []), (1, [1])]⟩,
    ⟨.endpoint 375 (0, 1, 3) false, [((mkRat (-170299) 500000), []), (1, [0])]⟩,
    ⟨.endpoint 371 (3, 4, 8) false, [((mkRat (-1367657) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 374 (4, 5, 8) true, [((mkRat (-2799) 10000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 377 (4, 6, 8) true, [((mkRat (-18781) 200000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 368 (4, 8, 9) false, [((mkRat (-181657) 1000000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 36 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 13 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 14 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 372 (3, 5, 8) false, [((mkRat (-346313) 1000000), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 373 (3, 6, 8) false, [((mkRat (-300331) 1000000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 17 (0, 6, 9) false, [((mkRat (-279) 1000), []), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.endpoint 6 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩],
    [⟨0, 1, true, ((mkRat (170299) 500000))⟩,
    ⟨1, 0, true, ((mkRat (170299) 500000))⟩,
    ⟨2, 10, true, ((mkRat (99671) 200000))⟩,
    ⟨3, 5, false, ((mkRat (645317) 1000000))⟩,
    ⟨4, 7, false, ((mkRat (45303) 50000))⟩,
    ⟨5, 13, false, ((mkRat (48113) 62500))⟩,
    ⟨6, 6, true, ((mkRat (13401) 62500))⟩,
    ⟨7, 5, true, ((mkRat (6759) 40000))⟩,
    ⟨8, 4, true, ((mkRat (177209) 1000000))⟩,
    ⟨9, 4, false, ((mkRat (616443) 1000000))⟩,
    ⟨10, 6, false, ((mkRat (629971) 1000000))⟩,
    ⟨11, 7, true, ((mkRat (392441) 1000000))⟩,
    ⟨12, 11, true, ((mkRat (740347) 1000000))⟩,
    ⟨4, 7, false, ((mkRat (906013) 1000000))⟩,
    ⟨6, 6, true, ((mkRat (214433) 1000000))⟩,
    ⟨7, 5, true, ((mkRat (169007) 1000000))⟩,
    ⟨8, 4, true, ((mkRat (7089) 40000))⟩,
    ⟨9, 4, false, ((mkRat (19263) 31250))⟩],
    [((mkRat (170299) 500000), 1), ((mkRat (170299) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (7089) 40000), (mkRat (19263) 31250)), ((mkRat (169007) 1000000), (mkRat (645317) 1000000)), ((mkRat (214433) 1000000), (mkRat (629971) 1000000)), ((mkRat (392441) 1000000), (mkRat (906013) 1000000)), ((mkRat (733889) 1000000), 1), ((mkRat (214457) 500000), (mkRat (11027) 12500)), ((mkRat (99671) 200000), (mkRat (441077) 500000)), ((mkRat (740347) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (48113) 62500))]⟩⟩

def bittt_node_rpmpmmpmpmmStage0Input : Box := [((mkRat (328901) 1000000), 1), ((mkRat (325099) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (87593) 500000), (mkRat (648441) 1000000)), ((mkRat (168129) 1000000), (mkRat (646457) 1000000)), ((mkRat (106987) 500000), (mkRat (25741) 40000)), ((mkRat (98071) 250000), (mkRat (907) 1000)), ((mkRat (733889) 1000000), 1), ((mkRat (214457) 500000), (mkRat (11027) 12500)), ((mkRat (488829) 1000000), (mkRat (441077) 500000)), ((mkRat (739461) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (780757) 1000000))]

def bittt_node_rpmpmmpmpmmStage0Facts0 : List SFact := (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))

def bittt_node_rpmpmmpmpmmStage0SignData1 : List SignStep := (bittt_node_rpmpmmpmpmmStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpmpmmStage0Facts1 : List SFact := bittt_node_rpmpmmpmpmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmStage0Facts0
theorem bittt_node_rpmpmmpmpmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts0 bittt_node_rpmpmmpmpmmStage0SignData1 = some bittt_node_rpmpmmpmpmmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmStage0SignData2 : List SignStep := (bittt_node_rpmpmmpmpmmStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpmpmmStage0Facts2 : List SFact := bittt_node_rpmpmmpmpmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmStage0Facts1
theorem bittt_node_rpmpmmpmpmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts1 bittt_node_rpmpmmpmpmmStage0SignData2 = some bittt_node_rpmpmmpmpmmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmStage0SignData3 : List SignStep := (bittt_node_rpmpmmpmpmmStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpmpmmStage0Facts3 : List SFact := bittt_node_rpmpmmpmpmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmStage0Facts2
theorem bittt_node_rpmpmmpmpmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts2 bittt_node_rpmpmmpmpmmStage0SignData3 = some bittt_node_rpmpmmpmpmmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmStage0SignData4 : List SignStep := (bittt_node_rpmpmmpmpmmStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpmpmmStage0Facts4 : List SFact := bittt_node_rpmpmmpmpmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmStage0Facts3
theorem bittt_node_rpmpmmpmpmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts3 bittt_node_rpmpmmpmpmmStage0SignData4 = some bittt_node_rpmpmmpmpmmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmStage0SignData5 : List SignStep := (bittt_node_rpmpmmpmpmmStage0.signs.drop 32).take 5
def bittt_node_rpmpmmpmpmmStage0Facts5 : List SFact := bittt_node_rpmpmmpmpmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmStage0Facts4
theorem bittt_node_rpmpmmpmpmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts4 bittt_node_rpmpmmpmpmmStage0SignData5 = some bittt_node_rpmpmmpmpmmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts0 bittt_node_rpmpmmpmpmmStage0.signs = some bittt_node_rpmpmmpmpmmStage0Facts5 := by
  let chunks := bittt_node_rpmpmmpmpmmStage0SignData1 ++ (bittt_node_rpmpmmpmpmmStage0SignData2 ++ (bittt_node_rpmpmmpmpmmStage0SignData3 ++ (bittt_node_rpmpmmpmpmmStage0SignData4 ++ (bittt_node_rpmpmmpmpmmStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpmpmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts0 steps = some bittt_node_rpmpmmpmpmmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmpmmStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpmpmmStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpmpmmStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmpmpmmStage0Signs4_checked (bittt_node_rpmpmmpmpmmStage0Signs5_checked)))))

theorem bittt_node_rpmpmmpmpmmStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpmpmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpmpmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpmpmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpmpmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpmpmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmpmpmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Seeds6_checked :
    (listSlice bittt_node_rpmpmmpmpmmStage0.area.seeds (48,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Seeds_checked : bittt_node_rpmpmmpmpmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmStage0Seeds0_checked, bittt_node_rpmpmmpmpmmStage0Seeds1_checked, bittt_node_rpmpmmpmpmmStage0Seeds2_checked, bittt_node_rpmpmmpmpmmStage0Seeds3_checked, bittt_node_rpmpmmpmpmmStage0Seeds4_checked, bittt_node_rpmpmmpmpmmStage0Seeds5_checked, bittt_node_rpmpmmpmpmmStage0Seeds6_checked]

def bittt_node_rpmpmmpmpmmStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (279) 1000))⟩,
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
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨38, false, ((mkRat (954538903) 1000000000))⟩,
    ⟨47, false, ((mkRat (480055499) 500000000))⟩,
    ⟨48, false, ((mkRat (813384127) 1000000000))⟩,
    ⟨49, false, ((mkRat (853009567) 1000000000))⟩,
    ⟨89, false, ((mkRat (728964279151) 1000000000000))⟩,
    ⟨345, false, ((mkRat (127958541107) 181400000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨389, false, ((mkRat (112568686337) 500000000000))⟩,
    ⟨36, false, ((mkRat (805351) 1000000))⟩,
    ⟨39, false, ((mkRat (582539) 1000000))⟩,
    ⟨45, true, ((mkRat (54417) 500000))⟩,
    ⟨35, true, ((mkRat (20647) 200000))⟩,
    ⟨45, true, ((mkRat (124133) 1000000))⟩,
    ⟨234, true, ((mkRat (148639) 1000000))⟩,
    ⟨39, true, ((mkRat (99531) 500000))⟩,
    ⟨134, true, ((mkRat (127721) 1000000))⟩,
    ⟨46, true, ((mkRat (15857) 125000))⟩,
    ⟨489, true, ((mkRat (31067) 200000))⟩,
    ⟨356, true, ((mkRat (121883) 1000000))⟩,
    ⟨258, true, ((mkRat (123099) 1000000))⟩,
    ⟨589, true, ((mkRat (113417) 1000000))⟩,
    ⟨28, true, ((mkRat (309099) 1000000))⟩,
    ⟨36, false, ((mkRat (154299) 200000))⟩,
    ⟨89, false, ((mkRat (662477) 1000000))⟩,
    ⟨48, true, ((mkRat (39107) 125000))⟩,
    ⟨89, true, ((mkRat (299417) 1000000))⟩,
    ⟨345, true, ((mkRat (307883) 1000000))⟩,
    ⟨348, true, ((mkRat (68267) 200000))⟩,
    ⟨145, true, ((mkRat (19437) 200000))⟩,
    ⟨19, false, ((mkRat (175599) 200000))⟩,
    ⟨39, false, ((mkRat (281061) 500000))⟩,
    ⟨689, true, ((mkRat (1509) 15625))⟩,
    ⟨235, true, ((mkRat (49533) 500000))⟩,
    ⟨589, true, ((mkRat (114867) 1000000))⟩,
    ⟨45, true, ((mkRat (4417) 31250))⟩,
    ⟨345, false, ((mkRat (326021) 500000))⟩,
    ⟨358, false, ((mkRat (11221) 15625))⟩,
    ⟨46, true, ((mkRat (13969) 100000))⟩,
    ⟨368, false, ((mkRat (615271) 1000000))⟩,
    ⟨49, false, ((mkRat (41971) 50000))⟩,
    ⟨29, true, ((mkRat (76889) 500000))⟩,
    ⟨89, false, ((mkRat (8149) 12500))⟩,
    ⟨48, true, ((mkRat (32569) 100000))⟩,
    ⟨89, true, ((mkRat (300867) 1000000))⟩,
    ⟨368, true, ((mkRat (17661) 62500))⟩,
    ⟨35, true, ((mkRat (637) 5000))⟩,
    ⟨45, true, ((mkRat (18183) 125000))⟩,
    ⟨234, true, ((mkRat (77019) 500000))⟩,
    ⟨134, true, ((mkRat (2107) 15625))⟩,
    ⟨46, true, ((mkRat (70139) 500000))⟩,
    ⟨467, true, ((mkRat (13073) 125000))⟩,
    ⟨689, true, ((mkRat (98127) 1000000))⟩,
    ⟨489, true, ((mkRat (32919) 200000))⟩,
    ⟨356, true, ((mkRat (25037) 200000))⟩,
    ⟨245, true, ((mkRat (100383) 1000000))⟩,
    ⟨258, true, ((mkRat (134841) 1000000))⟩,
    ⟨589, true, ((mkRat (26837) 200000))⟩,
    ⟨28, true, ((mkRat (320841) 1000000))⟩,
    ⟨36, false, ((mkRat (758073) 1000000))⟩,
    ⟨457, false, ((mkRat (721647) 1000000))⟩,
    ⟨48, true, ((mkRat (163139) 500000))⟩,
    ⟨89, true, ((mkRat (64037) 200000))⟩,
    ⟨345, true, ((mkRat (62237) 200000))⟩,
    ⟨348, true, ((mkRat (70119) 200000))⟩,
    ⟨368, true, ((mkRat (284127) 1000000))⟩,
    ⟨145, true, ((mkRat (98133) 1000000))⟩,
    ⟨39, false, ((mkRat (270677) 500000))⟩,
    ⟨689, true, ((mkRat (52183) 500000))⟩,
    ⟨235, true, ((mkRat (49881) 500000))⟩,
    ⟨45, true, ((mkRat (36387) 250000))⟩,
    ⟨345, false, ((mkRat (645227) 1000000))⟩,
    ⟨358, false, ((mkRat (178579) 250000))⟩,
    ⟨46, true, ((mkRat (35443) 250000))⟩,
    ⟨368, false, ((mkRat (153097) 250000))⟩,
    ⟨29, true, ((mkRat (155847) 1000000))⟩,
    ⟨89, false, ((mkRat (130099) 200000))⟩,
    ⟨368, false, ((mkRat (611327) 1000000))⟩,
    ⟨48, true, ((mkRat (81943) 250000))⟩,
    ⟨368, true, ((mkRat (145183) 500000))⟩,
    ⟨35, true, ((mkRat (127679) 1000000))⟩,
    ⟨45, true, ((mkRat (913) 6250))⟩,
    ⟨234, true, ((mkRat (159947) 1000000))⟩,
    ⟨134, true, ((mkRat (135907) 1000000))⟩,
    ⟨46, true, ((mkRat (17731) 125000))⟩,
    ⟨467, true, ((mkRat (4201) 40000))⟩,
    ⟨689, true, ((mkRat (106459) 1000000))⟩,
    ⟨489, true, ((mkRat (43557) 250000))⟩,
    ⟨356, true, ((mkRat (125563) 1000000))⟩,
    ⟨245, true, ((mkRat (5039) 50000))⟩,
    ⟨258, true, ((mkRat (5457) 40000))⟩,
    ⟨589, true, ((mkRat (3553) 25000))⟩,
    ⟨28, true, ((mkRat (12897) 40000))⟩,
    ⟨36, false, ((mkRat (756503) 1000000))⟩,
    ⟨457, false, ((mkRat (721031) 1000000))⟩,
    ⟨48, true, ((mkRat (40981) 125000))⟩,
    ⟨89, true, ((mkRat (8203) 25000))⟩,
    ⟨345, true, ((mkRat (311563) 1000000))⟩,
    ⟨348, true, ((mkRat (90057) 250000))⟩,
    ⟨368, true, ((mkRat (292459) 1000000))⟩,
    ⟨145, true, ((mkRat (49137) 500000))⟩,
    ⟨39, false, ((mkRat (533419) 1000000))⟩,
    ⟨689, true, ((mkRat (13699) 125000))⟩,
    ⟨235, true, ((mkRat (100417) 1000000))⟩,
    ⟨45, true, ((mkRat (146091) 1000000))⟩,
    ⟨345, false, ((mkRat (643091) 1000000))⟩,
    ⟨358, false, ((mkRat (71379) 100000))⟩,
    ⟨46, true, ((mkRat (142321) 1000000))⟩,
    ⟨29, true, ((mkRat (156197) 1000000))⟩,
    ⟨89, false, ((mkRat (649967) 1000000))⟩,
    ⟨368, false, ((mkRat (15279) 25000))⟩,
    ⟨48, true, ((mkRat (328321) 1000000))⟩,
    ⟨368, true, ((mkRat (36949) 125000))⟩,
    ⟨35, true, ((mkRat (127783) 1000000))⟩,
    ⟨45, true, ((mkRat (146277) 1000000))⟩,
    ⟨234, true, ((mkRat (162327) 1000000))⟩,
    ⟨134, true, ((mkRat (8563) 62500))⟩,
    ⟨46, true, ((mkRat (35587) 250000))⟩,
    ⟨467, true, ((mkRat (52583) 500000))⟩,
    ⟨689, true, ((mkRat (110669) 1000000))⟩,
    ⟨489, true, ((mkRat (178203) 1000000))⟩,
    ⟨356, true, ((mkRat (62803) 500000))⟩,
    ⟨245, true, ((mkRat (25211) 250000))⟩,
    ⟨258, true, ((mkRat (68823) 500000))⟩,
    ⟨589, true, ((mkRat (145639) 1000000))⟩,
    ⟨28, true, ((mkRat (161823) 500000))⟩,
    ⟨36, false, ((mkRat (756003) 1000000))⟩,
    ⟨457, false, ((mkRat (360417) 500000))⟩,
    ⟨48, true, ((mkRat (82087) 250000))⟩,
    ⟨89, true, ((mkRat (331639) 1000000))⟩,
    ⟨345, true, ((mkRat (155803) 500000))⟩,
    ⟨348, true, ((mkRat (364203) 1000000))⟩,
    ⟨368, true, ((mkRat (296669) 1000000))⟩,
    ⟨145, true, ((mkRat (98413) 1000000))⟩,
    ⟨39, false, ((mkRat (5299) 10000))⟩,
    ⟨689, true, ((mkRat (112133) 1000000))⟩,
    ⟨235, true, ((mkRat (2517) 25000))⟩,
    ⟨45, true, ((mkRat (146281) 1000000))⟩,
    ⟨345, false, ((mkRat (2007) 3125))⟩,
    ⟨358, false, ((mkRat (356797) 500000))⟩,
    ⟨46, true, ((mkRat (142537) 1000000))⟩,
    ⟨468, true, ((mkRat (93139) 1000000))⟩,
    ⟨29, true, ((mkRat (391) 2500))⟩,
    ⟨89, false, ((mkRat (162471) 250000))⟩,
    ⟨368, false, ((mkRat (305551) 500000))⟩,
    ⟨48, true, ((mkRat (82169) 250000))⟩,
    ⟨368, true, ((mkRat (298133) 1000000))⟩,
    ⟨458, true, ((mkRat (279139) 1000000))⟩,
    ⟨35, true, ((mkRat (127799) 1000000))⟩,
    ⟨45, true, ((mkRat (146347) 1000000))⟩,
    ⟨234, true, ((mkRat (32681) 200000))⟩,
    ⟨134, true, ((mkRat (68731) 500000))⟩,
    ⟨46, true, ((mkRat (142547) 1000000))⟩,
    ⟨467, true, ((mkRat (52611) 500000))⟩,
    ⟨468, true, ((mkRat (93159) 1000000))⟩,
    ⟨689, true, ((mkRat (56321) 500000))⟩,
    ⟨489, true, ((mkRat (45001) 250000))⟩,
    ⟨356, true, ((mkRat (125611) 1000000))⟩,
    ⟨245, true, ((mkRat (25223) 250000))⟩,
    ⟨258, true, ((mkRat (2159) 15625))⟩,
    ⟨589, true, ((mkRat (147133) 1000000))⟩,
    ⟨28, true, ((mkRat (20261) 62500))⟩,
    ⟨36, false, ((mkRat (188951) 250000))⟩,
    ⟨457, false, ((mkRat (180191) 250000))⟩,
    ⟨48, true, ((mkRat (164353) 500000))⟩,
    ⟨89, true, ((mkRat (333133) 1000000))⟩,
    ⟨345, true, ((mkRat (311611) 1000000))⟩,
    ⟨348, true, ((mkRat (91501) 250000))⟩,
    ⟨368, true, ((mkRat (149321) 500000))⟩,
    ⟨458, true, ((mkRat (279159) 1000000))⟩,
    ⟨145, true, ((mkRat (9847) 100000))⟩,
    ⟨39, false, ((mkRat (264203) 500000))⟩,
    ⟨689, true, ((mkRat (56643) 500000))⟩,
    ⟨235, true, ((mkRat (63) 625))⟩,
    ⟨45, true, ((mkRat (146351) 1000000))⟩,
    ⟨345, false, ((mkRat (641937) 1000000))⟩,
    ⟨358, false, ((mkRat (713563) 1000000))⟩,
    ⟨46, true, ((mkRat (28523) 200000))⟩,
    ⟨468, true, ((mkRat (93467) 1000000))⟩,
    ⟨29, true, ((mkRat (156487) 1000000))⟩,
    ⟨89, false, ((mkRat (129971) 200000))⟩,
    ⟨368, false, ((mkRat (38193) 62500))⟩,
    ⟨48, true, ((mkRat (164541) 500000))⟩,
    ⟨368, true, ((mkRat (149643) 500000))⟩,
    ⟨458, true, ((mkRat (279467) 1000000))⟩,
    ⟨35, true, ((mkRat (25561) 200000))⟩,
    ⟨45, true, ((mkRat (36603) 250000))⟩,
    ⟨234, true, ((mkRat (163867) 1000000))⟩,
    ⟨134, true, ((mkRat (34417) 250000))⟩,
    ⟨46, true, ((mkRat (4457) 31250))⟩,
    ⟨467, true, ((mkRat (26311) 250000))⟩,
    ⟨468, true, ((mkRat (93511) 1000000))⟩,
    ⟨689, true, ((mkRat (113511) 1000000))⟩,
    ⟨489, true, ((mkRat (22597) 125000))⟩,
    ⟨356, true, ((mkRat (31403) 250000))⟩,
    ⟨245, true, ((mkRat (6307) 62500))⟩,
    ⟨258, true, ((mkRat (3461) 25000))⟩,
    ⟨589, true, ((mkRat (147773) 1000000))⟩,
    ⟨28, true, ((mkRat (8111) 25000))⟩,
    ⟨36, false, ((mkRat (755727) 1000000))⟩,
    ⟨457, false, ((mkRat (720699) 1000000))⟩,
    ⟨48, true, ((mkRat (65827) 200000))⟩,
    ⟨89, true, ((mkRat (333773) 1000000))⟩,
    ⟨345, true, ((mkRat (77903) 250000))⟩,
    ⟨348, true, ((mkRat (45847) 125000))⟩,
    ⟨368, true, ((mkRat (299511) 1000000))⟩,
    ⟨458, true, ((mkRat (279511) 1000000))⟩,
    ⟨145, true, ((mkRat (1539) 15625))⟩,
    ⟨39, false, ((mkRat (263883) 500000))⟩,
    ⟨689, true, ((mkRat (11379) 100000))⟩,
    ⟨235, true, ((mkRat (100851) 1000000))⟩,
    ⟨45, true, ((mkRat (146419) 1000000))⟩,
    ⟨345, false, ((mkRat (641811) 1000000))⟩,
    ⟨358, false, ((mkRat (713553) 1000000))⟩,
    ⟨46, true, ((mkRat (142653) 1000000))⟩,
    ⟨468, true, ((mkRat (5853) 62500))⟩,
    ⟨29, true, ((mkRat (156529) 1000000))⟩,
    ⟨89, false, ((mkRat (81231) 125000))⟩,
    ⟨368, false, ((mkRat (611077) 1000000))⟩,
    ⟨48, true, ((mkRat (329301) 1000000))⟩,
    ⟨368, true, ((mkRat (29979) 100000))⟩,
    ⟨458, true, ((mkRat (8739) 31250))⟩,
    ⟨35, true, ((mkRat (63903) 500000))⟩,
    ⟨45, true, ((mkRat (29289) 200000))⟩,
    ⟨234, true, ((mkRat (32813) 200000))⟩,
    ⟨134, true, ((mkRat (137757) 1000000))⟩,
    ⟨46, true, ((mkRat (2229) 15625))⟩,
    ⟨467, true, ((mkRat (105253) 1000000))⟩,
    ⟨468, true, ((mkRat (23417) 250000))⟩,
    ⟨689, true, ((mkRat (3559) 31250))⟩,
    ⟨489, true, ((mkRat (45277) 250000))⟩,
    ⟨245, true, ((mkRat (100921) 1000000))⟩,
    ⟨258, true, ((mkRat (69279) 500000))⟩,
    ⟨589, true, ((mkRat (148047) 1000000))⟩,
    ⟨28, true, ((mkRat (162279) 500000))⟩,
    ⟨36, false, ((mkRat (151139) 200000))⟩,
    ⟨36, true, ((mkRat (173209) 500000))⟩,
    ⟨457, false, ((mkRat (360333) 500000))⟩,
    ⟨48, true, ((mkRat (82331) 250000))⟩,
    ⟨89, true, ((mkRat (334047) 1000000))⟩,
    ⟨348, true, ((mkRat (91777) 250000))⟩,
    ⟨368, true, ((mkRat (18743) 62500))⟩,
    ⟨458, true, ((mkRat (69917) 250000))⟩,
    ⟨26, false, ((mkRat (820197) 1000000))⟩,
    ⟨145, true, ((mkRat (24627) 250000))⟩,
    ⟨39, false, ((mkRat (131873) 250000))⟩,
    ⟨689, true, ((mkRat (14251) 125000))⟩,
    ⟨235, true, ((mkRat (100873) 1000000))⟩,
    ⟨45, true, ((mkRat (9153) 62500))⟩,
    ⟨345, false, ((mkRat (4011) 6250))⟩,
    ⟨358, false, ((mkRat (14271) 20000))⟩,
    ⟨46, true, ((mkRat (35667) 250000))⟩,
    ⟨468, true, ((mkRat (46863) 500000))⟩,
    ⟨29, true, ((mkRat (39137) 250000))⟩,
    ⟨89, false, ((mkRat (649843) 1000000))⟩,
    ⟨368, false, ((mkRat (611071) 1000000))⟩,
    ⟨48, true, ((mkRat (164697) 500000))⟩,
    ⟨368, true, ((mkRat (37501) 125000))⟩,
    ⟨458, true, ((mkRat (139863) 500000))⟩,
    ⟨35, true, ((mkRat (127807) 1000000))⟩,
    ⟨45, true, ((mkRat (146459) 1000000))⟩,
    ⟨234, true, ((mkRat (3283) 20000))⟩,
    ⟨134, true, ((mkRat (27559) 200000))⟩,
    ⟨46, true, ((mkRat (14267) 100000))⟩,
    ⟨467, true, ((mkRat (105257) 1000000))⟩,
    ⟨468, true, ((mkRat (18747) 200000))⟩,
    ⟨689, true, ((mkRat (2281) 20000))⟩,
    ⟨489, true, ((mkRat (29) 160))⟩,
    ⟨245, true, ((mkRat (4037) 40000))⟩,
    ⟨258, true, ((mkRat (8663) 62500))⟩,
    ⟨589, true, ((mkRat (37041) 250000))⟩,
    ⟨28, true, ((mkRat (5072) 15625))⟩,
    ⟨36, false, ((mkRat (755681) 1000000))⟩,
    ⟨457, false, ((mkRat (180163) 250000))⟩,
    ⟨48, true, ((mkRat (65881) 200000))⟩,
    ⟨89, true, ((mkRat (83541) 250000))⟩,
    ⟨348, true, ((mkRat (1469) 4000))⟩,
    ⟨368, true, ((mkRat (6001) 20000))⟩,
    ⟨458, true, ((mkRat (55947) 200000))⟩,
    ⟨359, true, ((mkRat (52513) 500000))⟩,
    ⟨145, true, ((mkRat (6157) 62500))⟩,
    ⟨39, false, ((mkRat (4219) 8000))⟩,
    ⟨689, true, ((mkRat (57051) 500000))⟩,
    ⟨235, true, ((mkRat (50441) 500000))⟩,
    ⟨45, true, ((mkRat (146461) 1000000))⟩,
    ⟨345, false, ((mkRat (641737) 1000000))⟩,
    ⟨358, false, ((mkRat (178387) 250000))⟩,
    ⟨46, true, ((mkRat (5707) 40000))⟩,
    ⟨468, true, ((mkRat (293) 3125))⟩,
    ⟨29, true, ((mkRat (39139) 250000))⟩,
    ⟨89, false, ((mkRat (8123) 12500))⟩,
    ⟨368, false, ((mkRat (611069) 1000000))⟩,
    ⟨48, true, ((mkRat (65887) 200000))⟩,
    ⟨368, true, ((mkRat (150051) 500000))⟩,
    ⟨458, true, ((mkRat (3497) 12500))⟩,
    ⟨35, true, ((mkRat (1997) 15625))⟩,
    ⟨45, true, ((mkRat (29293) 200000))⟩,
    ⟨134, true, ((mkRat (137811) 1000000))⟩,
    ⟨46, true, ((mkRat (35669) 250000))⟩,
    ⟨468, true, ((mkRat (23441) 250000))⟩,
    ⟨689, true, ((mkRat (2853) 25000))⟩,
    ⟨489, true, ((mkRat (181311) 1000000))⟩,
    ⟨245, true, ((mkRat (100927) 1000000))⟩,
    ⟨258, true, ((mkRat (13863) 100000))⟩,
    ⟨589, true, ((mkRat (74107) 500000))⟩,
    ⟨28, true, ((mkRat (32463) 100000))⟩,
    ⟨36, false, ((mkRat (30227) 40000))⟩,
    ⟨48, true, ((mkRat (2059) 6250))⟩,
    ⟨89, true, ((mkRat (167107) 500000))⟩,
    ⟨348, true, ((mkRat (367311) 1000000))⟩,
    ⟨368, true, ((mkRat (7503) 25000))⟩,
    ⟨458, true, ((mkRat (69941) 250000))⟩,
    ⟨145, true, ((mkRat (49257) 500000))⟩,
    ⟨39, false, ((mkRat (21093) 40000))⟩,
    ⟨689, true, ((mkRat (57071) 500000))⟩,
    ⟨45, true, ((mkRat (73233) 500000))⟩,
    ⟨345, false, ((mkRat (641727) 1000000))⟩,
    ⟨46, true, ((mkRat (71339) 500000))⟩,
    ⟨468, true, ((mkRat (3751) 40000))⟩,
    ⟨29, true, ((mkRat (1957) 12500))⟩,
    ⟨89, false, ((mkRat (649839) 1000000))⟩,
    ⟨48, true, ((mkRat (329453) 1000000))⟩,
    ⟨368, true, ((mkRat (150071) 500000))⟩,
    ⟨458, true, ((mkRat (11191) 40000))⟩,
    ⟨45, true, ((mkRat (36617) 250000))⟩,
    ⟨468, true, ((mkRat (5861) 62500))⟩,
    ⟨689, true, ((mkRat (2283) 20000))⟩,
    ⟨489, true, ((mkRat (181337) 1000000))⟩,
    ⟨245, true, ((mkRat (1577) 15625))⟩,
    ⟨589, true, ((mkRat (37059) 250000))⟩,
    ⟨24, true, ((mkRat (85099) 250000))⟩,
    ⟨348, true, ((mkRat (367337) 1000000))⟩,
    ⟨358, true, ((mkRat (173131) 500000))⟩,
    ⟨368, true, ((mkRat (6003) 20000))⟩,
    ⟨458, true, ((mkRat (8743) 31250))⟩,
    ⟨13, true, ((mkRat (85099) 250000))⟩,
    ⟨345, false, ((mkRat (320861) 500000))⟩,
    ⟨468, true, ((mkRat (93781) 1000000))⟩]
theorem bittt_node_rpmpmmpmpmmStage0Records_eq : bittt_node_rpmpmmpmpmmStage0Records = bittt_node_rpmpmmpmpmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpmpmmStage0Area0_checked :
    bittt_node_rpmpmmpmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 bittt_node_rpmpmmpmpmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Area1_checked :
    bittt_node_rpmpmmpmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 bittt_node_rpmpmmpmpmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Area2_checked :
    bittt_node_rpmpmmpmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 bittt_node_rpmpmmpmpmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Area3_checked :
    bittt_node_rpmpmmpmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 bittt_node_rpmpmmpmpmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Area4_checked :
    bittt_node_rpmpmmpmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 bittt_node_rpmpmmpmpmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Area5_checked :
    bittt_node_rpmpmmpmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 bittt_node_rpmpmmpmpmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Area6_checked :
    bittt_node_rpmpmmpmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 bittt_node_rpmpmmpmpmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Area7_checked :
    bittt_node_rpmpmmpmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 bittt_node_rpmpmmpmpmmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Area8_checked :
    bittt_node_rpmpmmpmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 bittt_node_rpmpmmpmpmmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Area9_checked :
    bittt_node_rpmpmmpmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 bittt_node_rpmpmmpmpmmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Area10_checked :
    bittt_node_rpmpmmpmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 bittt_node_rpmpmmpmpmmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Area11_checked :
    bittt_node_rpmpmmpmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 bittt_node_rpmpmmpmpmmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Area12_checked :
    bittt_node_rpmpmmpmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 bittt_node_rpmpmmpmpmmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Area13_checked :
    bittt_node_rpmpmmpmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 bittt_node_rpmpmmpmpmmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Area14_checked :
    bittt_node_rpmpmmpmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 bittt_node_rpmpmmpmpmmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Area15_checked :
    bittt_node_rpmpmmpmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 bittt_node_rpmpmmpmpmmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Area16_checked :
    bittt_node_rpmpmmpmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 bittt_node_rpmpmmpmpmmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Area17_checked :
    bittt_node_rpmpmmpmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 bittt_node_rpmpmmpmpmmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Area18_checked :
    bittt_node_rpmpmmpmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 bittt_node_rpmpmmpmpmmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Area19_checked :
    bittt_node_rpmpmmpmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 bittt_node_rpmpmmpmpmmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Area20_checked :
    bittt_node_rpmpmmpmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 bittt_node_rpmpmmpmpmmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Area21_checked :
    bittt_node_rpmpmmpmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 bittt_node_rpmpmmpmpmmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Area22_checked :
    bittt_node_rpmpmmpmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 bittt_node_rpmpmmpmpmmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Area23_checked :
    bittt_node_rpmpmmpmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 bittt_node_rpmpmmpmpmmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Area24_checked :
    bittt_node_rpmpmmpmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 bittt_node_rpmpmmpmpmmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Area25_checked :
    bittt_node_rpmpmmpmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 bittt_node_rpmpmmpmpmmStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Area26_checked :
    bittt_node_rpmpmmpmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 bittt_node_rpmpmmpmpmmStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Area27_checked :
    bittt_node_rpmpmmpmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 bittt_node_rpmpmmpmpmmStage0Records (324,5) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Area_checked :
    bittt_node_rpmpmmpmpmmStage0.area.check .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpmpmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 5)] bittt_node_rpmpmmpmpmmStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpmpmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmStage0Area0_checked, bittt_node_rpmpmmpmpmmStage0Area1_checked, bittt_node_rpmpmmpmpmmStage0Area2_checked, bittt_node_rpmpmmpmpmmStage0Area3_checked, bittt_node_rpmpmmpmpmmStage0Area4_checked, bittt_node_rpmpmmpmpmmStage0Area5_checked, bittt_node_rpmpmmpmpmmStage0Area6_checked, bittt_node_rpmpmmpmpmmStage0Area7_checked, bittt_node_rpmpmmpmpmmStage0Area8_checked, bittt_node_rpmpmmpmpmmStage0Area9_checked, bittt_node_rpmpmmpmpmmStage0Area10_checked, bittt_node_rpmpmmpmpmmStage0Area11_checked, bittt_node_rpmpmmpmpmmStage0Area12_checked, bittt_node_rpmpmmpmpmmStage0Area13_checked, bittt_node_rpmpmmpmpmmStage0Area14_checked, bittt_node_rpmpmmpmpmmStage0Area15_checked, bittt_node_rpmpmmpmpmmStage0Area16_checked, bittt_node_rpmpmmpmpmmStage0Area17_checked, bittt_node_rpmpmmpmpmmStage0Area18_checked, bittt_node_rpmpmmpmpmmStage0Area19_checked, bittt_node_rpmpmmpmpmmStage0Area20_checked, bittt_node_rpmpmmpmpmmStage0Area21_checked, bittt_node_rpmpmmpmpmmStage0Area22_checked, bittt_node_rpmpmmpmpmmStage0Area23_checked, bittt_node_rpmpmmpmpmmStage0Area24_checked, bittt_node_rpmpmmpmpmmStage0Area25_checked, bittt_node_rpmpmmpmpmmStage0Area26_checked, bittt_node_rpmpmmpmpmmStage0Area27_checked]

theorem bittt_node_rpmpmmpmpmmStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpmpmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 bittt_node_rpmpmmpmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmpmpmmStage0.coordinate.factors (8,6)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 bittt_node_rpmpmmpmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Factors_checked : bittt_node_rpmpmmpmpmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 bittt_node_rpmpmmpmpmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmStage0Factors0_checked, bittt_node_rpmpmmpmpmmStage0Factors1_checked]

def bittt_node_rpmpmmpmpmmStage0CutData1 : List Cut := (bittt_node_rpmpmmpmpmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpmpmmStage0CutBox1 : Box := [((mkRat (85099) 250000), 1), ((mkRat (85099) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (87593) 500000), (mkRat (648441) 1000000)), ((mkRat (168129) 1000000), (mkRat (322737) 500000)), ((mkRat (106987) 500000), (mkRat (25741) 40000)), ((mkRat (98071) 250000), (mkRat (906859) 1000000)), ((mkRat (733889) 1000000), 1), ((mkRat (214457) 500000), (mkRat (11027) 12500)), ((mkRat (249001) 500000), (mkRat (441077) 500000)), ((mkRat (739461) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (780757) 1000000))]
theorem bittt_node_rpmpmmpmpmmStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0CutData1 = some bittt_node_rpmpmmpmpmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmStage0CutData2 : List Cut := (bittt_node_rpmpmmpmpmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpmpmmStage0CutBox2 : Box := [((mkRat (85099) 250000), 1), ((mkRat (85099) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (176733) 1000000), (mkRat (648441) 1000000)), ((mkRat (168207) 1000000), (mkRat (322737) 500000)), ((mkRat (106999) 500000), (mkRat (25741) 40000)), ((mkRat (98071) 250000), (mkRat (906859) 1000000)), ((mkRat (733889) 1000000), 1), ((mkRat (214457) 500000), (mkRat (11027) 12500)), ((mkRat (249001) 500000), (mkRat (441077) 500000)), ((mkRat (739461) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (385107) 500000))]
theorem bittt_node_rpmpmmpmpmmStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmStage0CutBox1 bittt_node_rpmpmmpmpmmStage0CutData2 = some bittt_node_rpmpmmpmpmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmStage0CutData3 : List Cut := (bittt_node_rpmpmmpmpmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpmpmmStage0CutBox3 : Box := [((mkRat (85099) 250000), 1), ((mkRat (85099) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (176733) 1000000), (mkRat (617311) 1000000)), ((mkRat (168207) 1000000), (mkRat (322737) 500000)), ((mkRat (214217) 1000000), (mkRat (630189) 1000000)), ((mkRat (98071) 250000), (mkRat (906511) 1000000)), ((mkRat (733889) 1000000), 1), ((mkRat (214457) 500000), (mkRat (11027) 12500)), ((mkRat (249001) 500000), (mkRat (441077) 500000)), ((mkRat (370157) 500000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (385107) 500000))]
theorem bittt_node_rpmpmmpmpmmStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmStage0CutBox2 bittt_node_rpmpmmpmpmmStage0CutData3 = some bittt_node_rpmpmmpmpmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmStage0CutData4 : List Cut := (bittt_node_rpmpmmpmpmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpmpmmStage0CutBox4 : Box := [((mkRat (85099) 250000), 1), ((mkRat (85099) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (22133) 125000), (mkRat (616811) 1000000)), ((mkRat (168803) 1000000), (mkRat (322737) 500000)), ((mkRat (214217) 1000000), (mkRat (630189) 1000000)), ((mkRat (39237) 100000), (mkRat (113299) 125000)), ((mkRat (733889) 1000000), 1), ((mkRat (214457) 500000), (mkRat (11027) 12500)), ((mkRat (249001) 500000), (mkRat (441077) 500000)), ((mkRat (370157) 500000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (385107) 500000))]
theorem bittt_node_rpmpmmpmpmmStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmStage0CutBox3 bittt_node_rpmpmmpmpmmStage0CutData4 = some bittt_node_rpmpmmpmpmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmStage0CutData5 : List Cut := (bittt_node_rpmpmmpmpmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpmpmmStage0CutBox5 : Box := [((mkRat (85099) 250000), 1), ((mkRat (85099) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (88567) 500000), (mkRat (616691) 1000000)), ((mkRat (33789) 200000), (mkRat (322737) 500000)), ((mkRat (214353) 1000000), (mkRat (630177) 1000000)), ((mkRat (39237) 100000), (mkRat (113299) 125000)), ((mkRat (733889) 1000000), 1), ((mkRat (214457) 500000), (mkRat (11027) 12500)), ((mkRat (249001) 500000), (mkRat (441077) 500000)), ((mkRat (370157) 500000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (385107) 500000))]
theorem bittt_node_rpmpmmpmpmmStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmStage0CutBox4 bittt_node_rpmpmmpmpmmStage0CutData5 = some bittt_node_rpmpmmpmpmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmStage0CutData6 : List Cut := (bittt_node_rpmpmmpmpmmStage0.coordinate.updates.drop 25).take 1
def bittt_node_rpmpmmpmpmmStage0CutBox6 : Box := [((mkRat (85099) 250000), 1), ((mkRat (85099) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (88567) 500000), (mkRat (616691) 1000000)), ((mkRat (33789) 200000), (mkRat (322737) 500000)), ((mkRat (214353) 1000000), (mkRat (630177) 1000000)), ((mkRat (392419) 1000000), (mkRat (113299) 125000)), ((mkRat (733889) 1000000), 1), ((mkRat (214457) 500000), (mkRat (11027) 12500)), ((mkRat (249001) 500000), (mkRat (441077) 500000)), ((mkRat (370157) 500000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (385107) 500000))]
theorem bittt_node_rpmpmmpmpmmStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmStage0CutBox5 bittt_node_rpmpmmpmpmmStage0CutData6 = some bittt_node_rpmpmmpmpmmStage0CutBox6 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0.coordinate.updates = some bittt_node_rpmpmmpmpmmStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmpmpmmStage0CutData1 ++ (bittt_node_rpmpmmpmpmmStage0CutData2 ++ (bittt_node_rpmpmmpmpmmStage0CutData3 ++ (bittt_node_rpmpmmpmpmmStage0CutData4 ++ (bittt_node_rpmpmmpmpmmStage0CutData5 ++ (bittt_node_rpmpmmpmpmmStage0CutData6)))))
  have hUpdates : chunks = bittt_node_rpmpmmpmpmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpmpmmStage0CutBox6 = bittt_node_rpmpmmpmpmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmStage0Input updates = some bittt_node_rpmpmmpmpmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpmpmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmStage0Cut5_checked (bittt_node_rpmpmmpmpmmStage0Cut6_checked)))))))

theorem bittt_node_rpmpmmpmpmmStage0Coordinate_checked :
    bittt_node_rpmpmmpmpmmStage0.coordinate.check .bittt bittt_node_rpmpmmpmpmmStage0Input bittt_node_rpmpmmpmpmmStage0Facts5 bittt_node_rpmpmmpmpmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpmpmmStage0Factors_checked bittt_node_rpmpmmpmpmmStage0Cuts_checked

theorem bittt_node_rpmpmmpmpmmStage0_checked : bittt_node_rpmpmmpmpmmStage0.check .bittt bittt_node_rpmpmmpmpmmStage0Input (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpmpmmStage0Signs_checked bittt_node_rpmpmmpmpmmStage0Area_checked (bittt_node_rpmpmmpmpmmStage0Records_eq ▸ bittt_node_rpmpmmpmpmmStage0Coordinate_checked)

def bittt_node_rpmpmmpmpmmStage1Input : Box := [((mkRat (85099) 250000), 1), ((mkRat (85099) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (88567) 500000), (mkRat (616691) 1000000)), ((mkRat (33789) 200000), (mkRat (322737) 500000)), ((mkRat (214353) 1000000), (mkRat (630177) 1000000)), ((mkRat (392419) 1000000), (mkRat (113299) 125000)), ((mkRat (733889) 1000000), 1), ((mkRat (214457) 500000), (mkRat (11027) 12500)), ((mkRat (249001) 500000), (mkRat (441077) 500000)), ((mkRat (370157) 500000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (385107) 500000))]

def bittt_node_rpmpmmpmpmmStage1Facts0 : List SFact := (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))

def bittt_node_rpmpmmpmpmmStage1SignData1 : List SignStep := (bittt_node_rpmpmmpmpmmStage1.signs.drop 0).take 8
def bittt_node_rpmpmmpmpmmStage1Facts1 : List SFact := bittt_node_rpmpmmpmpmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmStage1Facts0
theorem bittt_node_rpmpmmpmpmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts0 bittt_node_rpmpmmpmpmmStage1SignData1 = some bittt_node_rpmpmmpmpmmStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmStage1SignData2 : List SignStep := (bittt_node_rpmpmmpmpmmStage1.signs.drop 8).take 8
def bittt_node_rpmpmmpmpmmStage1Facts2 : List SFact := bittt_node_rpmpmmpmpmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmStage1Facts1
theorem bittt_node_rpmpmmpmpmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts1 bittt_node_rpmpmmpmpmmStage1SignData2 = some bittt_node_rpmpmmpmpmmStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmStage1SignData3 : List SignStep := (bittt_node_rpmpmmpmpmmStage1.signs.drop 16).take 8
def bittt_node_rpmpmmpmpmmStage1Facts3 : List SFact := bittt_node_rpmpmmpmpmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmStage1Facts2
theorem bittt_node_rpmpmmpmpmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts2 bittt_node_rpmpmmpmpmmStage1SignData3 = some bittt_node_rpmpmmpmpmmStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmStage1SignData4 : List SignStep := (bittt_node_rpmpmmpmpmmStage1.signs.drop 24).take 8
def bittt_node_rpmpmmpmpmmStage1Facts4 : List SFact := bittt_node_rpmpmmpmpmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmStage1Facts3
theorem bittt_node_rpmpmmpmpmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts3 bittt_node_rpmpmmpmpmmStage1SignData4 = some bittt_node_rpmpmmpmpmmStage1Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmStage1SignData5 : List SignStep := (bittt_node_rpmpmmpmpmmStage1.signs.drop 32).take 5
def bittt_node_rpmpmmpmpmmStage1Facts5 : List SFact := bittt_node_rpmpmmpmpmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmStage1Facts4
theorem bittt_node_rpmpmmpmpmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts4 bittt_node_rpmpmmpmpmmStage1SignData5 = some bittt_node_rpmpmmpmpmmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts0 bittt_node_rpmpmmpmpmmStage1.signs = some bittt_node_rpmpmmpmpmmStage1Facts5 := by
  let chunks := bittt_node_rpmpmmpmpmmStage1SignData1 ++ (bittt_node_rpmpmmpmpmmStage1SignData2 ++ (bittt_node_rpmpmmpmpmmStage1SignData3 ++ (bittt_node_rpmpmmpmpmmStage1SignData4 ++ (bittt_node_rpmpmmpmpmmStage1SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpmpmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts0 steps = some bittt_node_rpmpmmpmpmmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmpmmStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmpmpmmStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmpmpmmStage1Signs3_checked (replaySigns_compose bittt_node_rpmpmmpmpmmStage1Signs4_checked (bittt_node_rpmpmmpmpmmStage1Signs5_checked)))))

theorem bittt_node_rpmpmmpmpmmStage1Seeds0_checked :
    (listSlice bittt_node_rpmpmmpmpmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Seeds1_checked :
    (listSlice bittt_node_rpmpmmpmpmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Seeds2_checked :
    (listSlice bittt_node_rpmpmmpmpmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Seeds3_checked :
    (listSlice bittt_node_rpmpmmpmpmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Seeds4_checked :
    (listSlice bittt_node_rpmpmmpmpmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Seeds5_checked :
    (listSlice bittt_node_rpmpmmpmpmmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Seeds6_checked :
    (listSlice bittt_node_rpmpmmpmpmmStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Seeds7_checked :
    (listSlice bittt_node_rpmpmmpmpmmStage1.area.seeds (56,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Seeds_checked : bittt_node_rpmpmmpmpmmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmStage1Seeds0_checked, bittt_node_rpmpmmpmpmmStage1Seeds1_checked, bittt_node_rpmpmmpmpmmStage1Seeds2_checked, bittt_node_rpmpmmpmpmmStage1Seeds3_checked, bittt_node_rpmpmmpmpmmStage1Seeds4_checked, bittt_node_rpmpmmpmpmmStage1Seeds5_checked, bittt_node_rpmpmmpmpmmStage1Seeds6_checked, bittt_node_rpmpmmpmpmmStage1Seeds7_checked]

def bittt_node_rpmpmmpmpmmStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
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
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨38, false, ((mkRat (476842907) 500000000))⟩,
    ⟨47, false, ((mkRat (480055499) 500000000))⟩,
    ⟨48, false, ((mkRat (406652399) 500000000))⟩,
    ⟨49, false, ((mkRat (853009567) 1000000000))⟩,
    ⟨78, false, ((mkRat (196599992543) 250000000000))⟩,
    ⟨89, false, ((mkRat (363044817619) 500000000000))⟩,
    ⟨345, false, ((mkRat (638065600159) 907000000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨389, false, ((mkRat (112568686337) 500000000000))⟩,
    ⟨36, false, ((mkRat (805351) 1000000))⟩,
    ⟨39, false, ((mkRat (290843) 500000))⟩,
    ⟨45, true, ((mkRat (108931) 1000000))⟩,
    ⟨35, true, ((mkRat (51623) 500000))⟩,
    ⟨45, true, ((mkRat (997) 8000))⟩,
    ⟨234, true, ((mkRat (148857) 1000000))⟩,
    ⟨39, true, ((mkRat (99531) 500000))⟩,
    ⟨134, true, ((mkRat (127733) 1000000))⟩,
    ⟨46, true, ((mkRat (3977) 31250))⟩,
    ⟨489, true, ((mkRat (155563) 1000000))⟩,
    ⟨356, true, ((mkRat (24379) 200000))⟩,
    ⟨258, true, ((mkRat (123099) 1000000))⟩,
    ⟨578, true, ((mkRat (65433) 500000))⟩,
    ⟨589, true, ((mkRat (113417) 1000000))⟩,
    ⟨28, true, ((mkRat (309099) 1000000))⟩,
    ⟨36, false, ((mkRat (771087) 1000000))⟩,
    ⟨89, false, ((mkRat (82703) 125000))⟩,
    ⟨48, true, ((mkRat (19579) 62500))⟩,
    ⟨78, true, ((mkRat (158433) 500000))⟩,
    ⟨89, true, ((mkRat (299417) 1000000))⟩,
    ⟨345, true, ((mkRat (61579) 200000))⟩,
    ⟨348, true, ((mkRat (341563) 1000000))⟩,
    ⟨145, true, ((mkRat (97189) 1000000))⟩,
    ⟨19, false, ((mkRat (438943) 500000))⟩,
    ⟨39, false, ((mkRat (561269) 1000000))⟩,
    ⟨689, true, ((mkRat (96663) 1000000))⟩,
    ⟨235, true, ((mkRat (99089) 1000000))⟩,
    ⟨578, true, ((mkRat (166221) 1000000))⟩,
    ⟨589, true, ((mkRat (28723) 250000))⟩,
    ⟨358, false, ((mkRat (358561) 500000))⟩,
    ⟨45, true, ((mkRat (8849) 62500))⟩,
    ⟨345, false, ((mkRat (651573) 1000000))⟩,
    ⟨46, true, ((mkRat (5593) 40000))⟩,
    ⟨368, false, ((mkRat (38407) 62500))⟩,
    ⟨49, false, ((mkRat (83941) 100000))⟩,
    ⟨29, true, ((mkRat (153853) 1000000))⟩,
    ⟨89, false, ((mkRat (650951) 1000000))⟩,
    ⟨48, true, ((mkRat (13033) 40000))⟩,
    ⟨89, true, ((mkRat (75223) 250000))⟩,
    ⟨368, true, ((mkRat (282663) 1000000))⟩,
    ⟨35, true, ((mkRat (127589) 1000000))⟩,
    ⟨45, true, ((mkRat (1457) 10000))⟩,
    ⟨234, true, ((mkRat (4821) 31250))⟩,
    ⟨134, true, ((mkRat (134887) 1000000))⟩,
    ⟨46, true, ((mkRat (140413) 1000000))⟩,
    ⟨467, true, ((mkRat (52311) 500000))⟩,
    ⟨689, true, ((mkRat (393) 4000))⟩,
    ⟨489, true, ((mkRat (164849) 1000000))⟩,
    ⟨356, true, ((mkRat (125199) 1000000))⟩,
    ⟨245, true, ((mkRat (25101) 250000))⟩,
    ⟨258, true, ((mkRat (67449) 500000))⟩,
    ⟨589, true, ((mkRat (67109) 500000))⟩,
    ⟨28, true, ((mkRat (160449) 500000))⟩,
    ⟨36, false, ((mkRat (378969) 500000))⟩,
    ⟨457, false, ((mkRat (721411) 1000000))⟩,
    ⟨48, true, ((mkRat (326413) 1000000))⟩,
    ⟨89, true, ((mkRat (160109) 500000))⟩,
    ⟨345, true, ((mkRat (311199) 1000000))⟩,
    ⟨348, true, ((mkRat (350849) 1000000))⟩,
    ⟨368, true, ((mkRat (1137) 4000))⟩,
    ⟨145, true, ((mkRat (98139) 1000000))⟩,
    ⟨39, false, ((mkRat (135117) 250000))⟩,
    ⟨689, true, ((mkRat (104511) 1000000))⟩,
    ⟨235, true, ((mkRat (24947) 250000))⟩,
    ⟨45, true, ((mkRat (18223) 125000))⟩,
    ⟨345, false, ((mkRat (25787) 40000))⟩,
    ⟨358, false, ((mkRat (713349) 1000000))⟩,
    ⟨46, true, ((mkRat (141927) 1000000))⟩,
    ⟨368, false, ((mkRat (1913) 3125))⟩,
    ⟨29, true, ((mkRat (155879) 1000000))⟩,
    ⟨89, false, ((mkRat (162447) 250000))⟩,
    ⟨368, false, ((mkRat (38197) 62500))⟩,
    ⟨48, true, ((mkRat (327927) 1000000))⟩,
    ⟨368, true, ((mkRat (290511) 1000000))⟩,
    ⟨35, true, ((mkRat (63909) 500000))⟩,
    ⟨45, true, ((mkRat (146261) 1000000))⟩,
    ⟨234, true, ((mkRat (160209) 1000000))⟩,
    ⟨134, true, ((mkRat (135949) 1000000))⟩,
    ⟨46, true, ((mkRat (35499) 250000))⟩,
    ⟨467, true, ((mkRat (105067) 1000000))⟩,
    ⟨689, true, ((mkRat (106613) 1000000))⟩,
    ⟨489, true, ((mkRat (174519) 1000000))⟩,
    ⟨356, true, ((mkRat (125577) 1000000))⟩,
    ⟨245, true, ((mkRat (100797) 1000000))⟩,
    ⟨258, true, ((mkRat (27297) 200000))⟩,
    ⟨589, true, ((mkRat (142159) 1000000))⟩,
    ⟨28, true, ((mkRat (64497) 200000))⟩,
    ⟨36, false, ((mkRat (151271) 200000))⟩,
    ⟨457, false, ((mkRat (14417) 20000))⟩,
    ⟨48, true, ((mkRat (81999) 250000))⟩,
    ⟨89, true, ((mkRat (328159) 1000000))⟩,
    ⟨345, true, ((mkRat (311577) 1000000))⟩,
    ⟨348, true, ((mkRat (360519) 1000000))⟩,
    ⟨368, true, ((mkRat (292613) 1000000))⟩,
    ⟨145, true, ((mkRat (2457) 25000))⟩,
    ⟨39, false, ((mkRat (532527) 1000000))⟩,
    ⟨689, true, ((mkRat (21951) 200000))⟩,
    ⟨235, true, ((mkRat (50223) 500000))⟩,
    ⟨45, true, ((mkRat (146271) 1000000))⟩,
    ⟨345, false, ((mkRat (642671) 1000000))⟩,
    ⟨358, false, ((mkRat (712919) 1000000))⟩,
    ⟨46, true, ((mkRat (3561) 25000))⟩,
    ⟨29, true, ((mkRat (6249) 40000))⟩,
    ⟨89, false, ((mkRat (324643) 500000))⟩,
    ⟨368, false, ((mkRat (611007) 1000000))⟩,
    ⟨48, true, ((mkRat (8211) 25000))⟩,
    ⟨368, true, ((mkRat (59151) 200000))⟩,
    ⟨35, true, ((mkRat (127917) 1000000))⟩,
    ⟨45, true, ((mkRat (9153) 62500))⟩,
    ⟨234, true, ((mkRat (81299) 500000))⟩,
    ⟨134, true, ((mkRat (27411) 200000))⟩,
    ⟨46, true, ((mkRat (71233) 500000))⟩,
    ⟨467, true, ((mkRat (105199) 1000000))⟩,
    ⟨689, true, ((mkRat (27709) 250000))⟩,
    ⟨489, true, ((mkRat (44627) 250000))⟩,
    ⟨356, true, ((mkRat (6281) 50000))⟩,
    ⟨245, true, ((mkRat (100861) 1000000))⟩,
    ⟨258, true, ((mkRat (137707) 1000000))⟩,
    ⟨589, true, ((mkRat (36421) 250000))⟩,
    ⟨28, true, ((mkRat (323707) 1000000))⟩,
    ⟨36, false, ((mkRat (151177) 200000))⟩,
    ⟨457, false, ((mkRat (720663) 1000000))⟩,
    ⟨48, true, ((mkRat (164233) 500000))⟩,
    ⟨89, true, ((mkRat (82921) 250000))⟩,
    ⟨345, true, ((mkRat (15581) 50000))⟩,
    ⟨348, true, ((mkRat (91127) 250000))⟩,
    ⟨368, true, ((mkRat (74209) 250000))⟩,
    ⟨145, true, ((mkRat (4921) 50000))⟩,
    ⟨39, false, ((mkRat (264501) 500000))⟩,
    ⟨689, true, ((mkRat (56153) 500000))⟩,
    ⟨235, true, ((mkRat (10071) 100000))⟩,
    ⟨45, true, ((mkRat (36613) 250000))⟩,
    ⟨345, false, ((mkRat (64183) 100000))⟩,
    ⟨358, false, ((mkRat (712733) 1000000))⟩,
    ⟨46, true, ((mkRat (142653) 1000000))⟩,
    ⟨468, true, ((mkRat (93243) 1000000))⟩,
    ⟨29, true, ((mkRat (78213) 500000))⟩,
    ⟨89, false, ((mkRat (324607) 500000))⟩,
    ⟨368, false, ((mkRat (76369) 125000))⟩,
    ⟨48, true, ((mkRat (5139) 15625))⟩,
    ⟨368, true, ((mkRat (149153) 500000))⟩,
    ⟨458, true, ((mkRat (279243) 1000000))⟩,
    ⟨35, true, ((mkRat (127931) 1000000))⟩,
    ⟨45, true, ((mkRat (14653) 100000))⟩,
    ⟨234, true, ((mkRat (81841) 500000))⟩,
    ⟨134, true, ((mkRat (137511) 1000000))⟩,
    ⟨46, true, ((mkRat (17833) 125000))⟩,
    ⟨467, true, ((mkRat (21051) 200000))⟩,
    ⟨468, true, ((mkRat (46639) 500000))⟩,
    ⟨689, true, ((mkRat (112817) 1000000))⟩,
    ⟨489, true, ((mkRat (90159) 500000))⟩,
    ⟨356, true, ((mkRat (201) 1600))⟩,
    ⟨245, true, ((mkRat (25227) 250000))⟩,
    ⟨258, true, ((mkRat (17281) 125000))⟩,
    ⟨589, true, ((mkRat (7359) 50000))⟩,
    ⟨28, true, ((mkRat (40531) 125000))⟩,
    ⟨36, false, ((mkRat (755687) 1000000))⟩,
    ⟨457, false, ((mkRat (720581) 1000000))⟩,
    ⟨48, true, ((mkRat (164471) 500000))⟩,
    ⟨89, true, ((mkRat (16659) 50000))⟩,
    ⟨345, true, ((mkRat (2493) 8000))⟩,
    ⟨348, true, ((mkRat (183159) 500000))⟩,
    ⟨368, true, ((mkRat (298817) 1000000))⟩,
    ⟨458, true, ((mkRat (139639) 500000))⟩,
    ⟨145, true, ((mkRat (98477) 1000000))⟩,
    ⟨39, false, ((mkRat (263753) 500000))⟩,
    ⟨689, true, ((mkRat (113463) 1000000))⟩,
    ⟨235, true, ((mkRat (100831) 1000000))⟩,
    ⟨45, true, ((mkRat (18317) 125000))⟩,
    ⟨345, false, ((mkRat (160383) 250000))⟩,
    ⟨358, false, ((mkRat (356353) 500000))⟩,
    ⟨46, true, ((mkRat (35683) 250000))⟩,
    ⟨468, true, ((mkRat (93589) 1000000))⟩,
    ⟨29, true, ((mkRat (78257) 500000))⟩,
    ⟨89, false, ((mkRat (649187) 1000000))⟩,
    ⟨368, false, ((mkRat (76367) 125000))⟩,
    ⟨48, true, ((mkRat (329321) 1000000))⟩,
    ⟨368, true, ((mkRat (299463) 1000000))⟩,
    ⟨458, true, ((mkRat (279589) 1000000))⟩,
    ⟨35, true, ((mkRat (1999) 15625))⟩,
    ⟨45, true, ((mkRat (36649) 250000))⟩,
    ⟨234, true, ((mkRat (82073) 500000))⟩,
    ⟨134, true, ((mkRat (68859) 500000))⟩,
    ⟨46, true, ((mkRat (7137) 50000))⟩,
    ⟨467, true, ((mkRat (105277) 1000000))⟩,
    ⟨468, true, ((mkRat (46817) 500000))⟩,
    ⟨689, true, ((mkRat (113689) 1000000))⟩,
    ⟨489, true, ((mkRat (181093) 1000000))⟩,
    ⟨245, true, ((mkRat (1577) 15625))⟩,
    ⟨258, true, ((mkRat (27703) 200000))⟩,
    ⟨589, true, ((mkRat (73911) 500000))⟩,
    ⟨28, true, ((mkRat (64903) 200000))⟩,
    ⟨36, false, ((mkRat (755611) 1000000))⟩,
    ⟨457, false, ((mkRat (144103) 200000))⟩,
    ⟨48, true, ((mkRat (164687) 500000))⟩,
    ⟨89, true, ((mkRat (166911) 500000))⟩,
    ⟨348, true, ((mkRat (367093) 1000000))⟩,
    ⟨368, true, ((mkRat (299689) 1000000))⟩,
    ⟨458, true, ((mkRat (139817) 500000))⟩,
    ⟨145, true, ((mkRat (98503) 1000000))⟩,
    ⟨39, false, ((mkRat (32929) 62500))⟩,
    ⟨689, true, ((mkRat (11397) 100000))⟩,
    ⟨235, true, ((mkRat (50441) 500000))⟩,
    ⟨45, true, ((mkRat (36651) 250000))⟩,
    ⟨345, false, ((mkRat (320703) 500000))⟩,
    ⟨358, false, ((mkRat (89087) 125000))⟩,
    ⟨46, true, ((mkRat (142769) 1000000))⟩,
    ⟨468, true, ((mkRat (93771) 1000000))⟩,
    ⟨29, true, ((mkRat (39139) 250000))⟩,
    ⟨89, false, ((mkRat (649179) 1000000))⟩,
    ⟨368, false, ((mkRat (24437) 40000))⟩,
    ⟨48, true, ((mkRat (16477) 50000))⟩,
    ⟨368, true, ((mkRat (29997) 100000))⟩,
    ⟨458, true, ((mkRat (279771) 1000000))⟩,
    ⟨35, true, ((mkRat (63969) 500000))⟩,
    ⟨45, true, ((mkRat (14663) 100000))⟩,
    ⟨234, true, ((mkRat (82173) 500000))⟩,
    ⟨134, true, ((mkRat (68903) 500000))⟩,
    ⟨46, true, ((mkRat (142773) 1000000))⟩,
    ⟨467, true, ((mkRat (52643) 500000))⟩,
    ⟨468, true, ((mkRat (93791) 1000000))⟩,
    ⟨689, true, ((mkRat (28517) 250000))⟩,
    ⟨489, true, ((mkRat (181427) 1000000))⟩,
    ⟨245, true, ((mkRat (50469) 500000))⟩,
    ⟨258, true, ((mkRat (69317) 500000))⟩,
    ⟨589, true, ((mkRat (2314) 15625))⟩,
    ⟨28, true, ((mkRat (162317) 500000))⟩,
    ⟨36, false, ((mkRat (377789) 500000))⟩,
    ⟨36, true, ((mkRat (346563) 1000000))⟩,
    ⟨457, false, ((mkRat (720481) 1000000))⟩,
    ⟨48, true, ((mkRat (82391) 250000))⟩,
    ⟨89, true, ((mkRat (20881) 62500))⟩,
    ⟨348, true, ((mkRat (367427) 1000000))⟩,
    ⟨368, true, ((mkRat (75017) 250000))⟩,
    ⟨458, true, ((mkRat (279791) 1000000))⟩,
    ⟨26, false, ((mkRat (820127) 1000000))⟩,
    ⟨145, true, ((mkRat (49257) 500000))⟩,
    ⟨39, false, ((mkRat (52659) 100000))⟩,
    ⟨689, true, ((mkRat (114189) 1000000))⟩,
    ⟨235, true, ((mkRat (12613) 125000))⟩,
    ⟨45, true, ((mkRat (146633) 1000000))⟩,
    ⟨345, false, ((mkRat (320677) 500000))⟩,
    ⟨358, false, ((mkRat (712693) 1000000))⟩,
    ⟨46, true, ((mkRat (28557) 200000))⟩,
    ⟨468, true, ((mkRat (1877) 20000))⟩,
    ⟨29, true, ((mkRat (6263) 40000))⟩,
    ⟨89, false, ((mkRat (649173) 1000000))⟩,
    ⟨368, false, ((mkRat (610919) 1000000))⟩,
    ⟨48, true, ((mkRat (65927) 200000))⟩,
    ⟨368, true, ((mkRat (300189) 1000000))⟩,
    ⟨458, true, ((mkRat (5597) 20000))⟩,
    ⟨35, true, ((mkRat (127939) 1000000))⟩,
    ⟨45, true, ((mkRat (29329) 200000))⟩,
    ⟨134, true, ((mkRat (27569) 200000))⟩,
    ⟨46, true, ((mkRat (142787) 1000000))⟩,
    ⟨467, true, ((mkRat (10529) 100000))⟩,
    ⟨468, true, ((mkRat (46929) 500000))⟩,
    ⟨689, true, ((mkRat (114231) 1000000))⟩,
    ⟨489, true, ((mkRat (181569) 1000000))⟩,
    ⟨245, true, ((mkRat (50471) 500000))⟩,
    ⟨258, true, ((mkRat (27737) 200000))⟩,
    ⟨589, true, ((mkRat (74107) 500000))⟩,
    ⟨28, true, ((mkRat (64937) 200000))⟩,
    ⟨36, false, ((mkRat (188891) 250000))⟩,
    ⟨457, false, ((mkRat (360233) 500000))⟩,
    ⟨48, true, ((mkRat (65929) 200000))⟩,
    ⟨89, true, ((mkRat (167107) 500000))⟩,
    ⟨348, true, ((mkRat (367569) 1000000))⟩,
    ⟨368, true, ((mkRat (300231) 1000000))⟩,
    ⟨458, true, ((mkRat (139929) 500000))⟩,
    ⟨359, true, ((mkRat (105027) 1000000))⟩,
    ⟨145, true, ((mkRat (98519) 1000000))⟩,
    ⟨39, false, ((mkRat (65809) 125000))⟩,
    ⟨689, true, ((mkRat (114283) 1000000))⟩,
    ⟨45, true, ((mkRat (73323) 500000))⟩,
    ⟨345, false, ((mkRat (64133) 100000))⟩,
    ⟨358, false, ((mkRat (712691) 1000000))⟩,
    ⟨46, true, ((mkRat (17849) 125000))⟩,
    ⟨468, true, ((mkRat (23471) 250000))⟩,
    ⟨29, true, ((mkRat (19573) 125000))⟩,
    ⟨89, false, ((mkRat (64917) 100000))⟩,
    ⟨368, false, ((mkRat (610917) 1000000))⟩,
    ⟨48, true, ((mkRat (82419) 250000))⟩,
    ⟨368, true, ((mkRat (300283) 1000000))⟩,
    ⟨458, true, ((mkRat (69971) 250000))⟩,
    ⟨45, true, ((mkRat (146651) 1000000))⟩,
    ⟨46, true, ((mkRat (142793) 1000000))⟩,
    ⟨468, true, ((mkRat (93887) 1000000))⟩,
    ⟨689, true, ((mkRat (114301) 1000000))⟩,
    ⟨489, true, ((mkRat (181631) 1000000))⟩,
    ⟨245, true, ((mkRat (6309) 62500))⟩,
    ⟨589, true, ((mkRat (18533) 125000))⟩,
    ⟨48, true, ((mkRat (4121) 12500))⟩,
    ⟨89, true, ((mkRat (41783) 125000))⟩,
    ⟨348, true, ((mkRat (367631) 1000000))⟩,
    ⟨368, true, ((mkRat (300301) 1000000))⟩,
    ⟨458, true, ((mkRat (279887) 1000000))⟩,
    ⟨39, false, ((mkRat (263211) 500000))⟩,
    ⟨689, true, ((mkRat (114323) 1000000))⟩,
    ⟨45, true, ((mkRat (36663) 250000))⟩,
    ⟨345, false, ((mkRat (16033) 25000))⟩,
    ⟨46, true, ((mkRat (35699) 250000))⟩,
    ⟨468, true, ((mkRat (46949) 500000))⟩,
    ⟨89, false, ((mkRat (649169) 1000000))⟩,
    ⟨48, true, ((mkRat (164847) 500000))⟩,
    ⟨368, true, ((mkRat (300323) 1000000))⟩,
    ⟨458, true, ((mkRat (139949) 500000))⟩,
    ⟨45, true, ((mkRat (73327) 500000))⟩,
    ⟨468, true, ((mkRat (939) 10000))⟩,
    ⟨689, true, ((mkRat (114331) 1000000))⟩,
    ⟨489, true, ((mkRat (181657) 1000000))⟩,
    ⟨589, true, ((mkRat (74143) 500000))⟩,
    ⟨24, true, ((mkRat (170299) 500000))⟩,
    ⟨348, true, ((mkRat (367657) 1000000))⟩,
    ⟨358, true, ((mkRat (346313) 1000000))⟩,
    ⟨368, true, ((mkRat (300331) 1000000))⟩,
    ⟨458, true, ((mkRat (2799) 10000))⟩,
    ⟨13, true, ((mkRat (170299) 500000))⟩,
    ⟨345, false, ((mkRat (160329) 250000))⟩,
    ⟨468, true, ((mkRat (18781) 200000))⟩]
theorem bittt_node_rpmpmmpmpmmStage1Records_eq : bittt_node_rpmpmmpmpmmStage1Records = bittt_node_rpmpmmpmpmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpmpmmStage1Area0_checked :
    bittt_node_rpmpmmpmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 bittt_node_rpmpmmpmpmmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Area1_checked :
    bittt_node_rpmpmmpmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 bittt_node_rpmpmmpmpmmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Area2_checked :
    bittt_node_rpmpmmpmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 bittt_node_rpmpmmpmpmmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Area3_checked :
    bittt_node_rpmpmmpmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 bittt_node_rpmpmmpmpmmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Area4_checked :
    bittt_node_rpmpmmpmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 bittt_node_rpmpmmpmpmmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Area5_checked :
    bittt_node_rpmpmmpmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 bittt_node_rpmpmmpmpmmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Area6_checked :
    bittt_node_rpmpmmpmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 bittt_node_rpmpmmpmpmmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Area7_checked :
    bittt_node_rpmpmmpmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 bittt_node_rpmpmmpmpmmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Area8_checked :
    bittt_node_rpmpmmpmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 bittt_node_rpmpmmpmpmmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Area9_checked :
    bittt_node_rpmpmmpmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 bittt_node_rpmpmmpmpmmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Area10_checked :
    bittt_node_rpmpmmpmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 bittt_node_rpmpmmpmpmmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Area11_checked :
    bittt_node_rpmpmmpmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 bittt_node_rpmpmmpmpmmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Area12_checked :
    bittt_node_rpmpmmpmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 bittt_node_rpmpmmpmpmmStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Area13_checked :
    bittt_node_rpmpmmpmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 bittt_node_rpmpmmpmpmmStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Area14_checked :
    bittt_node_rpmpmmpmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 bittt_node_rpmpmmpmpmmStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Area15_checked :
    bittt_node_rpmpmmpmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 bittt_node_rpmpmmpmpmmStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Area16_checked :
    bittt_node_rpmpmmpmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 bittt_node_rpmpmmpmpmmStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Area17_checked :
    bittt_node_rpmpmmpmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 bittt_node_rpmpmmpmpmmStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Area18_checked :
    bittt_node_rpmpmmpmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 bittt_node_rpmpmmpmpmmStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Area19_checked :
    bittt_node_rpmpmmpmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 bittt_node_rpmpmmpmpmmStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Area20_checked :
    bittt_node_rpmpmmpmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 bittt_node_rpmpmmpmpmmStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Area21_checked :
    bittt_node_rpmpmmpmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 bittt_node_rpmpmmpmpmmStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Area22_checked :
    bittt_node_rpmpmmpmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 bittt_node_rpmpmmpmpmmStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Area23_checked :
    bittt_node_rpmpmmpmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 bittt_node_rpmpmmpmpmmStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Area24_checked :
    bittt_node_rpmpmmpmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 bittt_node_rpmpmmpmpmmStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Area25_checked :
    bittt_node_rpmpmmpmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 bittt_node_rpmpmmpmpmmStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Area26_checked :
    bittt_node_rpmpmmpmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 bittt_node_rpmpmmpmpmmStage1Records (312,8) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Area_checked :
    bittt_node_rpmpmmpmpmmStage1.area.check .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpmpmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 8)] bittt_node_rpmpmmpmpmmStage1Records_eq (by decide +kernel) bittt_node_rpmpmmpmpmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmStage1Area0_checked, bittt_node_rpmpmmpmpmmStage1Area1_checked, bittt_node_rpmpmmpmpmmStage1Area2_checked, bittt_node_rpmpmmpmpmmStage1Area3_checked, bittt_node_rpmpmmpmpmmStage1Area4_checked, bittt_node_rpmpmmpmpmmStage1Area5_checked, bittt_node_rpmpmmpmpmmStage1Area6_checked, bittt_node_rpmpmmpmpmmStage1Area7_checked, bittt_node_rpmpmmpmpmmStage1Area8_checked, bittt_node_rpmpmmpmpmmStage1Area9_checked, bittt_node_rpmpmmpmpmmStage1Area10_checked, bittt_node_rpmpmmpmpmmStage1Area11_checked, bittt_node_rpmpmmpmpmmStage1Area12_checked, bittt_node_rpmpmmpmpmmStage1Area13_checked, bittt_node_rpmpmmpmpmmStage1Area14_checked, bittt_node_rpmpmmpmpmmStage1Area15_checked, bittt_node_rpmpmmpmpmmStage1Area16_checked, bittt_node_rpmpmmpmpmmStage1Area17_checked, bittt_node_rpmpmmpmpmmStage1Area18_checked, bittt_node_rpmpmmpmpmmStage1Area19_checked, bittt_node_rpmpmmpmpmmStage1Area20_checked, bittt_node_rpmpmmpmpmmStage1Area21_checked, bittt_node_rpmpmmpmpmmStage1Area22_checked, bittt_node_rpmpmmpmpmmStage1Area23_checked, bittt_node_rpmpmmpmpmmStage1Area24_checked, bittt_node_rpmpmmpmpmmStage1Area25_checked, bittt_node_rpmpmmpmpmmStage1Area26_checked]

theorem bittt_node_rpmpmmpmpmmStage1Factors0_checked :
    (listSlice bittt_node_rpmpmmpmpmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 bittt_node_rpmpmmpmpmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Factors1_checked :
    (listSlice bittt_node_rpmpmmpmpmmStage1.coordinate.factors (8,5)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 bittt_node_rpmpmmpmpmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Factors_checked : bittt_node_rpmpmmpmpmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 bittt_node_rpmpmmpmpmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmStage1Factors0_checked, bittt_node_rpmpmmpmpmmStage1Factors1_checked]

def bittt_node_rpmpmmpmpmmStage1CutData1 : List Cut := (bittt_node_rpmpmmpmpmmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpmpmmStage1CutBox1 : Box := [((mkRat (170299) 500000), 1), ((mkRat (170299) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (88567) 500000), (mkRat (616691) 1000000)), ((mkRat (33789) 200000), (mkRat (645317) 1000000)), ((mkRat (214353) 1000000), (mkRat (630177) 1000000)), ((mkRat (392419) 1000000), (mkRat (45303) 50000)), ((mkRat (733889) 1000000), 1), ((mkRat (214457) 500000), (mkRat (11027) 12500)), ((mkRat (99671) 200000), (mkRat (441077) 500000)), ((mkRat (370157) 500000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (385107) 500000))]
theorem bittt_node_rpmpmmpmpmmStage1Cut1_checked : fastRefineBox (bittt_node_rpmpmmpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1CutData1 = some bittt_node_rpmpmmpmpmmStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmStage1CutData2 : List Cut := (bittt_node_rpmpmmpmpmmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpmpmmStage1CutBox2 : Box := [((mkRat (170299) 500000), 1), ((mkRat (170299) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (177209) 1000000), (mkRat (616443) 1000000)), ((mkRat (6759) 40000), (mkRat (645317) 1000000)), ((mkRat (13401) 62500), (mkRat (630177) 1000000)), ((mkRat (392419) 1000000), (mkRat (45303) 50000)), ((mkRat (733889) 1000000), 1), ((mkRat (214457) 500000), (mkRat (11027) 12500)), ((mkRat (99671) 200000), (mkRat (441077) 500000)), ((mkRat (370157) 500000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (48113) 62500))]
theorem bittt_node_rpmpmmpmpmmStage1Cut2_checked : fastRefineBox (bittt_node_rpmpmmpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmStage1CutBox1 bittt_node_rpmpmmpmpmmStage1CutData2 = some bittt_node_rpmpmmpmpmmStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmStage1CutData3 : List Cut := (bittt_node_rpmpmmpmpmmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpmpmmStage1CutBox3 : Box := [((mkRat (170299) 500000), 1), ((mkRat (170299) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (177209) 1000000), (mkRat (616443) 1000000)), ((mkRat (6759) 40000), (mkRat (645317) 1000000)), ((mkRat (214433) 1000000), (mkRat (629971) 1000000)), ((mkRat (392441) 1000000), (mkRat (906013) 1000000)), ((mkRat (733889) 1000000), 1), ((mkRat (214457) 500000), (mkRat (11027) 12500)), ((mkRat (99671) 200000), (mkRat (441077) 500000)), ((mkRat (740347) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (48113) 62500))]
theorem bittt_node_rpmpmmpmpmmStage1Cut3_checked : fastRefineBox (bittt_node_rpmpmmpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmStage1CutBox2 bittt_node_rpmpmmpmpmmStage1CutData3 = some bittt_node_rpmpmmpmpmmStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmStage1CutData4 : List Cut := (bittt_node_rpmpmmpmpmmStage1.coordinate.updates.drop 15).take 3
def bittt_node_rpmpmmpmpmmStage1CutBox4 : Box := [((mkRat (170299) 500000), 1), ((mkRat (170299) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (7089) 40000), (mkRat (19263) 31250)), ((mkRat (169007) 1000000), (mkRat (645317) 1000000)), ((mkRat (214433) 1000000), (mkRat (629971) 1000000)), ((mkRat (392441) 1000000), (mkRat (906013) 1000000)), ((mkRat (733889) 1000000), 1), ((mkRat (214457) 500000), (mkRat (11027) 12500)), ((mkRat (99671) 200000), (mkRat (441077) 500000)), ((mkRat (740347) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (48113) 62500))]
theorem bittt_node_rpmpmmpmpmmStage1Cut4_checked : fastRefineBox (bittt_node_rpmpmmpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmStage1CutBox3 bittt_node_rpmpmmpmpmmStage1CutData4 = some bittt_node_rpmpmmpmpmmStage1CutBox4 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1.coordinate.updates = some bittt_node_rpmpmmpmpmmStage1.coordinate.final := by
  let chunks := bittt_node_rpmpmmpmpmmStage1CutData1 ++ (bittt_node_rpmpmmpmpmmStage1CutData2 ++ (bittt_node_rpmpmmpmpmmStage1CutData3 ++ (bittt_node_rpmpmmpmpmmStage1CutData4)))
  have hUpdates : chunks = bittt_node_rpmpmmpmpmmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpmpmmStage1CutBox4 = bittt_node_rpmpmmpmpmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmStage1Input updates = some bittt_node_rpmpmmpmpmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpmpmmStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmStage1Cut3_checked (bittt_node_rpmpmmpmpmmStage1Cut4_checked)))))

theorem bittt_node_rpmpmmpmpmmStage1Coordinate_checked :
    bittt_node_rpmpmmpmpmmStage1.coordinate.check .bittt bittt_node_rpmpmmpmpmmStage1Input bittt_node_rpmpmmpmpmmStage1Facts5 bittt_node_rpmpmmpmpmmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpmpmmStage1Factors_checked bittt_node_rpmpmmpmpmmStage1Cuts_checked

theorem bittt_node_rpmpmmpmpmmStage1_checked : bittt_node_rpmpmmpmpmmStage1.check .bittt bittt_node_rpmpmmpmpmmStage1Input (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpmpmmStage1Signs_checked bittt_node_rpmpmmpmpmmStage1Area_checked (bittt_node_rpmpmmpmpmmStage1Records_eq ▸ bittt_node_rpmpmmpmpmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
