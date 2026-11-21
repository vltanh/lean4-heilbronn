module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppmmmmpppmmmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmmmpppmmmpStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (-13201996109) 226750000000)),
    .box (0, 4, 9) false ((mkRat (-576305917) 226750000000)),
    .box (1, 5, 8) true ((mkRat (19320109311) 250000000000)),
    .box (1, 6, 8) true ((mkRat (40599837609) 500000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 6, 7), [], 2, ((2, 5, 6), false)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 2, ((2, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 9), [], 2, ((2, 6, 9), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 5, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨6, 8, 5, .triangle (0, 1, 2), 5, true⟩,
    .capacity ⟨(2, 3, 8), [6], 9, ((2, 8, 9), true)⟩ true ((mkRat (685007479) 1000000000)),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨8, 0, 2, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (60681) 200000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 9) true, ((mkRat (19016272461) 200000000000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (2, 5, 8) false [9], ((mkRat (279) 1000))),
    (.cost (2, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .unit, (1)),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 8) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (387929837) 500000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (101769149) 125000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (480097907) 500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (203477557) 250000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (19729) 25000))),
    (.cap (2, 3, 4) true .box, ((mkRat (35430432419) 45350000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (2873590511) 5000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (685007479) 1000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (394577) 500000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (193735511083) 250000000000)))], #[⟨.relation (.fan (0, 2, 8) 9), [38, 7, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (281081) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [62, 39, 10], ⟨areaIndex (0, 4, 6), false, ((mkRat (805351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [4, 12, 5, 9, 62], ⟨areaIndex (0, 2, 5), true, ((mkRat (2941) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [13, 16, 12, 19, 67], ⟨areaIndex (0, 5, 7), true, ((mkRat (55589) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [25, 1, 28, 0, 58], ⟨areaIndex (1, 3, 4), true, ((mkRat (102577) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [79, 9, 24, 8, 57], ⟨areaIndex (3, 4, 5), true, ((mkRat (53279) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [34, 8, 40, 4, 64], ⟨areaIndex (2, 3, 4), true, ((mkRat (319061) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [34, 8, 40, 4, 69], ⟨areaIndex (0, 3, 7), true, ((mkRat (83123) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [35, 8, 42, 4, 69], ⟨areaIndex (0, 3, 9), true, ((mkRat (310351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [80, 10, 43, 8, 63], ⟨areaIndex (3, 4, 6), true, ((mkRat (28307) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [44, 10, 43, 11, 63], ⟨areaIndex (3, 6, 8), true, ((mkRat (11663) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [41, 1, 28, 8, 67], ⟨areaIndex (1, 3, 4), true, ((mkRat (63819) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [22, 12, 32, 1, 23, 8, 60], ⟨areaIndex (1, 3, 5), true, ((mkRat (129833) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [86, 20, 42, 3, 29, 82, 66], ⟨areaIndex (1, 3, 9), true, ((mkRat (111487) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 9), [81, 21, 42, 75, 35, 14, 65], ⟨areaIndex (2, 4, 9), true, ((mkRat (69597) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [40, 2, 13, 87, 82, 26, 62], ⟨areaIndex (1, 5, 7), true, ((mkRat (29651) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [86, 77, 8, 23, 1, 32, 57], ⟨areaIndex (2, 4, 5), true, ((mkRat (57949) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 9), [42, 77, 15, 32, 83, 91, 62], ⟨areaIndex (2, 5, 9), true, ((mkRat (123631) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [8, 37, 40, 6, 13, 33, 64], ⟨areaIndex (2, 4, 6), true, ((mkRat (331) 1600))⟩⟩,
    ⟨.relation (.six 2 6 0 3 7 8), [47, 6, 19, 33, 11, 37, 64], ⟨areaIndex (2, 6, 8), true, ((mkRat (15221) 125000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [9, 94, 43, 75, 10, 36, 71], ⟨areaIndex (0, 5, 6), true, ((mkRat (62817) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [75, 42, 38, 8, 21, 81, 73], ⟨areaIndex (0, 2, 9), true, ((mkRat (186867) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [18, 42, 54, 8, 21, 84, 73], ⟨areaIndex (0, 6, 9), true, ((mkRat (39963) 250000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [4, 48, 8, 37, 5, 45, 69], ⟨areaIndex (0, 6, 7), true, ((mkRat (2642) 15625))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [8, 54, 84, 21, 10, 51, 76], ⟨areaIndex (3, 8, 9), true, ((mkRat (120591) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [38, 96, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (372867) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [43, 10, 95], ⟨areaIndex (0, 3, 5), true, ((mkRat (155817) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [45, 10, 98], ⟨areaIndex (0, 3, 7), true, ((mkRat (22193) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [46, 10, 97], ⟨areaIndex (0, 3, 9), true, ((mkRat (86463) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [99, 88, 31], ⟨areaIndex (1, 3, 8), true, ((mkRat (162539) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [33, 93, 84], ⟨areaIndex (2, 3, 4), true, ((mkRat (413103) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 8)), [33, 94, 85], ⟨areaIndex (2, 3, 8), true, ((mkRat (165699) 500000))⟩⟩,
    ⟨.relation (.affine (2, 5, 8, 9)), [38, 92, 53], ⟨areaIndex (2, 5, 8), true, ((mkRat (309631) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [42, 99, 51], ⟨areaIndex (3, 4, 8), true, ((mkRat (306591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [56, 23, 77, 2, 8, 86, 105], ⟨areaIndex (3, 4, 5), true, ((mkRat (44051) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 8, false⟩, [56, 23, 77, 2, 11, 104, 106], ⟨areaIndex (3, 5, 8), true, ((mkRat (14399) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [56, 23, 77, 2, 103, 88, 35], ⟨areaIndex (3, 5, 9), true, ((mkRat (148861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [57, 87, 101, 2, 13, 27, 40], ⟨areaIndex (4, 5, 7), true, ((mkRat (188327) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [57, 87, 101, 2, 14, 28, 108], ⟨areaIndex (4, 5, 8), true, ((mkRat (34253) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [57, 87, 101, 2, 15, 29, 42], ⟨areaIndex (4, 5, 9), true, ((mkRat (29287) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [61, 38, 21, 96, 102, 34, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (8417) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [62, 109, 12, 101, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (1041) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [62, 109, 12, 101, 62], ⟨areaIndex (0, 3, 5), false, ((mkRat (42381) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [62, 109, 12, 101, 62], ⟨areaIndex (0, 4, 5), false, ((mkRat (229731) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [62, 109, 12, 101, 19, 47, 49], ⟨areaIndex (5, 7, 8), true, ((mkRat (33581) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 4, false⟩, [117, 43, 95, 10, 62, 118], ⟨areaIndex (0, 4, 6), false, ((mkRat (782441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [117, 43, 95, 10, 0, 87], ⟨areaIndex (1, 3, 6), true, ((mkRat (112987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [117, 43, 95, 10, 8, 109], ⟨areaIndex (3, 4, 6), true, ((mkRat (72573) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [117, 43, 95, 10, 11, 110], ⟨areaIndex (3, 6, 8), true, ((mkRat (144551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [117, 43, 95, 10, 15, 42, 114], ⟨areaIndex (4, 6, 9), true, ((mkRat (121821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [117, 43, 95, 10, 19, 47, 119], ⟨areaIndex (6, 7, 8), true, ((mkRat (124177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 6, false⟩, [66, 50, 20, 15, 6, 93, 37], ⟨areaIndex (2, 6, 9), true, ((mkRat (13) 125))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 2, 6, false⟩, [67, 113, 16, 12, 6, 93, 94], ⟨areaIndex (2, 5, 6), true, ((mkRat (54649) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [68, 115, 30, 88, 28, 108, 49], ⟨areaIndex (4, 8, 9), true, ((mkRat (118171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 5, true⟩, [70, 45, 37, 33, 116, 101, 78], ⟨areaIndex (0, 5, 6), true, ((mkRat (34707) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 8, true⟩, [70, 45, 37, 33, 100, 11, 19], ⟨areaIndex (0, 6, 8), true, ((mkRat (5646) 15625))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 1, 5, false⟩, [70, 45, 37, 33, 23, 87, 90], ⟨areaIndex (1, 5, 6), true, ((mkRat (107901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 4, 5, false⟩, [70, 45, 37, 33, 91, 109, 112], ⟨areaIndex (4, 5, 6), true, ((mkRat (28901) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 8, 9, false⟩, [70, 45, 37, 33, 38, 99, 55], ⟨areaIndex (6, 8, 9), true, ((mkRat (12183) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 4, 8, false⟩, [71, 123, 94, 33, 72, 73], ⟨areaIndex (4, 6, 8), false, ((mkRat (668969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [72, 128, 38, 89, 34, 40, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (35693) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 6, 7, false⟩, [72, 128, 38, 89, 37, 48, 125], ⟨areaIndex (6, 7, 9), true, ((mkRat (60209) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [73, 128, 99, 42, 32, 91, 107], ⟨areaIndex (2, 5, 9), true, ((mkRat (167997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [73, 128, 99, 42, 43, 132, 52], ⟨areaIndex (5, 6, 9), true, ((mkRat (31461) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [74, 53, 99, 111, 86, 26, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (24289) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 4, false⟩, [134, 133, 128, 124, 120, 67], ⟨areaIndex (0, 4, 9), false, ((mkRat (689771) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [57, 121, 10], ⟨areaIndex (0, 1, 6), false, ((mkRat (794013) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [91, 116, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (156499) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [62, 122, 10], ⟨areaIndex (0, 4, 6), false, ((mkRat (150641) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [43, 10, 129], ⟨areaIndex (0, 3, 5), true, ((mkRat (81207) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [113, 12, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (80753) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [114, 12, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (75787) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [135, 88, 30], ⟨areaIndex (1, 3, 7), true, ((mkRat (347259) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [33, 93, 122], ⟨areaIndex (2, 3, 4), true, ((mkRat (445021) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [33, 127, 43], ⟨areaIndex (2, 3, 5), true, ((mkRat (147649) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [33, 126, 46], ⟨areaIndex (2, 3, 9), true, ((mkRat (29) 100))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [38, 137, 53], ⟨areaIndex (2, 5, 8), true, ((mkRat (353997) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [42, 135, 50], ⟨areaIndex (3, 4, 7), true, ((mkRat (82193) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 99, 128], ⟨areaIndex (3, 4, 8), true, ((mkRat (165881) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [99, 111, 53], ⟨areaIndex (3, 5, 8), true, ((mkRat (90613) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [50, 124, 136], ⟨areaIndex (4, 6, 7), true, ((mkRat (335239) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [128, 124, 133], ⟨areaIndex (4, 6, 8), true, ((mkRat (21091) 62500))⟩⟩,
    ⟨.relation (.fan (5, 6, 8) 9), [53, 138, 133], ⟨areaIndex (5, 6, 8), true, ((mkRat (79077) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [144, 1, 12, 0, 62], ⟨areaIndex (0, 1, 5), true, ((mkRat (95577) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [4, 12, 142, 144, 62], ⟨areaIndex (0, 2, 5), true, ((mkRat (111281) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [102, 16, 144, 19, 65], ⟨areaIndex (0, 5, 7), true, ((mkRat (16097) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [154, 10, 43, 11, 117], ⟨areaIndex (3, 6, 8), true, ((mkRat (144891) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [153, 1, 28, 8, 67], ⟨areaIndex (1, 3, 4), true, ((mkRat (133667) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [43, 1, 131, 8, 121, 12, 143], ⟨areaIndex (1, 3, 5), true, ((mkRat (14549) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [162, 20, 42, 3, 139, 102, 66], ⟨areaIndex (1, 3, 9), true, ((mkRat (23157) 200000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 9), [148, 21, 42, 100, 150, 145, 65], ⟨areaIndex (2, 4, 9), true, ((mkRat (176773) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [152, 158, 13, 163, 102, 26, 62], ⟨areaIndex (1, 5, 7), true, ((mkRat (166859) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [162, 159, 8, 23, 1, 149, 57], ⟨areaIndex (2, 4, 5), true, ((mkRat (30069) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 7), [0, 37, 147, 6, 3, 33, 64], ⟨areaIndex (1, 2, 6), true, ((mkRat (198217) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [8, 37, 152, 6, 13, 33, 64], ⟨areaIndex (2, 4, 6), true, ((mkRat (2657) 12500))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [144, 94, 43, 100, 10, 151, 71], ⟨areaIndex (0, 5, 6), true, ((mkRat (19553) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [100, 42, 38, 8, 21, 148, 73], ⟨areaIndex (0, 2, 9), true, ((mkRat (215159) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [130, 42, 133, 8, 21, 122, 73], ⟨areaIndex (0, 6, 9), true, ((mkRat (7197) 40000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [4, 155, 8, 37, 142, 45, 69], ⟨areaIndex (0, 6, 7), true, ((mkRat (44231) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [8, 133, 122, 21, 10, 128, 143], ⟨areaIndex (3, 8, 9), true, ((mkRat (35239) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [23, 159, 158], ⟨areaIndex (0, 1, 2), true, ((mkRat (149929) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [148, 59, 62], ⟨areaIndex (0, 2, 4), false, ((mkRat (59297) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [167, 159, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (324557) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [38, 171, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (401159) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [43, 10, 170], ⟨areaIndex (0, 3, 5), true, ((mkRat (42803) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [45, 10, 173], ⟨areaIndex (0, 3, 7), true, ((mkRat (90731) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [46, 10, 172], ⟨areaIndex (0, 3, 9), true, ((mkRat (14637) 40000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 8)), [33, 94, 161], ⟨areaIndex (2, 3, 8), true, ((mkRat (359659) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [42, 174, 128], ⟨areaIndex (3, 4, 8), true, ((mkRat (352127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [56, 23, 159, 158, 181, 164, 150], ⟨areaIndex (3, 5, 9), true, ((mkRat (77849) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 2, false⟩, [57, 163, 179, 158, 175, 4], ⟨areaIndex (0, 2, 5), true, ((mkRat (111567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [141, 131, 170, 158, 8, 162, 122], ⟨areaIndex (3, 4, 5), true, ((mkRat (23077) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [141, 131, 170, 158, 13, 27, 155], ⟨areaIndex (4, 5, 7), true, ((mkRat (20383) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [141, 131, 170, 158, 145, 28, 156], ⟨areaIndex (4, 5, 8), true, ((mkRat (76841) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [141, 131, 170, 158, 146, 139, 124], ⟨areaIndex (4, 5, 9), true, ((mkRat (128117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [176, 167, 12, 185, 11, 182, 183], ⟨areaIndex (3, 5, 8), true, ((mkRat (79241) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [62, 186, 12, 179, 4, 177], ⟨areaIndex (0, 2, 5), true, ((mkRat (12083) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, true⟩, [62, 186, 12, 179, 59, 176], ⟨areaIndex (0, 2, 5), false, ((mkRat (676647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [62, 186, 12, 179, 62], ⟨areaIndex (0, 3, 5), false, ((mkRat (667581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [62, 186, 12, 179, 62], ⟨areaIndex (3, 4, 5), false, ((mkRat (555927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [62, 186, 12, 179, 19, 47, 49], ⟨areaIndex (5, 7, 8), true, ((mkRat (136297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 2, true⟩, [193, 43, 170, 10, 59, 192], ⟨areaIndex (0, 2, 6), false, ((mkRat (518129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [193, 43, 170, 10, 0, 163], ⟨areaIndex (1, 3, 6), true, ((mkRat (29237) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [193, 43, 170, 10, 8, 186], ⟨areaIndex (3, 4, 6), true, ((mkRat (148897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [193, 43, 170, 10, 11, 190], ⟨areaIndex (3, 6, 8), true, ((mkRat (243) 1600))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [193, 43, 170, 10, 146, 42, 189], ⟨areaIndex (4, 6, 9), true, ((mkRat (127167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [193, 43, 170, 10, 19, 47, 195], ⟨areaIndex (6, 7, 8), true, ((mkRat (124943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 6, false⟩, [66, 50, 20, 146, 6, 169, 37], ⟨areaIndex (2, 6, 9), true, ((mkRat (104549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 6, false⟩, [140, 189, 17, 12, 6, 169, 202], ⟨areaIndex (2, 5, 6), true, ((mkRat (110677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [68, 135, 30, 164, 28, 183, 49], ⟨areaIndex (4, 8, 9), true, ((mkRat (123537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 5, true⟩, [70, 45, 37, 33, 191, 179, 160], ⟨areaIndex (0, 5, 6), true, ((mkRat (157973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 1, 5, false⟩, [70, 45, 37, 33, 23, 163, 166], ⟨areaIndex (1, 5, 6), true, ((mkRat (22689) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 4, 5, false⟩, [70, 45, 37, 33, 167, 186, 187], ⟨areaIndex (4, 5, 6), true, ((mkRat (37919) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 8, 9, false⟩, [70, 45, 37, 33, 38, 174, 55], ⟨areaIndex (6, 8, 9), true, ((mkRat (2519) 25000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [72, 204, 38, 165, 34, 152, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (74951) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 6, 7, false⟩, [72, 204, 38, 165, 37, 155, 201], ⟨areaIndex (6, 7, 9), true, ((mkRat (64351) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [73, 204, 174, 42, 149, 167, 151], ⟨areaIndex (2, 5, 9), true, ((mkRat (180851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [73, 204, 174, 42, 43, 207, 157], ⟨areaIndex (5, 6, 9), true, ((mkRat (133569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [74, 53, 174, 184, 162, 26, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (2447) 25000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 4, false⟩, [134, 208, 204, 200, 143, 67], ⟨areaIndex (0, 4, 9), false, ((mkRat (680109) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 7, 6, 2), false, ((mkRat (833) 1000), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 7) false [5, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 4) true), ((mkRat (60681) 200000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (223917499) 250000000))⟩, ⟨.seed (.cost (0, 2, 6) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 4, 6) false .box), ((mkRat (147045252329) 200000000000))⟩⟩) ⟨areaIndex (0, 2, 4), areaIndex (0, 2, 6), areaIndex (0, 4, 6), (mkRat (110889) 40000)⟩, [143, 196], ⟨areaIndex (0, 2, 4), false, ((mkRat (463169) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [57, 197, 10], ⟨areaIndex (0, 1, 6), false, ((mkRat (197513) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [167, 191, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (167053) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [62, 198, 10], ⟨areaIndex (0, 4, 6), false, ((mkRat (374727) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [43, 10, 205], ⟨areaIndex (0, 3, 5), true, ((mkRat (343973) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [188, 12, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (169841) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [189, 12, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (314117) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 9), [21, 172, 208], ⟨areaIndex (0, 6, 8), true, ((mkRat (74737) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [33, 168, 197], ⟨areaIndex (1, 2, 3), true, ((mkRat (81633) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [209, 164, 30], ⟨areaIndex (1, 3, 7), true, ((mkRat (358687) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [33, 169, 198], ⟨areaIndex (2, 3, 4), true, ((mkRat (454457) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [33, 203, 43], ⟨areaIndex (2, 3, 5), true, ((mkRat (296677) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 6), [33, 94, 199], ⟨areaIndex (2, 3, 8), true, ((mkRat (366643) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [33, 202, 46], ⟨areaIndex (2, 3, 9), true, ((mkRat (290549) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [38, 211, 53], ⟨areaIndex (2, 5, 8), true, ((mkRat (366851) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [42, 209, 50], ⟨areaIndex (3, 4, 7), true, ((mkRat (167951) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 174, 204], ⟨areaIndex (3, 4, 8), true, ((mkRat (357493) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [50, 200, 210], ⟨areaIndex (4, 6, 7), true, ((mkRat (348869) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [204, 200, 208], ⟨areaIndex (4, 6, 8), true, ((mkRat (43933) 125000))⟩⟩,
    ⟨.relation (.fan (5, 6, 8) 9), [53, 212, 208], ⟨areaIndex (5, 6, 8), true, ((mkRat (327329) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [219, 1, 12, 0, 62], ⟨areaIndex (0, 1, 5), true, ((mkRat (97373) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [4, 12, 217, 219, 62], ⟨areaIndex (0, 2, 5), true, ((mkRat (2493) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [180, 16, 219, 19, 65], ⟨areaIndex (0, 5, 7), true, ((mkRat (135097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 6, 7⟩), [34, 198, 33, 230, 69], ⟨areaIndex (3, 6, 7), true, ((mkRat (93157) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [231, 1, 28, 8, 67], ⟨areaIndex (1, 3, 4), true, ((mkRat (136607) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 5⟩), [225, 26, 167, 239, 194], ⟨areaIndex (1, 2, 4), true, ((mkRat (5279) 50000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [240, 219, 26, 4, 23, 8, 57], ⟨areaIndex (2, 4, 5), true, ((mkRat (15363) 125000))⟩⟩,
    ⟨.relation (.six 0 3 2 5 6 8), [234, 4, 94, 219, 229, 10, 65], ⟨areaIndex (2, 5, 6), true, ((mkRat (13857) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [223, 12, 226, 1, 23, 8, 215], ⟨areaIndex (1, 3, 5), true, ((mkRat (154899) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [239, 20, 42, 3, 213, 180, 66], ⟨areaIndex (1, 3, 9), true, ((mkRat (117133) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 9), [225, 21, 42, 178, 228, 220, 65], ⟨areaIndex (2, 4, 9), true, ((mkRat (23207) 125000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [230, 235, 13, 243, 180, 26, 62], ⟨areaIndex (1, 5, 7), true, ((mkRat (175477) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 7), [0, 37, 224, 6, 3, 33, 64], ⟨areaIndex (1, 2, 6), true, ((mkRat (99761) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [8, 37, 230, 6, 13, 33, 64], ⟨areaIndex (2, 4, 6), true, ((mkRat (1707) 8000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [219, 94, 43, 178, 10, 229, 71], ⟨areaIndex (0, 5, 6), true, ((mkRat (82707) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [178, 42, 38, 8, 21, 225, 73], ⟨areaIndex (0, 2, 9), true, ((mkRat (220061) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [222, 42, 208, 8, 21, 198, 73], ⟨areaIndex (0, 6, 9), true, ((mkRat (1487) 8000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [4, 232, 8, 37, 217, 238, 69], ⟨areaIndex (0, 6, 7), true, ((mkRat (181127) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [8, 208, 198, 21, 10, 204, 218], ⟨areaIndex (3, 8, 9), true, ((mkRat (73239) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 3)), [223, 59, 57], ⟨areaIndex (0, 1, 2), false, ((mkRat (994257) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [241, 236, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (170277) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [38, 250, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (406061) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [43, 10, 249], ⟨areaIndex (0, 3, 5), true, ((mkRat (175707) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [46, 10, 251], ⟨areaIndex (0, 3, 9), true, ((mkRat (119) 320))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [33, 242, 43], ⟨areaIndex (2, 3, 5), true, ((mkRat (37107) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 7)), [33, 37, 238], ⟨areaIndex (2, 3, 7), true, ((mkRat (279157) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [42, 253, 204], ⟨areaIndex (3, 4, 8), true, ((mkRat (72603) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [254, 23, 236, 235, 258, 244, 228], ⟨areaIndex (3, 5, 9), true, ((mkRat (19743) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [216, 206, 249, 235, 8, 239, 198], ⟨areaIndex (3, 4, 5), true, ((mkRat (59711) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [216, 206, 249, 235, 13, 27, 232], ⟨areaIndex (4, 5, 7), true, ((mkRat (105417) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [216, 206, 249, 235, 220, 28, 233], ⟨areaIndex (4, 5, 8), true, ((mkRat (40069) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [216, 206, 249, 235, 221, 213, 200], ⟨areaIndex (4, 5, 9), true, ((mkRat (132539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [215, 241, 12, 236, 11, 227, 261], ⟨areaIndex (3, 5, 8), true, ((mkRat (407293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [62, 263, 12, 257, 4, 255], ⟨areaIndex (0, 2, 5), true, ((mkRat (32361) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, true⟩, [62, 263, 12, 257, 59, 215], ⟨areaIndex (0, 2, 5), false, ((mkRat (654009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [62, 263, 12, 257, 62], ⟨areaIndex (0, 3, 5), false, ((mkRat (659507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [62, 263, 12, 257, 62], ⟨areaIndex (3, 4, 5), false, ((mkRat (546937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [62, 263, 12, 257, 19, 47, 49], ⟨areaIndex (5, 7, 8), true, ((mkRat (34453) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 2, true⟩, [270, 43, 249, 10, 59, 269], ⟨areaIndex (0, 2, 6), false, ((mkRat (498683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [270, 43, 249, 10, 0, 243], ⟨areaIndex (1, 3, 6), true, ((mkRat (119707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 2, 4, false⟩, [270, 43, 249, 10, 255, 69, 241], ⟨areaIndex (2, 4, 6), false, ((mkRat (495573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [270, 43, 249, 10, 8, 263], ⟨areaIndex (3, 4, 6), true, ((mkRat (75929) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [270, 43, 249, 10, 11, 267], ⟨areaIndex (3, 6, 8), true, ((mkRat (77649) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [270, 43, 249, 10, 221, 42, 266], ⟨areaIndex (4, 6, 9), true, ((mkRat (32439) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [270, 43, 249, 10, 19, 47, 272], ⟨areaIndex (6, 7, 8), true, ((mkRat (125547) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 6, false⟩, [66, 50, 20, 221, 6, 248, 37], ⟨areaIndex (2, 6, 9), true, ((mkRat (26157) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 6, false⟩, [214, 266, 17, 12, 6, 248, 280], ⟨areaIndex (2, 5, 6), true, ((mkRat (2221) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [68, 209, 30, 244, 28, 261, 49], ⟨areaIndex (4, 8, 9), true, ((mkRat (6241) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 3, 7, false⟩, [69, 276, 248, 33, 260, 230], ⟨areaIndex (3, 6, 7), true, ((mkRat (18849) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 5, true⟩, [70, 283, 37, 33, 268, 257, 237], ⟨areaIndex (0, 5, 6), true, ((mkRat (166277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 1, 5, false⟩, [70, 283, 37, 33, 23, 243, 246], ⟨areaIndex (1, 5, 6), true, ((mkRat (58181) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 4, 5, false⟩, [70, 283, 37, 33, 241, 263, 264], ⟨areaIndex (4, 5, 6), true, ((mkRat (155893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 8, 9, false⟩, [70, 283, 37, 33, 38, 253, 55], ⟨areaIndex (6, 8, 9), true, ((mkRat (101653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [72, 282, 38, 245, 260, 230, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (151069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 6, 7, false⟩, [72, 282, 38, 245, 37, 232, 279], ⟨areaIndex (6, 7, 9), true, ((mkRat (13081) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [73, 282, 253, 42, 259, 241, 229], ⟨areaIndex (2, 5, 9), true, ((mkRat (36987) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [73, 282, 253, 42, 43, 286, 234], ⟨areaIndex (5, 6, 9), true, ((mkRat (136317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [74, 53, 253, 262, 239, 26, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (98233) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 7, 6, 2), false, ((mkRat (833) 1000), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 7) false [5, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 4) true), ((mkRat (60681) 200000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (223917499) 250000000))⟩, ⟨.seed (.cost (0, 2, 6) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 4, 6) false .box), ((mkRat (147045252329) 200000000000))⟩⟩) ⟨areaIndex (0, 2, 4), areaIndex (0, 2, 6), areaIndex (0, 4, 6), (mkRat (110889) 40000)⟩, [218, 273], ⟨areaIndex (0, 2, 4), false, ((mkRat (913841) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [57, 274, 10], ⟨areaIndex (0, 1, 6), false, ((mkRat (787293) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [241, 268, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (86337) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [62, 276, 10], ⟨areaIndex (0, 4, 6), false, ((mkRat (746493) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [43, 10, 284], ⟨areaIndex (0, 3, 5), true, ((mkRat (352277) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [283, 10, 252], ⟨areaIndex (0, 3, 7), true, ((mkRat (92093) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [265, 12, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (86569) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [266, 12, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (318539) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 9), [21, 251, 287], ⟨areaIndex (0, 6, 8), true, ((mkRat (23783) 62500))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [33, 247, 274], ⟨areaIndex (1, 2, 3), true, ((mkRat (412229) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [288, 244, 30], ⟨areaIndex (1, 3, 7), true, ((mkRat (180601) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [33, 248, 276], ⟨areaIndex (2, 3, 4), true, ((mkRat (458233) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [33, 281, 43], ⟨areaIndex (2, 3, 5), true, ((mkRat (5941) 20000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 6), [33, 94, 277], ⟨areaIndex (2, 3, 8), true, ((mkRat (185033) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [33, 280, 46], ⟨areaIndex (2, 3, 9), true, ((mkRat (72657) 250000))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [38, 290, 53], ⟨areaIndex (2, 5, 8), true, ((mkRat (74187) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [42, 288, 50], ⟨areaIndex (3, 4, 7), true, ((mkRat (337069) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 253, 282], ⟨areaIndex (3, 4, 8), true, ((mkRat (182149) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [50, 278, 289], ⟨areaIndex (4, 6, 7), true, ((mkRat (176783) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [282, 278, 287], ⟨areaIndex (4, 6, 8), true, ((mkRat (356229) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 6, 8) 9), [53, 291, 287], ⟨areaIndex (5, 6, 8), true, ((mkRat (33097) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [297, 1, 12, 0, 62], ⟨areaIndex (0, 1, 5), true, ((mkRat (12269) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [4, 12, 295, 297, 62], ⟨areaIndex (0, 2, 5), true, ((mkRat (32861) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [298, 16, 297, 19, 65], ⟨areaIndex (0, 5, 7), true, ((mkRat (69019) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [310, 1, 28, 8, 67], ⟨areaIndex (1, 3, 4), true, ((mkRat (17173) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 5⟩), [304, 26, 241, 317, 271], ⟨areaIndex (1, 2, 4), true, ((mkRat (27197) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 3, 4, 7⟩), [33, 311, 37, 276, 275], ⟨areaIndex (3, 6, 7), true, ((mkRat (1482) 15625))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [318, 297, 26, 4, 23, 8, 57], ⟨areaIndex (2, 4, 5), true, ((mkRat (124911) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 5 6 8), [313, 4, 94, 297, 308, 10, 65], ⟨areaIndex (2, 5, 6), true, ((mkRat (112657) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [302, 12, 305, 1, 23, 8, 293], ⟨areaIndex (1, 3, 5), true, ((mkRat (157469) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [317, 20, 42, 3, 292, 298, 66], ⟨areaIndex (1, 3, 9), true, ((mkRat (117897) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 9), [304, 21, 42, 256, 307, 299, 65], ⟨areaIndex (2, 4, 9), true, ((mkRat (4713) 25000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [309, 314, 13, 322, 298, 26, 62], ⟨areaIndex (1, 5, 7), true, ((mkRat (178167) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 7), [0, 37, 303, 6, 3, 33, 64], ⟨areaIndex (1, 2, 6), true, ((mkRat (199809) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [8, 37, 309, 6, 13, 33, 64], ⟨areaIndex (2, 4, 6), true, ((mkRat (53377) 250000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [297, 94, 43, 256, 10, 308, 71], ⟨areaIndex (0, 5, 6), true, ((mkRat (16811) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [256, 42, 38, 8, 21, 304, 73], ⟨areaIndex (0, 2, 9), true, ((mkRat (55297) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [301, 42, 287, 8, 21, 276, 73], ⟨areaIndex (0, 6, 9), true, ((mkRat (94097) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [4, 311, 8, 37, 295, 319, 69], ⟨areaIndex (0, 6, 7), true, ((mkRat (91887) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [8, 287, 276, 21, 10, 282, 296], ⟨areaIndex (3, 8, 9), true, ((mkRat (14859) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 3)), [302, 59, 57], ⟨areaIndex (0, 1, 2), false, ((mkRat (990193) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [320, 315, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (69871) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [38, 329, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (101797) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [43, 10, 328], ⟨areaIndex (0, 3, 5), true, ((mkRat (35411) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [319, 10, 331], ⟨areaIndex (0, 3, 7), true, ((mkRat (185811) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [46, 10, 330], ⟨areaIndex (0, 3, 9), true, ((mkRat (187097) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [33, 321, 43], ⟨areaIndex (2, 3, 5), true, ((mkRat (298657) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 7)), [33, 37, 319], ⟨areaIndex (2, 3, 7), true, ((mkRat (17553) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [42, 332, 282], ⟨areaIndex (3, 4, 8), true, ((mkRat (36641) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [333, 23, 315, 314, 338, 323, 307], ⟨areaIndex (3, 5, 9), true, ((mkRat (15909) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [57, 322, 336, 314, 57], ⟨areaIndex (0, 1, 5), false, ((mkRat (488421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [294, 285, 328, 314, 8, 317, 276], ⟨areaIndex (3, 4, 5), true, ((mkRat (60687) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [294, 285, 328, 314, 13, 27, 311], ⟨areaIndex (4, 5, 7), true, ((mkRat (26789) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [294, 285, 328, 314, 299, 28, 312], ⟨areaIndex (4, 5, 8), true, ((mkRat (163251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [294, 285, 328, 314, 300, 292, 278], ⟨areaIndex (4, 5, 9), true, ((mkRat (33681) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [293, 320, 12, 315, 337, 340, 309], ⟨areaIndex (3, 5, 7), true, ((mkRat (150671) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [293, 320, 12, 315, 11, 306, 341], ⟨areaIndex (3, 5, 8), true, ((mkRat (411559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [62, 344, 12, 336, 4, 334], ⟨areaIndex (0, 2, 5), true, ((mkRat (133513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, true⟩, [62, 344, 12, 336, 59, 293], ⟨areaIndex (0, 2, 5), false, ((mkRat (40131) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [62, 344, 12, 336, 62], ⟨areaIndex (0, 3, 5), false, ((mkRat (655603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [62, 344, 12, 336, 62], ⟨areaIndex (3, 4, 5), false, ((mkRat (544241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [62, 344, 12, 336, 19, 47, 49], ⟨areaIndex (5, 7, 8), true, ((mkRat (27709) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [352, 43, 328, 10, 57, 343], ⟨areaIndex (0, 1, 6), false, ((mkRat (785577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 2, true⟩, [352, 43, 328, 10, 59, 351], ⟨areaIndex (0, 2, 6), false, ((mkRat (97911) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [352, 43, 328, 10, 0, 322], ⟨areaIndex (1, 3, 6), true, ((mkRat (7549) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 2, 4, false⟩, [352, 43, 328, 10, 334, 69, 320], ⟨areaIndex (2, 4, 6), false, ((mkRat (492339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [352, 43, 328, 10, 8, 344], ⟨areaIndex (3, 4, 6), true, ((mkRat (38329) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [352, 43, 328, 10, 337, 348], ⟨areaIndex (3, 6, 7), true, ((mkRat (47731) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [352, 43, 328, 10, 11, 349], ⟨areaIndex (3, 6, 8), true, ((mkRat (39207) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [352, 43, 328, 10, 300, 42, 347], ⟨areaIndex (4, 6, 9), true, ((mkRat (4091) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [352, 43, 328, 10, 19, 47, 354], ⟨areaIndex (6, 7, 8), true, ((mkRat (25169) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 6, false⟩, [66, 50, 20, 300, 6, 327, 37], ⟨areaIndex (2, 6, 9), true, ((mkRat (327) 3125))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [68, 288, 30, 323, 28, 341, 49], ⟨areaIndex (4, 8, 9), true, ((mkRat (6261) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 5, true⟩, [70, 360, 37, 33, 350, 336, 316], ⟨areaIndex (0, 5, 6), true, ((mkRat (169941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 1, 5, false⟩, [70, 360, 37, 33, 23, 322, 325], ⟨areaIndex (1, 5, 6), true, ((mkRat (117213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 4, 5, false⟩, [70, 360, 37, 33, 320, 344, 345], ⟨areaIndex (4, 5, 6), true, ((mkRat (31689) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 8, 9, false⟩, [70, 360, 37, 33, 38, 332, 55], ⟨areaIndex (6, 8, 9), true, ((mkRat (20399) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [72, 365, 38, 324, 340, 309, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (151569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 6, 7, false⟩, [72, 365, 38, 324, 37, 311, 363], ⟨areaIndex (6, 7, 9), true, ((mkRat (131553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [73, 365, 332, 42, 339, 320, 308], ⟨areaIndex (2, 5, 9), true, ((mkRat (187273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [73, 365, 332, 42, 43, 368, 313], ⟨areaIndex (5, 6, 9), true, ((mkRat (27501) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [74, 53, 332, 342, 317, 26, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (49163) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 7, 6, 2), false, ((mkRat (833) 1000), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 7) false [5, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 4) true), ((mkRat (60681) 200000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (223917499) 250000000))⟩, ⟨.seed (.cost (0, 2, 6) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 4, 6) false .box), ((mkRat (147045252329) 200000000000))⟩⟩) ⟨areaIndex (0, 2, 4), areaIndex (0, 2, 6), areaIndex (0, 4, 6), (mkRat (110889) 40000)⟩, [296, 356], ⟨areaIndex (0, 2, 4), false, ((mkRat (906591) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [320, 350, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (5491) 15625))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [62, 359, 10], ⟨areaIndex (0, 4, 6), false, ((mkRat (149007) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [43, 10, 366], ⟨areaIndex (0, 3, 5), true, ((mkRat (355941) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [360, 10, 331], ⟨areaIndex (0, 3, 7), true, ((mkRat (93059) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [346, 12, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (349251) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [347, 12, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (80181) 250000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 9), [21, 330, 369], ⟨areaIndex (0, 6, 8), true, ((mkRat (383189) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [33, 326, 357], ⟨areaIndex (1, 2, 3), true, ((mkRat (413593) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [370, 323, 30], ⟨areaIndex (1, 3, 7), true, ((mkRat (181233) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [33, 327, 359], ⟨areaIndex (2, 3, 4), true, ((mkRat (28739) 62500))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 6), [33, 94, 361], ⟨areaIndex (2, 3, 8), true, ((mkRat (92899) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [33, 364, 46], ⟨areaIndex (2, 3, 9), true, ((mkRat (3633) 12500))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [38, 372, 53], ⟨areaIndex (2, 5, 8), true, ((mkRat (373273) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [42, 370, 50], ⟨areaIndex (3, 4, 7), true, ((mkRat (337569) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 332, 365], ⟨areaIndex (3, 4, 8), true, ((mkRat (36681) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [50, 362, 371], ⟨areaIndex (4, 6, 7), true, ((mkRat (71093) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [365, 362, 369], ⟨areaIndex (4, 6, 8), true, ((mkRat (358127) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 6, 8) 9), [53, 373, 369], ⟨areaIndex (5, 6, 8), true, ((mkRat (133) 400))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [378, 1, 12, 0, 62], ⟨areaIndex (0, 1, 5), true, ((mkRat (1539) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [4, 12, 376, 378, 62], ⟨areaIndex (0, 2, 5), true, ((mkRat (134901) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [379, 16, 378, 19, 65], ⟨areaIndex (0, 5, 7), true, ((mkRat (139477) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [390, 1, 28, 8, 67], ⟨areaIndex (1, 3, 4), true, ((mkRat (17209) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 5⟩), [385, 26, 320, 397, 353], ⟨areaIndex (1, 2, 4), true, ((mkRat (27543) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 3, 4, 7⟩), [33, 391, 37, 359, 358], ⟨areaIndex (3, 6, 7), true, ((mkRat (19221) 200000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [398, 378, 26, 4, 23, 8, 57], ⟨areaIndex (2, 4, 5), true, ((mkRat (125803) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 5 6 8), [393, 4, 94, 378, 388, 10, 65], ⟨areaIndex (2, 5, 6), true, ((mkRat (14187) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [383, 12, 339, 1, 23, 8, 375], ⟨areaIndex (1, 3, 5), true, ((mkRat (159033) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [397, 20, 42, 3, 374, 379, 66], ⟨areaIndex (1, 3, 9), true, ((mkRat (23671) 200000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 9), [385, 21, 42, 335, 387, 380, 65], ⟨areaIndex (2, 4, 9), true, ((mkRat (23711) 125000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [389, 394, 13, 402, 379, 26, 62], ⟨areaIndex (1, 5, 7), true, ((mkRat (179791) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 7), [0, 37, 384, 6, 3, 33, 64], ⟨areaIndex (1, 2, 6), true, ((mkRat (99977) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [8, 37, 389, 6, 13, 33, 64], ⟨areaIndex (2, 4, 6), true, ((mkRat (42713) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [335, 42, 38, 8, 21, 385, 73], ⟨areaIndex (0, 2, 9), true, ((mkRat (221541) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [382, 42, 369, 8, 21, 359, 73], ⟨areaIndex (0, 6, 9), true, ((mkRat (18913) 100000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [4, 391, 8, 37, 376, 399, 69], ⟨areaIndex (0, 6, 7), true, ((mkRat (185303) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [8, 369, 359, 21, 10, 365, 377], ⟨areaIndex (3, 8, 9), true, ((mkRat (74749) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 3)), [383, 59, 57], ⟨areaIndex (0, 1, 2), false, ((mkRat (988829) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [402, 378, 57], ⟨areaIndex (0, 1, 5), false, ((mkRat (242513) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [400, 395, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (44213) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [38, 408, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (407541) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [62, 378, 12], ⟨areaIndex (3, 4, 5), false, ((mkRat (54241) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [399, 10, 410], ⟨areaIndex (0, 3, 7), true, ((mkRat (46801) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [46, 10, 409], ⟨areaIndex (0, 3, 9), true, ((mkRat (37513) 100000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [33, 401, 43], ⟨areaIndex (2, 3, 5), true, ((mkRat (37437) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 7)), [33, 37, 399], ⟨areaIndex (2, 3, 7), true, ((mkRat (56421) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [42, 411, 365], ⟨areaIndex (3, 4, 8), true, ((mkRat (183859) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [412, 23, 395, 394, 418, 403, 387], ⟨areaIndex (3, 5, 9), true, ((mkRat (31933) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [355, 367, 366, 394, 8, 397, 359], ⟨areaIndex (3, 4, 5), true, ((mkRat (48827) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [355, 367, 366, 394, 13, 27, 391], ⟨areaIndex (4, 5, 7), true, ((mkRat (10779) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [355, 367, 366, 394, 380, 28, 392], ⟨areaIndex (4, 5, 8), true, ((mkRat (6579) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [355, 367, 366, 394, 381, 374, 362], ⟨areaIndex (4, 5, 9), true, ((mkRat (67797) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [375, 400, 12, 395, 417, 420, 389], ⟨areaIndex (3, 5, 7), true, ((mkRat (151583) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [375, 400, 12, 395, 11, 386, 421], ⟨areaIndex (3, 5, 8), true, ((mkRat (25837) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [62, 423, 12, 378, 4, 414], ⟨areaIndex (0, 2, 5), true, ((mkRat (3393) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, true⟩, [62, 423, 12, 378, 59, 375], ⟨areaIndex (0, 2, 5), false, ((mkRat (636033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [62, 423, 12, 378, 62], ⟨areaIndex (0, 3, 5), false, ((mkRat (81777) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [62, 423, 12, 378, 19, 47, 49], ⟨areaIndex (5, 7, 8), true, ((mkRat (27761) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [431, 43, 366, 10, 57, 413], ⟨areaIndex (0, 1, 6), false, ((mkRat (2452) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 2, true⟩, [431, 43, 366, 10, 59, 430], ⟨areaIndex (0, 2, 6), false, ((mkRat (96987) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [431, 43, 366, 10, 0, 402], ⟨areaIndex (1, 3, 6), true, ((mkRat (60631) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 2, 4, false⟩, [431, 43, 366, 10, 414, 69, 400], ⟨areaIndex (2, 4, 6), false, ((mkRat (490981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [431, 43, 366, 10, 8, 423], ⟨areaIndex (3, 4, 6), true, ((mkRat (76919) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [431, 43, 366, 10, 417, 427], ⟨areaIndex (3, 6, 7), true, ((mkRat (301) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [431, 43, 366, 10, 11, 428], ⟨areaIndex (3, 6, 8), true, ((mkRat (157421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [431, 43, 366, 10, 381, 42, 426], ⟨areaIndex (4, 6, 9), true, ((mkRat (131427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [431, 43, 366, 10, 19, 47, 432], ⟨areaIndex (6, 7, 8), true, ((mkRat (1968) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 6, false⟩, [66, 50, 20, 381, 6, 407, 37], ⟨areaIndex (2, 6, 9), true, ((mkRat (52323) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [68, 370, 30, 403, 28, 421, 49], ⟨areaIndex (4, 8, 9), true, ((mkRat (62687) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 5, true⟩, [70, 438, 37, 33, 429, 378, 396], ⟨areaIndex (0, 5, 6), true, ((mkRat (171963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 1, 5, false⟩, [70, 438, 37, 33, 23, 402, 405], ⟨areaIndex (1, 5, 6), true, ((mkRat (117729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 4, 5, false⟩, [70, 438, 37, 33, 400, 423, 424], ⟨areaIndex (4, 5, 6), true, ((mkRat (79739) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 8, 9, false⟩, [70, 438, 37, 33, 38, 411, 55], ⟨areaIndex (6, 8, 9), true, ((mkRat (51071) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [72, 443, 38, 404, 420, 389, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (30373) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 6, 7, false⟩, [72, 443, 38, 404, 37, 391, 441], ⟨areaIndex (6, 7, 9), true, ((mkRat (131851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [73, 443, 411, 42, 419, 400, 388], ⟨areaIndex (2, 5, 9), true, ((mkRat (188381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [73, 443, 411, 42, 43, 446, 393], ⟨areaIndex (5, 6, 9), true, ((mkRat (138003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [74, 53, 411, 422, 397, 26, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (98361) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 7, 6, 2), false, ((mkRat (833) 1000), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 7) false [5, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 4) true), ((mkRat (60681) 200000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (223917499) 250000000))⟩, ⟨.seed (.cost (0, 2, 6) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 4, 6) false .box), ((mkRat (147045252329) 200000000000))⟩⟩) ⟨areaIndex (0, 2, 4), areaIndex (0, 2, 6), areaIndex (0, 4, 6), (mkRat (110889) 40000)⟩, [377, 434], ⟨areaIndex (0, 2, 4), false, ((mkRat (902993) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [400, 429, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (354523) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [62, 437, 10], ⟨areaIndex (0, 4, 6), false, ((mkRat (744513) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [43, 10, 444], ⟨areaIndex (0, 3, 5), true, ((mkRat (357963) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [438, 10, 410], ⟨areaIndex (0, 3, 7), true, ((mkRat (374623) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [425, 12, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (14019) 40000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [426, 12, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (160797) 500000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 9), [21, 409, 447], ⟨areaIndex (0, 6, 8), true, ((mkRat (24017) 62500))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [33, 406, 435], ⟨areaIndex (1, 2, 3), true, ((mkRat (51777) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [448, 403, 30], ⟨areaIndex (1, 3, 7), true, ((mkRat (18161) 50000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [33, 407, 437], ⟨areaIndex (2, 3, 4), true, ((mkRat (460403) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 6), [33, 94, 439], ⟨areaIndex (2, 3, 8), true, ((mkRat (372189) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [33, 442, 46], ⟨areaIndex (2, 3, 9), true, ((mkRat (145323) 500000))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [38, 450, 53], ⟨areaIndex (2, 5, 8), true, ((mkRat (374381) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [42, 448, 50], ⟨areaIndex (3, 4, 7), true, ((mkRat (67573) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 411, 443], ⟨areaIndex (3, 4, 8), true, ((mkRat (5748) 15625))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [50, 440, 449], ⟨areaIndex (4, 6, 7), true, ((mkRat (178139) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [443, 440, 447], ⟨areaIndex (4, 6, 8), true, ((mkRat (358943) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 6, 8) 9), [53, 451, 447], ⟨areaIndex (5, 6, 8), true, ((mkRat (66629) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [456, 1, 12, 0, 62], ⟨areaIndex (0, 1, 5), true, ((mkRat (49343) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [4, 12, 454, 456, 62], ⟨areaIndex (0, 2, 5), true, ((mkRat (136737) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [457, 16, 456, 19, 65], ⟨areaIndex (0, 5, 7), true, ((mkRat (28059) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [468, 1, 28, 8, 67], ⟨areaIndex (1, 3, 4), true, ((mkRat (137793) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 5⟩), [463, 26, 400, 475, 416], ⟨areaIndex (1, 2, 4), true, ((mkRat (55449) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 3, 4, 7⟩), [33, 469, 37, 437, 436], ⟨areaIndex (3, 6, 7), true, ((mkRat (6039) 62500))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [476, 456, 26, 4, 23, 8, 57], ⟨areaIndex (2, 4, 5), true, ((mkRat (25257) 200000))⟩⟩,
    ⟨.relation (.six 0 3 2 5 6 8), [471, 4, 94, 456, 466, 10, 65], ⟨areaIndex (2, 5, 6), true, ((mkRat (56961) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [461, 12, 419, 1, 23, 8, 453], ⟨areaIndex (1, 3, 5), true, ((mkRat (79909) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [475, 20, 42, 3, 452, 457, 66], ⟨areaIndex (1, 3, 9), true, ((mkRat (3707) 31250))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 9), [463, 21, 42, 415, 465, 458, 65], ⟨areaIndex (2, 4, 9), true, ((mkRat (190151) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [467, 472, 13, 480, 457, 26, 62], ⟨areaIndex (1, 5, 7), true, ((mkRat (90329) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 7), [0, 37, 462, 6, 3, 33, 64], ⟨areaIndex (1, 2, 6), true, ((mkRat (5001) 25000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [8, 37, 467, 6, 13, 33, 64], ⟨areaIndex (2, 4, 6), true, ((mkRat (213599) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [415, 42, 38, 8, 21, 463, 73], ⟨areaIndex (0, 2, 9), true, ((mkRat (221663) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [460, 42, 447, 8, 21, 437, 73], ⟨areaIndex (0, 6, 9), true, ((mkRat (189511) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [4, 469, 8, 37, 454, 477, 69], ⟨areaIndex (0, 6, 7), true, ((mkRat (5813) 31250))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [8, 447, 437, 21, 10, 443, 455], ⟨areaIndex (3, 8, 9), true, ((mkRat (149853) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 3)), [461, 59, 57], ⟨areaIndex (0, 1, 2), false, ((mkRat (494103) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [480, 456, 57], ⟨areaIndex (0, 1, 5), false, ((mkRat (482219) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [478, 473, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (178011) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [38, 486, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (407663) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [62, 456, 12], ⟨areaIndex (3, 4, 5), false, ((mkRat (135097) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [477, 10, 488], ⟨areaIndex (0, 3, 7), true, ((mkRat (9391) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [46, 10, 487], ⟨areaIndex (0, 3, 9), true, ((mkRat (375511) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [33, 479, 43], ⟨areaIndex (2, 3, 5), true, ((mkRat (149961) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 7)), [33, 37, 477], ⟨areaIndex (2, 3, 7), true, ((mkRat (4416) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [42, 489, 443], ⟨areaIndex (3, 4, 8), true, ((mkRat (368227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [490, 23, 473, 472, 496, 481, 465], ⟨areaIndex (3, 5, 9), true, ((mkRat (79989) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [433, 445, 444, 472, 8, 475, 437], ⟨areaIndex (3, 4, 5), true, ((mkRat (3061) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [433, 445, 444, 472, 13, 27, 469], ⟨areaIndex (4, 5, 7), true, ((mkRat (6759) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [433, 445, 444, 472, 458, 28, 470], ⟨areaIndex (4, 5, 8), true, ((mkRat (4127) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [433, 445, 444, 472, 459, 452, 440], ⟨areaIndex (4, 5, 9), true, ((mkRat (68007) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [453, 478, 12, 473, 495, 498, 467], ⟨areaIndex (3, 5, 7), true, ((mkRat (303997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [453, 478, 12, 473, 11, 464, 499], ⟨areaIndex (3, 5, 8), true, ((mkRat (207097) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [62, 501, 12, 456, 4, 492], ⟨areaIndex (0, 2, 5), true, ((mkRat (137279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, true⟩, [62, 501, 12, 456, 59, 453], ⟨areaIndex (0, 2, 5), false, ((mkRat (31649) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [62, 501, 12, 456, 62], ⟨areaIndex (0, 3, 5), false, ((mkRat (653471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [62, 501, 12, 456, 19, 47, 49], ⟨areaIndex (5, 7, 8), true, ((mkRat (27789) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [509, 43, 444, 10, 57, 491], ⟨areaIndex (0, 1, 6), false, ((mkRat (156799) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 2, true⟩, [509, 43, 444, 10, 59, 508], ⟨areaIndex (0, 2, 6), false, ((mkRat (30139) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [509, 43, 444, 10, 0, 480], ⟨areaIndex (1, 3, 6), true, ((mkRat (15189) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 2, 4, false⟩, [509, 43, 444, 10, 492, 69, 478], ⟨areaIndex (2, 4, 6), false, ((mkRat (122563) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [509, 43, 444, 10, 8, 501], ⟨areaIndex (3, 4, 6), true, ((mkRat (3853) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [509, 43, 444, 10, 495, 505], ⟨areaIndex (3, 6, 7), true, ((mkRat (96723) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [509, 43, 444, 10, 11, 506], ⟨areaIndex (3, 6, 8), true, ((mkRat (78857) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [509, 43, 444, 10, 459, 42, 504], ⟨areaIndex (4, 6, 9), true, ((mkRat (65827) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [509, 43, 444, 10, 19, 47, 510], ⟨areaIndex (6, 7, 8), true, ((mkRat (126009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 6, false⟩, [66, 50, 20, 459, 6, 485, 37], ⟨areaIndex (2, 6, 9), true, ((mkRat (104649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [68, 448, 30, 481, 28, 499, 49], ⟨areaIndex (4, 8, 9), true, ((mkRat (62717) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 5, true⟩, [70, 516, 37, 33, 507, 456, 474], ⟨areaIndex (0, 5, 6), true, ((mkRat (173477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 1, 5, false⟩, [70, 516, 37, 33, 23, 480, 483], ⟨areaIndex (1, 5, 6), true, ((mkRat (117997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 4, 5, false⟩, [70, 516, 37, 33, 478, 501, 502], ⟨areaIndex (4, 5, 6), true, ((mkRat (4001) 25000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 8, 9, false⟩, [70, 516, 37, 33, 38, 489, 55], ⟨areaIndex (6, 8, 9), true, ((mkRat (102199) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [72, 521, 38, 482, 498, 467, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (151997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 6, 7, false⟩, [72, 521, 38, 482, 37, 469, 519], ⟨areaIndex (6, 7, 9), true, ((mkRat (6599) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [73, 521, 489, 42, 497, 478, 466], ⟨areaIndex (2, 5, 9), true, ((mkRat (188949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [73, 521, 489, 42, 43, 524, 471], ⟨areaIndex (5, 6, 9), true, ((mkRat (138237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [74, 53, 489, 500, 475, 26, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (787) 8000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 7, 6, 2), false, ((mkRat (833) 1000), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 7) false [5, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 4) true), ((mkRat (60681) 200000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (223917499) 250000000))⟩, ⟨.seed (.cost (0, 2, 6) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 4, 6) false .box), ((mkRat (147045252329) 200000000000))⟩⟩) ⟨areaIndex (0, 2, 4), areaIndex (0, 2, 6), areaIndex (0, 4, 6), (mkRat (110889) 40000)⟩, [455, 512], ⟨areaIndex (0, 2, 4), false, ((mkRat (225323) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [478, 507, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (89141) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [62, 515, 10], ⟨areaIndex (0, 4, 6), false, ((mkRat (744231) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [43, 10, 522], ⟨areaIndex (0, 3, 5), true, ((mkRat (359477) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [516, 10, 488], ⟨areaIndex (0, 3, 7), true, ((mkRat (375739) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [503, 12, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (8777) 25000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [504, 12, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (161007) 500000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 9), [21, 487, 525], ⟨areaIndex (0, 6, 8), true, ((mkRat (38471) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [33, 484, 513], ⟨areaIndex (1, 2, 3), true, ((mkRat (51819) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [526, 481, 30], ⟨areaIndex (1, 3, 7), true, ((mkRat (363621) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [33, 485, 515], ⟨areaIndex (2, 3, 4), true, ((mkRat (460719) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 6), [33, 94, 517], ⟨areaIndex (2, 3, 8), true, ((mkRat (186241) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [33, 520, 46], ⟨areaIndex (2, 3, 9), true, ((mkRat (290649) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [38, 528, 53], ⟨areaIndex (2, 5, 8), true, ((mkRat (374949) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [42, 526, 50], ⟨areaIndex (3, 4, 7), true, ((mkRat (337997) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 489, 521], ⟨areaIndex (3, 4, 8), true, ((mkRat (368287) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [50, 518, 527], ⟨areaIndex (4, 6, 7), true, ((mkRat (178317) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [521, 518, 525], ⟨areaIndex (4, 6, 8), true, ((mkRat (359287) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 6, 8) 9), [53, 529, 525], ⟨areaIndex (5, 6, 8), true, ((mkRat (83359) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [534, 1, 12, 0, 62], ⟨areaIndex (0, 1, 5), true, ((mkRat (24707) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [4, 12, 532, 534, 62], ⟨areaIndex (0, 2, 5), true, ((mkRat (138019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [535, 16, 534, 19, 65], ⟨areaIndex (0, 5, 7), true, ((mkRat (140843) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [546, 1, 28, 8, 67], ⟨areaIndex (1, 3, 4), true, ((mkRat (1723) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 5⟩), [541, 26, 478, 553, 494], ⟨areaIndex (1, 2, 4), true, ((mkRat (111501) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 3, 4, 7⟩), [33, 547, 37, 515, 514], ⟨areaIndex (3, 6, 7), true, ((mkRat (96889) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [554, 534, 26, 4, 23, 8, 57], ⟨areaIndex (2, 4, 5), true, ((mkRat (12667) 100000))⟩⟩,
    ⟨.relation (.six 0 3 2 5 6 8), [549, 4, 94, 534, 544, 10, 65], ⟨areaIndex (2, 5, 6), true, ((mkRat (57099) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [539, 12, 497, 1, 23, 8, 531], ⟨areaIndex (1, 3, 5), true, ((mkRat (80099) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [553, 20, 42, 3, 530, 535, 66], ⟨areaIndex (1, 3, 9), true, ((mkRat (29687) 250000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 9), [541, 21, 42, 493, 543, 536, 65], ⟨areaIndex (2, 4, 9), true, ((mkRat (95189) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [545, 550, 13, 558, 535, 26, 62], ⟨areaIndex (1, 5, 7), true, ((mkRat (18109) 100000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 7), [0, 37, 540, 6, 3, 33, 64], ⟨areaIndex (1, 2, 6), true, ((mkRat (100043) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [8, 37, 545, 6, 13, 33, 64], ⟨areaIndex (2, 4, 6), true, ((mkRat (106807) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [493, 42, 38, 8, 21, 541, 73], ⟨areaIndex (0, 2, 9), true, ((mkRat (221719) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [538, 42, 525, 8, 21, 515, 73], ⟨areaIndex (0, 6, 9), true, ((mkRat (189671) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [4, 547, 8, 37, 532, 555, 69], ⟨areaIndex (0, 6, 7), true, ((mkRat (2913) 15625))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [8, 525, 515, 21, 10, 521, 533], ⟨areaIndex (3, 8, 9), true, ((mkRat (2344) 15625))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 3)), [539, 59, 57], ⟨areaIndex (0, 1, 2), false, ((mkRat (98787) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [558, 534, 57], ⟨areaIndex (0, 1, 5), false, ((mkRat (19213) 40000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [556, 551, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (357689) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [38, 564, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (407719) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [62, 534, 12], ⟨areaIndex (3, 4, 5), false, ((mkRat (269437) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [555, 10, 566], ⟨areaIndex (0, 3, 7), true, ((mkRat (376321) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [46, 10, 565], ⟨areaIndex (0, 3, 9), true, ((mkRat (375671) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [33, 557, 43], ⟨areaIndex (2, 3, 5), true, ((mkRat (150099) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 7)), [33, 37, 555], ⟨areaIndex (2, 3, 7), true, ((mkRat (282889) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [42, 567, 521], ⟨areaIndex (3, 4, 8), true, ((mkRat (7369) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [568, 23, 551, 550, 574, 559, 543], ⟨areaIndex (3, 5, 9), true, ((mkRat (40033) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [511, 523, 522, 550, 8, 553, 515], ⟨areaIndex (3, 4, 5), true, ((mkRat (1533) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [511, 523, 522, 550, 13, 27, 547], ⟨areaIndex (4, 5, 7), true, ((mkRat (216687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [511, 523, 522, 550, 536, 28, 548], ⟨areaIndex (4, 5, 8), true, ((mkRat (16541) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [511, 523, 522, 550, 537, 530, 518], ⟨areaIndex (4, 5, 9), true, ((mkRat (136229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [531, 556, 12, 551, 573, 576, 545], ⟨areaIndex (3, 5, 7), true, ((mkRat (304459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [531, 556, 12, 551, 11, 542, 577], ⟨areaIndex (3, 5, 8), true, ((mkRat (414619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [62, 579, 12, 534, 4, 570], ⟨areaIndex (0, 2, 5), true, ((mkRat (138427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, true⟩, [62, 579, 12, 534, 59, 531], ⟨areaIndex (0, 2, 5), false, ((mkRat (126299) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [62, 579, 12, 534, 62], ⟨areaIndex (0, 3, 5), false, ((mkRat (653071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [62, 579, 12, 534, 19, 47, 49], ⟨areaIndex (5, 7, 8), true, ((mkRat (6951) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [587, 43, 522, 10, 57, 569], ⟨areaIndex (0, 1, 6), false, ((mkRat (783593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 2, true⟩, [587, 43, 522, 10, 59, 586], ⟨areaIndex (0, 2, 6), false, ((mkRat (480719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [587, 43, 522, 10, 0, 558], ⟨areaIndex (1, 3, 6), true, ((mkRat (121641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 2, 4, false⟩, [587, 43, 522, 10, 570, 69, 556], ⟨areaIndex (2, 4, 6), false, ((mkRat (489781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [587, 43, 522, 10, 8, 579], ⟨areaIndex (3, 4, 6), true, ((mkRat (154271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [587, 43, 522, 10, 573, 583], ⟨areaIndex (3, 6, 7), true, ((mkRat (19389) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [587, 43, 522, 10, 11, 584], ⟨areaIndex (3, 6, 8), true, ((mkRat (157871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [587, 43, 522, 10, 537, 42, 582], ⟨areaIndex (4, 6, 9), true, ((mkRat (16471) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [587, 43, 522, 10, 19, 47, 588], ⟨areaIndex (6, 7, 8), true, ((mkRat (3151) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 6, false⟩, [66, 50, 20, 537, 6, 563, 37], ⟨areaIndex (2, 6, 9), true, ((mkRat (104651) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [68, 526, 30, 559, 28, 577, 49], ⟨areaIndex (4, 8, 9), true, ((mkRat (6273) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 5, true⟩, [70, 594, 37, 33, 585, 534, 552], ⟨areaIndex (0, 5, 6), true, ((mkRat (174587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 1, 5, false⟩, [70, 594, 37, 33, 23, 558, 561], ⟨areaIndex (1, 5, 6), true, ((mkRat (7383) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 4, 5, false⟩, [70, 594, 37, 33, 556, 579, 580], ⟨areaIndex (4, 5, 6), true, ((mkRat (160429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 8, 9, false⟩, [70, 594, 37, 33, 38, 567, 55], ⟨areaIndex (6, 8, 9), true, ((mkRat (51113) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [72, 599, 38, 560, 576, 545, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (7603) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 6, 7, false⟩, [72, 599, 38, 560, 37, 547, 597], ⟨areaIndex (6, 7, 9), true, ((mkRat (132039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [73, 599, 567, 42, 575, 556, 544], ⟨areaIndex (2, 5, 9), true, ((mkRat (37869) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [73, 599, 567, 42, 43, 602, 549], ⟨areaIndex (5, 6, 9), true, ((mkRat (34593) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [74, 53, 567, 578, 553, 26, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (98381) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 7, 6, 2), false, ((mkRat (833) 1000), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 7) false [5, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 4) true), ((mkRat (60681) 200000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (223917499) 250000000))⟩, ⟨.seed (.cost (0, 2, 6) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 4, 6) false .box), ((mkRat (147045252329) 200000000000))⟩⟩) ⟨areaIndex (0, 2, 4), areaIndex (0, 2, 6), areaIndex (0, 4, 6), (mkRat (110889) 40000)⟩, [533, 590], ⟨areaIndex (0, 2, 4), false, ((mkRat (900359) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [556, 585, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (358097) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [62, 593, 10], ⟨areaIndex (0, 4, 6), false, ((mkRat (9301) 12500))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [43, 10, 600], ⟨areaIndex (0, 3, 5), true, ((mkRat (360587) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [594, 10, 566], ⟨areaIndex (0, 3, 7), true, ((mkRat (376377) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [581, 12, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (35141) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [582, 12, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (322229) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 9), [21, 565, 603], ⟨areaIndex (0, 6, 8), true, ((mkRat (384897) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [33, 562, 591], ⟨areaIndex (1, 2, 3), true, ((mkRat (414727) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [604, 559, 30], ⟨areaIndex (1, 3, 7), true, ((mkRat (11369) 31250))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [33, 563, 593], ⟨areaIndex (2, 3, 4), true, ((mkRat (92177) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 6), [33, 94, 595], ⟨areaIndex (2, 3, 8), true, ((mkRat (372639) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [33, 598, 46], ⟨areaIndex (2, 3, 9), true, ((mkRat (290651) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [38, 606, 53], ⟨areaIndex (2, 5, 8), true, ((mkRat (75069) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [42, 604, 50], ⟨areaIndex (3, 4, 7), true, ((mkRat (16903) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 567, 599], ⟨areaIndex (3, 4, 8), true, ((mkRat (92119) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [50, 596, 605], ⟨areaIndex (4, 6, 7), true, ((mkRat (356807) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [599, 596, 603], ⟨areaIndex (4, 6, 8), true, ((mkRat (179727) 500000))⟩⟩,
    ⟨.relation (.fan (5, 6, 8) 9), [53, 607, 603], ⟨areaIndex (5, 6, 8), true, ((mkRat (166799) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [612, 1, 12, 0, 62], ⟨areaIndex (0, 1, 5), true, ((mkRat (24733) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [4, 12, 610, 612, 62], ⟨areaIndex (0, 2, 5), true, ((mkRat (4343) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [613, 16, 612, 19, 65], ⟨areaIndex (0, 5, 7), true, ((mkRat (35307) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [624, 1, 28, 8, 67], ⟨areaIndex (1, 3, 4), true, ((mkRat (68931) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 5⟩), [619, 26, 556, 631, 572], ⟨areaIndex (1, 2, 4), true, ((mkRat (55973) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 3, 4, 7⟩), [33, 625, 37, 593, 592], ⟨areaIndex (3, 6, 7), true, ((mkRat (97043) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [632, 612, 26, 4, 23, 8, 57], ⟨areaIndex (2, 4, 5), true, ((mkRat (63477) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 5 6 8), [627, 4, 94, 612, 622, 10, 65], ⟨areaIndex (2, 5, 6), true, ((mkRat (14299) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [617, 12, 575, 1, 23, 8, 609], ⟨areaIndex (1, 3, 5), true, ((mkRat (16041) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [631, 20, 42, 3, 608, 613, 66], ⟨areaIndex (1, 3, 9), true, ((mkRat (59409) 500000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 9), [619, 21, 42, 571, 621, 614, 65], ⟨areaIndex (2, 4, 9), true, ((mkRat (381) 2000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [623, 628, 13, 636, 613, 26, 62], ⟨areaIndex (1, 5, 7), true, ((mkRat (9067) 50000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 7), [0, 37, 618, 6, 3, 33, 64], ⟨areaIndex (1, 2, 6), true, ((mkRat (200107) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [8, 37, 623, 6, 13, 33, 64], ⟨areaIndex (2, 4, 6), true, ((mkRat (213621) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [571, 42, 38, 8, 21, 619, 73], ⟨areaIndex (0, 2, 9), true, ((mkRat (55437) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [616, 42, 603, 8, 21, 593, 73], ⟨areaIndex (0, 6, 9), true, ((mkRat (189747) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [4, 625, 8, 37, 610, 633, 69], ⟨areaIndex (0, 6, 7), true, ((mkRat (186713) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [8, 603, 593, 21, 10, 599, 611], ⟨areaIndex (3, 8, 9), true, ((mkRat (150099) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 3)), [617, 59, 57], ⟨areaIndex (0, 1, 2), false, ((mkRat (197539) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [636, 612, 57], ⟨areaIndex (0, 1, 5), false, ((mkRat (479003) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [634, 629, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (35893) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [38, 642, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (101937) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [62, 612, 12], ⟨areaIndex (3, 4, 5), false, ((mkRat (134441) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [633, 10, 644], ⟨areaIndex (0, 3, 7), true, ((mkRat (94189) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [46, 10, 643], ⟨areaIndex (0, 3, 9), true, ((mkRat (375747) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [33, 635, 43], ⟨areaIndex (2, 3, 5), true, ((mkRat (37549) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 7)), [33, 37, 633], ⟨areaIndex (2, 3, 7), true, ((mkRat (283043) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [42, 645, 599], ⟨areaIndex (3, 4, 8), true, ((mkRat (368559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [646, 23, 629, 628, 652, 637, 621], ⟨areaIndex (3, 5, 9), true, ((mkRat (160221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [589, 601, 600, 628, 8, 631, 593], ⟨areaIndex (3, 4, 5), true, ((mkRat (245489) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [589, 601, 600, 628, 614, 28, 626], ⟨areaIndex (4, 5, 8), true, ((mkRat (41399) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [589, 601, 600, 628, 615, 608, 596], ⟨areaIndex (4, 5, 9), true, ((mkRat (136341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [609, 634, 12, 629, 651, 654, 623], ⟨areaIndex (3, 5, 7), true, ((mkRat (304749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [609, 634, 12, 629, 11, 620, 655], ⟨areaIndex (3, 5, 8), true, ((mkRat (103717) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [62, 657, 12, 612, 4, 648], ⟨areaIndex (0, 2, 5), true, ((mkRat (139279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, true⟩, [62, 657, 12, 612, 59, 609], ⟨areaIndex (0, 2, 5), false, ((mkRat (630691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [62, 657, 12, 612, 62], ⟨areaIndex (0, 3, 5), false, ((mkRat (326431) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [62, 657, 12, 612, 19, 47, 49], ⟨areaIndex (5, 7, 8), true, ((mkRat (139059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [664, 43, 600, 10, 57, 647], ⟨areaIndex (0, 1, 6), false, ((mkRat (156667) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 2, true⟩, [664, 43, 600, 10, 59, 663], ⟨areaIndex (0, 2, 6), false, ((mkRat (239903) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [664, 43, 600, 10, 0, 636], ⟨areaIndex (1, 3, 6), true, ((mkRat (12171) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 2, 4, false⟩, [664, 43, 600, 10, 648, 69, 634], ⟨areaIndex (2, 4, 6), false, ((mkRat (489471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [664, 43, 600, 10, 8, 657], ⟨areaIndex (3, 4, 6), true, ((mkRat (3087) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [664, 43, 600, 10, 651, 660], ⟨areaIndex (3, 6, 7), true, ((mkRat (2427) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [664, 43, 600, 10, 11, 661], ⟨areaIndex (3, 6, 8), true, ((mkRat (157957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [664, 43, 600, 10, 615, 42, 659], ⟨areaIndex (4, 6, 9), true, ((mkRat (131827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [664, 43, 600, 10, 19, 47, 665], ⟨areaIndex (6, 7, 8), true, ((mkRat (15757) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [68, 604, 30, 637, 28, 655, 49], ⟨areaIndex (4, 8, 9), true, ((mkRat (125473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 5, true⟩, [70, 671, 37, 33, 662, 612, 630], ⟨areaIndex (0, 5, 6), true, ((mkRat (87703) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 1, 5, false⟩, [70, 671, 37, 33, 23, 636, 639], ⟨areaIndex (1, 5, 6), true, ((mkRat (118203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 8, 9, false⟩, [70, 671, 37, 33, 38, 645, 55], ⟨areaIndex (6, 8, 9), true, ((mkRat (102239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [72, 675, 38, 638, 654, 623, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (4753) 31250))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 6, 7, false⟩, [72, 675, 38, 638, 37, 625, 674], ⟨areaIndex (6, 7, 9), true, ((mkRat (33017) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [74, 53, 645, 656, 631, 26, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (98383) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 7, 6, 2), false, ((mkRat (833) 1000), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 7) false [5, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 4) true), ((mkRat (60681) 200000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (223917499) 250000000))⟩, ⟨.seed (.cost (0, 2, 6) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 4, 6) false .box), ((mkRat (147045252329) 200000000000))⟩⟩) ⟨areaIndex (0, 2, 4), areaIndex (0, 2, 6), areaIndex (0, 4, 6), (mkRat (110889) 40000)⟩, [611, 667], ⟨areaIndex (0, 2, 4), false, ((mkRat (899817) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [634, 662, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (359233) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [62, 670, 10], ⟨areaIndex (0, 4, 6), false, ((mkRat (744001) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [43, 10, 676], ⟨areaIndex (0, 3, 5), true, ((mkRat (180703) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [671, 10, 644], ⟨areaIndex (0, 3, 7), true, ((mkRat (376793) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [658, 12, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (87899) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [659, 12, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (322341) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 9), [21, 643, 678], ⟨areaIndex (0, 6, 8), true, ((mkRat (192493) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [33, 640, 668], ⟨areaIndex (1, 2, 3), true, ((mkRat (414817) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [33, 641, 670], ⟨areaIndex (2, 3, 4), true, ((mkRat (460971) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 6), [33, 94, 672], ⟨areaIndex (2, 3, 8), true, ((mkRat (14909) 40000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [42, 679, 50], ⟨areaIndex (3, 4, 7), true, ((mkRat (21131) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 645, 675], ⟨areaIndex (3, 4, 8), true, ((mkRat (92143) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [50, 673, 680], ⟨areaIndex (4, 6, 7), true, ((mkRat (71379) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [675, 673, 678], ⟨areaIndex (4, 6, 8), true, ((mkRat (359539) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [685, 1, 12, 0, 62], ⟨areaIndex (0, 1, 5), true, ((mkRat (99009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [4, 12, 683, 685, 62], ⟨areaIndex (0, 2, 5), true, ((mkRat (69843) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [686, 16, 685, 19, 65], ⟨areaIndex (0, 5, 7), true, ((mkRat (70753) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [694, 1, 28, 8, 67], ⟨areaIndex (1, 3, 4), true, ((mkRat (137873) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 5⟩), [691, 26, 634, 700, 650], ⟨areaIndex (1, 2, 4), true, ((mkRat (28067) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 3, 4, 7⟩), [33, 695, 37, 670, 669], ⟨areaIndex (3, 6, 7), true, ((mkRat (97137) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [701, 685, 26, 4, 23, 8, 57], ⟨areaIndex (2, 4, 5), true, ((mkRat (63581) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [690, 12, 653, 1, 23, 8, 682], ⟨areaIndex (1, 3, 5), true, ((mkRat (20067) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [700, 20, 42, 3, 681, 686, 66], ⟨areaIndex (1, 3, 9), true, ((mkRat (59431) 500000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 9), [691, 21, 42, 649, 621, 687, 65], ⟨areaIndex (2, 4, 9), true, ((mkRat (23821) 125000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [693, 697, 13, 704, 686, 26, 62], ⟨areaIndex (1, 5, 7), true, ((mkRat (90749) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [8, 37, 693, 6, 13, 33, 64], ⟨areaIndex (2, 4, 6), true, ((mkRat (1709) 8000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [649, 42, 38, 8, 21, 691, 73], ⟨areaIndex (0, 2, 9), true, ((mkRat (221763) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [689, 42, 678, 8, 21, 670, 73], ⟨areaIndex (0, 6, 9), true, ((mkRat (23723) 125000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [4, 695, 8, 37, 683, 702, 69], ⟨areaIndex (0, 6, 7), true, ((mkRat (46727) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [8, 678, 670, 21, 10, 675, 684], ⟨areaIndex (3, 8, 9), true, ((mkRat (150141) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 3)), [690, 59, 57], ⟨areaIndex (0, 1, 2), false, ((mkRat (197521) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [704, 685, 57], ⟨areaIndex (0, 1, 5), false, ((mkRat (239029) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [703, 698, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (44981) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [38, 709, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (407763) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [62, 685, 12], ⟨areaIndex (3, 4, 5), false, ((mkRat (107389) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [702, 10, 711], ⟨areaIndex (0, 3, 7), true, ((mkRat (75409) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [46, 10, 710], ⟨areaIndex (0, 3, 9), true, ((mkRat (46973) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 7)), [33, 37, 702], ⟨areaIndex (2, 3, 7), true, ((mkRat (283137) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [42, 712, 675], ⟨areaIndex (3, 4, 8), true, ((mkRat (184307) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [713, 23, 698, 697, 719, 705, 621], ⟨areaIndex (3, 5, 9), true, ((mkRat (160277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [666, 677, 676, 697, 8, 700, 670], ⟨areaIndex (3, 4, 5), true, ((mkRat (245611) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [666, 677, 676, 697, 687, 28, 696], ⟨areaIndex (4, 5, 8), true, ((mkRat (16571) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [666, 677, 676, 697, 688, 681, 673], ⟨areaIndex (4, 5, 9), true, ((mkRat (34101) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [682, 703, 12, 698, 718, 720, 693], ⟨areaIndex (3, 5, 7), true, ((mkRat (304939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [682, 703, 12, 698, 11, 692, 721], ⟨areaIndex (3, 5, 8), true, ((mkRat (207511) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [62, 723, 12, 685, 4, 715], ⟨areaIndex (0, 2, 5), true, ((mkRat (13991) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, true⟩, [62, 723, 12, 685, 59, 682], ⟨areaIndex (0, 2, 5), false, ((mkRat (630223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [62, 723, 12, 685, 62], ⟨areaIndex (0, 3, 5), false, ((mkRat (32637) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [62, 723, 12, 685, 19, 47, 49], ⟨areaIndex (5, 7, 8), true, ((mkRat (69541) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [730, 43, 676, 10, 57, 714], ⟨areaIndex (0, 1, 6), false, ((mkRat (19579) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 2, true⟩, [730, 43, 676, 10, 59, 729], ⟨areaIndex (0, 2, 6), false, ((mkRat (29951) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 2, 4, false⟩, [730, 43, 676, 10, 715, 69, 703], ⟨areaIndex (2, 4, 6), false, ((mkRat (61157) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [730, 43, 676, 10, 8, 723], ⟨areaIndex (3, 4, 6), true, ((mkRat (154397) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [730, 43, 676, 10, 718, 726], ⟨areaIndex (3, 6, 7), true, ((mkRat (48583) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [730, 43, 676, 10, 11, 727], ⟨areaIndex (3, 6, 8), true, ((mkRat (158009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [730, 43, 676, 10, 688, 42, 725], ⟨areaIndex (4, 6, 9), true, ((mkRat (131859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [730, 43, 676, 10, 19, 47, 731], ⟨areaIndex (6, 7, 8), true, ((mkRat (63033) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 6, false⟩, [66, 50, 20, 688, 6, 708, 37], ⟨areaIndex (2, 6, 9), true, ((mkRat (26163) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [68, 679, 30, 705, 28, 721, 49], ⟨areaIndex (4, 8, 9), true, ((mkRat (3137) 25000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 5, true⟩, [70, 736, 37, 33, 728, 685, 699], ⟨areaIndex (0, 5, 6), true, ((mkRat (17601) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 1, 5, false⟩, [70, 736, 37, 33, 23, 704, 707], ⟨areaIndex (1, 5, 6), true, ((mkRat (118249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 8, 9, false⟩, [70, 736, 37, 33, 38, 712, 55], ⟨areaIndex (6, 8, 9), true, ((mkRat (51123) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [72, 741, 38, 706, 720, 693, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (38029) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 6, 7, false⟩, [72, 741, 38, 706, 37, 695, 739], ⟨areaIndex (6, 7, 9), true, ((mkRat (33021) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [74, 53, 712, 722, 700, 26, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (19677) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 7, 6, 2), false, ((mkRat (833) 1000), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 7) false [5, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 4) true), ((mkRat (60681) 200000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (223917499) 250000000))⟩, ⟨.seed (.cost (0, 2, 6) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 4, 6) false .box), ((mkRat (147045252329) 200000000000))⟩⟩) ⟨areaIndex (0, 2, 4), areaIndex (0, 2, 6), areaIndex (0, 4, 6), (mkRat (110889) 40000)⟩, [684, 733], ⟨areaIndex (0, 2, 4), false, ((mkRat (89949) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [703, 728, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (45009) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [62, 735, 10], ⟨areaIndex (0, 4, 6), false, ((mkRat (371977) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [43, 10, 742], ⟨areaIndex (0, 3, 5), true, ((mkRat (36201) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [736, 10, 711], ⟨areaIndex (0, 3, 7), true, ((mkRat (188537) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [724, 12, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (35171) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [725, 12, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (80601) 250000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 9), [21, 710, 744], ⟨areaIndex (0, 6, 8), true, ((mkRat (38503) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [745, 705, 30], ⟨areaIndex (1, 3, 7), true, ((mkRat (181989) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [33, 708, 735], ⟨areaIndex (2, 3, 4), true, ((mkRat (230511) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 6), [33, 94, 737], ⟨areaIndex (2, 3, 8), true, ((mkRat (372777) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [33, 740, 46], ⟨areaIndex (2, 3, 9), true, ((mkRat (72663) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [42, 745, 50], ⟨areaIndex (3, 4, 7), true, ((mkRat (84529) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 712, 741], ⟨areaIndex (3, 4, 8), true, ((mkRat (368621) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [50, 738, 746], ⟨areaIndex (4, 6, 7), true, ((mkRat (356943) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [741, 738, 744], ⟨areaIndex (4, 6, 8), true, ((mkRat (71917) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [751, 1, 12, 0, 62], ⟨areaIndex (0, 1, 5), true, ((mkRat (19813) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [4, 12, 749, 751, 62], ⟨areaIndex (0, 2, 5), true, ((mkRat (140211) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [761, 1, 28, 8, 67], ⟨areaIndex (1, 3, 4), true, ((mkRat (68939) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 5⟩), [757, 26, 703, 766, 717], ⟨areaIndex (1, 2, 4), true, ((mkRat (56251) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 3, 4, 7⟩), [33, 762, 37, 735, 734], ⟨areaIndex (3, 6, 7), true, ((mkRat (97197) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [767, 751, 26, 4, 23, 8, 57], ⟨areaIndex (2, 4, 5), true, ((mkRat (25463) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [766, 20, 42, 3, 747, 752, 66], ⟨areaIndex (1, 3, 9), true, ((mkRat (29723) 250000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 9), [757, 21, 42, 716, 759, 753, 65], ⟨areaIndex (2, 4, 9), true, ((mkRat (190609) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 7), [0, 37, 756, 6, 3, 33, 64], ⟨areaIndex (1, 2, 6), true, ((mkRat (100063) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [8, 37, 760, 6, 13, 33, 64], ⟨areaIndex (2, 4, 6), true, ((mkRat (53407) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [716, 42, 38, 8, 21, 757, 73], ⟨areaIndex (0, 2, 9), true, ((mkRat (55443) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [755, 42, 744, 8, 21, 735, 73], ⟨areaIndex (0, 6, 9), true, ((mkRat (47451) 250000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [4, 762, 8, 37, 749, 768, 69], ⟨areaIndex (0, 6, 7), true, ((mkRat (93523) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [8, 744, 735, 21, 10, 741, 750], ⟨areaIndex (3, 8, 9), true, ((mkRat (30033) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [23, 765, 764], ⟨areaIndex (0, 1, 2), true, ((mkRat (83069) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 8)), [758, 59, 65], ⟨areaIndex (0, 2, 8), false, ((mkRat (12373) 12500))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [769, 765, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (180263) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [38, 774, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (101943) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [768, 10, 776], ⟨areaIndex (0, 3, 7), true, ((mkRat (377243) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 7)), [33, 37, 768], ⟨areaIndex (2, 3, 7), true, ((mkRat (283197) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [771, 38, 741], ⟨areaIndex (2, 4, 8), true, ((mkRat (409089) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [42, 777, 741], ⟨areaIndex (3, 4, 8), true, ((mkRat (73729) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [732, 743, 742, 764, 8, 766, 735], ⟨areaIndex (3, 4, 5), true, ((mkRat (245687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [732, 743, 742, 764, 754, 747, 738], ⟨areaIndex (4, 5, 9), true, ((mkRat (136443) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [748, 769, 12, 765, 782, 783, 760], ⟨areaIndex (3, 5, 7), true, ((mkRat (305069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, true⟩, [62, 786, 12, 751, 59, 748], ⟨areaIndex (0, 2, 5), false, ((mkRat (629939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [62, 786, 12, 751, 62], ⟨areaIndex (0, 3, 5), false, ((mkRat (81583) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 2, true⟩, [790, 43, 742, 10, 59, 789], ⟨areaIndex (0, 2, 6), false, ((mkRat (478821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 8, false⟩, [790, 43, 742, 10, 65, 16], ⟨areaIndex (0, 6, 8), false, ((mkRat (336651) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [790, 43, 742, 10, 782, 788], ⟨areaIndex (3, 6, 7), true, ((mkRat (12153) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [790, 43, 742, 10, 754, 42, 787], ⟨areaIndex (4, 6, 9), true, ((mkRat (65939) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 0, 2, true⟩, [792, 744, 21, 775, 791, 779], ⟨areaIndex (0, 2, 9), false, ((mkRat (768941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [68, 745, 30, 770, 28, 785, 49], ⟨areaIndex (4, 8, 9), true, ((mkRat (125483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 1, true⟩, [70, 793, 37, 33, 778, 0, 3], ⟨areaIndex (0, 1, 6), true, ((mkRat (449343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 8, 9, false⟩, [70, 793, 37, 33, 38, 777, 55], ⟨areaIndex (6, 8, 9), true, ((mkRat (409) 4000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 2, 4, false⟩, [72, 796, 38, 771, 72], ⟨areaIndex (2, 4, 9), false, ((mkRat (570671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [72, 796, 38, 771, 783, 760, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (152129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 4, false⟩, [134, 798, 796, 794, 750, 67], ⟨areaIndex (0, 4, 9), false, ((mkRat (135277) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 7, 6, 2), false, ((mkRat (833) 1000), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 7) false [5, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 4) true), ((mkRat (60681) 200000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (223917499) 250000000))⟩, ⟨.seed (.cost (0, 2, 6) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 4, 6) false .box), ((mkRat (147045252329) 200000000000))⟩⟩) ⟨areaIndex (0, 2, 4), areaIndex (0, 2, 6), areaIndex (0, 4, 6), (mkRat (110889) 40000)⟩, [750, 791], ⟨areaIndex (0, 2, 4), false, ((mkRat (899279) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 781 (0, 2, 8) true, [((mkRat (-101943) 250000), []), (1, [1, 11])]⟩,
    ⟨.endpoint 802 (0, 2, 4) true, [((mkRat (899279) 1000000), []), (-1, [1])]⟩,
    ⟨.endpoint 782 (0, 3, 7) true, [((mkRat (-377243) 1000000), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 13 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 783 (2, 3, 7) true, [((mkRat (-283197) 1000000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 784 (2, 4, 8) false, [((mkRat (-409089) 1000000), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 23 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 772 (1, 2, 6) true, [((mkRat (-100063) 500000), []), (-1, [0, 1]), (1, [0, 6]), (1, [1, 7])]⟩,
    ⟨.endpoint 6 (0, 2, 6) true, [((mkRat (-93) 1000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 763 (4, 6, 8) true, [((mkRat (-71917) 200000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 797 (0, 1, 6) false, [((mkRat (-449343) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 800 (3, 7, 9) true, [((mkRat (-152129) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 796 (4, 8, 9) false, [((mkRat (-125483) 1000000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 42 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 759 (2, 3, 9) true, [((mkRat (-72663) 250000), []), (1, [1, 2]), (-1, [1, 13]), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 777 (3, 8, 9) true, [((mkRat (-30033) 200000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 43 (3, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    ⟨.endpoint 751 (0, 3, 5) true, [((mkRat (-36201) 100000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 12 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 773 (2, 4, 6) false, [((mkRat (-53407) 250000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 37 (2, 6, 7) true, [((mkRat (-93) 1000), []), (1, [1, 7]), (-1, [1, 9]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 754 (0, 4, 9) false, [((mkRat (-80601) 250000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 798 (6, 8, 9) true, [((mkRat (-409) 4000), []), (1, [6, 11]), (-1, [6, 13]), (-1, [7, 10]), (1, [7, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.pentagon ⟨⟨(0, 2, 3, 9, 4), true, ((mkRat (3049) 10000), (mkRat (5391) 10000), (mkRat (3049) 10000)), ⟨.record 4, (mkRat (93) 1000)⟩, ⟨.record 759, (mkRat (72663) 250000)⟩, ⟨.record 42, (mkRat (93) 1000)⟩, ⟨.record 780, (mkRat (180263) 500000)⟩, ⟨.record 795, (mkRat (768941) 1000000)⟩, ⟨.record 754, (mkRat (80601) 250000)⟩, ⟨.record 799, (mkRat (570671) 1000000)⟩⟩, false, ⟨.record 801, (mkRat (135277) 200000)⟩⟩, [((mkRat (-64358621) 100000000), [1]), ((mkRat (131997121) 100000000), [1, 13])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 11 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 47 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 785 (3, 4, 8) false, [((mkRat (-273729) 200000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 49 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 33 (2, 3, 6) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 7]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 10 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    ⟨.endpoint 28 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 750 (0, 4, 6) false, [((mkRat (371977) 500000), []), (1, [3, 7]), (-1, [6])]⟩],
    [⟨0, 1, true, ((mkRat (101943) 250000))⟩,
    ⟨1, 1, false, ((mkRat (899279) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (445249) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (45963) 62500))⟩,
    ⟨4, 1, false, ((mkRat (672323) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (529639) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (502089) 1000000))⟩,
    ⟨6, 4, false, ((mkRat (96061) 250000))⟩,
    ⟨6, 5, false, ((mkRat (136643) 200000))⟩,
    ⟨7, 6, true, ((mkRat (6571) 20000))⟩,
    ⟨8, 7, true, ((mkRat (69163) 500000))⟩,
    ⟨9, 7, false, ((mkRat (272171) 500000))⟩,
    ⟨9, 10, true, ((mkRat (510309) 1000000))⟩,
    ⟨10, 6, true, ((mkRat (449343) 1000000))⟩,
    ⟨11, 12, false, ((mkRat (807227) 1000000))⟩,
    ⟨12, 13, false, ((mkRat (840991) 1000000))⟩,
    ⟨13, 12, true, ((mkRat (22159) 62500))⟩,
    ⟨13, 13, true, ((mkRat (97077) 250000))⟩,
    ⟨14, 13, true, ((mkRat (28413) 62500))⟩,
    ⟨15, 12, false, ((mkRat (157491) 200000))⟩,
    ⟨16, 7, false, ((mkRat (15703) 31250))⟩,
    ⟨17, 5, true, ((mkRat (23323) 62500))⟩,
    ⟨18, 4, true, ((mkRat (15963) 125000))⟩,
    ⟨19, 6, true, ((mkRat (115807) 250000))⟩,
    ⟨20, 6, true, ((mkRat (564569) 1000000))⟩,
    ⟨21, 12, true, ((mkRat (182341) 500000))⟩,
    ⟨22, 12, false, ((mkRat (48701) 62500))⟩,
    ⟨23, 13, true, ((mkRat (19503) 40000))⟩,
    ⟨24, 2, true, ((mkRat (69163) 500000))⟩,
    ⟨25, 11, true, ((mkRat (764589) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (92907) 125000))⟩,
    ⟨4, 1, false, ((mkRat (667019) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (556547) 1000000))⟩,
    ⟨26, 10, false, ((mkRat (874973) 1000000))⟩,
    ⟨27, 10, true, ((mkRat (65103) 125000))⟩,
    ⟨28, 9, false, ((mkRat (881071) 1000000))⟩,
    ⟨6, 4, false, ((mkRat (325109) 1000000))⟩,
    ⟨6, 5, false, ((mkRat (669119) 1000000))⟩,
    ⟨29, 7, true, ((mkRat (3887) 25000))⟩,
    ⟨12, 13, false, ((mkRat (839531) 1000000))⟩,
    ⟨13, 12, true, ((mkRat (369839) 1000000))⟩,
    ⟨15, 12, false, ((mkRat (387527) 500000))⟩,
    ⟨16, 7, false, ((mkRat (109173) 250000))⟩,
    ⟨17, 5, true, ((mkRat (189837) 500000))⟩,
    ⟨30, 7, true, ((mkRat (85547) 500000))⟩,
    ⟨18, 4, true, ((mkRat (128309) 1000000))⟩,
    ⟨20, 6, true, ((mkRat (72309) 125000))⟩,
    ⟨22, 12, false, ((mkRat (771417) 1000000))⟩,
    ⟨31, 3, false, ((mkRat (92747) 250000))⟩,
    ⟨32, 10, false, ((mkRat (874789) 1000000))⟩,
    ⟨33, 9, false, ((mkRat (881043) 1000000))⟩,
    ⟨24, 2, true, ((mkRat (69713) 500000))⟩,
    ⟨25, 11, true, ((mkRat (95827) 125000))⟩,
    ⟨3, 8, true, ((mkRat (372879) 500000))⟩,
    ⟨4, 1, false, ((mkRat (332967) 500000))⟩,
    ⟨4, 9, true, ((mkRat (557759) 1000000))⟩,
    ⟨26, 10, false, ((mkRat (874599) 1000000))⟩,
    ⟨27, 10, true, ((mkRat (521371) 1000000))⟩,
    ⟨28, 9, false, ((mkRat (440507) 500000))⟩,
    ⟨34, 0, false, ((mkRat (493629) 500000))⟩,
    ⟨6, 4, false, ((mkRat (315633) 1000000))⟩,
    ⟨6, 5, false, ((mkRat (131477) 200000))⟩,
    ⟨29, 7, true, ((mkRat (173029) 1000000))⟩,
    ⟨9, 10, true, ((mkRat (527821) 1000000))⟩,
    ⟨12, 13, false, ((mkRat (419727) 500000))⟩,
    ⟨13, 12, true, ((mkRat (185137) 500000))⟩,
    ⟨16, 7, false, ((mkRat (105893) 250000))⟩,
    ⟨17, 5, true, ((mkRat (379899) 1000000))⟩,
    ⟨30, 7, true, ((mkRat (86827) 500000))⟩,
    ⟨18, 4, true, ((mkRat (12833) 100000))⟩,
    ⟨20, 6, true, ((mkRat (579951) 1000000))⟩,
    ⟨35, 6, false, ((mkRat (180219) 200000))⟩,
    ⟨22, 12, false, ((mkRat (191823) 250000))⟩,
    ⟨31, 3, false, ((mkRat (46273) 125000))⟩],
    [((mkRat (347) 500), (mkRat (493629) 500000)), ((mkRat (101943) 250000), (mkRat (332967) 500000)), ((mkRat (69713) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (46273) 125000)), ((mkRat (12833) 100000), (mkRat (315633) 1000000)), ((mkRat (379899) 1000000), (mkRat (131477) 200000)), ((mkRat (579951) 1000000), (mkRat (180219) 200000)), ((mkRat (86827) 500000), (mkRat (105893) 250000)), ((mkRat (372879) 500000), 1), ((mkRat (557759) 1000000), (mkRat (440507) 500000)), ((mkRat (527821) 1000000), (mkRat (874599) 1000000)), ((mkRat (95827) 125000), 1), ((mkRat (185137) 500000), (mkRat (191823) 250000)), ((mkRat (19503) 40000), (mkRat (419727) 500000))]⟩⟩

def bittt_node_rmpppmmmmpppmmmpStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-20271501771) 113375000000)),
    .box (0, 4, 6) false ((mkRat (-13223481961) 31250000000)),
    .box (0, 4, 9) false ((mkRat (-3720097529) 62500000000)),
    .box (0, 6, 8) true ((mkRat (-18536017047) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-3280006977) 100000000000)),
    .box (1, 5, 7) true ((mkRat (15696226383) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-5728995439) 200000000000)),
    .box (1, 5, 9) true ((mkRat (10319391903) 200000000000)),
    .box (1, 6, 7) true ((mkRat (-33353942583) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-1542279769) 15625000000)),
    .box (2, 5, 6) false ((mkRat (-4307235399) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-35958379983) 200000000000)),
    .box (2, 5, 8) false ((mkRat (-4649669067) 40000000000)),
    .box (2, 5, 9) false ((mkRat (942577561) 40000000000)),
    .box (3, 4, 5) true ((mkRat (-59579816829) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-116870901994399) 907000000000000)),
    .box (3, 6, 8) false ((mkRat (4508471699) 62500000000)),
    .box (4, 5, 6) true ((mkRat (17135172153) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-125187241617) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (3816896703) 200000000000)),
    .box (4, 6, 7) true ((mkRat (18299241879) 1000000000000)),
    .box (5, 6, 7) true ((mkRat (-17123239489) 1000000000000)),
    .box (5, 6, 8) true ((mkRat (-1215695967) 15625000000)),
    .box (5, 6, 9) true ((mkRat (86641526087) 1000000000000)),
    .box (6, 7, 9) true ((mkRat (80467230513) 1000000000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(5, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 2, ((2, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 9), [], 2, ((2, 6, 9), true)⟩ 0 2 true,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(2, 3, 8), [6], 9, ((2, 8, 9), true)⟩ true ((mkRat (287745024063) 500000000000)),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨8, 0, 2, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 8) false, ((mkRat (183153887) 500000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (101943) 250000))),
    (.floor (0, 2, 5) true, ((mkRat (38728043757) 250000000000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 9) true, ((mkRat (1988194329) 10000000000))),
    (.floor (0, 3, 4) true, ((mkRat (24121385023) 28343750000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (81172579471) 250000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 8) true, ((mkRat (37416249519) 100000000000))),
    (.cost (1, 3, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (750602479) 2000000000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 8) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (2, 5, 8) false [9], ((mkRat (279) 1000))),
    (.cost (2, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (164362167243) 250000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (493629) 500000))),
    (.cap (0, 1, 5) false .box, ((mkRat (155805602157) 500000000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (431727429771) 500000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (30382905783) 113375000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (332967) 500000))),
    (.cap (0, 2, 8) true .box, ((mkRat (332967) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (493516691) 500000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (31974623071) 50000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (194258986273) 250000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (463204014627) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (948128413) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (25103241) 31250000))),
    (.cap (1, 2, 8) true .box, ((mkRat (87194019057) 100000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (185397) 250000))),
    (.cap (2, 3, 4) true .box, ((mkRat (40752582307) 56687500000))),
    (.cap (2, 3, 5) true .box, ((mkRat (22755504413023) 45350000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (118659280789) 250000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (287745024063) 500000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (781599) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (168155079) 250000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (336311888913) 500000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (719980983907) 1000000000000))),
    (.cap (3, 6, 8) false .box, ((mkRat (162820759608069) 453500000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [25, 7, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (21307) 62500))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [43, 9, 23], ⟨areaIndex (0, 2, 8), true, ((mkRat (384819) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [67, 43, 23], ⟨areaIndex (0, 2, 9), false, ((mkRat (239967) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [24, 2, 25, 0, 61], ⟨areaIndex (1, 3, 5), true, ((mkRat (144099) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [28, 1, 31, 0, 64], ⟨areaIndex (1, 3, 4), true, ((mkRat (52399) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [89, 11, 88, 10, 62], ⟨areaIndex (3, 4, 5), true, ((mkRat (153831) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [37, 10, 44, 5, 76], ⟨areaIndex (0, 3, 7), true, ((mkRat (366371) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [39, 10, 46, 5, 76], ⟨areaIndex (0, 3, 9), true, ((mkRat (34231) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [90, 12, 47, 10, 69], ⟨areaIndex (3, 4, 6), true, ((mkRat (73067) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [48, 12, 47, 13, 69], ⟨areaIndex (3, 6, 8), true, ((mkRat (141501) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [45, 1, 31, 10, 73], ⟨areaIndex (1, 3, 4), true, ((mkRat (5233) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 3, 5, 8⟩), [36, 56, 42, 47, 84], ⟨areaIndex (2, 5, 6), true, ((mkRat (96359) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 2, 9⟩), [43, 4, 26, 23, 67], ⟨areaIndex (1, 8, 9), true, ((mkRat (103409) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [38, 23, 43, 13, 67], ⟨areaIndex (3, 8, 9), true, ((mkRat (67941) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [24, 14, 35, 1, 25, 10, 66], ⟨areaIndex (1, 3, 5), true, ((mkRat (50789) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [95, 22, 46, 3, 32, 91, 72], ⟨areaIndex (1, 3, 9), true, ((mkRat (58421) 500000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 9), [34, 23, 46, 86, 39, 16, 71], ⟨areaIndex (2, 4, 9), true, ((mkRat (160331) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [95, 7, 10, 25, 1, 35, 62], ⟨areaIndex (2, 4, 5), true, ((mkRat (126977) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 9), [46, 7, 17, 35, 92, 102, 68], ⟨areaIndex (2, 5, 9), true, ((mkRat (17187) 125000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 7), [0, 41, 27, 8, 3, 36, 70], ⟨areaIndex (1, 2, 6), true, ((mkRat (39903) 200000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [10, 41, 44, 8, 15, 36, 70], ⟨areaIndex (2, 4, 6), true, ((mkRat (21831) 100000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 7 8), [51, 8, 21, 36, 13, 41, 70], ⟨areaIndex (2, 6, 8), true, ((mkRat (3987) 31250))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [11, 106, 47, 86, 12, 40, 79], ⟨areaIndex (0, 5, 6), true, ((mkRat (169127) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [86, 46, 43, 10, 23, 34, 82], ⟨areaIndex (0, 2, 9), true, ((mkRat (55691) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [86, 46, 43, 10, 23, 34, 87], ⟨areaIndex (3, 4, 8), true, ((mkRat (312203) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [20, 46, 59, 10, 23, 93, 82], ⟨areaIndex (0, 6, 9), true, ((mkRat (2757) 15625))⟩⟩,
    ⟨.relation (.six 3 6 0 5 7 8), [57, 12, 21, 47, 18, 49, 84], ⟨areaIndex (0, 5, 7), true, ((mkRat (120449) 1000000))⟩⟩,
    ⟨.relation (.six 3 7 0 2 8 9), [43, 91, 23, 37, 108, 51, 67], ⟨areaIndex (3, 7, 9), true, ((mkRat (60619) 500000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 5), [99, 16, 11, 31, 2, 109, 62], ⟨areaIndex (4, 5, 8), true, ((mkRat (113103) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 52, 10, 41, 6, 49, 76], ⟨areaIndex (0, 6, 7), true, ((mkRat (198937) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [43, 108, 23], ⟨areaIndex (0, 2, 8), true, ((mkRat (102191) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [47, 12, 107], ⟨areaIndex (0, 3, 5), true, ((mkRat (355127) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [49, 12, 114], ⟨areaIndex (0, 3, 7), true, ((mkRat (384937) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [50, 12, 110], ⟨areaIndex (0, 3, 9), true, ((mkRat (22653) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [113, 14, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (299103) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [23, 110, 59], ⟨areaIndex (0, 6, 8), true, ((mkRat (22653) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [112, 100, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (8277) 25000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [98, 100, 97], ⟨areaIndex (1, 3, 8), true, ((mkRat (356133) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [36, 105, 93], ⟨areaIndex (2, 3, 4), true, ((mkRat (114361) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [36, 96, 47], ⟨areaIndex (2, 3, 5), true, ((mkRat (282359) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 8)), [36, 106, 94], ⟨areaIndex (2, 3, 8), true, ((mkRat (72417) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [101, 43, 55], ⟨areaIndex (2, 4, 8), true, ((mkRat (346331) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 5, 8, 9)), [43, 103, 58], ⟨areaIndex (2, 5, 8), true, ((mkRat (40437) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [46, 112, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (153619) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [46, 98, 55], ⟨areaIndex (3, 4, 8), true, ((mkRat (160941) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [61, 25, 7, 2, 10, 95, 123], ⟨areaIndex (3, 4, 5), true, ((mkRat (34863) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 7, false⟩, [61, 25, 7, 2, 117, 121, 37], ⟨areaIndex (3, 5, 7), true, ((mkRat (19141) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 8, false⟩, [61, 25, 7, 2, 13, 122, 125], ⟨areaIndex (3, 5, 8), true, ((mkRat (12649) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [61, 25, 7, 2, 118, 100, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (87261) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 8, true⟩, [61, 25, 7, 2, 119, 31, 126], ⟨areaIndex (4, 5, 8), true, ((mkRat (157989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [62, 99, 116, 2, 15, 30, 128], ⟨areaIndex (4, 5, 7), true, ((mkRat (236853) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [62, 99, 116, 2, 17, 32, 46], ⟨areaIndex (4, 5, 9), true, ((mkRat (65637) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 0, 4, false⟩, [67, 43, 23, 108, 66, 73], ⟨areaIndex (0, 4, 9), false, ((mkRat (10499) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 2, 3, true⟩, [67, 43, 23, 108, 65, 79], ⟨areaIndex (2, 3, 9), false, ((mkRat (452177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [67, 43, 23, 108, 117, 37, 51], ⟨areaIndex (3, 7, 9), true, ((mkRat (31949) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [67, 43, 23, 108, 13, 125], ⟨areaIndex (3, 8, 9), true, ((mkRat (29497) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [68, 130, 14, 116, 5, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (6219) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [68, 130, 14, 116, 68], ⟨areaIndex (0, 3, 5), false, ((mkRat (61513) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [68, 130, 14, 116, 68], ⟨areaIndex (3, 4, 5), false, ((mkRat (538907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [68, 130, 14, 116, 21, 51, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (145557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [142, 47, 107, 12, 0, 99], ⟨areaIndex (1, 3, 6), true, ((mkRat (67819) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [142, 47, 107, 12, 10, 130], ⟨areaIndex (3, 4, 6), true, ((mkRat (170831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [142, 47, 107, 12, 13, 132], ⟨areaIndex (3, 6, 8), true, ((mkRat (4153) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [142, 47, 107, 12, 15, 128, 135], ⟨areaIndex (4, 6, 7), true, ((mkRat (325319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [142, 47, 107, 12, 17, 46, 136], ⟨areaIndex (4, 6, 9), true, ((mkRat (126907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [142, 47, 107, 12, 21, 51, 144], ⟨areaIndex (6, 7, 8), true, ((mkRat (64533) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [71, 147, 120, 12, 1, 95, 31], ⟨areaIndex (1, 4, 6), true, ((mkRat (53899) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 6, false⟩, [72, 54, 22, 17, 8, 105, 41], ⟨areaIndex (2, 6, 9), true, ((mkRat (105291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 6, false⟩, [137, 136, 19, 14, 8, 105, 152], ⟨areaIndex (2, 5, 6), true, ((mkRat (28011) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [75, 139, 33, 100, 31, 129, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (121703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 7, false⟩, [77, 47, 153, 36, 37, 131], ⟨areaIndex (3, 6, 7), true, ((mkRat (13559) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 1, true⟩, [78, 155, 41, 36, 85, 0, 3], ⟨areaIndex (0, 1, 6), true, ((mkRat (479279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 4, true⟩, [78, 155, 41, 36, 6, 10, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (275353) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 5, true⟩, [78, 155, 41, 36, 141, 116, 111], ⟨areaIndex (0, 5, 6), true, ((mkRat (43609) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 8, true⟩, [78, 155, 41, 36, 115, 13, 21], ⟨areaIndex (0, 6, 8), true, ((mkRat (38997) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 3, 8, true⟩, [78, 155, 41, 36, 79, 51], ⟨areaIndex (3, 6, 8), false, ((mkRat (165873) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 4, 5, false⟩, [78, 155, 41, 36, 102, 130, 135], ⟨areaIndex (4, 5, 6), true, ((mkRat (89137) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 8, 9, false⟩, [78, 155, 41, 36, 43, 140, 60], ⟨areaIndex (6, 8, 9), true, ((mkRat (4147) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 2, 5, true⟩, [79, 147, 106, 36, 124, 127], ⟨areaIndex (2, 5, 6), true, ((mkRat (919) 8000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 4, 8, false⟩, [79, 147, 106, 36, 80, 82], ⟨areaIndex (4, 6, 8), false, ((mkRat (631133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 6, 7, false⟩, [80, 154, 43, 101, 41, 148, 150], ⟨areaIndex (6, 7, 9), true, ((mkRat (128041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [82, 154, 140, 46, 124, 102, 127], ⟨areaIndex (2, 5, 9), true, ((mkRat (182263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [82, 154, 140, 46, 47, 161, 56], ⟨areaIndex (5, 6, 9), true, ((mkRat (27483) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [83, 58, 140, 133, 95, 29, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (19577) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [145, 12, 156], ⟨areaIndex (0, 1, 3), true, ((mkRat (707917) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [68, 12, 157], ⟨areaIndex (3, 4, 6), false, ((mkRat (10729) 31250))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [68, 146, 12], ⟨areaIndex (0, 4, 6), false, ((mkRat (723203) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [47, 12, 158], ⟨areaIndex (0, 3, 5), true, ((mkRat (90109) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [155, 12, 114], ⟨areaIndex (0, 3, 7), true, ((mkRat (400409) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [134, 14, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (343989) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [136, 14, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (158637) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [36, 104, 145], ⟨areaIndex (1, 2, 3), true, ((mkRat (428153) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [139, 100, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (369587) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [36, 105, 146], ⟨areaIndex (2, 3, 4), true, ((mkRat (482141) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [36, 163, 47], ⟨areaIndex (2, 3, 5), true, ((mkRat (2407) 8000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 6), [36, 41, 155], ⟨areaIndex (2, 3, 7), true, ((mkRat (36809) 125000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [36, 152, 50], ⟨areaIndex (2, 3, 9), true, ((mkRat (291291) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [43, 166, 58], ⟨areaIndex (2, 5, 8), true, ((mkRat (368263) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [46, 139, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (69149) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [46, 140, 154], ⟨areaIndex (3, 4, 8), true, ((mkRat (90547) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [140, 133, 58], ⟨areaIndex (3, 5, 8), true, ((mkRat (415007) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [54, 149, 165], ⟨areaIndex (4, 6, 7), true, ((mkRat (86987) 250000))⟩⟩,
    ⟨.relation (.fan (5, 6, 8) 9), [58, 167, 162], ⟨areaIndex (5, 6, 8), true, ((mkRat (33409) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [172, 1, 14, 169, 68], ⟨areaIndex (0, 1, 5), true, ((mkRat (50331) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [47, 169, 99, 12, 142], ⟨areaIndex (1, 3, 6), true, ((mkRat (68871) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [185, 12, 47, 13, 142], ⟨areaIndex (3, 6, 8), true, ((mkRat (41917) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 6, 7⟩), [180, 146, 36, 183, 76], ⟨areaIndex (3, 6, 7), true, ((mkRat (57351) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [184, 1, 31, 10, 73], ⟨areaIndex (1, 3, 4), true, ((mkRat (17557) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 5⟩), [178, 29, 102, 192, 143], ⟨areaIndex (1, 2, 4), true, ((mkRat (116297) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 3, 5, 8⟩), [36, 187, 106, 47, 160], ⟨areaIndex (2, 5, 6), true, ((mkRat (129423) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [193, 172, 29, 5, 25, 10, 62], ⟨areaIndex (2, 4, 5), true, ((mkRat (65693) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [176, 14, 179, 1, 25, 10, 66], ⟨areaIndex (1, 3, 5), true, ((mkRat (11033) 50000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [192, 22, 46, 3, 168, 173, 72], ⟨areaIndex (1, 3, 9), true, ((mkRat (30797) 250000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 9), [178, 23, 46, 115, 181, 174, 71], ⟨areaIndex (2, 4, 9), true, ((mkRat (49399) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [183, 188, 15, 196, 173, 29, 68], ⟨areaIndex (1, 5, 7), true, ((mkRat (228137) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 7), [169, 41, 177, 8, 3, 36, 70], ⟨areaIndex (1, 2, 6), true, ((mkRat (212023) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [10, 41, 183, 8, 15, 36, 70], ⟨areaIndex (2, 4, 6), true, ((mkRat (113149) 500000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [172, 106, 47, 115, 12, 182, 79], ⟨areaIndex (0, 5, 6), true, ((mkRat (8219) 40000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [115, 46, 43, 10, 23, 178, 82], ⟨areaIndex (0, 2, 9), true, ((mkRat (240847) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [159, 46, 162, 10, 23, 146, 82], ⟨areaIndex (0, 6, 9), true, ((mkRat (26089) 125000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 4 5), [6, 47, 195, 12, 14, 36, 170], ⟨areaIndex (0, 2, 5), true, ((mkRat (171237) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 186, 10, 41, 6, 191, 76], ⟨areaIndex (0, 6, 7), true, ((mkRat (110083) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [10, 162, 146, 23, 12, 154, 171], ⟨areaIndex (3, 8, 9), true, ((mkRat (159617) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [25, 205, 188], ⟨areaIndex (0, 1, 2), true, ((mkRat (364899) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [189, 12, 156], ⟨areaIndex (0, 1, 3), true, ((mkRat (710021) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [43, 203, 23], ⟨areaIndex (0, 2, 8), true, ((mkRat (426847) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [47, 12, 202], ⟨areaIndex (0, 3, 5), true, ((mkRat (15659) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [191, 12, 206], ⟨areaIndex (0, 3, 7), true, ((mkRat (106967) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [50, 12, 204], ⟨areaIndex (0, 3, 9), true, ((mkRat (49339) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [36, 201, 146], ⟨areaIndex (2, 3, 4), true, ((mkRat (490129) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [36, 194, 47], ⟨areaIndex (2, 3, 5), true, ((mkRat (315423) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 7)), [36, 41, 191], ⟨areaIndex (2, 3, 7), true, ((mkRat (150351) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 8)), [36, 106, 190], ⟨areaIndex (2, 3, 8), true, ((mkRat (97063) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [46, 207, 154], ⟨areaIndex (3, 4, 8), true, ((mkRat (4679) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [61, 25, 205, 188, 10, 192, 214], ⟨areaIndex (3, 4, 5), true, ((mkRat (294509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [61, 25, 205, 188, 213, 197, 181], ⟨areaIndex (3, 5, 9), true, ((mkRat (93667) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [61, 25, 205, 188, 157, 151, 201], ⟨areaIndex (4, 5, 6), true, ((mkRat (188593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [62, 196, 211, 188, 15, 30, 183], ⟨areaIndex (4, 5, 7), true, ((mkRat (126549) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [62, 196, 211, 188, 174, 31, 218], ⟨areaIndex (4, 5, 8), true, ((mkRat (177781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [62, 196, 211, 188, 175, 168, 46], ⟨areaIndex (4, 5, 9), true, ((mkRat (18133) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [66, 195, 14, 205, 13, 217, 218], ⟨areaIndex (3, 5, 8), true, ((mkRat (439337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [67, 43, 23, 203, 212, 216, 51], ⟨areaIndex (3, 7, 9), true, ((mkRat (168771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [68, 219, 14, 211, 68], ⟨areaIndex (0, 3, 5), false, ((mkRat (23981) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [68, 219, 14, 211, 68], ⟨areaIndex (3, 4, 5), false, ((mkRat (502559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [68, 219, 14, 211, 21, 51, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (74249) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [227, 47, 202, 12, 62, 63], ⟨areaIndex (0, 1, 6), false, ((mkRat (91163) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 8, false⟩, [227, 47, 202, 12, 71, 18], ⟨areaIndex (0, 6, 8), false, ((mkRat (78071) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [227, 47, 202, 12, 209, 196], ⟨areaIndex (1, 3, 6), true, ((mkRat (144369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 2, 4, false⟩, [227, 47, 202, 12, 6, 76, 195], ⟨areaIndex (2, 4, 6), false, ((mkRat (103057) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [227, 47, 202, 12, 10, 219], ⟨areaIndex (3, 4, 6), true, ((mkRat (177699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [227, 47, 202, 12, 13, 225], ⟨areaIndex (3, 6, 8), true, ((mkRat (87903) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [227, 47, 202, 12, 15, 183, 222], ⟨areaIndex (4, 6, 7), true, ((mkRat (88311) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [227, 47, 202, 12, 175, 46, 224], ⟨areaIndex (4, 6, 9), true, ((mkRat (67933) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [227, 47, 202, 12, 21, 51, 229], ⟨areaIndex (6, 7, 8), true, ((mkRat (130461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 6, false⟩, [72, 54, 22, 175, 8, 201, 41], ⟨areaIndex (2, 6, 9), true, ((mkRat (53037) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 3, 5, false⟩, [231, 162, 23, 204, 211, 47, 83], ⟨areaIndex (3, 5, 9), false, ((mkRat (41443) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [75, 226, 33, 197, 31, 218, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (128279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 3, 7, false⟩, [76, 234, 201, 36, 216, 183], ⟨areaIndex (3, 6, 7), true, ((mkRat (23811) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 1, true⟩, [78, 242, 41, 36, 208, 209, 3], ⟨areaIndex (0, 1, 6), true, ((mkRat (99401) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 1, 5, false⟩, [78, 242, 41, 36, 25, 196, 199], ⟨areaIndex (1, 5, 6), true, ((mkRat (36123) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 8, 9, false⟩, [78, 242, 41, 36, 43, 207, 60], ⟨areaIndex (6, 8, 9), true, ((mkRat (26513) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 2, 5, true⟩, [79, 235, 106, 36, 215, 182], ⟨areaIndex (2, 5, 6), true, ((mkRat (129439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 6, 7, false⟩, [80, 241, 43, 198, 41, 236, 238], ⟨areaIndex (6, 7, 9), true, ((mkRat (33359) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 5, false⟩, [81, 54, 226, 46, 196, 29, 199], ⟨areaIndex (1, 5, 9), true, ((mkRat (25867) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [82, 241, 207, 46, 215, 195, 182], ⟨areaIndex (2, 5, 9), true, ((mkRat (49809) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [82, 241, 207, 46, 47, 221, 187], ⟨areaIndex (5, 6, 9), true, ((mkRat (74509) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [83, 58, 207, 220, 192, 29, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (99129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 4, false⟩, [164, 245, 241, 237, 171, 73], ⟨areaIndex (0, 4, 9), false, ((mkRat (652041) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [232, 12, 243], ⟨areaIndex (0, 1, 3), true, ((mkRat (367187) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [68, 234, 12], ⟨areaIndex (0, 4, 6), false, ((mkRat (143267) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [242, 12, 206], ⟨areaIndex (0, 3, 7), true, ((mkRat (432221) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [223, 14, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (363781) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [224, 14, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (41383) 125000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 9), [23, 204, 245], ⟨areaIndex (0, 6, 8), true, ((mkRat (101941) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [36, 200, 232], ⟨areaIndex (1, 2, 3), true, ((mkRat (28087) 62500))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [226, 197, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (384959) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [36, 201, 234], ⟨areaIndex (2, 3, 4), true, ((mkRat (496997) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [36, 246, 47], ⟨areaIndex (2, 3, 5), true, ((mkRat (315439) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [36, 239, 50], ⟨areaIndex (2, 3, 9), true, ((mkRat (146037) 500000))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [43, 249, 58], ⟨areaIndex (2, 5, 8), true, ((mkRat (96309) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [46, 226, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (354771) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [54, 237, 247], ⟨areaIndex (4, 6, 7), true, ((mkRat (181151) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [241, 237, 245], ⟨areaIndex (4, 6, 8), true, ((mkRat (370197) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 6, 8) 9), [58, 250, 245], ⟨areaIndex (5, 6, 8), true, ((mkRat (34807) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [47, 253, 196, 12, 227], ⟨areaIndex (1, 3, 6), true, ((mkRat (148147) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [46, 1, 251, 10, 252], ⟨areaIndex (1, 3, 4), true, ((mkRat (28529) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 5⟩), [261, 29, 195, 270, 228], ⟨areaIndex (1, 2, 4), true, ((mkRat (64631) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [196, 14, 29, 211, 228], ⟨areaIndex (0, 1, 5), true, ((mkRat (113277) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 3, 4, 7⟩), [36, 266, 41, 234, 233], ⟨areaIndex (3, 6, 7), true, ((mkRat (60913) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 3, 5, 8⟩), [36, 268, 106, 47, 160], ⟨areaIndex (2, 5, 6), true, ((mkRat (66671) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [271, 211, 29, 5, 25, 10, 62], ⟨areaIndex (2, 4, 5), true, ((mkRat (140183) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [259, 14, 262, 1, 25, 10, 66], ⟨areaIndex (1, 3, 5), true, ((mkRat (11283) 50000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [270, 22, 46, 3, 251, 255, 72], ⟨areaIndex (1, 3, 9), true, ((mkRat (63627) 500000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 9), [261, 23, 46, 210, 263, 256, 71], ⟨areaIndex (2, 4, 9), true, ((mkRat (207433) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [265, 272, 15, 276, 255, 29, 68], ⟨areaIndex (1, 5, 7), true, ((mkRat (48021) 200000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 7), [253, 41, 260, 8, 3, 36, 70], ⟨areaIndex (1, 2, 6), true, ((mkRat (217029) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [10, 41, 265, 8, 15, 36, 70], ⟨areaIndex (2, 4, 6), true, ((mkRat (113689) 500000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [211, 106, 47, 210, 12, 264, 79], ⟨areaIndex (0, 5, 6), true, ((mkRat (109011) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [210, 46, 43, 10, 23, 261, 82], ⟨areaIndex (0, 2, 9), true, ((mkRat (122701) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [258, 46, 245, 10, 23, 234, 82], ⟨areaIndex (0, 6, 9), true, ((mkRat (215129) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 4 5), [6, 47, 275, 12, 14, 36, 170], ⟨areaIndex (0, 2, 5), true, ((mkRat (8681) 50000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 266, 10, 41, 6, 273, 76], ⟨areaIndex (0, 6, 7), true, ((mkRat (226063) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [10, 245, 234, 23, 12, 241, 254], ⟨areaIndex (3, 8, 9), true, ((mkRat (165717) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [25, 285, 272], ⟨areaIndex (0, 1, 2), true, ((mkRat (379897) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [269, 12, 243], ⟨areaIndex (0, 1, 3), true, ((mkRat (92269) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [248, 272, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (83903) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [43, 283, 23], ⟨areaIndex (0, 2, 8), true, ((mkRat (215701) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [47, 12, 282], ⟨areaIndex (0, 3, 5), true, ((mkRat (202011) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [273, 12, 286], ⟨areaIndex (0, 3, 7), true, ((mkRat (440889) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [50, 12, 284], ⟨areaIndex (0, 3, 9), true, ((mkRat (401129) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [226, 277, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (15561) 40000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [36, 281, 234], ⟨areaIndex (2, 3, 4), true, ((mkRat (498077) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [36, 274, 47], ⟨areaIndex (2, 3, 5), true, ((mkRat (159671) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 7)), [36, 41, 273], ⟨areaIndex (2, 3, 7), true, ((mkRat (153913) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [46, 287, 241], ⟨areaIndex (3, 4, 8), true, ((mkRat (96749) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 1, 4, 9, 3) false)) ⟨areaIndex (1, 3, 5), areaIndex (3, 5, 9), areaIndex (1, 5, 9), (mkRat (1023) 1000)⟩, [276, 240], ⟨areaIndex (1, 5, 9), true, ((mkRat (67121) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 7, 8, 9, 2) true)) ⟨areaIndex (2, 3, 7), areaIndex (2, 3, 9), areaIndex (3, 7, 9), (mkRat (1023) 1000)⟩, [298, 138], ⟨areaIndex (3, 7, 9), true, ((mkRat (171763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [61, 25, 285, 272, 10, 270, 296], ⟨areaIndex (3, 4, 5), true, ((mkRat (30409) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 7, false⟩, [61, 25, 285, 272, 293, 295, 298], ⟨areaIndex (3, 5, 7), true, ((mkRat (348091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [61, 25, 285, 272, 294, 277, 263], ⟨areaIndex (3, 5, 9), true, ((mkRat (194393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [62, 276, 292, 272, 15, 30, 265], ⟨areaIndex (4, 5, 7), true, ((mkRat (260407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [230, 244, 282, 272, 256, 31, 267], ⟨areaIndex (4, 5, 8), true, ((mkRat (94851) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [230, 244, 282, 272, 257, 251, 237], ⟨areaIndex (4, 5, 9), true, ((mkRat (75393) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [68, 302, 14, 292, 5, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (7027) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [68, 302, 14, 292, 68], ⟨areaIndex (0, 3, 5), false, ((mkRat (73743) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [68, 302, 14, 292, 68], ⟨areaIndex (3, 4, 5), false, ((mkRat (122503) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [68, 302, 14, 292, 21, 51, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (150303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [309, 47, 282, 12, 62, 63], ⟨areaIndex (0, 1, 6), false, ((mkRat (145023) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 8, false⟩, [309, 47, 282, 12, 71, 18], ⟨areaIndex (0, 6, 8), false, ((mkRat (309833) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [309, 47, 282, 12, 289, 276], ⟨areaIndex (1, 3, 6), true, ((mkRat (151937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [309, 47, 282, 12, 290, 277, 300], ⟨areaIndex (1, 6, 9), true, ((mkRat (161201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 2, 4, false⟩, [309, 47, 282, 12, 6, 76, 275], ⟨areaIndex (2, 4, 6), false, ((mkRat (405861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [309, 47, 282, 12, 10, 302], ⟨areaIndex (3, 4, 6), true, ((mkRat (36419) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [309, 47, 282, 12, 293, 303], ⟨areaIndex (3, 6, 7), true, ((mkRat (15547) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 9, false⟩, [309, 47, 282, 12, 294, 304], ⟨areaIndex (3, 6, 9), true, ((mkRat (93879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [309, 47, 282, 12, 15, 265, 305], ⟨areaIndex (4, 6, 7), true, ((mkRat (363633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [309, 47, 282, 12, 257, 46, 307], ⟨areaIndex (4, 6, 9), true, ((mkRat (69819) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [309, 47, 282, 12, 21, 51, 311], ⟨areaIndex (6, 7, 8), true, ((mkRat (65677) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 6, false⟩, [72, 54, 22, 257, 8, 281, 41], ⟨areaIndex (2, 6, 9), true, ((mkRat (5309) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 3, 5, false⟩, [313, 245, 23, 284, 292, 47, 83], ⟨areaIndex (3, 5, 9), false, ((mkRat (202801) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [75, 301, 33, 277, 31, 299, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (129869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 1, true⟩, [78, 318, 41, 36, 288, 289, 3], ⟨areaIndex (0, 1, 6), true, ((mkRat (255819) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 1, 5, false⟩, [78, 318, 41, 36, 25, 276, 279], ⟨areaIndex (1, 5, 6), true, ((mkRat (18477) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 4, 5, false⟩, [78, 318, 41, 36, 275, 302, 305], ⟨areaIndex (4, 5, 6), true, ((mkRat (39171) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 8, 9, false⟩, [78, 318, 41, 36, 43, 287, 60], ⟨areaIndex (6, 8, 9), true, ((mkRat (6703) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 6, 7, false⟩, [80, 325, 43, 278, 41, 320, 322], ⟨areaIndex (6, 7, 9), true, ((mkRat (6769) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [82, 325, 287, 46, 297, 275, 264], ⟨areaIndex (2, 5, 9), true, ((mkRat (13041) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [82, 325, 287, 46, 47, 328, 268], ⟨areaIndex (5, 6, 9), true, ((mkRat (153607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [83, 58, 287, 304, 270, 29, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (24853) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 4, false⟩, [164, 329, 325, 321, 254, 73], ⟨areaIndex (0, 4, 9), false, ((mkRat (81113) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [314, 12, 326], ⟨areaIndex (0, 1, 3), true, ((mkRat (30263) 40000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [275, 308, 14], ⟨areaIndex (0, 2, 4), true, ((mkRat (204429) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [68, 317, 12], ⟨areaIndex (0, 4, 6), false, ((mkRat (711939) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [318, 12, 286], ⟨areaIndex (0, 3, 7), true, ((mkRat (443439) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [319, 12, 284], ⟨areaIndex (0, 3, 9), true, ((mkRat (50251) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [306, 14, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (187851) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [307, 14, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (168393) 500000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 9), [23, 284, 329], ⟨areaIndex (0, 6, 8), true, ((mkRat (415377) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [36, 280, 314], ⟨areaIndex (1, 2, 3), true, ((mkRat (230983) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [301, 277, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (392017) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [36, 281, 317], ⟨areaIndex (2, 3, 4), true, ((mkRat (502473) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [36, 323, 319], ⟨areaIndex (2, 3, 9), true, ((mkRat (293059) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [43, 331, 58], ⟨areaIndex (2, 5, 8), true, ((mkRat (12333) 31250))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [46, 301, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (357763) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [46, 287, 325], ⟨areaIndex (3, 4, 8), true, ((mkRat (194293) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [287, 304, 58], ⟨areaIndex (3, 5, 8), true, ((mkRat (45311) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [54, 321, 330], ⟨areaIndex (4, 6, 7), true, ((mkRat (184009) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [325, 321, 329], ⟨areaIndex (4, 6, 8), true, ((mkRat (75351) 200000))⟩⟩,
    ⟨.relation (.fan (5, 6, 8) 9), [58, 332, 329], ⟨areaIndex (5, 6, 8), true, ((mkRat (70771) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [46, 335, 270, 339, 68], ⟨areaIndex (1, 3, 9), true, ((mkRat (129383) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [47, 335, 276, 12, 309], ⟨areaIndex (1, 3, 6), true, ((mkRat (154841) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [350, 12, 47, 13, 309], ⟨areaIndex (3, 6, 8), true, ((mkRat (5651) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [304, 12, 47, 339, 309], ⟨areaIndex (3, 6, 9), true, ((mkRat (94017) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [46, 1, 333, 10, 334], ⟨areaIndex (1, 3, 4), true, ((mkRat (71853) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 5⟩), [345, 29, 275, 358, 310], ⟨areaIndex (1, 2, 4), true, ((mkRat (34119) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [276, 14, 29, 292, 310], ⟨areaIndex (0, 1, 5), true, ((mkRat (29877) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [297, 14, 275, 292, 310], ⟨areaIndex (0, 2, 5), true, ((mkRat (176191) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 3, 4, 7⟩), [36, 351, 41, 317, 316], ⟨areaIndex (3, 6, 7), true, ((mkRat (63027) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 3, 5, 8⟩), [36, 353, 106, 47, 160], ⟨areaIndex (2, 5, 6), true, ((mkRat (33741) 250000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [359, 292, 29, 5, 25, 10, 62], ⟨areaIndex (2, 4, 5), true, ((mkRat (72389) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [343, 14, 297, 1, 25, 10, 66], ⟨areaIndex (1, 3, 5), true, ((mkRat (227961) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 9), [345, 23, 46, 291, 346, 340, 71], ⟨areaIndex (2, 4, 9), true, ((mkRat (106299) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [348, 360, 15, 365, 338, 29, 68], ⟨areaIndex (1, 5, 7), true, ((mkRat (122691) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [349, 360, 340, 365, 13, 29, 68], ⟨areaIndex (1, 5, 8), true, ((mkRat (199209) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 7), [335, 41, 344, 8, 3, 36, 70], ⟨areaIndex (1, 2, 6), true, ((mkRat (220531) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [10, 41, 348, 8, 15, 36, 70], ⟨areaIndex (2, 4, 6), true, ((mkRat (28467) 125000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [292, 106, 47, 291, 12, 347, 79], ⟨areaIndex (0, 5, 6), true, ((mkRat (111531) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [291, 46, 43, 10, 23, 345, 82], ⟨areaIndex (0, 2, 9), true, ((mkRat (246789) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [342, 46, 329, 10, 23, 317, 82], ⟨areaIndex (0, 6, 9), true, ((mkRat (218303) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 351, 10, 41, 336, 362, 76], ⟨areaIndex (0, 6, 7), true, ((mkRat (14337) 62500))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [335, 325, 358, 23, 1, 287, 68], ⟨areaIndex (1, 8, 9), true, ((mkRat (1287) 10000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [10, 329, 317, 23, 12, 325, 337], ⟨areaIndex (3, 8, 9), true, ((mkRat (21119) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [25, 361, 360], ⟨areaIndex (0, 1, 2), true, ((mkRat (388699) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [355, 12, 326], ⟨areaIndex (0, 1, 3), true, ((mkRat (759479) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [368, 360, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (411717) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [300, 360, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (1387) 4000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [364, 361, 14], ⟨areaIndex (0, 2, 4), true, ((mkRat (413969) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [43, 372, 23], ⟨areaIndex (0, 2, 8), true, ((mkRat (432789) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [47, 12, 371], ⟨areaIndex (0, 3, 5), true, ((mkRat (204531) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [362, 12, 374], ⟨areaIndex (0, 3, 7), true, ((mkRat (224223) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [357, 12, 373], ⟨areaIndex (0, 3, 9), true, ((mkRat (10133) 25000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [23, 373, 329], ⟨areaIndex (0, 6, 8), true, ((mkRat (418551) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [375, 315, 329], ⟨areaIndex (1, 6, 8), true, ((mkRat (397149) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [36, 370, 317], ⟨areaIndex (2, 3, 4), true, ((mkRat (502831) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [36, 363, 47], ⟨areaIndex (2, 3, 5), true, ((mkRat (80241) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 7)), [36, 41, 362], ⟨areaIndex (2, 3, 7), true, ((mkRat (156027) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 8)), [36, 106, 356], ⟨areaIndex (2, 3, 8), true, ((mkRat (50177) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 9)), [36, 323, 357], ⟨areaIndex (2, 3, 9), true, ((mkRat (293197) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [46, 376, 325], ⟨areaIndex (3, 4, 8), true, ((mkRat (391821) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 1, 4, 9, 3) false)) ⟨areaIndex (1, 3, 5), areaIndex (3, 5, 9), areaIndex (1, 5, 9), (mkRat (1023) 1000)⟩, [365, 324], ⟨areaIndex (1, 5, 9), true, ((mkRat (68789) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 7, 8, 9, 2) true)) ⟨areaIndex (2, 3, 7), areaIndex (2, 3, 9), areaIndex (3, 7, 9), (mkRat (1023) 1000)⟩, [390, 138], ⟨areaIndex (3, 7, 9), true, ((mkRat (87061) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [61, 25, 361, 360, 10, 358, 388], ⟨areaIndex (3, 4, 5), true, ((mkRat (309041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [61, 25, 361, 360, 385, 354, 392], ⟨areaIndex (3, 5, 9), true, ((mkRat (198193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [62, 365, 383, 360, 15, 30, 348], ⟨areaIndex (4, 5, 7), true, ((mkRat (131911) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [312, 327, 371, 360, 340, 31, 352], ⟨areaIndex (4, 5, 8), true, ((mkRat (39479) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [312, 327, 371, 360, 341, 333, 321], ⟨areaIndex (4, 5, 9), true, ((mkRat (15443) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [66, 364, 14, 361, 384, 390, 348], ⟨areaIndex (3, 5, 7), true, ((mkRat (353799) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [66, 364, 14, 361, 13, 391, 393], ⟨areaIndex (3, 5, 8), true, ((mkRat (57357) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [68, 396, 14, 383, 5, 381], ⟨areaIndex (0, 2, 5), true, ((mkRat (90163) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [68, 396, 14, 383, 68], ⟨areaIndex (0, 3, 5), false, ((mkRat (584993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [68, 396, 14, 383, 68], ⟨areaIndex (3, 4, 5), false, ((mkRat (121243) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [68, 396, 14, 383, 21, 51, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (37809) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [404, 47, 371, 12, 62, 63], ⟨areaIndex (0, 1, 6), false, ((mkRat (45181) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 8, false⟩, [404, 47, 371, 12, 71, 18], ⟨areaIndex (0, 6, 8), false, ((mkRat (61707) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [404, 47, 371, 12, 378, 365], ⟨areaIndex (1, 3, 6), true, ((mkRat (156979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [404, 47, 371, 12, 380, 354, 394], ⟨areaIndex (1, 6, 9), true, ((mkRat (82621) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 2, 4, false⟩, [404, 47, 371, 12, 381, 76, 364], ⟨areaIndex (2, 4, 6), false, ((mkRat (50187) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [404, 47, 371, 12, 10, 396], ⟨areaIndex (3, 4, 6), true, ((mkRat (184423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [404, 47, 371, 12, 384, 401], ⟨areaIndex (3, 6, 7), true, ((mkRat (127537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [404, 47, 371, 12, 13, 402], ⟨areaIndex (3, 6, 8), true, ((mkRat (45819) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 9, false⟩, [404, 47, 371, 12, 385, 397], ⟨areaIndex (3, 6, 9), true, ((mkRat (11993) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [404, 47, 371, 12, 15, 348, 398], ⟨areaIndex (4, 6, 7), true, ((mkRat (36803) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [404, 47, 371, 12, 341, 46, 400], ⟨areaIndex (4, 6, 9), true, ((mkRat (70761) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [404, 47, 371, 12, 21, 51, 406], ⟨areaIndex (6, 7, 8), true, ((mkRat (131827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 6, false⟩, [72, 54, 22, 341, 8, 370, 41], ⟨areaIndex (2, 6, 9), true, ((mkRat (21243) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 1, 8, true⟩, [408, 329, 23, 373, 379, 387], ⟨areaIndex (1, 8, 9), true, ((mkRat (32853) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 3, 5, false⟩, [408, 329, 23, 373, 383, 47, 83], ⟨areaIndex (3, 5, 9), false, ((mkRat (16049) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [75, 395, 33, 354, 31, 393, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (65237) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 1, true⟩, [78, 413, 41, 36, 377, 378, 3], ⟨areaIndex (0, 1, 6), true, ((mkRat (521169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 1, 5, false⟩, [78, 413, 41, 36, 25, 365, 367], ⟨areaIndex (1, 5, 6), true, ((mkRat (149301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 4, 5, false⟩, [78, 413, 41, 36, 364, 396, 398], ⟨areaIndex (4, 5, 6), true, ((mkRat (6259) 31250))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 8, 9, false⟩, [78, 413, 41, 36, 43, 376, 60], ⟨areaIndex (6, 8, 9), true, ((mkRat (107881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 6, 7, false⟩, [80, 422, 43, 366, 41, 416, 418], ⟨areaIndex (6, 7, 9), true, ((mkRat (68143) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [82, 422, 376, 46, 389, 364, 347], ⟨areaIndex (2, 5, 9), true, ((mkRat (213503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [82, 422, 376, 46, 47, 425, 353], ⟨areaIndex (5, 6, 9), true, ((mkRat (31203) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [83, 58, 376, 397, 358, 29, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (99549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 4, false⟩, [164, 426, 422, 417, 337, 73], ⟨areaIndex (0, 4, 9), false, ((mkRat (323553) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [409, 12, 423], ⟨areaIndex (0, 1, 3), true, ((mkRat (192787) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [364, 403, 14], ⟨areaIndex (0, 2, 4), true, ((mkRat (52263) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [68, 412, 12], ⟨areaIndex (0, 4, 6), false, ((mkRat (709611) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [413, 12, 374], ⟨areaIndex (0, 3, 7), true, ((mkRat (449929) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [414, 12, 386], ⟨areaIndex (0, 3, 8), true, ((mkRat (694827) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [415, 12, 373], ⟨areaIndex (0, 3, 9), true, ((mkRat (407247) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [399, 14, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (76679) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [400, 14, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (34043) 100000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 9), [23, 373, 426], ⟨areaIndex (0, 6, 8), true, ((mkRat (26199) 62500))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [36, 369, 409], ⟨areaIndex (1, 2, 3), true, ((mkRat (47051) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [395, 354, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (79301) 200000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [33, 410, 427], ⟨areaIndex (1, 6, 7), true, ((mkRat (12329) 31250))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [420, 410, 426], ⟨areaIndex (1, 6, 8), true, ((mkRat (80907) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [36, 370, 412], ⟨areaIndex (2, 3, 4), true, ((mkRat (505159) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [43, 428, 58], ⟨areaIndex (2, 5, 8), true, ((mkRat (399503) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [46, 395, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (180061) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [46, 376, 422], ⟨areaIndex (3, 4, 8), true, ((mkRat (196213) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [376, 397, 58], ⟨areaIndex (3, 5, 8), true, ((mkRat (92029) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [54, 417, 427], ⟨areaIndex (4, 6, 7), true, ((mkRat (46351) 125000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [422, 417, 426], ⟨areaIndex (4, 6, 8), true, ((mkRat (379877) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 6, 8) 9), [58, 429, 426], ⟨areaIndex (5, 6, 8), true, ((mkRat (11153) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [46, 432, 358, 437, 68], ⟨areaIndex (1, 3, 9), true, ((mkRat (131951) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [47, 432, 365, 12, 404], ⟨areaIndex (1, 3, 6), true, ((mkRat (79417) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [449, 12, 47, 436, 404], ⟨areaIndex (3, 6, 8), true, ((mkRat (183613) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [397, 12, 47, 437, 404], ⟨areaIndex (3, 6, 9), true, ((mkRat (77) 800))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [46, 1, 430, 10, 431], ⟨areaIndex (1, 3, 4), true, ((mkRat (28857) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 5⟩), [445, 29, 364, 457, 405], ⟨areaIndex (1, 2, 4), true, ((mkRat (17493) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [365, 14, 29, 383, 405], ⟨areaIndex (0, 1, 5), true, ((mkRat (122157) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [389, 14, 364, 383, 405], ⟨areaIndex (0, 2, 5), true, ((mkRat (36733) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 3, 4, 7⟩), [36, 450, 41, 412, 411], ⟨areaIndex (3, 6, 7), true, ((mkRat (12861) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 3, 5, 8⟩), [36, 452, 106, 47, 160], ⟨areaIndex (2, 5, 6), true, ((mkRat (16977) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 6, 9⟩), [444, 23, 379, 426, 408], ⟨areaIndex (1, 8, 9), true, ((mkRat (132947) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [458, 383, 29, 5, 25, 10, 62], ⟨areaIndex (2, 4, 5), true, ((mkRat (4591) 31250))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [441, 14, 389, 1, 25, 10, 66], ⟨areaIndex (1, 3, 5), true, ((mkRat (229381) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [447, 459, 15, 465, 435, 29, 68], ⟨areaIndex (1, 5, 7), true, ((mkRat (62061) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [448, 459, 438, 465, 436, 29, 68], ⟨areaIndex (1, 5, 8), true, ((mkRat (203133) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 7), [432, 41, 442, 8, 3, 36, 70], ⟨areaIndex (1, 2, 6), true, ((mkRat (222813) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [10, 41, 447, 8, 15, 36, 70], ⟨areaIndex (2, 4, 6), true, ((mkRat (228019) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 7 8), [51, 8, 21, 36, 436, 41, 70], ⟨areaIndex (2, 6, 8), true, ((mkRat (127683) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [383, 470, 47, 382, 12, 446, 79], ⟨areaIndex (0, 5, 6), true, ((mkRat (225257) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [382, 46, 43, 10, 23, 445, 82], ⟨areaIndex (0, 2, 9), true, ((mkRat (30919) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [440, 46, 426, 10, 23, 412, 82], ⟨areaIndex (0, 6, 9), true, ((mkRat (13747) 62500))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 450, 10, 41, 433, 461, 76], ⟨areaIndex (0, 6, 7), true, ((mkRat (11643) 50000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [10, 426, 412, 23, 12, 422, 434], ⟨areaIndex (3, 8, 9), true, ((mkRat (3413) 20000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [25, 460, 459], ⟨areaIndex (0, 1, 2), true, ((mkRat (199411) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [454, 12, 423], ⟨areaIndex (0, 1, 3), true, ((mkRat (773003) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [467, 459, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (41829) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [394, 459, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (70547) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [464, 460, 14], ⟨areaIndex (0, 2, 4), true, ((mkRat (423577) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [43, 472, 23], ⟨areaIndex (0, 2, 8), true, ((mkRat (54169) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [47, 12, 471], ⟨areaIndex (0, 3, 5), true, ((mkRat (411257) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [461, 12, 474], ⟨areaIndex (0, 3, 7), true, ((mkRat (45447) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [455, 12, 440], ⟨areaIndex (0, 3, 8), true, ((mkRat (695797) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [456, 12, 473], ⟨areaIndex (0, 3, 9), true, ((mkRat (204601) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [23, 473, 426], ⟨areaIndex (0, 6, 8), true, ((mkRat (420833) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [36, 468, 454], ⟨areaIndex (1, 2, 3), true, ((mkRat (474647) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [463, 410, 426], ⟨areaIndex (1, 6, 8), true, ((mkRat (40607) 100000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [36, 469, 412], ⟨areaIndex (2, 3, 4), true, ((mkRat (252721) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [36, 462, 47], ⟨areaIndex (2, 3, 5), true, ((mkRat (40227) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 7)), [36, 41, 461], ⟨areaIndex (2, 3, 7), true, ((mkRat (31461) 100000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 8)), [36, 470, 455], ⟨areaIndex (2, 3, 8), true, ((mkRat (50537) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 9)), [36, 419, 456], ⟨areaIndex (2, 3, 9), true, ((mkRat (59093) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [46, 475, 422], ⟨areaIndex (3, 4, 8), true, ((mkRat (98531) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 1, 4, 9, 3) false)) ⟨areaIndex (1, 2, 3), areaIndex (2, 3, 9), areaIndex (1, 2, 9), (mkRat (1023) 1000)⟩, [487, 138], ⟨areaIndex (1, 2, 9), true, ((mkRat (264847) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 1, 4, 9, 3) false)) ⟨areaIndex (1, 3, 5), areaIndex (3, 5, 9), areaIndex (1, 5, 9), (mkRat (1023) 1000)⟩, [465, 421], ⟨areaIndex (1, 5, 9), true, ((mkRat (17427) 125000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 7, 8, 9, 2) true)) ⟨areaIndex (2, 3, 7), areaIndex (2, 3, 9), areaIndex (3, 7, 9), (mkRat (1023) 1000)⟩, [491, 138], ⟨areaIndex (3, 7, 9), true, ((mkRat (43887) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [61, 25, 460, 459, 10, 457, 489], ⟨areaIndex (3, 4, 5), true, ((mkRat (155681) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [61, 25, 460, 459, 485, 453, 493], ⟨areaIndex (3, 5, 9), true, ((mkRat (201551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [62, 465, 482, 459, 15, 30, 447], ⟨areaIndex (4, 5, 7), true, ((mkRat (265689) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [407, 424, 471, 459, 438, 31, 451], ⟨areaIndex (4, 5, 8), true, ((mkRat (201453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [407, 424, 471, 459, 439, 430, 417], ⟨areaIndex (4, 5, 9), true, ((mkRat (156391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [66, 464, 14, 460, 483, 491, 447], ⟨areaIndex (3, 5, 7), true, ((mkRat (5594) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [66, 464, 14, 460, 484, 492, 494], ⟨areaIndex (3, 5, 8), true, ((mkRat (28881) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [68, 498, 14, 482, 5, 480], ⟨areaIndex (0, 2, 5), true, ((mkRat (741) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [68, 498, 14, 482, 68], ⟨areaIndex (0, 3, 5), false, ((mkRat (36417) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [68, 498, 14, 482, 68], ⟨areaIndex (3, 4, 5), false, ((mkRat (482777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [68, 498, 14, 482, 21, 51, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (75837) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [506, 47, 471, 12, 62, 63], ⟨areaIndex (0, 1, 6), false, ((mkRat (721843) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 8, false⟩, [506, 47, 471, 12, 71, 18], ⟨areaIndex (0, 6, 8), false, ((mkRat (307919) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [506, 47, 471, 12, 477, 465], ⟨areaIndex (1, 3, 6), true, ((mkRat (15999) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [506, 47, 471, 12, 479, 453, 496], ⟨areaIndex (1, 6, 9), true, ((mkRat (168381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 2, 4, false⟩, [506, 47, 471, 12, 480, 76, 464], ⟨areaIndex (2, 4, 6), false, ((mkRat (199179) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [506, 47, 471, 12, 10, 498], ⟨areaIndex (3, 4, 6), true, ((mkRat (23191) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [506, 47, 471, 12, 483, 503], ⟨areaIndex (3, 6, 7), true, ((mkRat (1621) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [506, 47, 471, 12, 484, 504], ⟨areaIndex (3, 6, 8), true, ((mkRat (18481) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 9, false⟩, [506, 47, 471, 12, 485, 499], ⟨areaIndex (3, 6, 9), true, ((mkRat (97481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [506, 47, 471, 12, 439, 46, 502], ⟨areaIndex (4, 6, 9), true, ((mkRat (142609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [506, 47, 471, 12, 21, 51, 508], ⟨areaIndex (6, 7, 8), true, ((mkRat (33013) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 8, true⟩, [434, 425, 471, 14, 67, 80, 470], ⟨areaIndex (2, 5, 8), false, ((mkRat (125957) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 6, false⟩, [72, 54, 22, 439, 8, 469, 41], ⟨areaIndex (2, 6, 9), true, ((mkRat (106243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 1, 8, true⟩, [510, 426, 23, 473, 478, 488], ⟨areaIndex (1, 8, 9), true, ((mkRat (134597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 3, 5, false⟩, [510, 426, 23, 473, 482, 47, 83], ⟨areaIndex (3, 5, 9), false, ((mkRat (399043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 6, 7, false⟩, [74, 43, 522, 495, 443, 41, 519], ⟨areaIndex (6, 7, 9), true, ((mkRat (68511) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [75, 497, 33, 453, 31, 494, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (65381) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 1, true⟩, [78, 515, 41, 36, 476, 477, 3], ⟨areaIndex (0, 1, 6), true, ((mkRat (21199) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 4, true⟩, [78, 515, 41, 36, 480, 10, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (280159) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 1, 5, false⟩, [78, 515, 41, 36, 25, 465, 466], ⟨areaIndex (1, 5, 6), true, ((mkRat (7507) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 4, 5, false⟩, [78, 515, 41, 36, 464, 498, 500], ⟨areaIndex (4, 5, 6), true, ((mkRat (202407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 8, 9, false⟩, [78, 515, 41, 36, 43, 475, 60], ⟨areaIndex (6, 8, 9), true, ((mkRat (54107) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 2, 5, true⟩, [79, 516, 470, 36, 490, 446], ⟨areaIndex (2, 5, 6), true, ((mkRat (135961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 4, 8, false⟩, [79, 516, 470, 36, 80, 82], ⟨areaIndex (4, 6, 8), false, ((mkRat (315557) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 5), 9, 1, 4, true⟩, [520, 58, 43, 428, 458, 29, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (24983) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [82, 525, 475, 46, 490, 464, 446], ⟨areaIndex (2, 5, 9), true, ((mkRat (107919) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 4, false⟩, [532, 530, 525, 518, 434, 73], ⟨areaIndex (0, 4, 9), false, ((mkRat (646153) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [511, 12, 526], ⟨areaIndex (0, 1, 3), true, ((mkRat (156593) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [464, 505, 14], ⟨areaIndex (0, 2, 4), true, ((mkRat (212581) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [68, 514, 12], ⟨areaIndex (0, 4, 6), false, ((mkRat (354253) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [515, 12, 474], ⟨areaIndex (0, 3, 7), true, ((mkRat (22777) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [516, 12, 486], ⟨areaIndex (0, 3, 8), true, ((mkRat (698643) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [517, 12, 473], ⟨areaIndex (0, 3, 9), true, ((mkRat (410433) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [501, 14, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (387453) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [502, 14, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (342391) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 9), [23, 473, 530], ⟨areaIndex (0, 6, 8), true, ((mkRat (210583) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [36, 468, 511], ⟨areaIndex (1, 2, 3), true, ((mkRat (475803) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [497, 453, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (400499) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [33, 512, 524], ⟨areaIndex (1, 6, 7), true, ((mkRat (398403) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [522, 512, 530], ⟨areaIndex (1, 6, 8), true, ((mkRat (51399) 125000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [36, 469, 514], ⟨areaIndex (2, 3, 4), true, ((mkRat (506547) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [36, 531, 47], ⟨areaIndex (2, 3, 5), true, ((mkRat (321961) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [43, 534, 58], ⟨areaIndex (2, 5, 8), true, ((mkRat (200919) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [46, 497, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (90387) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [46, 475, 525], ⟨areaIndex (3, 4, 8), true, ((mkRat (98603) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [475, 499, 58], ⟨areaIndex (3, 5, 8), true, ((mkRat (465201) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [54, 518, 524], ⟨areaIndex (4, 6, 7), true, ((mkRat (372631) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [525, 518, 530], ⟨areaIndex (4, 6, 8), true, ((mkRat (76317) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 5, 6, 8⟩), [550, 470, 36, 551, 79], ⟨areaIndex (2, 5, 6), true, ((mkRat (13637) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [46, 536, 457, 541, 68], ⟨areaIndex (1, 3, 9), true, ((mkRat (133769) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [47, 536, 465, 12, 506], ⟨areaIndex (1, 3, 6), true, ((mkRat (8079) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [554, 12, 47, 540, 506], ⟨areaIndex (3, 6, 8), true, ((mkRat (1161) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [499, 12, 47, 541, 506], ⟨areaIndex (3, 6, 9), true, ((mkRat (48839) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [46, 1, 533, 10, 535], ⟨areaIndex (1, 3, 4), true, ((mkRat (145003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 5⟩), [549, 29, 464, 562, 507], ⟨areaIndex (1, 2, 4), true, ((mkRat (17713) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [465, 14, 29, 482, 507], ⟨areaIndex (0, 1, 5), true, ((mkRat (123409) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [550, 14, 464, 482, 507], ⟨areaIndex (0, 2, 5), true, ((mkRat (187169) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 3, 4, 7⟩), [36, 555, 41, 514, 513], ⟨areaIndex (3, 6, 7), true, ((mkRat (65153) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 6, 9⟩), [548, 23, 478, 530, 510], ⟨areaIndex (1, 8, 9), true, ((mkRat (33899) 250000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [563, 482, 29, 5, 25, 10, 62], ⟨areaIndex (2, 4, 5), true, ((mkRat (36989) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [545, 14, 550, 1, 25, 10, 66], ⟨areaIndex (1, 3, 5), true, ((mkRat (230259) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [552, 564, 15, 569, 539, 29, 68], ⟨areaIndex (1, 5, 7), true, ((mkRat (10001) 40000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [553, 564, 542, 569, 540, 29, 68], ⟨areaIndex (1, 5, 8), true, ((mkRat (205527) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 7), [536, 41, 546, 8, 3, 36, 70], ⟨areaIndex (1, 2, 6), true, ((mkRat (44941) 200000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [10, 41, 552, 8, 15, 36, 70], ⟨areaIndex (2, 4, 6), true, ((mkRat (228189) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 7 8), [51, 8, 21, 36, 540, 41, 70], ⟨areaIndex (2, 6, 8), true, ((mkRat (6407) 50000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [482, 574, 47, 481, 12, 551, 79], ⟨areaIndex (0, 5, 6), true, ((mkRat (226539) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [481, 46, 43, 10, 23, 549, 82], ⟨areaIndex (0, 2, 9), true, ((mkRat (247621) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [544, 46, 530, 10, 23, 514, 82], ⟨areaIndex (0, 6, 9), true, ((mkRat (138) 625))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 555, 10, 41, 537, 566, 76], ⟨areaIndex (0, 6, 7), true, ((mkRat (117681) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [10, 530, 514, 23, 12, 525, 538], ⟨areaIndex (3, 8, 9), true, ((mkRat (171499) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [25, 565, 564], ⟨areaIndex (0, 1, 2), true, ((mkRat (201789) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [559, 12, 526], ⟨areaIndex (0, 1, 3), true, ((mkRat (156911) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [571, 564, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (26371) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [496, 564, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (14233) 40000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [568, 565, 14], ⟨areaIndex (0, 2, 4), true, ((mkRat (137) 320))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [43, 576, 23], ⟨areaIndex (0, 2, 8), true, ((mkRat (433621) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [47, 12, 575], ⟨areaIndex (0, 3, 5), true, ((mkRat (412539) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [566, 12, 578], ⟨areaIndex (0, 3, 7), true, ((mkRat (114667) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [560, 12, 544], ⟨areaIndex (0, 3, 8), true, ((mkRat (349963) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [561, 12, 577], ⟨areaIndex (0, 3, 9), true, ((mkRat (205739) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [23, 577, 530], ⟨areaIndex (0, 6, 8), true, ((mkRat (211007) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [36, 572, 559], ⟨areaIndex (1, 2, 3), true, ((mkRat (95857) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [497, 558, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (402317) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [567, 512, 530], ⟨areaIndex (1, 6, 8), true, ((mkRat (412191) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [36, 573, 514], ⟨areaIndex (2, 3, 4), true, ((mkRat (506717) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [36, 557, 47], ⟨areaIndex (2, 3, 5), true, ((mkRat (32237) 100000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 7)), [36, 41, 566], ⟨areaIndex (2, 3, 7), true, ((mkRat (158153) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 9)), [36, 521, 561], ⟨areaIndex (2, 3, 9), true, ((mkRat (296921) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [46, 579, 525], ⟨areaIndex (3, 4, 8), true, ((mkRat (395261) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [579, 499, 58], ⟨areaIndex (3, 5, 8), true, ((mkRat (9321) 20000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 1, 4, 9, 3) false)) ⟨areaIndex (1, 2, 3), areaIndex (2, 3, 9), areaIndex (1, 2, 9), (mkRat (1023) 1000)⟩, [591, 138], ⟨areaIndex (1, 2, 9), true, ((mkRat (53487) 200000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 1, 4, 9, 3) false)) ⟨areaIndex (1, 3, 5), areaIndex (3, 5, 9), areaIndex (1, 5, 9), (mkRat (1023) 1000)⟩, [569, 523], ⟨areaIndex (1, 5, 9), true, ((mkRat (140441) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 7, 8, 9, 2) true)) ⟨areaIndex (2, 3, 7), areaIndex (2, 3, 9), areaIndex (3, 7, 9), (mkRat (1023) 1000)⟩, [596, 138], ⟨areaIndex (3, 7, 9), true, ((mkRat (35299) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [61, 25, 565, 564, 10, 562, 594], ⟨areaIndex (3, 4, 5), true, ((mkRat (312771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 7, false⟩, [61, 25, 565, 564, 587, 592, 596], ⟨areaIndex (3, 5, 7), true, ((mkRat (36093) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [61, 25, 565, 564, 589, 558, 597], ⟨areaIndex (3, 5, 9), true, ((mkRat (203677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [62, 569, 586, 564, 15, 30, 552], ⟨areaIndex (4, 5, 7), true, ((mkRat (13337) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [509, 528, 575, 564, 542, 31, 556], ⟨areaIndex (4, 5, 8), true, ((mkRat (101791) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [509, 528, 575, 564, 543, 533, 518], ⟨areaIndex (4, 5, 9), true, ((mkRat (78829) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [68, 603, 14, 586, 5, 584], ⟨areaIndex (0, 2, 5), true, ((mkRat (187701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [68, 603, 14, 586, 68], ⟨areaIndex (0, 3, 5), false, ((mkRat (581263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [68, 603, 14, 586, 68], ⟨areaIndex (3, 4, 5), false, ((mkRat (96299) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [68, 603, 14, 586, 21, 51, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (151939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, false⟩, [68, 514, 527, 12, 5, 584], ⟨areaIndex (0, 2, 6), true, ((mkRat (23283) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [610, 47, 575, 12, 62, 63], ⟨areaIndex (0, 1, 6), false, ((mkRat (1803) 2500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 8, false⟩, [610, 47, 575, 12, 71, 18], ⟨areaIndex (0, 6, 8), false, ((mkRat (123017) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [610, 47, 575, 12, 581, 569], ⟨areaIndex (1, 3, 6), true, ((mkRat (81183) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [610, 47, 575, 12, 583, 558, 601], ⟨areaIndex (1, 6, 9), true, ((mkRat (42591) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 2, 4, false⟩, [610, 47, 575, 12, 584, 76, 568], ⟨areaIndex (2, 4, 6), false, ((mkRat (198343) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [610, 47, 575, 12, 10, 603], ⟨areaIndex (3, 4, 6), true, ((mkRat (46551) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [610, 47, 575, 12, 587, 604], ⟨areaIndex (3, 6, 7), true, ((mkRat (32783) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [610, 47, 575, 12, 588, 599], ⟨areaIndex (3, 6, 8), true, ((mkRat (186551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 9, false⟩, [610, 47, 575, 12, 589, 605], ⟨areaIndex (3, 6, 9), true, ((mkRat (49211) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [610, 47, 575, 12, 543, 46, 608], ⟨areaIndex (4, 6, 9), true, ((mkRat (71623) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [610, 47, 575, 12, 21, 51, 612], ⟨areaIndex (6, 7, 8), true, ((mkRat (132189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 8, true⟩, [538, 529, 575, 14, 67, 80, 574], ⟨areaIndex (2, 5, 8), false, ((mkRat (314571) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 6, false⟩, [72, 54, 22, 543, 613, 573, 41], ⟨areaIndex (2, 6, 9), true, ((mkRat (106273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 1, 8, true⟩, [615, 530, 23, 577, 582, 593], ⟨areaIndex (1, 8, 9), true, ((mkRat (27311) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 3, 5, false⟩, [615, 530, 23, 577, 586, 47, 83], ⟨areaIndex (3, 5, 9), false, ((mkRat (99453) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 6, 7, false⟩, [74, 43, 627, 600, 547, 41, 624], ⟨areaIndex (6, 7, 9), true, ((mkRat (137593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [75, 602, 33, 558, 31, 598, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (26181) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 1, true⟩, [78, 620, 41, 36, 580, 581, 3], ⟨areaIndex (0, 1, 6), true, ((mkRat (535131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 4, true⟩, [78, 620, 41, 36, 584, 10, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (563083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 1, 5, false⟩, [78, 620, 41, 36, 25, 569, 570], ⟨areaIndex (1, 5, 6), true, ((mkRat (150661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 4, 5, false⟩, [78, 620, 41, 36, 568, 603, 606], ⟨areaIndex (4, 5, 6), true, ((mkRat (50881) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 8, 9, false⟩, [78, 620, 41, 36, 43, 579, 60], ⟨areaIndex (6, 8, 9), true, ((mkRat (108381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 2, 5, true⟩, [79, 621, 574, 36, 595, 551], ⟨areaIndex (2, 5, 6), true, ((mkRat (136717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 4, 8, false⟩, [79, 621, 574, 36, 80, 82], ⟨areaIndex (4, 6, 8), false, ((mkRat (631027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 5), 9, 1, 4, true⟩, [625, 58, 43, 534, 563, 29, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (100199) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [82, 630, 579, 46, 595, 568, 551], ⟨areaIndex (2, 5, 9), true, ((mkRat (217003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 4, false⟩, [637, 635, 630, 623, 538, 73], ⟨areaIndex (0, 4, 9), false, ((mkRat (645669) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [616, 12, 631], ⟨areaIndex (0, 1, 3), true, ((mkRat (790497) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [568, 609, 14], ⟨areaIndex (0, 2, 4), true, ((mkRat (428657) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [68, 619, 12], ⟨areaIndex (0, 4, 6), false, ((mkRat (70783) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [620, 12, 578], ⟨areaIndex (0, 3, 7), true, ((mkRat (229747) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [621, 12, 590], ⟨areaIndex (0, 3, 8), true, ((mkRat (140313) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [622, 12, 577], ⟨areaIndex (0, 3, 9), true, ((mkRat (206111) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [607, 14, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (194791) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [608, 14, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (171829) 500000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 9), [23, 577, 635], ⟨areaIndex (0, 6, 8), true, ((mkRat (422181) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [36, 572, 616], ⟨areaIndex (1, 2, 3), true, ((mkRat (480071) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [602, 558, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (6301) 15625))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [33, 617, 629], ⟨areaIndex (1, 6, 7), true, ((mkRat (400957) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [627, 617, 635], ⟨areaIndex (1, 6, 8), true, ((mkRat (4153) 10000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [36, 573, 619], ⟨areaIndex (2, 3, 4), true, ((mkRat (507393) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [36, 636, 47], ⟨areaIndex (2, 3, 5), true, ((mkRat (322717) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [43, 639, 58], ⟨areaIndex (2, 5, 8), true, ((mkRat (403003) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [46, 602, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (72499) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [46, 579, 630], ⟨areaIndex (3, 4, 8), true, ((mkRat (98851) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [579, 605, 58], ⟨areaIndex (3, 5, 8), true, ((mkRat (29261) 62500))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [54, 623, 629], ⟨areaIndex (4, 6, 7), true, ((mkRat (373839) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [630, 623, 635], ⟨areaIndex (4, 6, 8), true, ((mkRat (95633) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 632, 642, 12, 68], ⟨areaIndex (0, 2, 6), true, ((mkRat (93443) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 5, 6, 8⟩), [655, 574, 36, 656, 79], ⟨areaIndex (2, 5, 6), true, ((mkRat (68491) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [46, 641, 562, 646, 68], ⟨areaIndex (1, 3, 9), true, ((mkRat (422) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [47, 641, 569, 12, 610], ⟨areaIndex (1, 3, 6), true, ((mkRat (163317) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [659, 12, 47, 645, 610], ⟨areaIndex (3, 6, 8), true, ((mkRat (93577) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [605, 12, 47, 646, 610], ⟨areaIndex (3, 6, 9), true, ((mkRat (98541) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [46, 1, 638, 10, 640], ⟨areaIndex (1, 3, 4), true, ((mkRat (145463) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 5⟩), [654, 29, 568, 668, 611], ⟨areaIndex (1, 2, 4), true, ((mkRat (1427) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [569, 14, 29, 586, 611], ⟨areaIndex (0, 1, 5), true, ((mkRat (24831) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [655, 14, 568, 586, 611], ⟨areaIndex (0, 2, 5), true, ((mkRat (189099) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 3, 4, 7⟩), [36, 660, 41, 619, 618], ⟨areaIndex (3, 6, 7), true, ((mkRat (131297) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 6, 9⟩), [653, 23, 582, 635, 615], ⟨areaIndex (1, 8, 9), true, ((mkRat (137139) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [669, 586, 29, 5, 25, 10, 62], ⟨areaIndex (2, 4, 5), true, ((mkRat (148557) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [650, 14, 655, 1, 25, 10, 66], ⟨areaIndex (1, 3, 5), true, ((mkRat (230961) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [657, 670, 15, 675, 644, 29, 68], ⟨areaIndex (1, 5, 7), true, ((mkRat (251283) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [658, 670, 647, 675, 645, 29, 68], ⟨areaIndex (1, 5, 8), true, ((mkRat (206999) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 7), [641, 41, 651, 662, 3, 36, 70], ⟨areaIndex (1, 2, 6), true, ((mkRat (226167) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [10, 41, 657, 662, 15, 36, 70], ⟨areaIndex (2, 4, 6), true, ((mkRat (228509) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 7 8), [51, 662, 21, 36, 645, 41, 70], ⟨areaIndex (2, 6, 8), true, ((mkRat (128543) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [586, 680, 47, 585, 12, 656, 79], ⟨areaIndex (0, 5, 6), true, ((mkRat (45469) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [585, 46, 43, 10, 23, 654, 82], ⟨areaIndex (0, 2, 9), true, ((mkRat (7743) 31250))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [649, 46, 635, 10, 23, 619, 82], ⟨areaIndex (0, 6, 9), true, ((mkRat (44249) 200000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 660, 10, 41, 642, 672, 76], ⟨areaIndex (0, 6, 7), true, ((mkRat (118371) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [10, 635, 619, 23, 12, 630, 643], ⟨areaIndex (3, 8, 9), true, ((mkRat (171971) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [25, 671, 670], ⟨areaIndex (0, 1, 2), true, ((mkRat (203127) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [665, 12, 631], ⟨areaIndex (0, 1, 3), true, ((mkRat (98931) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [677, 670, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (212077) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [601, 670, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (89399) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [674, 671, 14], ⟨areaIndex (0, 2, 4), true, ((mkRat (6729) 15625))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [43, 682, 23], ⟨areaIndex (0, 2, 8), true, ((mkRat (27111) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [47, 12, 681], ⟨areaIndex (0, 3, 5), true, ((mkRat (82669) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [672, 12, 684], ⟨areaIndex (0, 3, 7), true, ((mkRat (461039) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [666, 12, 649], ⟨areaIndex (0, 3, 8), true, ((mkRat (140467) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [667, 12, 683], ⟨areaIndex (0, 3, 9), true, ((mkRat (206393) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [23, 683, 635], ⟨areaIndex (0, 6, 8), true, ((mkRat (211313) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [36, 678, 665], ⟨areaIndex (1, 2, 3), true, ((mkRat (120621) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [602, 664, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (80907) 200000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [673, 617, 635], ⟨areaIndex (1, 6, 8), true, ((mkRat (103971) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [36, 679, 619], ⟨areaIndex (2, 3, 4), true, ((mkRat (507713) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [36, 663, 47], ⟨areaIndex (2, 3, 5), true, ((mkRat (161491) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 7)), [36, 41, 672], ⟨areaIndex (2, 3, 7), true, ((mkRat (317297) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 9)), [36, 626, 667], ⟨areaIndex (2, 3, 9), true, ((mkRat (148907) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [46, 685, 630], ⟨areaIndex (3, 4, 8), true, ((mkRat (98969) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [685, 605, 58], ⟨areaIndex (3, 5, 8), true, ((mkRat (58581) 125000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 1, 4, 9, 3) false)) ⟨areaIndex (1, 2, 3), areaIndex (2, 3, 9), areaIndex (1, 2, 9), (mkRat (1023) 1000)⟩, [697, 138], ⟨areaIndex (1, 2, 9), true, ((mkRat (13461) 50000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 1, 4, 9, 3) false)) ⟨areaIndex (1, 3, 5), areaIndex (3, 5, 9), areaIndex (1, 5, 9), (mkRat (1023) 1000)⟩, [675, 628], ⟨areaIndex (1, 5, 9), true, ((mkRat (141147) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 7, 8, 9, 2) true)) ⟨areaIndex (2, 3, 7), areaIndex (2, 3, 9), areaIndex (3, 7, 9), (mkRat (1023) 1000)⟩, [702, 138], ⟨areaIndex (3, 7, 9), true, ((mkRat (22131) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [61, 25, 671, 670, 10, 668, 700], ⟨areaIndex (3, 4, 5), true, ((mkRat (156839) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 7, false⟩, [61, 25, 671, 670, 693, 698, 702], ⟨areaIndex (3, 5, 7), true, ((mkRat (181361) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [61, 25, 671, 670, 695, 664, 703], ⟨areaIndex (3, 5, 9), true, ((mkRat (205067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [62, 675, 692, 670, 15, 30, 657], ⟨areaIndex (4, 5, 7), true, ((mkRat (26749) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [614, 633, 681, 670, 647, 31, 661], ⟨areaIndex (4, 5, 8), true, ((mkRat (128) 625))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [614, 633, 681, 670, 648, 638, 623], ⟨areaIndex (4, 5, 9), true, ((mkRat (39617) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [68, 709, 14, 692, 5, 690], ⟨areaIndex (0, 2, 5), true, ((mkRat (18911) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [68, 709, 14, 692, 68], ⟨areaIndex (0, 3, 5), false, ((mkRat (145089) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [68, 709, 14, 692, 68], ⟨areaIndex (3, 4, 5), false, ((mkRat (480689) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [68, 709, 14, 692, 21, 51, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (15211) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, false⟩, [68, 619, 632, 12, 5, 690], ⟨areaIndex (0, 2, 6), true, ((mkRat (93631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [716, 47, 681, 12, 62, 63], ⟨areaIndex (0, 1, 6), false, ((mkRat (45049) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 8, false⟩, [716, 47, 681, 12, 71, 18], ⟨areaIndex (0, 6, 8), false, ((mkRat (307299) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [716, 47, 681, 12, 687, 675], ⟨areaIndex (1, 3, 6), true, ((mkRat (163837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [716, 47, 681, 12, 689, 664, 707], ⟨areaIndex (1, 6, 9), true, ((mkRat (85841) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [716, 47, 681, 12, 10, 709], ⟨areaIndex (3, 4, 6), true, ((mkRat (2333) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [716, 47, 681, 12, 693, 710], ⟨areaIndex (3, 6, 7), true, ((mkRat (33001) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [716, 47, 681, 12, 694, 705], ⟨areaIndex (3, 6, 8), true, ((mkRat (37529) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 9, false⟩, [716, 47, 681, 12, 695, 711], ⟨areaIndex (3, 6, 9), true, ((mkRat (1547) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [716, 47, 681, 12, 648, 46, 714], ⟨areaIndex (4, 6, 9), true, ((mkRat (71829) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [716, 47, 681, 12, 21, 51, 718], ⟨areaIndex (6, 7, 8), true, ((mkRat (66139) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 8, true⟩, [643, 634, 681, 14, 67, 80, 680], ⟨areaIndex (2, 5, 8), false, ((mkRat (628761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 6, false⟩, [72, 54, 22, 648, 719, 679, 41], ⟨areaIndex (2, 6, 9), true, ((mkRat (106353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 1, 8, true⟩, [721, 635, 23, 683, 688, 699], ⟨areaIndex (1, 8, 9), true, ((mkRat (2152) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 3, 5, false⟩, [721, 635, 23, 683, 692, 47, 83], ⟨areaIndex (3, 5, 9), false, ((mkRat (397107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 6, 7, false⟩, [74, 43, 732, 706, 652, 41, 729], ⟨areaIndex (6, 7, 9), true, ((mkRat (137973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [75, 708, 33, 664, 31, 704, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (65491) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 1, true⟩, [78, 725, 41, 36, 686, 687, 3], ⟨areaIndex (0, 1, 6), true, ((mkRat (538109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 4, true⟩, [78, 725, 41, 36, 690, 10, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (564623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 1, 5, false⟩, [78, 725, 41, 36, 25, 675, 676], ⟨areaIndex (1, 5, 6), true, ((mkRat (30209) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 4, 5, false⟩, [78, 725, 41, 36, 674, 709, 712], ⟨areaIndex (4, 5, 6), true, ((mkRat (102107) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 8, 9, false⟩, [78, 725, 41, 36, 43, 685, 60], ⟨areaIndex (6, 8, 9), true, ((mkRat (108473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 2, 5, true⟩, [79, 726, 680, 36, 701, 656], ⟨areaIndex (2, 5, 6), true, ((mkRat (137267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 4, 8, false⟩, [79, 726, 680, 36, 80, 82], ⟨areaIndex (4, 6, 8), false, ((mkRat (630951) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 5), 9, 1, 4, true⟩, [730, 58, 43, 639, 669, 29, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (100351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [82, 735, 685, 46, 701, 674, 656], ⟨areaIndex (2, 5, 9), true, ((mkRat (27213) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 4, false⟩, [742, 740, 735, 728, 643, 73], ⟨areaIndex (0, 4, 9), false, ((mkRat (645381) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [722, 12, 736], ⟨areaIndex (0, 1, 3), true, ((mkRat (397473) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [674, 715, 14], ⟨areaIndex (0, 2, 4), true, ((mkRat (430667) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [68, 724, 12], ⟨areaIndex (0, 4, 6), false, ((mkRat (353697) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [725, 12, 684], ⟨areaIndex (0, 3, 7), true, ((mkRat (230873) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [726, 12, 696], ⟨areaIndex (0, 3, 8), true, ((mkRat (703271) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [727, 12, 683], ⟨areaIndex (0, 3, 9), true, ((mkRat (413253) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [713, 14, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (977) 2500))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [714, 14, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (86117) 250000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 9), [23, 683, 740], ⟨areaIndex (0, 6, 8), true, ((mkRat (211359) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [36, 678, 722], ⟨areaIndex (1, 2, 3), true, ((mkRat (120751) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [708, 664, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (12659) 31250))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [33, 723, 734], ⟨areaIndex (1, 6, 7), true, ((mkRat (80531) 200000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [732, 723, 740], ⟨areaIndex (1, 6, 8), true, ((mkRat (417883) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [36, 679, 724], ⟨areaIndex (2, 3, 4), true, ((mkRat (508149) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [36, 741, 47], ⟨areaIndex (2, 3, 5), true, ((mkRat (323267) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [43, 744, 58], ⟨areaIndex (2, 5, 8), true, ((mkRat (50463) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [46, 708, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (45381) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [46, 685, 735], ⟨areaIndex (3, 4, 8), true, ((mkRat (395953) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [685, 711, 58], ⟨areaIndex (3, 5, 8), true, ((mkRat (235019) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [54, 728, 734], ⟨areaIndex (4, 6, 7), true, ((mkRat (374631) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [735, 728, 740], ⟨areaIndex (4, 6, 8), true, ((mkRat (383113) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 737, 747, 12, 68], ⟨areaIndex (0, 2, 6), true, ((mkRat (93777) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 5, 6, 8⟩), [760, 680, 36, 761, 79], ⟨areaIndex (2, 5, 6), true, ((mkRat (34361) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [46, 746, 668, 751, 68], ⟨areaIndex (1, 3, 9), true, ((mkRat (135803) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [47, 746, 675, 12, 716], ⟨areaIndex (1, 3, 6), true, ((mkRat (164397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 7⟩), [710, 12, 47, 749, 716], ⟨areaIndex (3, 6, 7), true, ((mkRat (66059) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [764, 12, 47, 750, 716], ⟨areaIndex (3, 6, 8), true, ((mkRat (94009) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [711, 12, 47, 751, 716], ⟨areaIndex (3, 6, 9), true, ((mkRat (99083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [46, 1, 743, 10, 745], ⟨areaIndex (1, 3, 4), true, ((mkRat (2277) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 5⟩), [759, 29, 674, 774, 717], ⟨areaIndex (1, 2, 4), true, ((mkRat (2867) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [675, 14, 29, 692, 717], ⟨areaIndex (0, 1, 5), true, ((mkRat (24931) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [760, 14, 674, 692, 717], ⟨areaIndex (0, 2, 5), true, ((mkRat (190287) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 6, 9⟩), [758, 23, 688, 740, 721], ⟨areaIndex (1, 8, 9), true, ((mkRat (69047) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [775, 692, 29, 5, 25, 10, 62], ⟨areaIndex (2, 4, 5), true, ((mkRat (29789) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [755, 14, 760, 1, 25, 10, 66], ⟨areaIndex (1, 3, 5), true, ((mkRat (231447) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [762, 776, 15, 780, 749, 29, 68], ⟨areaIndex (1, 5, 7), true, ((mkRat (252091) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [763, 776, 752, 780, 750, 29, 68], ⟨areaIndex (1, 5, 8), true, ((mkRat (207907) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 7), [746, 41, 756, 767, 3, 36, 70], ⟨areaIndex (1, 2, 6), true, ((mkRat (227093) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [10, 41, 762, 767, 15, 36, 70], ⟨areaIndex (2, 4, 6), true, ((mkRat (57183) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 7 8), [51, 767, 21, 36, 750, 41, 70], ⟨areaIndex (2, 6, 8), true, ((mkRat (128787) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [692, 785, 47, 691, 12, 761, 79], ⟨areaIndex (0, 5, 6), true, ((mkRat (227839) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [691, 46, 43, 10, 23, 759, 82], ⟨areaIndex (0, 2, 9), true, ((mkRat (123951) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [754, 46, 740, 10, 23, 724, 82], ⟨areaIndex (0, 6, 9), true, ((mkRat (27687) 125000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 765, 10, 41, 747, 771, 76], ⟨areaIndex (0, 6, 7), true, ((mkRat (29713) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [10, 740, 724, 23, 12, 735, 748], ⟨areaIndex (3, 8, 9), true, ((mkRat (34451) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [25, 777, 776], ⟨areaIndex (0, 1, 2), true, ((mkRat (203971) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [770, 12, 736], ⟨areaIndex (0, 1, 3), true, ((mkRat (397753) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [782, 776, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (212781) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [707, 776, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (179401) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [779, 777, 14], ⟨areaIndex (0, 2, 4), true, ((mkRat (54029) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [43, 787, 23], ⟨areaIndex (0, 2, 8), true, ((mkRat (216951) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [47, 12, 786], ⟨areaIndex (0, 3, 5), true, ((mkRat (413839) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [771, 12, 789], ⟨areaIndex (0, 3, 7), true, ((mkRat (231411) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [772, 12, 754], ⟨areaIndex (0, 3, 8), true, ((mkRat (87967) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [773, 12, 788], ⟨areaIndex (0, 3, 9), true, ((mkRat (413579) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [23, 788, 740], ⟨areaIndex (0, 6, 8), true, ((mkRat (422969) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [36, 783, 770], ⟨areaIndex (1, 2, 3), true, ((mkRat (48449) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [708, 769, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (405851) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [778, 723, 740], ⟨areaIndex (1, 6, 8), true, ((mkRat (418249) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [36, 784, 724], ⟨areaIndex (2, 3, 4), true, ((mkRat (127093) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [36, 768, 47], ⟨areaIndex (2, 3, 5), true, ((mkRat (80861) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 7)), [36, 41, 771], ⟨areaIndex (2, 3, 7), true, ((mkRat (159059) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 9)), [36, 731, 773], ⟨areaIndex (2, 3, 9), true, ((mkRat (74609) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [46, 790, 735], ⟨areaIndex (3, 4, 8), true, ((mkRat (396237) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [790, 711, 58], ⟨areaIndex (3, 5, 8), true, ((mkRat (235161) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 1, 4, 9, 3) false)) ⟨areaIndex (1, 2, 3), areaIndex (2, 3, 9), areaIndex (1, 2, 9), (mkRat (1023) 1000)⟩, [802, 138], ⟨areaIndex (1, 2, 9), true, ((mkRat (13517) 50000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 1, 4, 9, 3) false)) ⟨areaIndex (1, 3, 5), areaIndex (3, 5, 9), areaIndex (1, 5, 9), (mkRat (1023) 1000)⟩, [780, 733], ⟨areaIndex (1, 5, 9), true, ((mkRat (35401) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 7, 8, 9, 2) true)) ⟨areaIndex (2, 3, 7), areaIndex (2, 3, 9), areaIndex (3, 7, 9), (mkRat (1023) 1000)⟩, [807, 138], ⟨areaIndex (3, 7, 9), true, ((mkRat (88753) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [61, 25, 777, 776, 10, 774, 805], ⟨areaIndex (3, 4, 5), true, ((mkRat (62851) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 7, false⟩, [61, 25, 777, 776, 798, 803, 807], ⟨areaIndex (3, 5, 7), true, ((mkRat (18199) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [61, 25, 777, 776, 800, 769, 808], ⟨areaIndex (3, 5, 9), true, ((mkRat (205931) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [62, 780, 797, 776, 15, 30, 762], ⟨areaIndex (4, 5, 7), true, ((mkRat (33499) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [720, 738, 786, 776, 752, 31, 766], ⟨areaIndex (4, 5, 8), true, ((mkRat (205579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [720, 738, 786, 776, 753, 743, 728], ⟨areaIndex (4, 5, 9), true, ((mkRat (39749) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [68, 814, 14, 797, 68], ⟨areaIndex (0, 3, 5), false, ((mkRat (579779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [68, 814, 14, 797, 68], ⟨areaIndex (3, 4, 5), false, ((mkRat (96039) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [68, 814, 14, 797, 21, 51, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (152219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, false⟩, [68, 724, 737, 12, 5, 795], ⟨areaIndex (0, 2, 6), true, ((mkRat (3757) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [820, 47, 786, 12, 62, 63], ⟨areaIndex (0, 1, 6), false, ((mkRat (720519) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 8, false⟩, [820, 47, 786, 12, 71, 18], ⟨areaIndex (0, 6, 8), false, ((mkRat (38393) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [820, 47, 786, 12, 792, 780], ⟨areaIndex (1, 3, 6), true, ((mkRat (164729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [820, 47, 786, 12, 794, 769, 812], ⟨areaIndex (1, 6, 9), true, ((mkRat (172503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [820, 47, 786, 12, 10, 814], ⟨areaIndex (3, 4, 6), true, ((mkRat (93459) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [820, 47, 786, 12, 798, 815], ⟨areaIndex (3, 6, 7), true, ((mkRat (132623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [820, 47, 786, 12, 799, 810], ⟨areaIndex (3, 6, 8), true, ((mkRat (7533) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 9, false⟩, [820, 47, 786, 12, 800, 816], ⟨areaIndex (3, 6, 9), true, ((mkRat (99373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [820, 47, 786, 12, 753, 46, 819], ⟨areaIndex (4, 6, 9), true, ((mkRat (143923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [820, 47, 786, 12, 21, 51, 822], ⟨areaIndex (6, 7, 8), true, ((mkRat (66167) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 8, true⟩, [748, 739, 786, 14, 67, 80, 785], ⟨areaIndex (2, 5, 8), false, ((mkRat (314261) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 6, false⟩, [72, 54, 22, 753, 823, 784, 41], ⟨areaIndex (2, 6, 9), true, ((mkRat (26601) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 1, 8, true⟩, [825, 740, 23, 788, 793, 804], ⟨areaIndex (1, 8, 9), true, ((mkRat (138467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 6, 7, false⟩, [74, 43, 836, 811, 757, 41, 833], ⟨areaIndex (6, 7, 9), true, ((mkRat (69111) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [75, 813, 33, 769, 31, 809, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (131027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 1, true⟩, [78, 829, 41, 36, 791, 792, 3], ⟨areaIndex (0, 1, 6), true, ((mkRat (53993) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 4, true⟩, [78, 829, 41, 36, 795, 10, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (565581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 1, 5, false⟩, [78, 829, 41, 36, 25, 780, 781], ⟨areaIndex (1, 5, 6), true, ((mkRat (151299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 4, 5, false⟩, [78, 829, 41, 36, 779, 814, 817], ⟨areaIndex (4, 5, 6), true, ((mkRat (204661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 8, 9, false⟩, [78, 829, 41, 36, 43, 790, 60], ⟨areaIndex (6, 8, 9), true, ((mkRat (108529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 2, 5, true⟩, [79, 830, 785, 36, 806, 761], ⟨areaIndex (2, 5, 6), true, ((mkRat (137621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 4, 8, false⟩, [79, 830, 785, 36, 80, 82], ⟨areaIndex (4, 6, 8), false, ((mkRat (126181) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 5), 9, 1, 4, true⟩, [834, 58, 43, 744, 775, 29, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (2009) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [82, 838, 790, 46, 806, 779, 761], ⟨areaIndex (2, 5, 9), true, ((mkRat (218161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 4, false⟩, [845, 843, 838, 832, 748, 73], ⟨areaIndex (0, 4, 9), false, ((mkRat (1613) 2500))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [826, 12, 839], ⟨areaIndex (0, 1, 3), true, ((mkRat (797659) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [68, 828, 12], ⟨areaIndex (0, 4, 6), false, ((mkRat (176779) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [829, 12, 789], ⟨areaIndex (0, 3, 7), true, ((mkRat (463327) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [830, 12, 801], ⟨areaIndex (0, 3, 8), true, ((mkRat (352147) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [831, 12, 788], ⟨areaIndex (0, 3, 9), true, ((mkRat (413869) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [818, 14, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (391579) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [819, 14, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (86249) 250000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 9), [23, 788, 843], ⟨areaIndex (0, 6, 8), true, ((mkRat (16921) 40000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [36, 783, 826], ⟨areaIndex (1, 2, 3), true, ((mkRat (242411) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [813, 769, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (406309) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [33, 827, 837], ⟨areaIndex (1, 6, 7), true, ((mkRat (16149) 40000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [836, 827, 843], ⟨areaIndex (1, 6, 8), true, ((mkRat (419499) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [36, 784, 828], ⟨areaIndex (2, 3, 4), true, ((mkRat (10173) 20000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [36, 844, 47], ⟨areaIndex (2, 3, 5), true, ((mkRat (323621) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [43, 847, 58], ⟨areaIndex (2, 5, 8), true, ((mkRat (404161) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [46, 813, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (181753) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [46, 790, 838], ⟨areaIndex (3, 4, 8), true, ((mkRat (198141) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [790, 816, 58], ⟨areaIndex (3, 5, 8), true, ((mkRat (235593) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [54, 832, 837], ⟨areaIndex (4, 6, 7), true, ((mkRat (75029) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [838, 832, 843], ⟨areaIndex (4, 6, 8), true, ((mkRat (383479) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 840, 795, 12, 68], ⟨areaIndex (0, 2, 6), true, ((mkRat (18803) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 5, 6, 8⟩), [862, 785, 36, 863, 79], ⟨areaIndex (2, 5, 6), true, ((mkRat (27547) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [46, 849, 774, 853, 68], ⟨areaIndex (1, 3, 9), true, ((mkRat (136261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [47, 849, 780, 12, 820], ⟨areaIndex (1, 3, 6), true, ((mkRat (82537) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 7⟩), [815, 12, 47, 851, 820], ⟨areaIndex (3, 6, 7), true, ((mkRat (4147) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [866, 12, 47, 852, 820], ⟨areaIndex (3, 6, 8), true, ((mkRat (188553) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [816, 12, 47, 853, 820], ⟨areaIndex (3, 6, 9), true, ((mkRat (99419) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [46, 1, 846, 10, 848], ⟨areaIndex (1, 3, 4), true, ((mkRat (1459) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 5⟩), [861, 29, 779, 876, 821], ⟨areaIndex (1, 2, 4), true, ((mkRat (28753) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [780, 14, 29, 797, 821], ⟨areaIndex (0, 1, 5), true, ((mkRat (124973) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [862, 14, 779, 797, 821], ⟨areaIndex (0, 2, 5), true, ((mkRat (191039) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 6, 9⟩), [860, 23, 793, 843, 825], ⟨areaIndex (1, 8, 9), true, ((mkRat (27739) 200000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [877, 797, 29, 5, 25, 10, 62], ⟨areaIndex (2, 4, 5), true, ((mkRat (149191) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [857, 14, 862, 1, 25, 10, 66], ⟨areaIndex (1, 3, 5), true, ((mkRat (231751) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [864, 878, 15, 882, 851, 29, 68], ⟨areaIndex (1, 5, 7), true, ((mkRat (63157) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [865, 878, 854, 882, 852, 29, 68], ⟨areaIndex (1, 5, 8), true, ((mkRat (8339) 40000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 7), [849, 41, 858, 869, 3, 36, 70], ⟨areaIndex (1, 2, 6), true, ((mkRat (22769) 100000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [10, 41, 864, 869, 15, 36, 70], ⟨areaIndex (2, 4, 6), true, ((mkRat (228899) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 7 8), [51, 869, 21, 36, 852, 41, 70], ⟨areaIndex (2, 6, 8), true, ((mkRat (64469) 500000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [797, 887, 47, 796, 12, 863, 79], ⟨areaIndex (0, 5, 6), true, ((mkRat (28519) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [796, 46, 43, 10, 23, 861, 82], ⟨areaIndex (0, 2, 9), true, ((mkRat (61997) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [856, 46, 843, 10, 23, 828, 82], ⟨areaIndex (0, 6, 9), true, ((mkRat (13853) 62500))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 867, 10, 41, 795, 873, 76], ⟨areaIndex (0, 6, 7), true, ((mkRat (23841) 100000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [10, 843, 828, 23, 12, 838, 850], ⟨areaIndex (3, 8, 9), true, ((mkRat (172433) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [25, 879, 878], ⟨areaIndex (0, 1, 2), true, ((mkRat (102253) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [872, 12, 839], ⟨areaIndex (0, 1, 3), true, ((mkRat (199501) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [884, 878, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (26653) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [881, 879, 14], ⟨areaIndex (0, 2, 4), true, ((mkRat (43323) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [43, 889, 23], ⟨areaIndex (0, 2, 8), true, ((mkRat (108497) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [47, 12, 888], ⟨areaIndex (0, 3, 5), true, ((mkRat (51769) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [873, 12, 891], ⟨areaIndex (0, 3, 7), true, ((mkRat (232057) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [874, 12, 856], ⟨areaIndex (0, 3, 8), true, ((mkRat (352289) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [875, 12, 890], ⟨areaIndex (0, 3, 9), true, ((mkRat (414067) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [23, 890, 843], ⟨areaIndex (0, 6, 8), true, ((mkRat (423177) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [36, 885, 872], ⟨areaIndex (1, 2, 3), true, ((mkRat (121441) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [813, 871, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (406767) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [880, 827, 843], ⟨areaIndex (1, 6, 8), true, ((mkRat (419727) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [36, 886, 828], ⟨areaIndex (2, 3, 4), true, ((mkRat (508817) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [36, 870, 47], ⟨areaIndex (2, 3, 5), true, ((mkRat (64747) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 7)), [36, 41, 873], ⟨areaIndex (2, 3, 7), true, ((mkRat (19919) 62500))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 9)), [36, 835, 875], ⟨areaIndex (2, 3, 9), true, ((mkRat (298823) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [46, 892, 838], ⟨areaIndex (3, 4, 8), true, ((mkRat (19823) 50000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [892, 816, 58], ⟨areaIndex (3, 5, 8), true, ((mkRat (117841) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 1, 4, 9, 3) false)) ⟨areaIndex (1, 2, 3), areaIndex (2, 3, 9), areaIndex (1, 2, 9), (mkRat (1023) 1000)⟩, [903, 138], ⟨areaIndex (1, 2, 9), true, ((mkRat (271051) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 7, 8, 9, 2) true)) ⟨areaIndex (2, 3, 7), areaIndex (2, 3, 9), areaIndex (3, 7, 9), (mkRat (1023) 1000)⟩, [908, 138], ⟨areaIndex (3, 7, 9), true, ((mkRat (177833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [61, 25, 879, 878, 10, 876, 906], ⟨areaIndex (3, 4, 5), true, ((mkRat (31463) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 7, false⟩, [61, 25, 879, 878, 899, 904, 908], ⟨areaIndex (3, 5, 7), true, ((mkRat (182431) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [61, 25, 879, 878, 901, 871, 909], ⟨areaIndex (3, 5, 9), true, ((mkRat (206459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [824, 841, 888, 878, 854, 31, 868], ⟨areaIndex (4, 5, 8), true, ((mkRat (644) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [824, 841, 888, 878, 855, 846, 832], ⟨areaIndex (4, 5, 9), true, ((mkRat (159341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [68, 914, 14, 898, 68], ⟨areaIndex (0, 3, 5), false, ((mkRat (144851) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [68, 914, 14, 898, 68], ⟨areaIndex (3, 4, 5), false, ((mkRat (239941) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [68, 914, 14, 898, 21, 51, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (152289) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, false⟩, [68, 828, 840, 12, 5, 896], ⟨areaIndex (0, 2, 6), true, ((mkRat (94109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [919, 47, 888, 12, 62, 63], ⟨areaIndex (0, 1, 6), false, ((mkRat (360173) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 8, false⟩, [919, 47, 888, 12, 71, 18], ⟨areaIndex (0, 6, 8), false, ((mkRat (307043) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [919, 47, 888, 12, 894, 882], ⟨areaIndex (1, 3, 6), true, ((mkRat (33057) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [919, 47, 888, 12, 10, 914], ⟨areaIndex (3, 4, 6), true, ((mkRat (187099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [919, 47, 888, 12, 899, 915], ⟨areaIndex (3, 6, 7), true, ((mkRat (66529) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [919, 47, 888, 12, 900, 911], ⟨areaIndex (3, 6, 8), true, ((mkRat (151) 800))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 9, false⟩, [919, 47, 888, 12, 901, 916], ⟨areaIndex (3, 6, 9), true, ((mkRat (249) 2500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [919, 47, 888, 12, 855, 46, 918], ⟨areaIndex (4, 6, 9), true, ((mkRat (4503) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [919, 47, 888, 12, 21, 51, 921], ⟨areaIndex (6, 7, 8), true, ((mkRat (132371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 8, true⟩, [850, 842, 888, 14, 67, 80, 887], ⟨areaIndex (2, 5, 8), false, ((mkRat (628369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 6, false⟩, [72, 54, 22, 855, 922, 886, 41], ⟨areaIndex (2, 6, 9), true, ((mkRat (53219) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 1, 8, true⟩, [924, 843, 23, 890, 895, 905], ⟨areaIndex (1, 8, 9), true, ((mkRat (34733) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 6, 7, false⟩, [74, 43, 934, 912, 859, 41, 931], ⟨areaIndex (6, 7, 9), true, ((mkRat (6919) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [75, 913, 33, 871, 31, 910, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (26211) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 1, true⟩, [78, 927, 41, 36, 893, 894, 3], ⟨areaIndex (0, 1, 6), true, ((mkRat (541071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 4, true⟩, [78, 927, 41, 36, 896, 10, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (141547) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 1, 5, false⟩, [78, 927, 41, 36, 25, 882, 883], ⟨areaIndex (1, 5, 6), true, ((mkRat (18933) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 8, 9, false⟩, [78, 927, 41, 36, 43, 892, 60], ⟨areaIndex (6, 8, 9), true, ((mkRat (27141) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 4, 8, false⟩, [79, 928, 887, 36, 80, 82], ⟨areaIndex (4, 6, 8), false, ((mkRat (157719) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 5), 9, 1, 4, true⟩, [932, 58, 43, 847, 877, 29, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (100513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [82, 936, 892, 46, 907, 881, 863], ⟨areaIndex (2, 5, 9), true, ((mkRat (54613) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 4, false⟩, [941, 940, 936, 930, 850, 73], ⟨areaIndex (0, 4, 9), false, ((mkRat (645087) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [925, 12, 937], ⟨areaIndex (0, 1, 3), true, ((mkRat (199839) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [68, 12, 938], ⟨areaIndex (3, 4, 6), false, ((mkRat (163923) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [68, 926, 12], ⟨areaIndex (0, 4, 6), false, ((mkRat (141387) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [927, 12, 891], ⟨areaIndex (0, 3, 7), true, ((mkRat (116117) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [928, 12, 902], ⟨areaIndex (0, 3, 8), true, ((mkRat (704927) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [929, 12, 890], ⟨areaIndex (0, 3, 9), true, ((mkRat (51781) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [917, 14, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (4901) 12500))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [918, 14, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (345341) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 9), [23, 890, 940], ⟨areaIndex (0, 6, 8), true, ((mkRat (105803) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [36, 886, 926], ⟨areaIndex (2, 3, 4), true, ((mkRat (254499) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [36, 933, 929], ⟨areaIndex (2, 3, 9), true, ((mkRat (149519) 500000))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [43, 943, 58], ⟨areaIndex (2, 5, 8), true, ((mkRat (101113) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [46, 913, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (363833) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [892, 916, 58], ⟨areaIndex (3, 5, 8), true, ((mkRat (117973) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [54, 930, 935], ⟨areaIndex (4, 6, 7), true, ((mkRat (93869) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [936, 930, 940], ⟨areaIndex (4, 6, 8), true, ((mkRat (76743) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 938, 896, 12, 68], ⟨areaIndex (0, 2, 6), true, ((mkRat (47083) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [46, 945, 876, 950, 68], ⟨areaIndex (1, 3, 9), true, ((mkRat (136549) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [47, 945, 882, 12, 919], ⟨areaIndex (1, 3, 6), true, ((mkRat (82751) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 7⟩), [915, 12, 47, 948, 919], ⟨areaIndex (3, 6, 7), true, ((mkRat (26623) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [958, 12, 47, 949, 919], ⟨areaIndex (3, 6, 8), true, ((mkRat (18889) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [916, 12, 47, 950, 919], ⟨areaIndex (3, 6, 9), true, ((mkRat (99629) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [46, 1, 942, 10, 944], ⟨areaIndex (1, 3, 4), true, ((mkRat (146009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 5⟩), [954, 29, 881, 967, 920], ⟨areaIndex (1, 2, 4), true, ((mkRat (28807) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [882, 14, 29, 898, 920], ⟨areaIndex (0, 1, 5), true, ((mkRat (62587) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [968, 898, 29, 5, 25, 10, 62], ⟨areaIndex (2, 4, 5), true, ((mkRat (2987) 20000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 9), [954, 23, 46, 897, 955, 951, 71], ⟨areaIndex (2, 4, 9), true, ((mkRat (27653) 125000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [10, 41, 957, 961, 15, 36, 70], ⟨areaIndex (2, 4, 6), true, ((mkRat (229009) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 7 8), [51, 961, 21, 36, 949, 41, 70], ⟨areaIndex (2, 6, 8), true, ((mkRat (16129) 125000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [898, 973, 47, 897, 12, 956, 79], ⟨areaIndex (0, 5, 6), true, ((mkRat (228351) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [897, 46, 43, 10, 23, 954, 82], ⟨areaIndex (0, 2, 9), true, ((mkRat (15503) 62500))⟩⟩,
    ⟨.relation (.six 3 6 0 2 4 5), [896, 47, 970, 12, 14, 36, 946], ⟨areaIndex (0, 2, 5), true, ((mkRat (191641) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 959, 10, 41, 896, 964, 76], ⟨areaIndex (0, 6, 7), true, ((mkRat (47777) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [10, 940, 926, 23, 12, 936, 947], ⟨areaIndex (3, 8, 9), true, ((mkRat (172547) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [963, 12, 937], ⟨areaIndex (0, 1, 3), true, ((mkRat (799573) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [970, 976, 14], ⟨areaIndex (0, 2, 4), true, ((mkRat (433991) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [43, 975, 23], ⟨areaIndex (0, 2, 8), true, ((mkRat (6782) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [47, 12, 974], ⟨areaIndex (0, 3, 5), true, ((mkRat (414351) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [964, 12, 977], ⟨areaIndex (0, 3, 7), true, ((mkRat (93) 200))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [965, 12, 953], ⟨areaIndex (0, 3, 8), true, ((mkRat (352551) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [913, 962, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (203691) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [36, 972, 926], ⟨areaIndex (2, 3, 4), true, ((mkRat (127277) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 7)), [36, 41, 964], ⟨areaIndex (2, 3, 7), true, ((mkRat (63823) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 8)), [36, 973, 965], ⟨areaIndex (2, 3, 8), true, ((mkRat (205461) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 9)), [36, 933, 966], ⟨areaIndex (2, 3, 9), true, ((mkRat (299067) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [971, 43, 936], ⟨areaIndex (2, 4, 8), true, ((mkRat (445279) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [46, 978, 936], ⟨areaIndex (3, 4, 8), true, ((mkRat (198301) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [978, 916, 58], ⟨areaIndex (3, 5, 8), true, ((mkRat (236003) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 7, 8, 9, 2) true)) ⟨areaIndex (2, 3, 7), areaIndex (2, 3, 9), areaIndex (3, 7, 9), (mkRat (1023) 1000)⟩, [987, 138], ⟨areaIndex (3, 7, 9), true, ((mkRat (89031) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [61, 25, 976, 969, 10, 967, 986], ⟨areaIndex (3, 4, 5), true, ((mkRat (31487) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 7, false⟩, [61, 25, 976, 969, 983, 985, 987], ⟨areaIndex (3, 5, 7), true, ((mkRat (9137) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [923, 939, 974, 969, 952, 942, 930], ⟨areaIndex (4, 5, 9), true, ((mkRat (31913) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 2, 4, false⟩, [67, 43, 23, 975, 980, 80], ⟨areaIndex (2, 4, 9), false, ((mkRat (100537) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [68, 994, 14, 982, 68], ⟨areaIndex (0, 3, 5), false, ((mkRat (144791) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [68, 994, 14, 982, 21, 51, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (30467) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [998, 47, 974, 12, 983, 995], ⟨areaIndex (3, 6, 7), true, ((mkRat (26671) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [998, 47, 974, 12, 984, 992], ⟨areaIndex (3, 6, 8), true, ((mkRat (37803) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [998, 47, 974, 12, 952, 46, 996], ⟨areaIndex (4, 6, 9), true, ((mkRat (9013) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [998, 47, 974, 12, 21, 51, 999], ⟨areaIndex (6, 7, 8), true, ((mkRat (66197) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [75, 993, 33, 962, 31, 991, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (131073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 8, 9, false⟩, [78, 1000, 41, 36, 43, 978, 60], ⟨areaIndex (6, 8, 9), true, ((mkRat (54293) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 4, 8, false⟩, [79, 1001, 973, 36, 80, 82], ⟨areaIndex (4, 6, 8), false, ((mkRat (315429) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 4, false⟩, [1006, 1005, 1004, 1002, 947, 73], ⟨areaIndex (0, 4, 9), false, ((mkRat (322507) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 981 (0, 2, 8) true, [((mkRat (-6782) 15625), []), (1, [1, 11])]⟩,
    ⟨.endpoint 983 (0, 3, 7) true, [((mkRat (-93) 200), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 984 (0, 3, 8) true, [((mkRat (-352551) 500000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 979 (0, 1, 3) false, [((mkRat (-799573) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 15 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 987 (2, 3, 7) true, [((mkRat (-63823) 200000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 990 (2, 4, 8) false, [((mkRat (-445279) 1000000), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 51 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 991 (3, 4, 8) false, [((mkRat (-698301) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 53 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 31 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 25 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 36 (2, 3, 6) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 7]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 1000 (3, 6, 7) false, [((mkRat (-26671) 200000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 960 (4, 6, 8) true, [((mkRat (-76743) 200000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 993 (3, 7, 9) true, [((mkRat (-89031) 500000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 1004 (4, 8, 9) false, [((mkRat (-131073) 1000000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 46 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 989 (2, 3, 9) true, [((mkRat (-299067) 1000000), []), (1, [1, 2]), (-1, [1, 13]), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 978 (3, 8, 9) true, [((mkRat (-172547) 1000000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 47 (3, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    ⟨.endpoint 982 (0, 3, 5) true, [((mkRat (-414351) 1000000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 14 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 41 (2, 6, 7) true, [((mkRat (-93) 1000), []), (1, [1, 7]), (-1, [1, 9]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 952 (0, 4, 9) false, [((mkRat (-345341) 1000000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 1001 (3, 6, 8) false, [((mkRat (-37803) 200000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 1005 (6, 8, 9) true, [((mkRat (-54293) 500000), []), (1, [6, 11]), (-1, [6, 13]), (-1, [7, 10]), (1, [7, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.pentagon ⟨⟨(0, 2, 3, 9, 4), true, ((mkRat (3049) 10000), (mkRat (1367) 2500), (mkRat (3049) 10000)), ⟨.record 5, (mkRat (93) 1000)⟩, ⟨.record 989, (mkRat (299067) 1000000)⟩, ⟨.record 46, (mkRat (93) 1000)⟩, ⟨.record 980, (mkRat (433991) 1000000)⟩, ⟨.record 87, (mkRat (239967) 500000)⟩, ⟨.record 952, (mkRat (345341) 1000000)⟩, ⟨.record 997, (mkRat (100537) 200000)⟩⟩, false, ⟨.record 1007, (mkRat (322507) 500000)⟩⟩, [((mkRat (-17317739) 25000000), [1]), ((mkRat (33443089) 25000000), [1, 13])]⟩,
    ⟨.endpoint 988 (2, 3, 8) true, [((mkRat (-205461) 500000), []), (1, [1, 2]), (-1, [1, 11]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 29 (1, 4, 5) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 1002 (4, 6, 9) true, [((mkRat (-9013) 62500), []), (1, [3, 7]), (-1, [3, 13]), (-1, [6]), (1, [6, 13]), (-1, [7, 12]), (1, [12])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    ⟨.endpoint 1003 (6, 7, 8) true, [((mkRat (-66197) 500000), []), (1, [6, 9]), (-1, [6, 11]), (-1, [7, 8]), (1, [7, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 23 (0, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [10, 13]), (1, [11, 12])]⟩],
    [⟨0, 2, true, ((mkRat (139653) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (6782) 15625))⟩,
    ⟨2, 9, true, ((mkRat (569147) 1000000))⟩,
    ⟨3, 11, true, ((mkRat (778813) 1000000))⟩,
    ⟨4, 0, true, ((mkRat (799573) 1000000))⟩,
    ⟨5, 8, true, ((mkRat (74693) 100000))⟩,
    ⟨6, 3, true, ((mkRat (471) 5000))⟩,
    ⟨7, 1, false, ((mkRat (617227) 1000000))⟩,
    ⟨7, 9, true, ((mkRat (641061) 1000000))⟩,
    ⟨8, 10, true, ((mkRat (539479) 1000000))⟩,
    ⟨9, 10, false, ((mkRat (218639) 250000))⟩,
    ⟨10, 10, true, ((mkRat (555179) 1000000))⟩,
    ⟨11, 9, false, ((mkRat (110103) 125000))⟩,
    ⟨12, 0, false, ((mkRat (977953) 1000000))⟩,
    ⟨13, 4, false, ((mkRat (282361) 1000000))⟩,
    ⟨13, 5, false, ((mkRat (12479) 20000))⟩,
    ⟨14, 7, true, ((mkRat (200327) 1000000))⟩,
    ⟨15, 6, false, ((mkRat (207039) 250000))⟩,
    ⟨16, 10, true, ((mkRat (574039) 1000000))⟩,
    ⟨17, 12, false, ((mkRat (189939) 250000))⟩,
    ⟨18, 13, false, ((mkRat (166407) 200000))⟩,
    ⟨19, 12, true, ((mkRat (189567) 500000))⟩,
    ⟨20, 13, true, ((mkRat (97877) 200000))⟩,
    ⟨21, 12, false, ((mkRat (187113) 250000))⟩,
    ⟨22, 7, false, ((mkRat (80499) 200000))⟩,
    ⟨23, 5, true, ((mkRat (27017) 62500))⟩,
    ⟨24, 4, true, ((mkRat (3343) 25000))⟩,
    ⟨25, 6, true, ((mkRat (61079) 100000))⟩,
    ⟨26, 12, true, ((mkRat (391441) 1000000))⟩,
    ⟨27, 6, false, ((mkRat (413877) 500000))⟩,
    ⟨28, 12, false, ((mkRat (364469) 500000))⟩,
    ⟨29, 2, false, ((mkRat (40163) 100000))⟩,
    ⟨29, 3, false, ((mkRat (370017) 1000000))⟩,
    ⟨30, 10, false, ((mkRat (874523) 1000000))⟩,
    ⟨31, 13, true, ((mkRat (517827) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (150673) 1000000))⟩,
    ⟨3, 11, true, ((mkRat (395797) 500000))⟩,
    ⟨5, 8, true, ((mkRat (754387) 1000000))⟩,
    ⟨6, 3, true, ((mkRat (11887) 125000))⟩,
    ⟨7, 1, false, ((mkRat (613631) 1000000))⟩,
    ⟨7, 9, true, ((mkRat (324569) 500000))⟩,
    ⟨32, 1, false, ((mkRat (599173) 1000000))⟩,
    ⟨9, 10, false, ((mkRat (87263) 100000))⟩,
    ⟨11, 9, false, ((mkRat (110049) 125000))⟩,
    ⟨12, 0, false, ((mkRat (968393) 1000000))⟩,
    ⟨13, 4, false, ((mkRat (235679) 1000000))⟩,
    ⟨13, 5, false, ((mkRat (597059) 1000000))⟩,
    ⟨33, 3, true, ((mkRat (62297) 500000))⟩,
    ⟨14, 7, true, ((mkRat (105689) 500000))⟩,
    ⟨15, 6, false, ((mkRat (409531) 500000))⟩,
    ⟨16, 10, true, ((mkRat (611157) 1000000))⟩,
    ⟨18, 13, false, ((mkRat (412389) 500000))⟩,
    ⟨19, 12, true, ((mkRat (207347) 500000))⟩,
    ⟨19, 13, true, ((mkRat (64987) 125000))⟩,
    ⟨22, 7, false, ((mkRat (382079) 1000000))⟩,
    ⟨23, 5, true, ((mkRat (217249) 500000))⟩,
    ⟨24, 3, false, ((mkRat (328377) 1000000))⟩,
    ⟨24, 4, true, ((mkRat (29427) 200000))⟩,
    ⟨25, 6, true, ((mkRat (308297) 500000))⟩,
    ⟨27, 6, false, ((mkRat (3231) 4000))⟩,
    ⟨34, 12, true, ((mkRat (416771) 1000000))⟩,
    ⟨28, 12, false, ((mkRat (180131) 250000))⟩,
    ⟨29, 2, false, ((mkRat (76171) 200000))⟩,
    ⟨30, 10, false, ((mkRat (436277) 500000))⟩,
    ⟨35, 9, false, ((mkRat (437831) 500000))⟩,
    ⟨0, 2, true, ((mkRat (155213) 1000000))⟩,
    ⟨3, 11, true, ((mkRat (799961) 1000000))⟩,
    ⟨5, 8, true, ((mkRat (387439) 500000))⟩,
    ⟨7, 9, true, ((mkRat (41083) 62500))⟩,
    ⟨32, 1, false, ((mkRat (292511) 500000))⟩,
    ⟨9, 10, false, ((mkRat (435457) 500000))⟩,
    ⟨11, 9, false, ((mkRat (875389) 1000000))⟩,
    ⟨12, 0, false, ((mkRat (47483) 50000))⟩,
    ⟨13, 1, true, ((mkRat (451757) 1000000))⟩,
    ⟨13, 4, false, ((mkRat (54857) 250000))⟩,
    ⟨13, 5, false, ((mkRat (551849) 1000000))⟩,
    ⟨33, 3, true, ((mkRat (5371) 40000))⟩,
    ⟨14, 7, true, ((mkRat (216299) 1000000))⟩,
    ⟨36, 8, true, ((mkRat (156191) 200000))⟩,
    ⟨16, 10, true, ((mkRat (311947) 500000))⟩,
    ⟨18, 13, false, ((mkRat (822067) 1000000))⟩,
    ⟨19, 12, true, ((mkRat (26669) 62500))⟩,
    ⟨19, 13, true, ((mkRat (267677) 500000))⟩,
    ⟨22, 7, false, ((mkRat (174341) 500000))⟩,
    ⟨23, 5, true, ((mkRat (109297) 250000))⟩,
    ⟨24, 3, false, ((mkRat (57837) 200000))⟩,
    ⟨24, 4, true, ((mkRat (151703) 1000000))⟩,
    ⟨37, 12, true, ((mkRat (106751) 250000))⟩,
    ⟨25, 6, true, ((mkRat (79917) 125000))⟩,
    ⟨27, 6, false, ((mkRat (397339) 500000))⟩,
    ⟨34, 12, true, ((mkRat (432953) 1000000))⟩,
    ⟨28, 12, false, ((mkRat (14301) 20000))⟩,
    ⟨29, 2, false, ((mkRat (373931) 1000000))⟩,
    ⟨30, 10, false, ((mkRat (174173) 200000))⟩,
    ⟨35, 9, false, ((mkRat (873743) 1000000))⟩],
    [((mkRat (799573) 1000000), (mkRat (47483) 50000)), ((mkRat (451757) 1000000), (mkRat (292511) 500000)), ((mkRat (155213) 1000000), (mkRat (373931) 1000000)), ((mkRat (5371) 40000), (mkRat (57837) 200000)), ((mkRat (151703) 1000000), (mkRat (54857) 250000)), ((mkRat (109297) 250000), (mkRat (551849) 1000000)), ((mkRat (79917) 125000), (mkRat (397339) 500000)), ((mkRat (216299) 1000000), (mkRat (174341) 500000)), ((mkRat (156191) 200000), 1), ((mkRat (41083) 62500), (mkRat (873743) 1000000)), ((mkRat (311947) 500000), (mkRat (174173) 200000)), ((mkRat (799961) 1000000), 1), ((mkRat (432953) 1000000), (mkRat (14301) 20000)), ((mkRat (267677) 500000), (mkRat (822067) 1000000))]⟩⟩

def bittt_node_rmpppmmmmpppmmmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (-5359492769) 20000000000)),
    .box (0, 4, 6) false ((mkRat (-53850239583) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-39044710921) 200000000000)),
    .box (0, 6, 8) true ((mkRat (-103894457983) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-329648479) 1953125000)),
    .box (1, 3, 5) false ((mkRat (-664583587) 6250000000)),
    .box (1, 3, 6) false ((mkRat (764596451) 12500000000)),
    .box (1, 5, 6) true ((mkRat (-3799027999) 125000000000)),
    .box (1, 5, 7) true ((mkRat (-2028109507) 12500000000)),
    .box (1, 5, 8) true ((mkRat (-7730618901) 50000000000)),
    .box (1, 5, 9) true ((mkRat (-76993441) 1562500000)),
    .box (1, 6, 7) true ((mkRat (-118513482447) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-25598406641) 100000000000)),
    .box (1, 6, 9) true ((mkRat (34522317717) 500000000000)),
    .box (1, 8, 9) false ((mkRat (3429720351) 125000000000)),
    .box (2, 4, 5) true ((mkRat (-28563437891) 500000000000)),
    .box (2, 4, 9) false ((mkRat (-3154260649) 500000000000)),
    .box (2, 5, 6) false ((mkRat (-51411522819) 500000000000)),
    .box (2, 5, 7) false ((mkRat (-37079721517) 125000000000)),
    .box (2, 5, 8) false ((mkRat (-10444414797) 40000000000)),
    .box (2, 5, 9) false ((mkRat (-22360616939) 200000000000)),
    .box (2, 6, 8) true ((mkRat (14054806793) 250000000000)),
    .box (2, 6, 9) true ((mkRat (813060297) 50000000000)),
    .box (2, 7, 9) true ((mkRat (53812949607) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-39504922133) 125000000000)),
    .box (3, 5, 8) false ((mkRat (-66407765463) 250000000000)),
    .box (3, 5, 9) false ((mkRat (-2511440581) 100000000000)),
    .box (3, 6, 8) false ((mkRat (-29808048571) 500000000000)),
    .box (3, 6, 9) false ((mkRat (31654705641) 1000000000000)),
    .box (4, 5, 6) true ((mkRat (-79804550479) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-229194526819) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-76841845249) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-36770088891) 250000000000)),
    .box (5, 6, 7) true ((mkRat (-71068527891) 500000000000)),
    .box (5, 6, 8) true ((mkRat (-93179178759) 500000000000)),
    .box (5, 6, 9) true ((mkRat (-1355699397) 40000000000)),
    .box (6, 7, 9) true ((mkRat (6659083293) 500000000000)),
    .box (6, 8, 9) true ((mkRat (6869140697) 100000000000)),
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(3, 6, 9), [], 4, ((4, 6, 9), true)⟩ 8 4 true,
    .capacity ⟨(2, 3, 8), [6], 9, ((2, 8, 9), true)⟩ true ((mkRat (521525099819) 1000000000000))],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (799573) 1000000))),
    (.floor (0, 1, 4) false, ((mkRat (4294506583) 40000000000))),
    (.floor (0, 1, 5) false, ((mkRat (121297622819) 1000000000000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 8) false, ((mkRat (249424398631) 500000000000))),
    (.floor (0, 1, 9) false, ((mkRat (346177529069) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (451757) 1000000))),
    (.floor (0, 2, 5) true, ((mkRat (49375684829) 250000000000))),
    (.floor (0, 2, 6) true, ((mkRat (97714587343) 1000000000000))),
    (.floor (0, 2, 7) true, ((mkRat (18559532831) 62500000000))),
    (.floor (0, 2, 9) true, ((mkRat (120924958489) 500000000000))),
    (.floor (0, 3, 4) true, ((mkRat (178372952753) 200000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 4, 6) false, ((mkRat (53850239583) 100000000000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 5, 6) false, ((mkRat (25374929159) 125000000000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (5282602801) 12500000000))),
    (.floor (1, 2, 4) true, ((mkRat (3756426097) 25000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (21648563113) 40000000000))),
    (.floor (1, 2, 8) true, ((mkRat (249512039489) 500000000000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (460895748281) 1000000000000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 9) true [6], ((mkRat (279) 1000))),
    (.floor (2, 5, 6) false, ((mkRat (51411522819) 500000000000))),
    (.floor (2, 5, 7) false, ((mkRat (37079721517) 125000000000))),
    (.cost (2, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (39504922133) 125000000000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (13889299813) 25000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (47483) 50000))),
    (.cap (0, 2, 4) true .box, ((mkRat (292511) 500000))),
    (.cap (0, 2, 8) true .box, ((mkRat (292511) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (39166350977) 40000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (528302722261) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (150505726317) 200000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (1607245813) 10000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (2279343207) 2500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (30538009469) 40000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (12863306833) 20000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (71853) 100000))),
    (.cap (1, 3, 8) true .box, ((mkRat (3807887857) 5000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (333479680871) 500000000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (414746843581) 1000000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (684684279) 1600000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (521525099819) 1000000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (73659) 100000))),
    (.cap (3, 4, 8) false .box, ((mkRat (62226165633) 100000000000)))], #[⟨.relation (.fan (0, 2, 8) 9), [39, 11, 22], ⟨areaIndex (0, 2, 8), true, ((mkRat (427849) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [54, 39, 22], ⟨areaIndex (0, 2, 9), false, ((mkRat (199511) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [44, 13, 18], ⟨areaIndex (0, 3, 5), true, ((mkRat (388999) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [33, 36, 44], ⟨areaIndex (2, 3, 5), true, ((mkRat (288823) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [23, 2, 25, 0, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (3533) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 5, 6, 7⟩), [73, 38, 33, 37, 66], ⟨areaIndex (2, 5, 6), true, ((mkRat (31809) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [44, 0, 74, 13, 56], ⟨areaIndex (1, 3, 6), true, ((mkRat (45139) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [34, 12, 41, 6, 64], ⟨areaIndex (0, 3, 7), true, ((mkRat (82397) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [35, 12, 43, 6, 64], ⟨areaIndex (0, 3, 9), true, ((mkRat (386049) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [40, 13, 44, 12, 56], ⟨areaIndex (3, 4, 6), true, ((mkRat (212633) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 8⟩), [42, 72, 40, 14, 55], ⟨areaIndex (3, 5, 8), true, ((mkRat (8371) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [80, 13, 44, 14, 56], ⟨areaIndex (3, 6, 8), true, ((mkRat (22639) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 6, 7⟩), [34, 79, 33, 41, 64], ⟨areaIndex (3, 6, 7), true, ((mkRat (127851) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [42, 1, 29, 12, 60], ⟨areaIndex (1, 3, 4), true, ((mkRat (73939) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [46, 1, 29, 17, 60], ⟨areaIndex (1, 4, 7), true, ((mkRat (48809) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 7⟩), [32, 17, 41, 7, 55], ⟨areaIndex (2, 4, 7), true, ((mkRat (14231) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [41, 16, 79, 17, 55], ⟨areaIndex (4, 6, 7), true, ((mkRat (76037) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 2, 9⟩), [39, 4, 27, 22, 54], ⟨areaIndex (1, 8, 9), true, ((mkRat (15863) 100000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [24, 72, 28, 6, 25, 12, 52], ⟨areaIndex (2, 4, 5), true, ((mkRat (31599) 200000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 7), [86, 6, 38, 12, 85, 13, 57], ⟨areaIndex (2, 4, 6), true, ((mkRat (102043) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [23, 15, 73, 1, 25, 12, 53], ⟨areaIndex (1, 3, 5), true, ((mkRat (65491) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [83, 21, 43, 3, 30, 77, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (127897) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 8 9), [70, 91, 39, 0, 22, 23, 71], ⟨areaIndex (1, 3, 8), true, ((mkRat (42199) 100000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 4 6), [89, 2, 16, 25, 9, 28, 53], ⟨areaIndex (1, 5, 6), true, ((mkRat (143453) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 9), [12, 31, 43, 3, 78, 84, 61], ⟨areaIndex (1, 3, 7), true, ((mkRat (57581) 200000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [12, 87, 43, 4, 78, 29, 63], ⟨areaIndex (0, 4, 9), true, ((mkRat (146913) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [92, 8, 14, 25, 4, 73, 52], ⟨areaIndex (2, 5, 8), true, ((mkRat (307441) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 9), [91, 8, 78, 25, 5, 73, 52], ⟨areaIndex (2, 5, 9), true, ((mkRat (21211) 125000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 7), [0, 38, 94, 9, 3, 33, 57], ⟨areaIndex (1, 2, 6), true, ((mkRat (55491) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [12, 38, 41, 9, 17, 33, 57], ⟨areaIndex (2, 4, 6), true, ((mkRat (116107) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 7 8), [45, 9, 20, 33, 14, 38, 57], ⟨areaIndex (2, 6, 8), true, ((mkRat (66161) 500000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [72, 100, 44, 70, 13, 96, 67], ⟨areaIndex (0, 5, 6), true, ((mkRat (28727) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 7), [9, 41, 38, 12, 10, 79, 64], ⟨areaIndex (0, 6, 7), true, ((mkRat (259907) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [70, 43, 39, 12, 22, 32, 69], ⟨areaIndex (0, 2, 9), true, ((mkRat (6653) 25000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [70, 43, 39, 12, 22, 32, 71], ⟨areaIndex (3, 4, 8), true, ((mkRat (207503) 500000))⟩⟩,
    ⟨.relation (.six 3 7 0 2 8 9), [39, 77, 22, 34, 103, 45, 54], ⟨areaIndex (3, 7, 9), true, ((mkRat (152149) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 7), [1, 105, 84, 78, 3, 43, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (3251) 25000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 5), [90, 95, 72, 30, 2, 43, 52], ⟨areaIndex (4, 5, 9), true, ((mkRat (5241) 40000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 9), [106, 101, 78, 93, 5, 44, 52], ⟨areaIndex (5, 6, 9), true, ((mkRat (61843) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [39, 103, 22], ⟨areaIndex (0, 2, 8), true, ((mkRat (11303) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [44, 13, 101], ⟨areaIndex (0, 3, 5), true, ((mkRat (51977) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [82, 13, 102], ⟨areaIndex (0, 3, 7), true, ((mkRat (240379) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [107, 15, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (12681) 40000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [33, 98, 76], ⟨areaIndex (1, 2, 3), true, ((mkRat (3097) 6250))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [33, 99, 79], ⟨areaIndex (2, 3, 4), true, ((mkRat (537847) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [33, 75, 44], ⟨areaIndex (2, 3, 5), true, ((mkRat (78309) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 7)), [33, 38, 82], ⟨areaIndex (2, 3, 7), true, ((mkRat (313851) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 8)), [33, 100, 81], ⟨areaIndex (2, 3, 8), true, ((mkRat (203217) 500000))⟩⟩,
    ⟨.relation (.affine (2, 5, 8, 9)), [39, 97, 48], ⟨areaIndex (2, 5, 8), true, ((mkRat (44461) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 105, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (338149) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 8, 9)), [48, 108, 49], ⟨areaIndex (5, 6, 8), true, ((mkRat (154843) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [51, 25, 8, 2, 12, 83, 114], ⟨areaIndex (3, 4, 5), true, ((mkRat (357559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [52, 90, 110, 2, 17, 84, 119], ⟨areaIndex (4, 5, 7), true, ((mkRat (73213) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [52, 90, 110, 2, 112, 30, 43], ⟨areaIndex (4, 5, 9), true, ((mkRat (154797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [53, 88, 15, 8, 111, 116, 119], ⟨areaIndex (3, 5, 7), true, ((mkRat (36713) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [53, 88, 15, 8, 14, 117, 104], ⟨areaIndex (3, 5, 8), true, ((mkRat (486989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 1, 4, true⟩, [54, 39, 22, 103, 1, 24, 29], ⟨areaIndex (1, 4, 9), true, ((mkRat (20877) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [54, 39, 22, 103, 111, 116, 45], ⟨areaIndex (3, 7, 9), true, ((mkRat (189749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [54, 39, 22, 103, 14, 117], ⟨areaIndex (3, 8, 9), true, ((mkRat (87467) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [55, 121, 15, 110, 55], ⟨areaIndex (3, 4, 5), false, ((mkRat (470343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 4, false⟩, [56, 44, 101, 13, 55, 58], ⟨areaIndex (0, 4, 6), false, ((mkRat (662719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [56, 44, 101, 13, 0, 90], ⟨areaIndex (1, 3, 6), true, ((mkRat (46717) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 2, 4, false⟩, [56, 44, 101, 13, 7, 64, 88], ⟨areaIndex (2, 4, 6), false, ((mkRat (64961) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [56, 44, 101, 13, 12, 121], ⟨areaIndex (3, 4, 6), true, ((mkRat (109971) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [56, 44, 101, 13, 14, 125], ⟨areaIndex (3, 6, 8), true, ((mkRat (41579) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [56, 44, 101, 13, 112, 43, 123], ⟨areaIndex (4, 6, 9), true, ((mkRat (71657) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [62, 127, 31, 106, 29, 104, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (134677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 2, 5, true⟩, [64, 133, 99, 33, 115, 88], ⟨areaIndex (2, 5, 6), true, ((mkRat (131089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 7, false⟩, [65, 44, 137, 33, 116, 124], ⟨areaIndex (3, 6, 7), true, ((mkRat (76349) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 4, true⟩, [66, 138, 38, 33, 7, 12, 17], ⟨areaIndex (0, 4, 6), true, ((mkRat (600049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 8, true⟩, [66, 138, 38, 33, 109, 14, 20], ⟨areaIndex (0, 6, 8), true, ((mkRat (86193) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 1, 2, false⟩, [66, 138, 38, 33, 113, 26], ⟨areaIndex (1, 2, 6), true, ((mkRat (225309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 3, 8, true⟩, [66, 138, 38, 33, 67, 45], ⟨areaIndex (3, 6, 8), false, ((mkRat (34329) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 4, 5, false⟩, [66, 138, 38, 33, 88, 121, 122], ⟨areaIndex (4, 5, 6), true, ((mkRat (230673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 8, 9, false⟩, [66, 138, 38, 33, 39, 128, 50], ⟨areaIndex (6, 8, 9), true, ((mkRat (55403) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 2, false⟩, [67, 134, 100, 33, 6, 109], ⟨areaIndex (0, 2, 6), true, ((mkRat (104219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 2, 5, true⟩, [67, 134, 100, 33, 115, 118], ⟨areaIndex (2, 5, 6), true, ((mkRat (71451) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 4, 8, false⟩, [67, 134, 100, 33, 68, 69], ⟨areaIndex (4, 6, 8), false, ((mkRat (72029) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [69, 136, 128, 43, 44, 143, 120], ⟨areaIndex (5, 6, 9), true, ((mkRat (20511) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 4, false⟩, [147, 144, 136, 135, 130, 60], ⟨areaIndex (0, 4, 9), false, ((mkRat (593101) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [133, 13, 139], ⟨areaIndex (0, 3, 4), true, ((mkRat (912991) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [55, 13, 139], ⟨areaIndex (3, 4, 6), false, ((mkRat (28611) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [130, 143, 15], ⟨areaIndex (0, 5, 6), false, ((mkRat (169523) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [33, 141, 131], ⟨areaIndex (1, 2, 3), true, ((mkRat (505177) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [33, 99, 133], ⟨areaIndex (2, 3, 4), true, ((mkRat (136289) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [33, 146, 44], ⟨areaIndex (2, 3, 5), true, ((mkRat (164451) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [43, 127, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (375749) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 6, 8) 9), [48, 148, 144], ⟨areaIndex (5, 6, 8), true, ((mkRat (183947) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [121, 13, 44, 150, 56], ⟨areaIndex (3, 4, 6), true, ((mkRat (223661) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [43, 1, 126, 150, 149], ⟨areaIndex (1, 3, 4), true, ((mkRat (2219) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [156, 139, 158, 17, 55], ⟨areaIndex (4, 6, 7), true, ((mkRat (388791) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 5⟩), [154, 28, 88, 159, 129], ⟨areaIndex (1, 2, 4), true, ((mkRat (2616) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [90, 15, 28, 110, 129], ⟨areaIndex (0, 1, 5), true, ((mkRat (2094) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [44, 139, 143, 13, 152], ⟨areaIndex (3, 4, 6), true, ((mkRat (113933) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 8⟩), [44, 140, 13, 157, 142], ⟨areaIndex (0, 5, 6), true, ((mkRat (270521) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 3, 4, 7⟩), [33, 160, 38, 163, 132], ⟨areaIndex (3, 6, 7), true, ((mkRat (44141) 250000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [161, 110, 28, 6, 25, 150, 52], ⟨areaIndex (2, 4, 5), true, ((mkRat (10739) 62500))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [153, 15, 155, 1, 25, 150, 53], ⟨areaIndex (1, 3, 5), true, ((mkRat (285803) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 2 3 6 7), [33, 17, 165, 7, 38, 150, 130], ⟨areaIndex (2, 3, 7), true, ((mkRat (345869) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [150, 38, 156, 145, 17, 33, 132], ⟨areaIndex (0, 3, 7), true, ((mkRat (580687) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [150, 38, 156, 145, 17, 33, 57], ⟨areaIndex (2, 4, 6), true, ((mkRat (50127) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [109, 43, 39, 150, 22, 154, 69], ⟨areaIndex (0, 2, 9), true, ((mkRat (142749) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [109, 43, 39, 150, 22, 154, 71], ⟨areaIndex (3, 4, 8), true, ((mkRat (17809) 40000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 4 5), [7, 44, 166, 13, 15, 33, 151], ⟨areaIndex (0, 2, 5), true, ((mkRat (58231) 250000))⟩⟩,
    ⟨.relation (.six 3 7 0 2 8 9), [39, 169, 22, 168, 171, 45, 54], ⟨areaIndex (3, 7, 9), true, ((mkRat (96339) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [159, 50, 172, 31, 29, 174, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (3983) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [25, 173, 162], ⟨areaIndex (0, 1, 2), true, ((mkRat (22997) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [166, 173, 15], ⟨areaIndex (0, 2, 4), true, ((mkRat (124437) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [163, 13, 139], ⟨areaIndex (0, 3, 4), true, ((mkRat (184183) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [44, 13, 164], ⟨areaIndex (0, 3, 5), true, ((mkRat (456521) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [33, 170, 163], ⟨areaIndex (2, 3, 4), true, ((mkRat (571501) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 7)), [33, 38, 165], ⟨areaIndex (2, 3, 7), true, ((mkRat (90641) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 174, 175], ⟨areaIndex (3, 4, 7), true, ((mkRat (385253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [51, 25, 173, 162, 178, 159, 180], ⟨areaIndex (3, 4, 5), true, ((mkRat (396997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 2, false⟩, [52, 167, 179, 162, 176, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (117113) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [53, 166, 15, 184, 169, 181, 182], ⟨areaIndex (3, 5, 7), true, ((mkRat (435711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [55, 183, 15, 179, 55], ⟨areaIndex (0, 3, 5), false, ((mkRat (244581) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [55, 183, 15, 179, 55], ⟨areaIndex (0, 4, 5), false, ((mkRat (125641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 4, false⟩, [186, 44, 164, 13, 55, 187], ⟨areaIndex (0, 4, 6), false, ((mkRat (630729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [186, 44, 164, 13, 169, 185], ⟨areaIndex (3, 6, 7), true, ((mkRat (96619) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 4, true⟩, [66, 189, 38, 33, 177, 178, 17], ⟨areaIndex (0, 4, 6), true, ((mkRat (158091) 250000))⟩⟩]⟩, .interval 190 188⟩

def bittt_node_rmpppmmmmpppmmmpStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (60681) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (309981) 1000000), (mkRat (907) 1000)), ((mkRat (30457) 250000), (mkRat (625609) 1000000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (214001) 500000), (mkRat (441077) 500000)), ((mkRat (183451) 250000), 1), ((mkRat (86217) 250000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (850667) 1000000))]

def bittt_node_rmpppmmmmpppmmmpStage0Facts0 : List SFact := (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))

def bittt_node_rmpppmmmmpppmmmpStage0SignData1 : List SignStep := (bittt_node_rmpppmmmmpppmmmpStage0.signs.drop 0).take 8
def bittt_node_rmpppmmmmpppmmmpStage0Facts1 : List SFact := bittt_node_rmpppmmmmpppmmmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmpStage0Facts0
theorem bittt_node_rmpppmmmmpppmmmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts0 bittt_node_rmpppmmmmpppmmmpStage0SignData1 = some bittt_node_rmpppmmmmpppmmmpStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage0SignData2 : List SignStep := (bittt_node_rmpppmmmmpppmmmpStage0.signs.drop 8).take 8
def bittt_node_rmpppmmmmpppmmmpStage0Facts2 : List SFact := bittt_node_rmpppmmmmpppmmmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmpStage0Facts1
theorem bittt_node_rmpppmmmmpppmmmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts1 bittt_node_rmpppmmmmpppmmmpStage0SignData2 = some bittt_node_rmpppmmmmpppmmmpStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage0SignData3 : List SignStep := (bittt_node_rmpppmmmmpppmmmpStage0.signs.drop 16).take 8
def bittt_node_rmpppmmmmpppmmmpStage0Facts3 : List SFact := bittt_node_rmpppmmmmpppmmmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmpStage0Facts2
theorem bittt_node_rmpppmmmmpppmmmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts2 bittt_node_rmpppmmmmpppmmmpStage0SignData3 = some bittt_node_rmpppmmmmpppmmmpStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage0SignData4 : List SignStep := (bittt_node_rmpppmmmmpppmmmpStage0.signs.drop 24).take 8
def bittt_node_rmpppmmmmpppmmmpStage0Facts4 : List SFact := bittt_node_rmpppmmmmpppmmmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmpStage0Facts3
theorem bittt_node_rmpppmmmmpppmmmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts3 bittt_node_rmpppmmmmpppmmmpStage0SignData4 = some bittt_node_rmpppmmmmpppmmmpStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage0SignData5 : List SignStep := (bittt_node_rmpppmmmmpppmmmpStage0.signs.drop 32).take 8
def bittt_node_rmpppmmmmpppmmmpStage0Facts5 : List SFact := bittt_node_rmpppmmmmpppmmmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmpStage0Facts4
theorem bittt_node_rmpppmmmmpppmmmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts4 bittt_node_rmpppmmmmpppmmmpStage0SignData5 = some bittt_node_rmpppmmmmpppmmmpStage0Facts5 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage0SignData6 : List SignStep := (bittt_node_rmpppmmmmpppmmmpStage0.signs.drop 40).take 2
def bittt_node_rmpppmmmmpppmmmpStage0Facts6 : List SFact := bittt_node_rmpppmmmmpppmmmpStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmpStage0Facts5
theorem bittt_node_rmpppmmmmpppmmmpStage0Signs6_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmpStage0SignData6 = some bittt_node_rmpppmmmmpppmmmpStage0Facts6 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts0 bittt_node_rmpppmmmmpppmmmpStage0.signs = some bittt_node_rmpppmmmmpppmmmpStage0Facts6 := by
  let chunks := bittt_node_rmpppmmmmpppmmmpStage0SignData1 ++ (bittt_node_rmpppmmmmpppmmmpStage0SignData2 ++ (bittt_node_rmpppmmmmpppmmmpStage0SignData3 ++ (bittt_node_rmpppmmmmpppmmmpStage0SignData4 ++ (bittt_node_rmpppmmmmpppmmmpStage0SignData5 ++ (bittt_node_rmpppmmmmpppmmmpStage0SignData6)))))
  have hSteps : chunks = bittt_node_rmpppmmmmpppmmmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts0 steps = some bittt_node_rmpppmmmmpppmmmpStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmpppmmmpStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmpStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmpStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmpStage0Signs4_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmpStage0Signs5_checked (bittt_node_rmpppmmmmpppmmmpStage0Signs6_checked))))))

theorem bittt_node_rmpppmmmmpppmmmpStage0Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Seeds6_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Seeds7_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Seeds8_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpStage0.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Seeds9_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpStage0.area.seeds (72,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Seeds_checked : bittt_node_rmpppmmmmpppmmmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmpStage0Seeds0_checked, bittt_node_rmpppmmmmpppmmmpStage0Seeds1_checked, bittt_node_rmpppmmmmpppmmmpStage0Seeds2_checked, bittt_node_rmpppmmmmpppmmmpStage0Seeds3_checked, bittt_node_rmpppmmmmpppmmmpStage0Seeds4_checked, bittt_node_rmpppmmmmpppmmmpStage0Seeds5_checked, bittt_node_rmpppmmmmpppmmmpStage0Seeds6_checked, bittt_node_rmpppmmmmpppmmmpStage0Seeds7_checked, bittt_node_rmpppmmmmpppmmmpStage0Seeds8_checked, bittt_node_rmpppmmmmpppmmmpStage0Seeds9_checked]

def bittt_node_rmpppmmmmpppmmmpStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (60681) 200000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨29, true, ((mkRat (19016272461) 200000000000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨135, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (279) 1000))⟩,
    ⟨239, true, ((mkRat (279) 1000))⟩,
    ⟨258, true, ((mkRat (279) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (279) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, (1)⟩,
    ⟨13, false, (1)⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨28, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨35, false, ((mkRat (387929837) 500000000))⟩,
    ⟨37, false, ((mkRat (101769149) 125000000))⟩,
    ⟨38, false, ((mkRat (480097907) 500000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (203477557) 250000000))⟩,
    ⟨137, false, ((mkRat (19729) 25000))⟩,
    ⟨234, false, ((mkRat (35430432419) 45350000000))⟩,
    ⟨237, false, ((mkRat (2873590511) 5000000000))⟩,
    ⟨238, false, ((mkRat (685007479) 1000000000))⟩,
    ⟨248, false, ((mkRat (394577) 500000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨358, false, ((mkRat (193735511083) 250000000000))⟩,
    ⟨28, true, ((mkRat (281081) 1000000))⟩,
    ⟨46, false, ((mkRat (805351) 1000000))⟩,
    ⟨25, true, ((mkRat (2941) 31250))⟩,
    ⟨57, true, ((mkRat (55589) 500000))⟩,
    ⟨134, true, ((mkRat (102577) 1000000))⟩,
    ⟨345, true, ((mkRat (53279) 500000))⟩,
    ⟨234, true, ((mkRat (319061) 1000000))⟩,
    ⟨37, true, ((mkRat (83123) 250000))⟩,
    ⟨39, true, ((mkRat (310351) 1000000))⟩,
    ⟨346, true, ((mkRat (28307) 250000))⟩,
    ⟨368, true, ((mkRat (11663) 100000))⟩,
    ⟨134, true, ((mkRat (63819) 500000))⟩,
    ⟨135, true, ((mkRat (129833) 1000000))⟩,
    ⟨139, true, ((mkRat (111487) 1000000))⟩,
    ⟨249, true, ((mkRat (69597) 500000))⟩,
    ⟨157, true, ((mkRat (29651) 200000))⟩,
    ⟨245, true, ((mkRat (57949) 500000))⟩,
    ⟨259, true, ((mkRat (123631) 1000000))⟩,
    ⟨246, true, ((mkRat (331) 1600))⟩,
    ⟨268, true, ((mkRat (15221) 125000))⟩,
    ⟨56, true, ((mkRat (62817) 500000))⟩,
    ⟨29, true, ((mkRat (186867) 1000000))⟩,
    ⟨69, true, ((mkRat (39963) 250000))⟩,
    ⟨67, true, ((mkRat (2642) 15625))⟩,
    ⟨389, true, ((mkRat (120591) 1000000))⟩,
    ⟨28, true, ((mkRat (372867) 1000000))⟩,
    ⟨35, true, ((mkRat (155817) 500000))⟩,
    ⟨37, true, ((mkRat (22193) 62500))⟩,
    ⟨39, true, ((mkRat (86463) 250000))⟩,
    ⟨138, true, ((mkRat (162539) 500000))⟩,
    ⟨234, true, ((mkRat (413103) 1000000))⟩,
    ⟨238, true, ((mkRat (165699) 500000))⟩,
    ⟨258, true, ((mkRat (309631) 1000000))⟩,
    ⟨348, true, ((mkRat (306591) 1000000))⟩,
    ⟨345, true, ((mkRat (44051) 200000))⟩,
    ⟨358, true, ((mkRat (14399) 40000))⟩,
    ⟨359, true, ((mkRat (148861) 1000000))⟩,
    ⟨457, true, ((mkRat (188327) 1000000))⟩,
    ⟨458, true, ((mkRat (34253) 250000))⟩,
    ⟨459, true, ((mkRat (29287) 250000))⟩,
    ⟨379, true, ((mkRat (8417) 62500))⟩,
    ⟨25, true, ((mkRat (1041) 10000))⟩,
    ⟨35, false, ((mkRat (42381) 62500))⟩,
    ⟨45, false, ((mkRat (229731) 500000))⟩,
    ⟨578, true, ((mkRat (33581) 250000))⟩,
    ⟨46, false, ((mkRat (782441) 1000000))⟩,
    ⟨136, true, ((mkRat (112987) 1000000))⟩,
    ⟨346, true, ((mkRat (72573) 500000))⟩,
    ⟨368, true, ((mkRat (144551) 1000000))⟩,
    ⟨469, true, ((mkRat (121821) 1000000))⟩,
    ⟨678, true, ((mkRat (124177) 1000000))⟩,
    ⟨269, true, ((mkRat (13) 125))⟩,
    ⟨256, true, ((mkRat (54649) 500000))⟩,
    ⟨489, true, ((mkRat (118171) 1000000))⟩,
    ⟨56, true, ((mkRat (34707) 250000))⟩,
    ⟨68, true, ((mkRat (5646) 15625))⟩,
    ⟨156, true, ((mkRat (107901) 1000000))⟩,
    ⟨456, true, ((mkRat (28901) 200000))⟩,
    ⟨689, true, ((mkRat (12183) 125000))⟩,
    ⟨468, false, ((mkRat (668969) 1000000))⟩,
    ⟨379, true, ((mkRat (35693) 250000))⟩,
    ⟨679, true, ((mkRat (60209) 500000))⟩,
    ⟨259, true, ((mkRat (167997) 1000000))⟩,
    ⟨569, true, ((mkRat (31461) 250000))⟩,
    ⟨149, true, ((mkRat (24289) 250000))⟩,
    ⟨49, false, ((mkRat (689771) 1000000))⟩,
    ⟨16, false, ((mkRat (794013) 1000000))⟩,
    ⟨24, true, ((mkRat (156499) 500000))⟩,
    ⟨46, false, ((mkRat (150641) 200000))⟩,
    ⟨35, true, ((mkRat (81207) 250000))⟩,
    ⟨48, true, ((mkRat (80753) 250000))⟩,
    ⟨49, true, ((mkRat (75787) 250000))⟩,
    ⟨137, true, ((mkRat (347259) 1000000))⟩,
    ⟨234, true, ((mkRat (445021) 1000000))⟩,
    ⟨235, true, ((mkRat (147649) 500000))⟩,
    ⟨239, true, ((mkRat (29) 100))⟩,
    ⟨258, true, ((mkRat (353997) 1000000))⟩,
    ⟨347, true, ((mkRat (82193) 250000))⟩,
    ⟨348, true, ((mkRat (165881) 500000))⟩,
    ⟨358, true, ((mkRat (90613) 250000))⟩,
    ⟨467, true, ((mkRat (335239) 1000000))⟩,
    ⟨468, true, ((mkRat (21091) 62500))⟩,
    ⟨568, true, ((mkRat (79077) 250000))⟩,
    ⟨15, true, ((mkRat (95577) 1000000))⟩,
    ⟨25, true, ((mkRat (111281) 1000000))⟩,
    ⟨57, true, ((mkRat (16097) 125000))⟩,
    ⟨368, true, ((mkRat (144891) 1000000))⟩,
    ⟨134, true, ((mkRat (133667) 1000000))⟩,
    ⟨135, true, ((mkRat (14549) 100000))⟩,
    ⟨139, true, ((mkRat (23157) 200000))⟩,
    ⟨249, true, ((mkRat (176773) 1000000))⟩,
    ⟨157, true, ((mkRat (166859) 1000000))⟩,
    ⟨245, true, ((mkRat (30069) 250000))⟩,
    ⟨126, true, ((mkRat (198217) 1000000))⟩,
    ⟨246, true, ((mkRat (2657) 12500))⟩,
    ⟨56, true, ((mkRat (19553) 125000))⟩,
    ⟨29, true, ((mkRat (215159) 1000000))⟩,
    ⟨69, true, ((mkRat (7197) 40000))⟩,
    ⟨67, true, ((mkRat (44231) 250000))⟩,
    ⟨389, true, ((mkRat (35239) 250000))⟩,
    ⟨12, true, ((mkRat (149929) 500000))⟩,
    ⟨24, false, ((mkRat (59297) 62500))⟩,
    ⟨24, true, ((mkRat (324557) 1000000))⟩,
    ⟨28, true, ((mkRat (401159) 1000000))⟩,
    ⟨35, true, ((mkRat (42803) 125000))⟩,
    ⟨37, true, ((mkRat (90731) 250000))⟩,
    ⟨39, true, ((mkRat (14637) 40000))⟩,
    ⟨238, true, ((mkRat (359659) 1000000))⟩,
    ⟨348, true, ((mkRat (352127) 1000000))⟩,
    ⟨359, true, ((mkRat (77849) 500000))⟩,
    ⟨25, true, ((mkRat (111567) 1000000))⟩,
    ⟨345, true, ((mkRat (23077) 100000))⟩,
    ⟨457, true, ((mkRat (20383) 100000))⟩,
    ⟨458, true, ((mkRat (76841) 500000))⟩,
    ⟨459, true, ((mkRat (128117) 1000000))⟩,
    ⟨358, true, ((mkRat (79241) 200000))⟩,
    ⟨25, true, ((mkRat (12083) 100000))⟩,
    ⟨25, false, ((mkRat (676647) 1000000))⟩,
    ⟨35, false, ((mkRat (667581) 1000000))⟩,
    ⟨345, false, ((mkRat (555927) 1000000))⟩,
    ⟨578, true, ((mkRat (136297) 1000000))⟩,
    ⟨26, false, ((mkRat (518129) 1000000))⟩,
    ⟨136, true, ((mkRat (29237) 250000))⟩,
    ⟨346, true, ((mkRat (148897) 1000000))⟩,
    ⟨368, true, ((mkRat (243) 1600))⟩,
    ⟨469, true, ((mkRat (127167) 1000000))⟩,
    ⟨678, true, ((mkRat (124943) 1000000))⟩,
    ⟨269, true, ((mkRat (104549) 1000000))⟩,
    ⟨256, true, ((mkRat (110677) 1000000))⟩,
    ⟨489, true, ((mkRat (123537) 1000000))⟩,
    ⟨56, true, ((mkRat (157973) 1000000))⟩,
    ⟨156, true, ((mkRat (22689) 200000))⟩,
    ⟨456, true, ((mkRat (37919) 250000))⟩,
    ⟨689, true, ((mkRat (2519) 25000))⟩,
    ⟨379, true, ((mkRat (74951) 500000))⟩,
    ⟨679, true, ((mkRat (64351) 500000))⟩,
    ⟨259, true, ((mkRat (180851) 1000000))⟩,
    ⟨569, true, ((mkRat (133569) 1000000))⟩,
    ⟨149, true, ((mkRat (2447) 25000))⟩,
    ⟨49, false, ((mkRat (680109) 1000000))⟩,
    ⟨24, false, ((mkRat (463169) 500000))⟩,
    ⟨16, false, ((mkRat (197513) 250000))⟩,
    ⟨24, true, ((mkRat (167053) 500000))⟩,
    ⟨46, false, ((mkRat (374727) 500000))⟩,
    ⟨35, true, ((mkRat (343973) 1000000))⟩,
    ⟨48, true, ((mkRat (169841) 500000))⟩,
    ⟨49, true, ((mkRat (314117) 1000000))⟩,
    ⟨68, true, ((mkRat (74737) 200000))⟩,
    ⟨123, true, ((mkRat (81633) 200000))⟩,
    ⟨137, true, ((mkRat (358687) 1000000))⟩,
    ⟨234, true, ((mkRat (454457) 1000000))⟩,
    ⟨235, true, ((mkRat (296677) 1000000))⟩,
    ⟨238, true, ((mkRat (366643) 1000000))⟩,
    ⟨239, true, ((mkRat (290549) 1000000))⟩,
    ⟨258, true, ((mkRat (366851) 1000000))⟩,
    ⟨347, true, ((mkRat (167951) 500000))⟩,
    ⟨348, true, ((mkRat (357493) 1000000))⟩,
    ⟨467, true, ((mkRat (348869) 1000000))⟩,
    ⟨468, true, ((mkRat (43933) 125000))⟩,
    ⟨568, true, ((mkRat (327329) 1000000))⟩,
    ⟨15, true, ((mkRat (97373) 1000000))⟩,
    ⟨25, true, ((mkRat (2493) 20000))⟩,
    ⟨57, true, ((mkRat (135097) 1000000))⟩,
    ⟨367, true, ((mkRat (93157) 1000000))⟩,
    ⟨134, true, ((mkRat (136607) 1000000))⟩,
    ⟨124, true, ((mkRat (5279) 50000))⟩,
    ⟨245, true, ((mkRat (15363) 125000))⟩,
    ⟨256, true, ((mkRat (13857) 125000))⟩,
    ⟨135, true, ((mkRat (154899) 1000000))⟩,
    ⟨139, true, ((mkRat (117133) 1000000))⟩,
    ⟨249, true, ((mkRat (23207) 125000))⟩,
    ⟨157, true, ((mkRat (175477) 1000000))⟩,
    ⟨126, true, ((mkRat (99761) 500000))⟩,
    ⟨246, true, ((mkRat (1707) 8000))⟩,
    ⟨56, true, ((mkRat (82707) 500000))⟩,
    ⟨29, true, ((mkRat (220061) 1000000))⟩,
    ⟨69, true, ((mkRat (1487) 8000))⟩,
    ⟨67, true, ((mkRat (181127) 1000000))⟩,
    ⟨389, true, ((mkRat (73239) 500000))⟩,
    ⟨12, false, ((mkRat (994257) 1000000))⟩,
    ⟨24, true, ((mkRat (170277) 500000))⟩,
    ⟨28, true, ((mkRat (406061) 1000000))⟩,
    ⟨35, true, ((mkRat (175707) 500000))⟩,
    ⟨39, true, ((mkRat (119) 320))⟩,
    ⟨235, true, ((mkRat (37107) 125000))⟩,
    ⟨237, true, ((mkRat (279157) 1000000))⟩,
    ⟨348, true, ((mkRat (72603) 200000))⟩,
    ⟨359, true, ((mkRat (19743) 125000))⟩,
    ⟨345, true, ((mkRat (59711) 250000))⟩,
    ⟨457, true, ((mkRat (105417) 500000))⟩,
    ⟨458, true, ((mkRat (40069) 250000))⟩,
    ⟨459, true, ((mkRat (132539) 1000000))⟩,
    ⟨358, true, ((mkRat (407293) 1000000))⟩,
    ⟨25, true, ((mkRat (32361) 250000))⟩,
    ⟨25, false, ((mkRat (654009) 1000000))⟩,
    ⟨35, false, ((mkRat (659507) 1000000))⟩,
    ⟨345, false, ((mkRat (546937) 1000000))⟩,
    ⟨578, true, ((mkRat (34453) 250000))⟩,
    ⟨26, false, ((mkRat (498683) 1000000))⟩,
    ⟨136, true, ((mkRat (119707) 1000000))⟩,
    ⟨246, false, ((mkRat (495573) 1000000))⟩,
    ⟨346, true, ((mkRat (75929) 500000))⟩,
    ⟨368, true, ((mkRat (77649) 500000))⟩,
    ⟨469, true, ((mkRat (32439) 250000))⟩,
    ⟨678, true, ((mkRat (125547) 1000000))⟩,
    ⟨269, true, ((mkRat (26157) 250000))⟩,
    ⟨256, true, ((mkRat (2221) 20000))⟩,
    ⟨489, true, ((mkRat (6241) 50000))⟩,
    ⟨367, true, ((mkRat (18849) 200000))⟩,
    ⟨56, true, ((mkRat (166277) 1000000))⟩,
    ⟨156, true, ((mkRat (58181) 500000))⟩,
    ⟨456, true, ((mkRat (155893) 1000000))⟩,
    ⟨689, true, ((mkRat (101653) 1000000))⟩,
    ⟨379, true, ((mkRat (151069) 1000000))⟩,
    ⟨679, true, ((mkRat (13081) 100000))⟩,
    ⟨259, true, ((mkRat (36987) 200000))⟩,
    ⟨569, true, ((mkRat (136317) 1000000))⟩,
    ⟨149, true, ((mkRat (98233) 1000000))⟩,
    ⟨24, false, ((mkRat (913841) 1000000))⟩,
    ⟨16, false, ((mkRat (787293) 1000000))⟩,
    ⟨24, true, ((mkRat (86337) 250000))⟩,
    ⟨46, false, ((mkRat (746493) 1000000))⟩,
    ⟨35, true, ((mkRat (352277) 1000000))⟩,
    ⟨37, true, ((mkRat (92093) 250000))⟩,
    ⟨48, true, ((mkRat (86569) 250000))⟩,
    ⟨49, true, ((mkRat (318539) 1000000))⟩,
    ⟨68, true, ((mkRat (23783) 62500))⟩,
    ⟨123, true, ((mkRat (412229) 1000000))⟩,
    ⟨137, true, ((mkRat (180601) 500000))⟩,
    ⟨234, true, ((mkRat (458233) 1000000))⟩,
    ⟨235, true, ((mkRat (5941) 20000))⟩,
    ⟨238, true, ((mkRat (185033) 500000))⟩,
    ⟨239, true, ((mkRat (72657) 250000))⟩,
    ⟨258, true, ((mkRat (74187) 200000))⟩,
    ⟨347, true, ((mkRat (337069) 1000000))⟩,
    ⟨348, true, ((mkRat (182149) 500000))⟩,
    ⟨467, true, ((mkRat (176783) 500000))⟩,
    ⟨468, true, ((mkRat (356229) 1000000))⟩,
    ⟨568, true, ((mkRat (33097) 100000))⟩,
    ⟨15, true, ((mkRat (12269) 125000))⟩,
    ⟨25, true, ((mkRat (32861) 250000))⟩,
    ⟨57, true, ((mkRat (69019) 500000))⟩,
    ⟨134, true, ((mkRat (17173) 125000))⟩,
    ⟨124, true, ((mkRat (27197) 250000))⟩,
    ⟨367, true, ((mkRat (1482) 15625))⟩,
    ⟨245, true, ((mkRat (124911) 1000000))⟩,
    ⟨256, true, ((mkRat (112657) 1000000))⟩,
    ⟨135, true, ((mkRat (157469) 1000000))⟩,
    ⟨139, true, ((mkRat (117897) 1000000))⟩,
    ⟨249, true, ((mkRat (4713) 25000))⟩,
    ⟨157, true, ((mkRat (178167) 1000000))⟩,
    ⟨126, true, ((mkRat (199809) 1000000))⟩,
    ⟨246, true, ((mkRat (53377) 250000))⟩,
    ⟨56, true, ((mkRat (16811) 100000))⟩,
    ⟨29, true, ((mkRat (55297) 250000))⟩,
    ⟨69, true, ((mkRat (94097) 500000))⟩,
    ⟨67, true, ((mkRat (91887) 500000))⟩,
    ⟨389, true, ((mkRat (14859) 100000))⟩,
    ⟨12, false, ((mkRat (990193) 1000000))⟩,
    ⟨24, true, ((mkRat (69871) 200000))⟩,
    ⟨28, true, ((mkRat (101797) 250000))⟩,
    ⟨35, true, ((mkRat (35411) 100000))⟩,
    ⟨37, true, ((mkRat (185811) 500000))⟩,
    ⟨39, true, ((mkRat (187097) 500000))⟩,
    ⟨235, true, ((mkRat (298657) 1000000))⟩,
    ⟨237, true, ((mkRat (17553) 62500))⟩,
    ⟨348, true, ((mkRat (36641) 100000))⟩,
    ⟨359, true, ((mkRat (15909) 100000))⟩,
    ⟨15, false, ((mkRat (488421) 1000000))⟩,
    ⟨345, true, ((mkRat (60687) 250000))⟩,
    ⟨457, true, ((mkRat (26789) 125000))⟩,
    ⟨458, true, ((mkRat (163251) 1000000))⟩,
    ⟨459, true, ((mkRat (33681) 250000))⟩,
    ⟨357, true, ((mkRat (150671) 500000))⟩,
    ⟨358, true, ((mkRat (411559) 1000000))⟩,
    ⟨25, true, ((mkRat (133513) 1000000))⟩,
    ⟨25, false, ((mkRat (40131) 62500))⟩,
    ⟨35, false, ((mkRat (655603) 1000000))⟩,
    ⟨345, false, ((mkRat (544241) 1000000))⟩,
    ⟨578, true, ((mkRat (27709) 200000))⟩,
    ⟨16, false, ((mkRat (785577) 1000000))⟩,
    ⟨26, false, ((mkRat (97911) 200000))⟩,
    ⟨136, true, ((mkRat (7549) 62500))⟩,
    ⟨246, false, ((mkRat (492339) 1000000))⟩,
    ⟨346, true, ((mkRat (38329) 250000))⟩,
    ⟨367, true, ((mkRat (47731) 500000))⟩,
    ⟨368, true, ((mkRat (39207) 250000))⟩,
    ⟨469, true, ((mkRat (4091) 31250))⟩,
    ⟨678, true, ((mkRat (25169) 200000))⟩,
    ⟨269, true, ((mkRat (327) 3125))⟩,
    ⟨489, true, ((mkRat (6261) 50000))⟩,
    ⟨56, true, ((mkRat (169941) 1000000))⟩,
    ⟨156, true, ((mkRat (117213) 1000000))⟩,
    ⟨456, true, ((mkRat (31689) 200000))⟩,
    ⟨689, true, ((mkRat (20399) 200000))⟩,
    ⟨379, true, ((mkRat (151569) 1000000))⟩,
    ⟨679, true, ((mkRat (131553) 1000000))⟩,
    ⟨259, true, ((mkRat (187273) 1000000))⟩,
    ⟨569, true, ((mkRat (27501) 200000))⟩,
    ⟨149, true, ((mkRat (49163) 500000))⟩,
    ⟨24, false, ((mkRat (906591) 1000000))⟩,
    ⟨24, true, ((mkRat (5491) 15625))⟩,
    ⟨46, false, ((mkRat (149007) 200000))⟩,
    ⟨35, true, ((mkRat (355941) 1000000))⟩,
    ⟨37, true, ((mkRat (93059) 250000))⟩,
    ⟨48, true, ((mkRat (349251) 1000000))⟩,
    ⟨49, true, ((mkRat (80181) 250000))⟩,
    ⟨68, true, ((mkRat (383189) 1000000))⟩,
    ⟨123, true, ((mkRat (413593) 1000000))⟩,
    ⟨137, true, ((mkRat (181233) 500000))⟩,
    ⟨234, true, ((mkRat (28739) 62500))⟩,
    ⟨238, true, ((mkRat (92899) 250000))⟩,
    ⟨239, true, ((mkRat (3633) 12500))⟩,
    ⟨258, true, ((mkRat (373273) 1000000))⟩,
    ⟨347, true, ((mkRat (337569) 1000000))⟩,
    ⟨348, true, ((mkRat (36681) 100000))⟩,
    ⟨467, true, ((mkRat (71093) 200000))⟩,
    ⟨468, true, ((mkRat (358127) 1000000))⟩,
    ⟨568, true, ((mkRat (133) 400))⟩,
    ⟨15, true, ((mkRat (1539) 15625))⟩,
    ⟨25, true, ((mkRat (134901) 1000000))⟩,
    ⟨57, true, ((mkRat (139477) 1000000))⟩,
    ⟨134, true, ((mkRat (17209) 125000))⟩,
    ⟨124, true, ((mkRat (27543) 250000))⟩,
    ⟨367, true, ((mkRat (19221) 200000))⟩,
    ⟨245, true, ((mkRat (125803) 1000000))⟩,
    ⟨256, true, ((mkRat (14187) 125000))⟩,
    ⟨135, true, ((mkRat (159033) 1000000))⟩,
    ⟨139, true, ((mkRat (23671) 200000))⟩,
    ⟨249, true, ((mkRat (23711) 125000))⟩,
    ⟨157, true, ((mkRat (179791) 1000000))⟩,
    ⟨126, true, ((mkRat (99977) 500000))⟩,
    ⟨246, true, ((mkRat (42713) 200000))⟩,
    ⟨29, true, ((mkRat (221541) 1000000))⟩,
    ⟨69, true, ((mkRat (18913) 100000))⟩,
    ⟨67, true, ((mkRat (185303) 1000000))⟩,
    ⟨389, true, ((mkRat (74749) 500000))⟩,
    ⟨12, false, ((mkRat (988829) 1000000))⟩,
    ⟨15, false, ((mkRat (242513) 500000))⟩,
    ⟨24, true, ((mkRat (44213) 125000))⟩,
    ⟨28, true, ((mkRat (407541) 1000000))⟩,
    ⟨345, false, ((mkRat (54241) 100000))⟩,
    ⟨37, true, ((mkRat (46801) 125000))⟩,
    ⟨39, true, ((mkRat (37513) 100000))⟩,
    ⟨235, true, ((mkRat (37437) 125000))⟩,
    ⟨237, true, ((mkRat (56421) 200000))⟩,
    ⟨348, true, ((mkRat (183859) 500000))⟩,
    ⟨359, true, ((mkRat (31933) 200000))⟩,
    ⟨345, true, ((mkRat (48827) 200000))⟩,
    ⟨457, true, ((mkRat (10779) 50000))⟩,
    ⟨458, true, ((mkRat (6579) 40000))⟩,
    ⟨459, true, ((mkRat (67797) 500000))⟩,
    ⟨357, true, ((mkRat (151583) 500000))⟩,
    ⟨358, true, ((mkRat (25837) 62500))⟩,
    ⟨25, true, ((mkRat (3393) 25000))⟩,
    ⟨25, false, ((mkRat (636033) 1000000))⟩,
    ⟨35, false, ((mkRat (81777) 125000))⟩,
    ⟨578, true, ((mkRat (27761) 200000))⟩,
    ⟨16, false, ((mkRat (2452) 3125))⟩,
    ⟨26, false, ((mkRat (96987) 200000))⟩,
    ⟨136, true, ((mkRat (60631) 500000))⟩,
    ⟨246, false, ((mkRat (490981) 1000000))⟩,
    ⟨346, true, ((mkRat (76919) 500000))⟩,
    ⟨367, true, ((mkRat (301) 3125))⟩,
    ⟨368, true, ((mkRat (157421) 1000000))⟩,
    ⟨469, true, ((mkRat (131427) 1000000))⟩,
    ⟨678, true, ((mkRat (1968) 15625))⟩,
    ⟨269, true, ((mkRat (52323) 500000))⟩,
    ⟨489, true, ((mkRat (62687) 500000))⟩,
    ⟨56, true, ((mkRat (171963) 1000000))⟩,
    ⟨156, true, ((mkRat (117729) 1000000))⟩,
    ⟨456, true, ((mkRat (79739) 500000))⟩,
    ⟨689, true, ((mkRat (51071) 500000))⟩,
    ⟨379, true, ((mkRat (30373) 200000))⟩,
    ⟨679, true, ((mkRat (131851) 1000000))⟩,
    ⟨259, true, ((mkRat (188381) 1000000))⟩,
    ⟨569, true, ((mkRat (138003) 1000000))⟩,
    ⟨149, true, ((mkRat (98361) 1000000))⟩,
    ⟨24, false, ((mkRat (902993) 1000000))⟩,
    ⟨24, true, ((mkRat (354523) 1000000))⟩,
    ⟨46, false, ((mkRat (744513) 1000000))⟩,
    ⟨35, true, ((mkRat (357963) 1000000))⟩,
    ⟨37, true, ((mkRat (374623) 1000000))⟩,
    ⟨48, true, ((mkRat (14019) 40000))⟩,
    ⟨49, true, ((mkRat (160797) 500000))⟩,
    ⟨68, true, ((mkRat (24017) 62500))⟩,
    ⟨123, true, ((mkRat (51777) 125000))⟩,
    ⟨137, true, ((mkRat (18161) 50000))⟩,
    ⟨234, true, ((mkRat (460403) 1000000))⟩,
    ⟨238, true, ((mkRat (372189) 1000000))⟩,
    ⟨239, true, ((mkRat (145323) 500000))⟩,
    ⟨258, true, ((mkRat (374381) 1000000))⟩,
    ⟨347, true, ((mkRat (67573) 200000))⟩,
    ⟨348, true, ((mkRat (5748) 15625))⟩,
    ⟨467, true, ((mkRat (178139) 500000))⟩,
    ⟨468, true, ((mkRat (358943) 1000000))⟩,
    ⟨568, true, ((mkRat (66629) 200000))⟩,
    ⟨15, true, ((mkRat (49343) 500000))⟩,
    ⟨25, true, ((mkRat (136737) 1000000))⟩,
    ⟨57, true, ((mkRat (28059) 200000))⟩,
    ⟨134, true, ((mkRat (137793) 1000000))⟩,
    ⟨124, true, ((mkRat (55449) 500000))⟩,
    ⟨367, true, ((mkRat (6039) 62500))⟩,
    ⟨245, true, ((mkRat (25257) 200000))⟩,
    ⟨256, true, ((mkRat (56961) 500000))⟩,
    ⟨135, true, ((mkRat (79909) 500000))⟩,
    ⟨139, true, ((mkRat (3707) 31250))⟩,
    ⟨249, true, ((mkRat (190151) 1000000))⟩,
    ⟨157, true, ((mkRat (90329) 500000))⟩,
    ⟨126, true, ((mkRat (5001) 25000))⟩,
    ⟨246, true, ((mkRat (213599) 1000000))⟩,
    ⟨29, true, ((mkRat (221663) 1000000))⟩,
    ⟨69, true, ((mkRat (189511) 1000000))⟩,
    ⟨67, true, ((mkRat (5813) 31250))⟩,
    ⟨389, true, ((mkRat (149853) 1000000))⟩,
    ⟨12, false, ((mkRat (494103) 500000))⟩,
    ⟨15, false, ((mkRat (482219) 1000000))⟩,
    ⟨24, true, ((mkRat (178011) 500000))⟩,
    ⟨28, true, ((mkRat (407663) 1000000))⟩,
    ⟨345, false, ((mkRat (135097) 250000))⟩,
    ⟨37, true, ((mkRat (9391) 25000))⟩,
    ⟨39, true, ((mkRat (375511) 1000000))⟩,
    ⟨235, true, ((mkRat (149961) 500000))⟩,
    ⟨237, true, ((mkRat (4416) 15625))⟩,
    ⟨348, true, ((mkRat (368227) 1000000))⟩,
    ⟨359, true, ((mkRat (79989) 500000))⟩,
    ⟨345, true, ((mkRat (3061) 12500))⟩,
    ⟨457, true, ((mkRat (6759) 31250))⟩,
    ⟨458, true, ((mkRat (4127) 25000))⟩,
    ⟨459, true, ((mkRat (68007) 500000))⟩,
    ⟨357, true, ((mkRat (303997) 1000000))⟩,
    ⟨358, true, ((mkRat (207097) 500000))⟩,
    ⟨25, true, ((mkRat (137279) 1000000))⟩,
    ⟨25, false, ((mkRat (31649) 50000))⟩,
    ⟨35, false, ((mkRat (653471) 1000000))⟩,
    ⟨578, true, ((mkRat (27789) 200000))⟩,
    ⟨16, false, ((mkRat (156799) 200000))⟩,
    ⟨26, false, ((mkRat (30139) 62500))⟩,
    ⟨136, true, ((mkRat (15189) 125000))⟩,
    ⟨246, false, ((mkRat (122563) 250000))⟩,
    ⟨346, true, ((mkRat (3853) 25000))⟩,
    ⟨367, true, ((mkRat (96723) 1000000))⟩,
    ⟨368, true, ((mkRat (78857) 500000))⟩,
    ⟨469, true, ((mkRat (65827) 500000))⟩,
    ⟨678, true, ((mkRat (126009) 1000000))⟩,
    ⟨269, true, ((mkRat (104649) 1000000))⟩,
    ⟨489, true, ((mkRat (62717) 500000))⟩,
    ⟨56, true, ((mkRat (173477) 1000000))⟩,
    ⟨156, true, ((mkRat (117997) 1000000))⟩,
    ⟨456, true, ((mkRat (4001) 25000))⟩,
    ⟨689, true, ((mkRat (102199) 1000000))⟩,
    ⟨379, true, ((mkRat (151997) 1000000))⟩,
    ⟨679, true, ((mkRat (6599) 50000))⟩,
    ⟨259, true, ((mkRat (188949) 1000000))⟩,
    ⟨569, true, ((mkRat (138237) 1000000))⟩,
    ⟨149, true, ((mkRat (787) 8000))⟩,
    ⟨24, false, ((mkRat (225323) 250000))⟩,
    ⟨24, true, ((mkRat (89141) 250000))⟩,
    ⟨46, false, ((mkRat (744231) 1000000))⟩,
    ⟨35, true, ((mkRat (359477) 1000000))⟩,
    ⟨37, true, ((mkRat (375739) 1000000))⟩,
    ⟨48, true, ((mkRat (8777) 25000))⟩,
    ⟨49, true, ((mkRat (161007) 500000))⟩,
    ⟨68, true, ((mkRat (38471) 100000))⟩,
    ⟨123, true, ((mkRat (51819) 125000))⟩,
    ⟨137, true, ((mkRat (363621) 1000000))⟩,
    ⟨234, true, ((mkRat (460719) 1000000))⟩,
    ⟨238, true, ((mkRat (186241) 500000))⟩,
    ⟨239, true, ((mkRat (290649) 1000000))⟩,
    ⟨258, true, ((mkRat (374949) 1000000))⟩,
    ⟨347, true, ((mkRat (337997) 1000000))⟩,
    ⟨348, true, ((mkRat (368287) 1000000))⟩,
    ⟨467, true, ((mkRat (178317) 500000))⟩,
    ⟨468, true, ((mkRat (359287) 1000000))⟩,
    ⟨568, true, ((mkRat (83359) 250000))⟩,
    ⟨15, true, ((mkRat (24707) 250000))⟩,
    ⟨25, true, ((mkRat (138019) 1000000))⟩,
    ⟨57, true, ((mkRat (140843) 1000000))⟩,
    ⟨134, true, ((mkRat (1723) 12500))⟩,
    ⟨124, true, ((mkRat (111501) 1000000))⟩,
    ⟨367, true, ((mkRat (96889) 1000000))⟩,
    ⟨245, true, ((mkRat (12667) 100000))⟩,
    ⟨256, true, ((mkRat (57099) 500000))⟩,
    ⟨135, true, ((mkRat (80099) 500000))⟩,
    ⟨139, true, ((mkRat (29687) 250000))⟩,
    ⟨249, true, ((mkRat (95189) 500000))⟩,
    ⟨157, true, ((mkRat (18109) 100000))⟩,
    ⟨126, true, ((mkRat (100043) 500000))⟩,
    ⟨246, true, ((mkRat (106807) 500000))⟩,
    ⟨29, true, ((mkRat (221719) 1000000))⟩,
    ⟨69, true, ((mkRat (189671) 1000000))⟩,
    ⟨67, true, ((mkRat (2913) 15625))⟩,
    ⟨389, true, ((mkRat (2344) 15625))⟩,
    ⟨12, false, ((mkRat (98787) 100000))⟩,
    ⟨15, false, ((mkRat (19213) 40000))⟩,
    ⟨24, true, ((mkRat (357689) 1000000))⟩,
    ⟨28, true, ((mkRat (407719) 1000000))⟩,
    ⟨345, false, ((mkRat (269437) 500000))⟩,
    ⟨37, true, ((mkRat (376321) 1000000))⟩,
    ⟨39, true, ((mkRat (375671) 1000000))⟩,
    ⟨235, true, ((mkRat (150099) 500000))⟩,
    ⟨237, true, ((mkRat (282889) 1000000))⟩,
    ⟨348, true, ((mkRat (7369) 20000))⟩,
    ⟨359, true, ((mkRat (40033) 250000))⟩,
    ⟨345, true, ((mkRat (1533) 6250))⟩,
    ⟨457, true, ((mkRat (216687) 1000000))⟩,
    ⟨458, true, ((mkRat (16541) 100000))⟩,
    ⟨459, true, ((mkRat (136229) 1000000))⟩,
    ⟨357, true, ((mkRat (304459) 1000000))⟩,
    ⟨358, true, ((mkRat (414619) 1000000))⟩,
    ⟨25, true, ((mkRat (138427) 1000000))⟩,
    ⟨25, false, ((mkRat (126299) 200000))⟩,
    ⟨35, false, ((mkRat (653071) 1000000))⟩,
    ⟨578, true, ((mkRat (6951) 50000))⟩,
    ⟨16, false, ((mkRat (783593) 1000000))⟩,
    ⟨26, false, ((mkRat (480719) 1000000))⟩,
    ⟨136, true, ((mkRat (121641) 1000000))⟩,
    ⟨246, false, ((mkRat (489781) 1000000))⟩,
    ⟨346, true, ((mkRat (154271) 1000000))⟩,
    ⟨367, true, ((mkRat (19389) 200000))⟩,
    ⟨368, true, ((mkRat (157871) 1000000))⟩,
    ⟨469, true, ((mkRat (16471) 125000))⟩,
    ⟨678, true, ((mkRat (3151) 25000))⟩,
    ⟨269, true, ((mkRat (104651) 1000000))⟩,
    ⟨489, true, ((mkRat (6273) 50000))⟩,
    ⟨56, true, ((mkRat (174587) 1000000))⟩,
    ⟨156, true, ((mkRat (7383) 62500))⟩,
    ⟨456, true, ((mkRat (160429) 1000000))⟩,
    ⟨689, true, ((mkRat (51113) 500000))⟩,
    ⟨379, true, ((mkRat (7603) 50000))⟩,
    ⟨679, true, ((mkRat (132039) 1000000))⟩,
    ⟨259, true, ((mkRat (37869) 200000))⟩,
    ⟨569, true, ((mkRat (34593) 250000))⟩,
    ⟨149, true, ((mkRat (98381) 1000000))⟩,
    ⟨24, false, ((mkRat (900359) 1000000))⟩,
    ⟨24, true, ((mkRat (358097) 1000000))⟩,
    ⟨46, false, ((mkRat (9301) 12500))⟩,
    ⟨35, true, ((mkRat (360587) 1000000))⟩,
    ⟨37, true, ((mkRat (376377) 1000000))⟩,
    ⟨48, true, ((mkRat (35141) 100000))⟩,
    ⟨49, true, ((mkRat (322229) 1000000))⟩,
    ⟨68, true, ((mkRat (384897) 1000000))⟩,
    ⟨123, true, ((mkRat (414727) 1000000))⟩,
    ⟨137, true, ((mkRat (11369) 31250))⟩,
    ⟨234, true, ((mkRat (92177) 200000))⟩,
    ⟨238, true, ((mkRat (372639) 1000000))⟩,
    ⟨239, true, ((mkRat (290651) 1000000))⟩,
    ⟨258, true, ((mkRat (75069) 200000))⟩,
    ⟨347, true, ((mkRat (16903) 50000))⟩,
    ⟨348, true, ((mkRat (92119) 250000))⟩,
    ⟨467, true, ((mkRat (356807) 1000000))⟩,
    ⟨468, true, ((mkRat (179727) 500000))⟩,
    ⟨568, true, ((mkRat (166799) 500000))⟩,
    ⟨15, true, ((mkRat (24733) 250000))⟩,
    ⟨25, true, ((mkRat (4343) 31250))⟩,
    ⟨57, true, ((mkRat (35307) 250000))⟩,
    ⟨134, true, ((mkRat (68931) 500000))⟩,
    ⟨124, true, ((mkRat (55973) 500000))⟩,
    ⟨367, true, ((mkRat (97043) 1000000))⟩,
    ⟨245, true, ((mkRat (63477) 500000))⟩,
    ⟨256, true, ((mkRat (14299) 125000))⟩,
    ⟨135, true, ((mkRat (16041) 100000))⟩,
    ⟨139, true, ((mkRat (59409) 500000))⟩,
    ⟨249, true, ((mkRat (381) 2000))⟩,
    ⟨157, true, ((mkRat (9067) 50000))⟩,
    ⟨126, true, ((mkRat (200107) 1000000))⟩,
    ⟨246, true, ((mkRat (213621) 1000000))⟩,
    ⟨29, true, ((mkRat (55437) 250000))⟩,
    ⟨69, true, ((mkRat (189747) 1000000))⟩,
    ⟨67, true, ((mkRat (186713) 1000000))⟩,
    ⟨389, true, ((mkRat (150099) 1000000))⟩,
    ⟨12, false, ((mkRat (197539) 200000))⟩,
    ⟨15, false, ((mkRat (479003) 1000000))⟩,
    ⟨24, true, ((mkRat (35893) 100000))⟩,
    ⟨28, true, ((mkRat (101937) 250000))⟩,
    ⟨345, false, ((mkRat (134441) 250000))⟩,
    ⟨37, true, ((mkRat (94189) 250000))⟩,
    ⟨39, true, ((mkRat (375747) 1000000))⟩,
    ⟨235, true, ((mkRat (37549) 125000))⟩,
    ⟨237, true, ((mkRat (283043) 1000000))⟩,
    ⟨348, true, ((mkRat (368559) 1000000))⟩,
    ⟨359, true, ((mkRat (160221) 1000000))⟩,
    ⟨345, true, ((mkRat (245489) 1000000))⟩,
    ⟨458, true, ((mkRat (41399) 250000))⟩,
    ⟨459, true, ((mkRat (136341) 1000000))⟩,
    ⟨357, true, ((mkRat (304749) 1000000))⟩,
    ⟨358, true, ((mkRat (103717) 250000))⟩,
    ⟨25, true, ((mkRat (139279) 1000000))⟩,
    ⟨25, false, ((mkRat (630691) 1000000))⟩,
    ⟨35, false, ((mkRat (326431) 500000))⟩,
    ⟨578, true, ((mkRat (139059) 1000000))⟩,
    ⟨16, false, ((mkRat (156667) 200000))⟩,
    ⟨26, false, ((mkRat (239903) 500000))⟩,
    ⟨136, true, ((mkRat (12171) 100000))⟩,
    ⟨246, false, ((mkRat (489471) 1000000))⟩,
    ⟨346, true, ((mkRat (3087) 20000))⟩,
    ⟨367, true, ((mkRat (2427) 25000))⟩,
    ⟨368, true, ((mkRat (157957) 1000000))⟩,
    ⟨469, true, ((mkRat (131827) 1000000))⟩,
    ⟨678, true, ((mkRat (15757) 125000))⟩,
    ⟨489, true, ((mkRat (125473) 1000000))⟩,
    ⟨56, true, ((mkRat (87703) 500000))⟩,
    ⟨156, true, ((mkRat (118203) 1000000))⟩,
    ⟨689, true, ((mkRat (102239) 1000000))⟩,
    ⟨379, true, ((mkRat (4753) 31250))⟩,
    ⟨679, true, ((mkRat (33017) 250000))⟩,
    ⟨149, true, ((mkRat (98383) 1000000))⟩,
    ⟨24, false, ((mkRat (899817) 1000000))⟩,
    ⟨24, true, ((mkRat (359233) 1000000))⟩,
    ⟨46, false, ((mkRat (744001) 1000000))⟩,
    ⟨35, true, ((mkRat (180703) 500000))⟩,
    ⟨37, true, ((mkRat (376793) 1000000))⟩,
    ⟨48, true, ((mkRat (87899) 250000))⟩,
    ⟨49, true, ((mkRat (322341) 1000000))⟩,
    ⟨68, true, ((mkRat (192493) 500000))⟩,
    ⟨123, true, ((mkRat (414817) 1000000))⟩,
    ⟨234, true, ((mkRat (460971) 1000000))⟩,
    ⟨238, true, ((mkRat (14909) 40000))⟩,
    ⟨347, true, ((mkRat (21131) 62500))⟩,
    ⟨348, true, ((mkRat (92143) 250000))⟩,
    ⟨467, true, ((mkRat (71379) 200000))⟩,
    ⟨468, true, ((mkRat (359539) 1000000))⟩,
    ⟨15, true, ((mkRat (99009) 1000000))⟩,
    ⟨25, true, ((mkRat (69843) 500000))⟩,
    ⟨57, true, ((mkRat (70753) 500000))⟩,
    ⟨134, true, ((mkRat (137873) 1000000))⟩,
    ⟨124, true, ((mkRat (28067) 250000))⟩,
    ⟨367, true, ((mkRat (97137) 1000000))⟩,
    ⟨245, true, ((mkRat (63581) 500000))⟩,
    ⟨135, true, ((mkRat (20067) 125000))⟩,
    ⟨139, true, ((mkRat (59431) 500000))⟩,
    ⟨249, true, ((mkRat (23821) 125000))⟩,
    ⟨157, true, ((mkRat (90749) 500000))⟩,
    ⟨246, true, ((mkRat (1709) 8000))⟩,
    ⟨29, true, ((mkRat (221763) 1000000))⟩,
    ⟨69, true, ((mkRat (23723) 125000))⟩,
    ⟨67, true, ((mkRat (46727) 250000))⟩,
    ⟨389, true, ((mkRat (150141) 1000000))⟩,
    ⟨12, false, ((mkRat (197521) 200000))⟩,
    ⟨15, false, ((mkRat (239029) 500000))⟩,
    ⟨24, true, ((mkRat (44981) 125000))⟩,
    ⟨28, true, ((mkRat (407763) 1000000))⟩,
    ⟨345, false, ((mkRat (107389) 200000))⟩,
    ⟨37, true, ((mkRat (75409) 200000))⟩,
    ⟨39, true, ((mkRat (46973) 125000))⟩,
    ⟨237, true, ((mkRat (283137) 1000000))⟩,
    ⟨348, true, ((mkRat (184307) 500000))⟩,
    ⟨359, true, ((mkRat (160277) 1000000))⟩,
    ⟨345, true, ((mkRat (245611) 1000000))⟩,
    ⟨458, true, ((mkRat (16571) 100000))⟩,
    ⟨459, true, ((mkRat (34101) 250000))⟩,
    ⟨357, true, ((mkRat (304939) 1000000))⟩,
    ⟨358, true, ((mkRat (207511) 500000))⟩,
    ⟨25, true, ((mkRat (13991) 100000))⟩,
    ⟨25, false, ((mkRat (630223) 1000000))⟩,
    ⟨35, false, ((mkRat (32637) 50000))⟩,
    ⟨578, true, ((mkRat (69541) 500000))⟩,
    ⟨16, false, ((mkRat (19579) 25000))⟩,
    ⟨26, false, ((mkRat (29951) 62500))⟩,
    ⟨246, false, ((mkRat (61157) 125000))⟩,
    ⟨346, true, ((mkRat (154397) 1000000))⟩,
    ⟨367, true, ((mkRat (48583) 500000))⟩,
    ⟨368, true, ((mkRat (158009) 1000000))⟩,
    ⟨469, true, ((mkRat (131859) 1000000))⟩,
    ⟨678, true, ((mkRat (63033) 500000))⟩,
    ⟨269, true, ((mkRat (26163) 250000))⟩,
    ⟨489, true, ((mkRat (3137) 25000))⟩,
    ⟨56, true, ((mkRat (17601) 100000))⟩,
    ⟨156, true, ((mkRat (118249) 1000000))⟩,
    ⟨689, true, ((mkRat (51123) 500000))⟩,
    ⟨379, true, ((mkRat (38029) 250000))⟩,
    ⟨679, true, ((mkRat (33021) 250000))⟩,
    ⟨149, true, ((mkRat (19677) 200000))⟩,
    ⟨24, false, ((mkRat (89949) 100000))⟩,
    ⟨24, true, ((mkRat (45009) 125000))⟩,
    ⟨46, false, ((mkRat (371977) 500000))⟩,
    ⟨35, true, ((mkRat (36201) 100000))⟩,
    ⟨37, true, ((mkRat (188537) 500000))⟩,
    ⟨48, true, ((mkRat (35171) 100000))⟩,
    ⟨49, true, ((mkRat (80601) 250000))⟩,
    ⟨68, true, ((mkRat (38503) 100000))⟩,
    ⟨137, true, ((mkRat (181989) 500000))⟩,
    ⟨234, true, ((mkRat (230511) 500000))⟩,
    ⟨238, true, ((mkRat (372777) 1000000))⟩,
    ⟨239, true, ((mkRat (72663) 250000))⟩,
    ⟨347, true, ((mkRat (84529) 250000))⟩,
    ⟨348, true, ((mkRat (368621) 1000000))⟩,
    ⟨467, true, ((mkRat (356943) 1000000))⟩,
    ⟨468, true, ((mkRat (71917) 200000))⟩,
    ⟨15, true, ((mkRat (19813) 200000))⟩,
    ⟨25, true, ((mkRat (140211) 1000000))⟩,
    ⟨134, true, ((mkRat (68939) 500000))⟩,
    ⟨124, true, ((mkRat (56251) 500000))⟩,
    ⟨367, true, ((mkRat (97197) 1000000))⟩,
    ⟨245, true, ((mkRat (25463) 200000))⟩,
    ⟨139, true, ((mkRat (29723) 250000))⟩,
    ⟨249, true, ((mkRat (190609) 1000000))⟩,
    ⟨126, true, ((mkRat (100063) 500000))⟩,
    ⟨246, true, ((mkRat (53407) 250000))⟩,
    ⟨29, true, ((mkRat (55443) 250000))⟩,
    ⟨69, true, ((mkRat (47451) 250000))⟩,
    ⟨67, true, ((mkRat (93523) 500000))⟩,
    ⟨389, true, ((mkRat (30033) 200000))⟩,
    ⟨12, true, ((mkRat (83069) 250000))⟩,
    ⟨28, false, ((mkRat (12373) 12500))⟩,
    ⟨24, true, ((mkRat (180263) 500000))⟩,
    ⟨28, true, ((mkRat (101943) 250000))⟩,
    ⟨37, true, ((mkRat (377243) 1000000))⟩,
    ⟨237, true, ((mkRat (283197) 1000000))⟩,
    ⟨248, true, ((mkRat (409089) 1000000))⟩,
    ⟨348, true, ((mkRat (73729) 200000))⟩,
    ⟨345, true, ((mkRat (245687) 1000000))⟩,
    ⟨459, true, ((mkRat (136443) 1000000))⟩,
    ⟨357, true, ((mkRat (305069) 1000000))⟩,
    ⟨25, false, ((mkRat (629939) 1000000))⟩,
    ⟨35, false, ((mkRat (81583) 125000))⟩,
    ⟨26, false, ((mkRat (478821) 1000000))⟩,
    ⟨68, false, ((mkRat (336651) 500000))⟩,
    ⟨367, true, ((mkRat (12153) 125000))⟩,
    ⟨469, true, ((mkRat (65939) 500000))⟩,
    ⟨29, false, ((mkRat (768941) 1000000))⟩,
    ⟨489, true, ((mkRat (125483) 1000000))⟩,
    ⟨16, true, ((mkRat (449343) 1000000))⟩,
    ⟨689, true, ((mkRat (409) 4000))⟩,
    ⟨249, false, ((mkRat (570671) 1000000))⟩,
    ⟨379, true, ((mkRat (152129) 1000000))⟩,
    ⟨49, false, ((mkRat (135277) 200000))⟩,
    ⟨24, false, ((mkRat (899279) 1000000))⟩]
theorem bittt_node_rmpppmmmmpppmmmpStage0Records_eq : bittt_node_rmpppmmmmpppmmmpStage0Records = bittt_node_rmpppmmmmpppmmmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmpppmmmpStage0Area0_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area1_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area2_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area3_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area4_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area5_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area6_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area7_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area8_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area9_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area10_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area11_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area12_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area13_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area14_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area15_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area16_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area17_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area18_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area19_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area20_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area21_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area22_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area23_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area24_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area25_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area26_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area27_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area28_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area29_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area30_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area31_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area32_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area33_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area34_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area35_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area36_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area37_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area38_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area39_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area40_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area41_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area42_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (504,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area43_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (516,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area44_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (528,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area45_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (540,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area46_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (552,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area47_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (564,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area48_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (576,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area49_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (588,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area50_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (600,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area51_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (612,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area52_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (624,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area53_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (636,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area54_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (648,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area55_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (660,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area56_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (672,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area57_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (684,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area58_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (696,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area59_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (708,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area60_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records (720,8) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Area_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.area.check .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmpppmmmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12), (564, 12), (576, 12), (588, 12), (600, 12), (612, 12), (624, 12), (636, 12), (648, 12), (660, 12), (672, 12), (684, 12), (696, 12), (708, 12), (720, 8)] bittt_node_rmpppmmmmpppmmmpStage0Records_eq (by decide +kernel) bittt_node_rmpppmmmmpppmmmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmpStage0Area0_checked, bittt_node_rmpppmmmmpppmmmpStage0Area1_checked, bittt_node_rmpppmmmmpppmmmpStage0Area2_checked, bittt_node_rmpppmmmmpppmmmpStage0Area3_checked, bittt_node_rmpppmmmmpppmmmpStage0Area4_checked, bittt_node_rmpppmmmmpppmmmpStage0Area5_checked, bittt_node_rmpppmmmmpppmmmpStage0Area6_checked, bittt_node_rmpppmmmmpppmmmpStage0Area7_checked, bittt_node_rmpppmmmmpppmmmpStage0Area8_checked, bittt_node_rmpppmmmmpppmmmpStage0Area9_checked, bittt_node_rmpppmmmmpppmmmpStage0Area10_checked, bittt_node_rmpppmmmmpppmmmpStage0Area11_checked, bittt_node_rmpppmmmmpppmmmpStage0Area12_checked, bittt_node_rmpppmmmmpppmmmpStage0Area13_checked, bittt_node_rmpppmmmmpppmmmpStage0Area14_checked, bittt_node_rmpppmmmmpppmmmpStage0Area15_checked, bittt_node_rmpppmmmmpppmmmpStage0Area16_checked, bittt_node_rmpppmmmmpppmmmpStage0Area17_checked, bittt_node_rmpppmmmmpppmmmpStage0Area18_checked, bittt_node_rmpppmmmmpppmmmpStage0Area19_checked, bittt_node_rmpppmmmmpppmmmpStage0Area20_checked, bittt_node_rmpppmmmmpppmmmpStage0Area21_checked, bittt_node_rmpppmmmmpppmmmpStage0Area22_checked, bittt_node_rmpppmmmmpppmmmpStage0Area23_checked, bittt_node_rmpppmmmmpppmmmpStage0Area24_checked, bittt_node_rmpppmmmmpppmmmpStage0Area25_checked, bittt_node_rmpppmmmmpppmmmpStage0Area26_checked, bittt_node_rmpppmmmmpppmmmpStage0Area27_checked, bittt_node_rmpppmmmmpppmmmpStage0Area28_checked, bittt_node_rmpppmmmmpppmmmpStage0Area29_checked, bittt_node_rmpppmmmmpppmmmpStage0Area30_checked, bittt_node_rmpppmmmmpppmmmpStage0Area31_checked, bittt_node_rmpppmmmmpppmmmpStage0Area32_checked, bittt_node_rmpppmmmmpppmmmpStage0Area33_checked, bittt_node_rmpppmmmmpppmmmpStage0Area34_checked, bittt_node_rmpppmmmmpppmmmpStage0Area35_checked, bittt_node_rmpppmmmmpppmmmpStage0Area36_checked, bittt_node_rmpppmmmmpppmmmpStage0Area37_checked, bittt_node_rmpppmmmmpppmmmpStage0Area38_checked, bittt_node_rmpppmmmmpppmmmpStage0Area39_checked, bittt_node_rmpppmmmmpppmmmpStage0Area40_checked, bittt_node_rmpppmmmmpppmmmpStage0Area41_checked, bittt_node_rmpppmmmmpppmmmpStage0Area42_checked, bittt_node_rmpppmmmmpppmmmpStage0Area43_checked, bittt_node_rmpppmmmmpppmmmpStage0Area44_checked, bittt_node_rmpppmmmmpppmmmpStage0Area45_checked, bittt_node_rmpppmmmmpppmmmpStage0Area46_checked, bittt_node_rmpppmmmmpppmmmpStage0Area47_checked, bittt_node_rmpppmmmmpppmmmpStage0Area48_checked, bittt_node_rmpppmmmmpppmmmpStage0Area49_checked, bittt_node_rmpppmmmmpppmmmpStage0Area50_checked, bittt_node_rmpppmmmmpppmmmpStage0Area51_checked, bittt_node_rmpppmmmmpppmmmpStage0Area52_checked, bittt_node_rmpppmmmmpppmmmpStage0Area53_checked, bittt_node_rmpppmmmmpppmmmpStage0Area54_checked, bittt_node_rmpppmmmmpppmmmpStage0Area55_checked, bittt_node_rmpppmmmmpppmmmpStage0Area56_checked, bittt_node_rmpppmmmmpppmmmpStage0Area57_checked, bittt_node_rmpppmmmmpppmmmpStage0Area58_checked, bittt_node_rmpppmmmmpppmmmpStage0Area59_checked, bittt_node_rmpppmmmmpppmmmpStage0Area60_checked]

theorem bittt_node_rmpppmmmmpppmmmpStage0Factors0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Factors1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Factors2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Factors3_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Factors4_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpStage0.coordinate.factors (32,4)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Factors_checked : bittt_node_rmpppmmmmpppmmmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmpStage0Factors0_checked, bittt_node_rmpppmmmmpppmmmpStage0Factors1_checked, bittt_node_rmpppmmmmpppmmmpStage0Factors2_checked, bittt_node_rmpppmmmmpppmmmpStage0Factors3_checked, bittt_node_rmpppmmmmpppmmmpStage0Factors4_checked]

def bittt_node_rmpppmmmmpppmmmpStage0CutData1 : List Cut := (bittt_node_rmpppmmmmpppmmmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmpppmmmpStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (101943) 250000), (mkRat (672323) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (309981) 1000000), (mkRat (907) 1000)), ((mkRat (30457) 250000), (mkRat (625609) 1000000)), ((mkRat (45963) 62500), 1), ((mkRat (445249) 1000000), (mkRat (11027) 12500)), ((mkRat (214001) 500000), (mkRat (441077) 500000)), ((mkRat (183451) 250000), 1), ((mkRat (86217) 250000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (850667) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmpStage0Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0CutData1 = some bittt_node_rmpppmmmmpppmmmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage0CutData2 : List Cut := (bittt_node_rmpppmmmmpppmmmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmpppmmmpStage0CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (101943) 250000), (mkRat (672323) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (96061) 250000)), ((mkRat (145079) 500000), (mkRat (136643) 200000)), ((mkRat (6571) 20000), (mkRat (907) 1000)), ((mkRat (30457) 250000), (mkRat (625609) 1000000)), ((mkRat (45963) 62500), 1), ((mkRat (529639) 1000000), (mkRat (11027) 12500)), ((mkRat (502089) 1000000), (mkRat (441077) 500000)), ((mkRat (183451) 250000), 1), ((mkRat (86217) 250000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (850667) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmpStage0Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage0CutBox1 bittt_node_rmpppmmmmpppmmmpStage0CutData2 = some bittt_node_rmpppmmmmpppmmmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage0CutData3 : List Cut := (bittt_node_rmpppmmmmpppmmmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmpppmmmpStage0CutBox3 : Box := [((mkRat (347) 500), 1), ((mkRat (101943) 250000), (mkRat (672323) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (96061) 250000)), ((mkRat (145079) 500000), (mkRat (136643) 200000)), ((mkRat (449343) 1000000), (mkRat (907) 1000)), ((mkRat (69163) 500000), (mkRat (272171) 500000)), ((mkRat (45963) 62500), 1), ((mkRat (529639) 1000000), (mkRat (11027) 12500)), ((mkRat (510309) 1000000), (mkRat (441077) 500000)), ((mkRat (183451) 250000), 1), ((mkRat (86217) 250000), (mkRat (807227) 1000000)), ((mkRat (313381) 1000000), (mkRat (850667) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmpStage0Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage0CutBox2 bittt_node_rmpppmmmmpppmmmpStage0CutData3 = some bittt_node_rmpppmmmmpppmmmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage0CutData4 : List Cut := (bittt_node_rmpppmmmmpppmmmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmpppmmmpStage0CutBox4 : Box := [((mkRat (347) 500), 1), ((mkRat (101943) 250000), (mkRat (672323) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (96061) 250000)), ((mkRat (145079) 500000), (mkRat (136643) 200000)), ((mkRat (449343) 1000000), (mkRat (907) 1000)), ((mkRat (69163) 500000), (mkRat (272171) 500000)), ((mkRat (45963) 62500), 1), ((mkRat (529639) 1000000), (mkRat (11027) 12500)), ((mkRat (510309) 1000000), (mkRat (441077) 500000)), ((mkRat (183451) 250000), 1), ((mkRat (22159) 62500), (mkRat (157491) 200000)), ((mkRat (28413) 62500), (mkRat (840991) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmpStage0Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage0CutBox3 bittt_node_rmpppmmmmpppmmmpStage0CutData4 = some bittt_node_rmpppmmmmpppmmmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage0CutData5 : List Cut := (bittt_node_rmpppmmmmpppmmmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmpppmmmpStage0CutBox5 : Box := [((mkRat (347) 500), 1), ((mkRat (101943) 250000), (mkRat (672323) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (15963) 125000), (mkRat (96061) 250000)), ((mkRat (23323) 62500), (mkRat (136643) 200000)), ((mkRat (564569) 1000000), (mkRat (907) 1000)), ((mkRat (69163) 500000), (mkRat (15703) 31250)), ((mkRat (45963) 62500), 1), ((mkRat (529639) 1000000), (mkRat (11027) 12500)), ((mkRat (510309) 1000000), (mkRat (441077) 500000)), ((mkRat (183451) 250000), 1), ((mkRat (22159) 62500), (mkRat (157491) 200000)), ((mkRat (28413) 62500), (mkRat (840991) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmpStage0Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage0CutBox4 bittt_node_rmpppmmmmpppmmmpStage0CutData5 = some bittt_node_rmpppmmmmpppmmmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage0CutData6 : List Cut := (bittt_node_rmpppmmmmpppmmmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmpppmmmpStage0CutBox6 : Box := [((mkRat (347) 500), 1), ((mkRat (101943) 250000), (mkRat (672323) 1000000)), ((mkRat (69163) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (15963) 125000), (mkRat (96061) 250000)), ((mkRat (23323) 62500), (mkRat (136643) 200000)), ((mkRat (564569) 1000000), (mkRat (907) 1000)), ((mkRat (69163) 500000), (mkRat (15703) 31250)), ((mkRat (45963) 62500), 1), ((mkRat (529639) 1000000), (mkRat (11027) 12500)), ((mkRat (510309) 1000000), (mkRat (441077) 500000)), ((mkRat (764589) 1000000), 1), ((mkRat (182341) 500000), (mkRat (48701) 62500)), ((mkRat (19503) 40000), (mkRat (840991) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmpStage0Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage0CutBox5 bittt_node_rmpppmmmmpppmmmpStage0CutData6 = some bittt_node_rmpppmmmmpppmmmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage0CutData7 : List Cut := (bittt_node_rmpppmmmmpppmmmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmpppmmmpStage0CutBox7 : Box := [((mkRat (347) 500), 1), ((mkRat (101943) 250000), (mkRat (667019) 1000000)), ((mkRat (69163) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (15963) 125000), (mkRat (96061) 250000)), ((mkRat (23323) 62500), (mkRat (136643) 200000)), ((mkRat (564569) 1000000), (mkRat (907) 1000)), ((mkRat (69163) 500000), (mkRat (15703) 31250)), ((mkRat (92907) 125000), 1), ((mkRat (556547) 1000000), (mkRat (11027) 12500)), ((mkRat (65103) 125000), (mkRat (874973) 1000000)), ((mkRat (764589) 1000000), 1), ((mkRat (182341) 500000), (mkRat (48701) 62500)), ((mkRat (19503) 40000), (mkRat (840991) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmpStage0Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage0CutBox6 bittt_node_rmpppmmmmpppmmmpStage0CutData7 = some bittt_node_rmpppmmmmpppmmmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage0CutData8 : List Cut := (bittt_node_rmpppmmmmpppmmmpStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmmpppmmmpStage0CutBox8 : Box := [((mkRat (347) 500), 1), ((mkRat (101943) 250000), (mkRat (667019) 1000000)), ((mkRat (69163) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (15963) 125000), (mkRat (325109) 1000000)), ((mkRat (23323) 62500), (mkRat (669119) 1000000)), ((mkRat (564569) 1000000), (mkRat (907) 1000)), ((mkRat (3887) 25000), (mkRat (15703) 31250)), ((mkRat (92907) 125000), 1), ((mkRat (556547) 1000000), (mkRat (881071) 1000000)), ((mkRat (65103) 125000), (mkRat (874973) 1000000)), ((mkRat (764589) 1000000), 1), ((mkRat (182341) 500000), (mkRat (48701) 62500)), ((mkRat (19503) 40000), (mkRat (839531) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmpStage0Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage0CutBox7 bittt_node_rmpppmmmmpppmmmpStage0CutData8 = some bittt_node_rmpppmmmmpppmmmpStage0CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage0CutData9 : List Cut := (bittt_node_rmpppmmmmpppmmmpStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmmmpppmmmpStage0CutBox9 : Box := [((mkRat (347) 500), 1), ((mkRat (101943) 250000), (mkRat (667019) 1000000)), ((mkRat (69163) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (15963) 125000), (mkRat (325109) 1000000)), ((mkRat (189837) 500000), (mkRat (669119) 1000000)), ((mkRat (564569) 1000000), (mkRat (907) 1000)), ((mkRat (85547) 500000), (mkRat (109173) 250000)), ((mkRat (92907) 125000), 1), ((mkRat (556547) 1000000), (mkRat (881071) 1000000)), ((mkRat (65103) 125000), (mkRat (874973) 1000000)), ((mkRat (764589) 1000000), 1), ((mkRat (369839) 1000000), (mkRat (387527) 500000)), ((mkRat (19503) 40000), (mkRat (839531) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmpStage0Cut9_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage0CutBox8 bittt_node_rmpppmmmmpppmmmpStage0CutData9 = some bittt_node_rmpppmmmmpppmmmpStage0CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage0CutData10 : List Cut := (bittt_node_rmpppmmmmpppmmmpStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmpppmmmmpppmmmpStage0CutBox10 : Box := [((mkRat (347) 500), 1), ((mkRat (101943) 250000), (mkRat (667019) 1000000)), ((mkRat (69163) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (92747) 250000)), ((mkRat (128309) 1000000), (mkRat (325109) 1000000)), ((mkRat (189837) 500000), (mkRat (669119) 1000000)), ((mkRat (72309) 125000), (mkRat (907) 1000)), ((mkRat (85547) 500000), (mkRat (109173) 250000)), ((mkRat (92907) 125000), 1), ((mkRat (556547) 1000000), (mkRat (881071) 1000000)), ((mkRat (65103) 125000), (mkRat (874789) 1000000)), ((mkRat (764589) 1000000), 1), ((mkRat (369839) 1000000), (mkRat (771417) 1000000)), ((mkRat (19503) 40000), (mkRat (839531) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmpStage0Cut10_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage0CutBox9 bittt_node_rmpppmmmmpppmmmpStage0CutData10 = some bittt_node_rmpppmmmmpppmmmpStage0CutBox10 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage0CutData11 : List Cut := (bittt_node_rmpppmmmmpppmmmpStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmpppmmmmpppmmmpStage0CutBox11 : Box := [((mkRat (347) 500), 1), ((mkRat (101943) 250000), (mkRat (332967) 500000)), ((mkRat (69713) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (92747) 250000)), ((mkRat (128309) 1000000), (mkRat (325109) 1000000)), ((mkRat (189837) 500000), (mkRat (669119) 1000000)), ((mkRat (72309) 125000), (mkRat (907) 1000)), ((mkRat (85547) 500000), (mkRat (109173) 250000)), ((mkRat (372879) 500000), 1), ((mkRat (556547) 1000000), (mkRat (881043) 1000000)), ((mkRat (65103) 125000), (mkRat (874789) 1000000)), ((mkRat (95827) 125000), 1), ((mkRat (369839) 1000000), (mkRat (771417) 1000000)), ((mkRat (19503) 40000), (mkRat (839531) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmpStage0Cut11_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage0CutBox10 bittt_node_rmpppmmmmpppmmmpStage0CutData11 = some bittt_node_rmpppmmmmpppmmmpStage0CutBox11 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage0CutData12 : List Cut := (bittt_node_rmpppmmmmpppmmmpStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmpppmmmmpppmmmpStage0CutBox12 : Box := [((mkRat (347) 500), (mkRat (493629) 500000)), ((mkRat (101943) 250000), (mkRat (332967) 500000)), ((mkRat (69713) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (92747) 250000)), ((mkRat (128309) 1000000), (mkRat (325109) 1000000)), ((mkRat (189837) 500000), (mkRat (669119) 1000000)), ((mkRat (72309) 125000), (mkRat (907) 1000)), ((mkRat (85547) 500000), (mkRat (109173) 250000)), ((mkRat (372879) 500000), 1), ((mkRat (557759) 1000000), (mkRat (440507) 500000)), ((mkRat (521371) 1000000), (mkRat (874599) 1000000)), ((mkRat (95827) 125000), 1), ((mkRat (369839) 1000000), (mkRat (771417) 1000000)), ((mkRat (19503) 40000), (mkRat (839531) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmpStage0Cut12_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage0CutBox11 bittt_node_rmpppmmmmpppmmmpStage0CutData12 = some bittt_node_rmpppmmmmpppmmmpStage0CutBox12 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage0CutData13 : List Cut := (bittt_node_rmpppmmmmpppmmmpStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmpppmmmmpppmmmpStage0CutBox13 : Box := [((mkRat (347) 500), (mkRat (493629) 500000)), ((mkRat (101943) 250000), (mkRat (332967) 500000)), ((mkRat (69713) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (92747) 250000)), ((mkRat (128309) 1000000), (mkRat (315633) 1000000)), ((mkRat (189837) 500000), (mkRat (131477) 200000)), ((mkRat (72309) 125000), (mkRat (907) 1000)), ((mkRat (173029) 1000000), (mkRat (109173) 250000)), ((mkRat (372879) 500000), 1), ((mkRat (557759) 1000000), (mkRat (440507) 500000)), ((mkRat (527821) 1000000), (mkRat (874599) 1000000)), ((mkRat (95827) 125000), 1), ((mkRat (369839) 1000000), (mkRat (771417) 1000000)), ((mkRat (19503) 40000), (mkRat (419727) 500000))]
theorem bittt_node_rmpppmmmmpppmmmpStage0Cut13_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage0CutBox12 bittt_node_rmpppmmmmpppmmmpStage0CutData13 = some bittt_node_rmpppmmmmpppmmmpStage0CutBox13 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage0CutData14 : List Cut := (bittt_node_rmpppmmmmpppmmmpStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmpppmmmmpppmmmpStage0CutBox14 : Box := [((mkRat (347) 500), (mkRat (493629) 500000)), ((mkRat (101943) 250000), (mkRat (332967) 500000)), ((mkRat (69713) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (92747) 250000)), ((mkRat (12833) 100000), (mkRat (315633) 1000000)), ((mkRat (379899) 1000000), (mkRat (131477) 200000)), ((mkRat (72309) 125000), (mkRat (907) 1000)), ((mkRat (86827) 500000), (mkRat (105893) 250000)), ((mkRat (372879) 500000), 1), ((mkRat (557759) 1000000), (mkRat (440507) 500000)), ((mkRat (527821) 1000000), (mkRat (874599) 1000000)), ((mkRat (95827) 125000), 1), ((mkRat (185137) 500000), (mkRat (771417) 1000000)), ((mkRat (19503) 40000), (mkRat (419727) 500000))]
theorem bittt_node_rmpppmmmmpppmmmpStage0Cut14_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage0CutBox13 bittt_node_rmpppmmmmpppmmmpStage0CutData14 = some bittt_node_rmpppmmmmpppmmmpStage0CutBox14 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage0CutData15 : List Cut := (bittt_node_rmpppmmmmpppmmmpStage0.coordinate.updates.drop 70).take 4
def bittt_node_rmpppmmmmpppmmmpStage0CutBox15 : Box := [((mkRat (347) 500), (mkRat (493629) 500000)), ((mkRat (101943) 250000), (mkRat (332967) 500000)), ((mkRat (69713) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (46273) 125000)), ((mkRat (12833) 100000), (mkRat (315633) 1000000)), ((mkRat (379899) 1000000), (mkRat (131477) 200000)), ((mkRat (579951) 1000000), (mkRat (180219) 200000)), ((mkRat (86827) 500000), (mkRat (105893) 250000)), ((mkRat (372879) 500000), 1), ((mkRat (557759) 1000000), (mkRat (440507) 500000)), ((mkRat (527821) 1000000), (mkRat (874599) 1000000)), ((mkRat (95827) 125000), 1), ((mkRat (185137) 500000), (mkRat (191823) 250000)), ((mkRat (19503) 40000), (mkRat (419727) 500000))]
theorem bittt_node_rmpppmmmmpppmmmpStage0Cut15_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage0CutBox14 bittt_node_rmpppmmmmpppmmmpStage0CutData15 = some bittt_node_rmpppmmmmpppmmmpStage0CutBox15 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0.coordinate.updates = some bittt_node_rmpppmmmmpppmmmpStage0.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmpppmmmpStage0CutData1 ++ (bittt_node_rmpppmmmmpppmmmpStage0CutData2 ++ (bittt_node_rmpppmmmmpppmmmpStage0CutData3 ++ (bittt_node_rmpppmmmmpppmmmpStage0CutData4 ++ (bittt_node_rmpppmmmmpppmmmpStage0CutData5 ++ (bittt_node_rmpppmmmmpppmmmpStage0CutData6 ++ (bittt_node_rmpppmmmmpppmmmpStage0CutData7 ++ (bittt_node_rmpppmmmmpppmmmpStage0CutData8 ++ (bittt_node_rmpppmmmmpppmmmpStage0CutData9 ++ (bittt_node_rmpppmmmmpppmmmpStage0CutData10 ++ (bittt_node_rmpppmmmmpppmmmpStage0CutData11 ++ (bittt_node_rmpppmmmmpppmmmpStage0CutData12 ++ (bittt_node_rmpppmmmmpppmmmpStage0CutData13 ++ (bittt_node_rmpppmmmmpppmmmpStage0CutData14 ++ (bittt_node_rmpppmmmmpppmmmpStage0CutData15))))))))))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmpppmmmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmpppmmmpStage0CutBox15 = bittt_node_rmpppmmmmpppmmmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage0Input updates = some bittt_node_rmpppmmmmpppmmmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmpStage0Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmpStage0Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmpStage0Cut9_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmpStage0Cut10_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmpStage0Cut11_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmpStage0Cut12_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmpStage0Cut13_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmpStage0Cut14_checked (bittt_node_rmpppmmmmpppmmmpStage0Cut15_checked))))))))))))))))

theorem bittt_node_rmpppmmmmpppmmmpStage0Coordinate_checked :
    bittt_node_rmpppmmmmpppmmmpStage0.coordinate.check .bittt bittt_node_rmpppmmmmpppmmmpStage0Input bittt_node_rmpppmmmmpppmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmpppmmmpStage0Factors_checked bittt_node_rmpppmmmmpppmmmpStage0Cuts_checked

theorem bittt_node_rmpppmmmmpppmmmpStage0_checked : bittt_node_rmpppmmmmpppmmmpStage0.check .bittt bittt_node_rmpppmmmmpppmmmpStage0Input (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmpppmmmpStage0Signs_checked bittt_node_rmpppmmmmpppmmmpStage0Area_checked (bittt_node_rmpppmmmmpppmmmpStage0Records_eq ▸ bittt_node_rmpppmmmmpppmmmpStage0Coordinate_checked)

def bittt_node_rmpppmmmmpppmmmpStage1Input : Box := [((mkRat (347) 500), (mkRat (493629) 500000)), ((mkRat (101943) 250000), (mkRat (332967) 500000)), ((mkRat (69713) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (46273) 125000)), ((mkRat (12833) 100000), (mkRat (315633) 1000000)), ((mkRat (379899) 1000000), (mkRat (131477) 200000)), ((mkRat (579951) 1000000), (mkRat (180219) 200000)), ((mkRat (86827) 500000), (mkRat (105893) 250000)), ((mkRat (372879) 500000), 1), ((mkRat (557759) 1000000), (mkRat (440507) 500000)), ((mkRat (527821) 1000000), (mkRat (874599) 1000000)), ((mkRat (95827) 125000), 1), ((mkRat (185137) 500000), (mkRat (191823) 250000)), ((mkRat (19503) 40000), (mkRat (419727) 500000))]

def bittt_node_rmpppmmmmpppmmmpStage1Facts0 : List SFact := (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))

def bittt_node_rmpppmmmmpppmmmpStage1SignData1 : List SignStep := (bittt_node_rmpppmmmmpppmmmpStage1.signs.drop 0).take 8
def bittt_node_rmpppmmmmpppmmmpStage1Facts1 : List SFact := bittt_node_rmpppmmmmpppmmmpStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmpStage1Facts0
theorem bittt_node_rmpppmmmmpppmmmpStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts0 bittt_node_rmpppmmmmpppmmmpStage1SignData1 = some bittt_node_rmpppmmmmpppmmmpStage1Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage1SignData2 : List SignStep := (bittt_node_rmpppmmmmpppmmmpStage1.signs.drop 8).take 8
def bittt_node_rmpppmmmmpppmmmpStage1Facts2 : List SFact := bittt_node_rmpppmmmmpppmmmpStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmpStage1Facts1
theorem bittt_node_rmpppmmmmpppmmmpStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts1 bittt_node_rmpppmmmmpppmmmpStage1SignData2 = some bittt_node_rmpppmmmmpppmmmpStage1Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage1SignData3 : List SignStep := (bittt_node_rmpppmmmmpppmmmpStage1.signs.drop 16).take 8
def bittt_node_rmpppmmmmpppmmmpStage1Facts3 : List SFact := bittt_node_rmpppmmmmpppmmmpStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmpStage1Facts2
theorem bittt_node_rmpppmmmmpppmmmpStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts2 bittt_node_rmpppmmmmpppmmmpStage1SignData3 = some bittt_node_rmpppmmmmpppmmmpStage1Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage1SignData4 : List SignStep := (bittt_node_rmpppmmmmpppmmmpStage1.signs.drop 24).take 8
def bittt_node_rmpppmmmmpppmmmpStage1Facts4 : List SFact := bittt_node_rmpppmmmmpppmmmpStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmpStage1Facts3
theorem bittt_node_rmpppmmmmpppmmmpStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts3 bittt_node_rmpppmmmmpppmmmpStage1SignData4 = some bittt_node_rmpppmmmmpppmmmpStage1Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage1SignData5 : List SignStep := (bittt_node_rmpppmmmmpppmmmpStage1.signs.drop 32).take 8
def bittt_node_rmpppmmmmpppmmmpStage1Facts5 : List SFact := bittt_node_rmpppmmmmpppmmmpStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmpStage1Facts4
theorem bittt_node_rmpppmmmmpppmmmpStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts4 bittt_node_rmpppmmmmpppmmmpStage1SignData5 = some bittt_node_rmpppmmmmpppmmmpStage1Facts5 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage1SignData6 : List SignStep := (bittt_node_rmpppmmmmpppmmmpStage1.signs.drop 40).take 2
def bittt_node_rmpppmmmmpppmmmpStage1Facts6 : List SFact := bittt_node_rmpppmmmmpppmmmpStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmpStage1Facts5
theorem bittt_node_rmpppmmmmpppmmmpStage1Signs6_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts5 bittt_node_rmpppmmmmpppmmmpStage1SignData6 = some bittt_node_rmpppmmmmpppmmmpStage1Facts6 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts0 bittt_node_rmpppmmmmpppmmmpStage1.signs = some bittt_node_rmpppmmmmpppmmmpStage1Facts6 := by
  let chunks := bittt_node_rmpppmmmmpppmmmpStage1SignData1 ++ (bittt_node_rmpppmmmmpppmmmpStage1SignData2 ++ (bittt_node_rmpppmmmmpppmmmpStage1SignData3 ++ (bittt_node_rmpppmmmmpppmmmpStage1SignData4 ++ (bittt_node_rmpppmmmmpppmmmpStage1SignData5 ++ (bittt_node_rmpppmmmmpppmmmpStage1SignData6)))))
  have hSteps : chunks = bittt_node_rmpppmmmmpppmmmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts0 steps = some bittt_node_rmpppmmmmpppmmmpStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmpppmmmpStage1Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmpStage1Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmpStage1Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmpStage1Signs4_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmpStage1Signs5_checked (bittt_node_rmpppmmmmpppmmmpStage1Signs6_checked))))))

theorem bittt_node_rmpppmmmmpppmmmpStage1Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Seeds6_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Seeds7_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Seeds8_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpStage1.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Seeds9_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpStage1.area.seeds (72,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Seeds10_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpStage1.area.seeds (80,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Seeds_checked : bittt_node_rmpppmmmmpppmmmpStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 8), (80, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmpStage1Seeds0_checked, bittt_node_rmpppmmmmpppmmmpStage1Seeds1_checked, bittt_node_rmpppmmmmpppmmmpStage1Seeds2_checked, bittt_node_rmpppmmmmpppmmmpStage1Seeds3_checked, bittt_node_rmpppmmmmpppmmmpStage1Seeds4_checked, bittt_node_rmpppmmmmpppmmmpStage1Seeds5_checked, bittt_node_rmpppmmmmpppmmmpStage1Seeds6_checked, bittt_node_rmpppmmmmpppmmmpStage1Seeds7_checked, bittt_node_rmpppmmmmpppmmmpStage1Seeds8_checked, bittt_node_rmpppmmmmpppmmmpStage1Seeds9_checked, bittt_node_rmpppmmmmpppmmmpStage1Seeds10_checked]

def bittt_node_rmpppmmmmpppmmmpStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨18, true, ((mkRat (183153887) 500000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (101943) 250000))⟩,
    ⟨25, true, ((mkRat (38728043757) 250000000000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨29, true, ((mkRat (1988194329) 10000000000))⟩,
    ⟨34, true, ((mkRat (24121385023) 28343750000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (81172579471) 250000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨128, true, ((mkRat (37416249519) 100000000000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (750602479) 2000000000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (279) 1000))⟩,
    ⟨238, true, ((mkRat (279) 1000))⟩,
    ⟨239, true, ((mkRat (279) 1000))⟩,
    ⟨258, true, ((mkRat (279) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (279) 1000))⟩,
    ⟨578, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (164362167243) 250000000000))⟩,
    ⟨13, false, ((mkRat (493629) 500000))⟩,
    ⟨15, false, ((mkRat (155805602157) 500000000000))⟩,
    ⟨18, false, ((mkRat (431727429771) 500000000000))⟩,
    ⟨23, false, ((mkRat (30382905783) 113375000000))⟩,
    ⟨24, false, ((mkRat (332967) 500000))⟩,
    ⟨28, false, ((mkRat (332967) 500000))⟩,
    ⟨34, false, ((mkRat (493516691) 500000000))⟩,
    ⟨35, false, ((mkRat (31974623071) 50000000000))⟩,
    ⟨37, false, ((mkRat (194258986273) 250000000000))⟩,
    ⟨38, false, ((mkRat (463204014627) 500000000000))⟩,
    ⟨47, false, ((mkRat (948128413) 1000000000))⟩,
    ⟨48, false, ((mkRat (25103241) 31250000))⟩,
    ⟨128, false, ((mkRat (87194019057) 100000000000))⟩,
    ⟨137, false, ((mkRat (185397) 250000))⟩,
    ⟨234, false, ((mkRat (40752582307) 56687500000))⟩,
    ⟨235, false, ((mkRat (22755504413023) 45350000000000))⟩,
    ⟨237, false, ((mkRat (118659280789) 250000000000))⟩,
    ⟨238, false, ((mkRat (287745024063) 500000000000))⟩,
    ⟨248, false, ((mkRat (781599) 1000000))⟩,
    ⟨347, false, ((mkRat (168155079) 250000000))⟩,
    ⟨348, false, ((mkRat (336311888913) 500000000000))⟩,
    ⟨358, false, ((mkRat (719980983907) 1000000000000))⟩,
    ⟨368, false, ((mkRat (162820759608069) 453500000000000))⟩,
    ⟨12, true, ((mkRat (21307) 62500))⟩,
    ⟨28, true, ((mkRat (384819) 1000000))⟩,
    ⟨29, false, ((mkRat (239967) 500000))⟩,
    ⟨135, true, ((mkRat (144099) 1000000))⟩,
    ⟨134, true, ((mkRat (52399) 500000))⟩,
    ⟨345, true, ((mkRat (153831) 1000000))⟩,
    ⟨37, true, ((mkRat (366371) 1000000))⟩,
    ⟨39, true, ((mkRat (34231) 100000))⟩,
    ⟨346, true, ((mkRat (73067) 500000))⟩,
    ⟨368, true, ((mkRat (141501) 1000000))⟩,
    ⟨134, true, ((mkRat (5233) 40000))⟩,
    ⟨256, true, ((mkRat (96359) 1000000))⟩,
    ⟨189, true, ((mkRat (103409) 1000000))⟩,
    ⟨389, true, ((mkRat (67941) 500000))⟩,
    ⟨135, true, ((mkRat (50789) 250000))⟩,
    ⟨139, true, ((mkRat (58421) 500000))⟩,
    ⟨249, true, ((mkRat (160331) 1000000))⟩,
    ⟨245, true, ((mkRat (126977) 1000000))⟩,
    ⟨259, true, ((mkRat (17187) 125000))⟩,
    ⟨126, true, ((mkRat (39903) 200000))⟩,
    ⟨246, true, ((mkRat (21831) 100000))⟩,
    ⟨268, true, ((mkRat (3987) 31250))⟩,
    ⟨56, true, ((mkRat (169127) 1000000))⟩,
    ⟨29, true, ((mkRat (55691) 250000))⟩,
    ⟨348, true, ((mkRat (312203) 1000000))⟩,
    ⟨69, true, ((mkRat (2757) 15625))⟩,
    ⟨57, true, ((mkRat (120449) 1000000))⟩,
    ⟨379, true, ((mkRat (60619) 500000))⟩,
    ⟨458, true, ((mkRat (113103) 1000000))⟩,
    ⟨67, true, ((mkRat (198937) 1000000))⟩,
    ⟨28, true, ((mkRat (102191) 250000))⟩,
    ⟨35, true, ((mkRat (355127) 1000000))⟩,
    ⟨37, true, ((mkRat (384937) 1000000))⟩,
    ⟨39, true, ((mkRat (22653) 62500))⟩,
    ⟨48, true, ((mkRat (299103) 1000000))⟩,
    ⟨68, true, ((mkRat (22653) 62500))⟩,
    ⟨137, true, ((mkRat (8277) 25000))⟩,
    ⟨138, true, ((mkRat (356133) 1000000))⟩,
    ⟨234, true, ((mkRat (114361) 250000))⟩,
    ⟨235, true, ((mkRat (282359) 1000000))⟩,
    ⟨238, true, ((mkRat (72417) 200000))⟩,
    ⟨248, true, ((mkRat (346331) 1000000))⟩,
    ⟨258, true, ((mkRat (40437) 125000))⟩,
    ⟨347, true, ((mkRat (153619) 500000))⟩,
    ⟨348, true, ((mkRat (160941) 500000))⟩,
    ⟨345, true, ((mkRat (34863) 125000))⟩,
    ⟨357, true, ((mkRat (19141) 62500))⟩,
    ⟨358, true, ((mkRat (12649) 31250))⟩,
    ⟨359, true, ((mkRat (87261) 500000))⟩,
    ⟨458, true, ((mkRat (157989) 1000000))⟩,
    ⟨457, true, ((mkRat (236853) 1000000))⟩,
    ⟨459, true, ((mkRat (65637) 500000))⟩,
    ⟨49, false, ((mkRat (10499) 15625))⟩,
    ⟨239, false, ((mkRat (452177) 1000000))⟩,
    ⟨379, true, ((mkRat (31949) 200000))⟩,
    ⟨389, true, ((mkRat (29497) 200000))⟩,
    ⟨25, true, ((mkRat (6219) 40000))⟩,
    ⟨35, false, ((mkRat (61513) 100000))⟩,
    ⟨345, false, ((mkRat (538907) 1000000))⟩,
    ⟨578, true, ((mkRat (145557) 1000000))⟩,
    ⟨136, true, ((mkRat (67819) 500000))⟩,
    ⟨346, true, ((mkRat (170831) 1000000))⟩,
    ⟨368, true, ((mkRat (4153) 25000))⟩,
    ⟨467, true, ((mkRat (325319) 1000000))⟩,
    ⟨469, true, ((mkRat (126907) 1000000))⟩,
    ⟨678, true, ((mkRat (64533) 500000))⟩,
    ⟨146, true, ((mkRat (53899) 500000))⟩,
    ⟨269, true, ((mkRat (105291) 1000000))⟩,
    ⟨256, true, ((mkRat (28011) 250000))⟩,
    ⟨489, true, ((mkRat (121703) 1000000))⟩,
    ⟨367, true, ((mkRat (13559) 125000))⟩,
    ⟨16, true, ((mkRat (479279) 1000000))⟩,
    ⟨46, true, ((mkRat (275353) 500000))⟩,
    ⟨56, true, ((mkRat (43609) 250000))⟩,
    ⟨68, true, ((mkRat (38997) 100000))⟩,
    ⟨368, false, ((mkRat (165873) 500000))⟩,
    ⟨456, true, ((mkRat (89137) 500000))⟩,
    ⟨689, true, ((mkRat (4147) 40000))⟩,
    ⟨256, true, ((mkRat (919) 8000))⟩,
    ⟨468, false, ((mkRat (631133) 1000000))⟩,
    ⟨679, true, ((mkRat (128041) 1000000))⟩,
    ⟨259, true, ((mkRat (182263) 1000000))⟩,
    ⟨569, true, ((mkRat (27483) 200000))⟩,
    ⟨149, true, ((mkRat (19577) 200000))⟩,
    ⟨13, true, ((mkRat (707917) 1000000))⟩,
    ⟨346, false, ((mkRat (10729) 31250))⟩,
    ⟨46, false, ((mkRat (723203) 1000000))⟩,
    ⟨35, true, ((mkRat (90109) 250000))⟩,
    ⟨37, true, ((mkRat (400409) 1000000))⟩,
    ⟨48, true, ((mkRat (343989) 1000000))⟩,
    ⟨49, true, ((mkRat (158637) 500000))⟩,
    ⟨123, true, ((mkRat (428153) 1000000))⟩,
    ⟨137, true, ((mkRat (369587) 1000000))⟩,
    ⟨234, true, ((mkRat (482141) 1000000))⟩,
    ⟨235, true, ((mkRat (2407) 8000))⟩,
    ⟨237, true, ((mkRat (36809) 125000))⟩,
    ⟨239, true, ((mkRat (291291) 1000000))⟩,
    ⟨258, true, ((mkRat (368263) 1000000))⟩,
    ⟨347, true, ((mkRat (69149) 200000))⟩,
    ⟨348, true, ((mkRat (90547) 250000))⟩,
    ⟨358, true, ((mkRat (415007) 1000000))⟩,
    ⟨467, true, ((mkRat (86987) 250000))⟩,
    ⟨568, true, ((mkRat (33409) 100000))⟩,
    ⟨15, true, ((mkRat (50331) 500000))⟩,
    ⟨136, true, ((mkRat (68871) 500000))⟩,
    ⟨368, true, ((mkRat (41917) 250000))⟩,
    ⟨367, true, ((mkRat (57351) 500000))⟩,
    ⟨134, true, ((mkRat (17557) 125000))⟩,
    ⟨124, true, ((mkRat (116297) 1000000))⟩,
    ⟨256, true, ((mkRat (129423) 1000000))⟩,
    ⟨245, true, ((mkRat (65693) 500000))⟩,
    ⟨135, true, ((mkRat (11033) 50000))⟩,
    ⟨139, true, ((mkRat (30797) 250000))⟩,
    ⟨249, true, ((mkRat (49399) 250000))⟩,
    ⟨157, true, ((mkRat (228137) 1000000))⟩,
    ⟨126, true, ((mkRat (212023) 1000000))⟩,
    ⟨246, true, ((mkRat (113149) 500000))⟩,
    ⟨56, true, ((mkRat (8219) 40000))⟩,
    ⟨29, true, ((mkRat (240847) 1000000))⟩,
    ⟨69, true, ((mkRat (26089) 125000))⟩,
    ⟨25, true, ((mkRat (171237) 1000000))⟩,
    ⟨67, true, ((mkRat (110083) 500000))⟩,
    ⟨389, true, ((mkRat (159617) 1000000))⟩,
    ⟨12, true, ((mkRat (364899) 1000000))⟩,
    ⟨13, true, ((mkRat (710021) 1000000))⟩,
    ⟨28, true, ((mkRat (426847) 1000000))⟩,
    ⟨35, true, ((mkRat (15659) 40000))⟩,
    ⟨37, true, ((mkRat (106967) 250000))⟩,
    ⟨39, true, ((mkRat (49339) 125000))⟩,
    ⟨234, true, ((mkRat (490129) 1000000))⟩,
    ⟨235, true, ((mkRat (315423) 1000000))⟩,
    ⟨237, true, ((mkRat (150351) 500000))⟩,
    ⟨238, true, ((mkRat (97063) 250000))⟩,
    ⟨348, true, ((mkRat (4679) 12500))⟩,
    ⟨345, true, ((mkRat (294509) 1000000))⟩,
    ⟨359, true, ((mkRat (93667) 500000))⟩,
    ⟨456, true, ((mkRat (188593) 1000000))⟩,
    ⟨457, true, ((mkRat (126549) 500000))⟩,
    ⟨458, true, ((mkRat (177781) 1000000))⟩,
    ⟨459, true, ((mkRat (18133) 125000))⟩,
    ⟨358, true, ((mkRat (439337) 1000000))⟩,
    ⟨379, true, ((mkRat (168771) 1000000))⟩,
    ⟨35, false, ((mkRat (23981) 40000))⟩,
    ⟨345, false, ((mkRat (502559) 1000000))⟩,
    ⟨578, true, ((mkRat (74249) 500000))⟩,
    ⟨16, false, ((mkRat (91163) 125000))⟩,
    ⟨68, false, ((mkRat (78071) 125000))⟩,
    ⟨136, true, ((mkRat (144369) 1000000))⟩,
    ⟨246, false, ((mkRat (103057) 250000))⟩,
    ⟨346, true, ((mkRat (177699) 1000000))⟩,
    ⟨368, true, ((mkRat (87903) 500000))⟩,
    ⟨467, true, ((mkRat (88311) 250000))⟩,
    ⟨469, true, ((mkRat (67933) 500000))⟩,
    ⟨678, true, ((mkRat (130461) 1000000))⟩,
    ⟨269, true, ((mkRat (53037) 500000))⟩,
    ⟨359, false, ((mkRat (41443) 100000))⟩,
    ⟨489, true, ((mkRat (128279) 1000000))⟩,
    ⟨367, true, ((mkRat (23811) 200000))⟩,
    ⟨16, true, ((mkRat (99401) 200000))⟩,
    ⟨156, true, ((mkRat (36123) 250000))⟩,
    ⟨689, true, ((mkRat (26513) 250000))⟩,
    ⟨256, true, ((mkRat (129439) 1000000))⟩,
    ⟨679, true, ((mkRat (33359) 250000))⟩,
    ⟨159, true, ((mkRat (25867) 200000))⟩,
    ⟨259, true, ((mkRat (49809) 250000))⟩,
    ⟨569, true, ((mkRat (74509) 500000))⟩,
    ⟨149, true, ((mkRat (99129) 1000000))⟩,
    ⟨49, false, ((mkRat (652041) 1000000))⟩,
    ⟨13, true, ((mkRat (367187) 500000))⟩,
    ⟨46, false, ((mkRat (143267) 200000))⟩,
    ⟨37, true, ((mkRat (432221) 1000000))⟩,
    ⟨48, true, ((mkRat (363781) 1000000))⟩,
    ⟨49, true, ((mkRat (41383) 125000))⟩,
    ⟨68, true, ((mkRat (101941) 250000))⟩,
    ⟨123, true, ((mkRat (28087) 62500))⟩,
    ⟨137, true, ((mkRat (384959) 1000000))⟩,
    ⟨234, true, ((mkRat (496997) 1000000))⟩,
    ⟨235, true, ((mkRat (315439) 1000000))⟩,
    ⟨239, true, ((mkRat (146037) 500000))⟩,
    ⟨258, true, ((mkRat (96309) 250000))⟩,
    ⟨347, true, ((mkRat (354771) 1000000))⟩,
    ⟨467, true, ((mkRat (181151) 500000))⟩,
    ⟨468, true, ((mkRat (370197) 1000000))⟩,
    ⟨568, true, ((mkRat (34807) 100000))⟩,
    ⟨136, true, ((mkRat (148147) 1000000))⟩,
    ⟨134, true, ((mkRat (28529) 200000))⟩,
    ⟨124, true, ((mkRat (64631) 500000))⟩,
    ⟨15, true, ((mkRat (113277) 1000000))⟩,
    ⟨367, true, ((mkRat (60913) 500000))⟩,
    ⟨256, true, ((mkRat (66671) 500000))⟩,
    ⟨245, true, ((mkRat (140183) 1000000))⟩,
    ⟨135, true, ((mkRat (11283) 50000))⟩,
    ⟨139, true, ((mkRat (63627) 500000))⟩,
    ⟨249, true, ((mkRat (207433) 1000000))⟩,
    ⟨157, true, ((mkRat (48021) 200000))⟩,
    ⟨126, true, ((mkRat (217029) 1000000))⟩,
    ⟨246, true, ((mkRat (113689) 500000))⟩,
    ⟨56, true, ((mkRat (109011) 500000))⟩,
    ⟨29, true, ((mkRat (122701) 500000))⟩,
    ⟨69, true, ((mkRat (215129) 1000000))⟩,
    ⟨25, true, ((mkRat (8681) 50000))⟩,
    ⟨67, true, ((mkRat (226063) 1000000))⟩,
    ⟨389, true, ((mkRat (165717) 1000000))⟩,
    ⟨12, true, ((mkRat (379897) 1000000))⟩,
    ⟨13, true, ((mkRat (92269) 125000))⟩,
    ⟨19, true, ((mkRat (83903) 250000))⟩,
    ⟨28, true, ((mkRat (215701) 500000))⟩,
    ⟨35, true, ((mkRat (202011) 500000))⟩,
    ⟨37, true, ((mkRat (440889) 1000000))⟩,
    ⟨39, true, ((mkRat (401129) 1000000))⟩,
    ⟨137, true, ((mkRat (15561) 40000))⟩,
    ⟨234, true, ((mkRat (498077) 1000000))⟩,
    ⟨235, true, ((mkRat (159671) 500000))⟩,
    ⟨237, true, ((mkRat (153913) 500000))⟩,
    ⟨348, true, ((mkRat (96749) 250000))⟩,
    ⟨159, true, ((mkRat (67121) 500000))⟩,
    ⟨379, true, ((mkRat (171763) 1000000))⟩,
    ⟨345, true, ((mkRat (30409) 100000))⟩,
    ⟨357, true, ((mkRat (348091) 1000000))⟩,
    ⟨359, true, ((mkRat (194393) 1000000))⟩,
    ⟨457, true, ((mkRat (260407) 1000000))⟩,
    ⟨458, true, ((mkRat (94851) 500000))⟩,
    ⟨459, true, ((mkRat (75393) 500000))⟩,
    ⟨25, true, ((mkRat (7027) 40000))⟩,
    ⟨35, false, ((mkRat (73743) 125000))⟩,
    ⟨345, false, ((mkRat (122503) 250000))⟩,
    ⟨578, true, ((mkRat (150303) 1000000))⟩,
    ⟨16, false, ((mkRat (145023) 200000))⟩,
    ⟨68, false, ((mkRat (309833) 500000))⟩,
    ⟨136, true, ((mkRat (151937) 1000000))⟩,
    ⟨169, true, ((mkRat (161201) 1000000))⟩,
    ⟨246, false, ((mkRat (405861) 1000000))⟩,
    ⟨346, true, ((mkRat (36419) 200000))⟩,
    ⟨367, true, ((mkRat (15547) 125000))⟩,
    ⟨369, true, ((mkRat (93879) 1000000))⟩,
    ⟨467, true, ((mkRat (363633) 1000000))⟩,
    ⟨469, true, ((mkRat (69819) 500000))⟩,
    ⟨678, true, ((mkRat (65677) 500000))⟩,
    ⟨269, true, ((mkRat (5309) 50000))⟩,
    ⟨359, false, ((mkRat (202801) 500000))⟩,
    ⟨489, true, ((mkRat (129869) 1000000))⟩,
    ⟨16, true, ((mkRat (255819) 500000))⟩,
    ⟨156, true, ((mkRat (18477) 125000))⟩,
    ⟨456, true, ((mkRat (39171) 200000))⟩,
    ⟨689, true, ((mkRat (6703) 62500))⟩,
    ⟨679, true, ((mkRat (6769) 50000))⟩,
    ⟨259, true, ((mkRat (13041) 62500))⟩,
    ⟨569, true, ((mkRat (153607) 1000000))⟩,
    ⟨149, true, ((mkRat (24853) 250000))⟩,
    ⟨49, false, ((mkRat (81113) 125000))⟩,
    ⟨13, true, ((mkRat (30263) 40000))⟩,
    ⟨24, true, ((mkRat (204429) 500000))⟩,
    ⟨46, false, ((mkRat (711939) 1000000))⟩,
    ⟨37, true, ((mkRat (443439) 1000000))⟩,
    ⟨39, true, ((mkRat (50251) 125000))⟩,
    ⟨48, true, ((mkRat (187851) 500000))⟩,
    ⟨49, true, ((mkRat (168393) 500000))⟩,
    ⟨68, true, ((mkRat (415377) 1000000))⟩,
    ⟨123, true, ((mkRat (230983) 500000))⟩,
    ⟨137, true, ((mkRat (392017) 1000000))⟩,
    ⟨234, true, ((mkRat (502473) 1000000))⟩,
    ⟨239, true, ((mkRat (293059) 1000000))⟩,
    ⟨258, true, ((mkRat (12333) 31250))⟩,
    ⟨347, true, ((mkRat (357763) 1000000))⟩,
    ⟨348, true, ((mkRat (194293) 500000))⟩,
    ⟨358, true, ((mkRat (45311) 100000))⟩,
    ⟨467, true, ((mkRat (184009) 500000))⟩,
    ⟨468, true, ((mkRat (75351) 200000))⟩,
    ⟨568, true, ((mkRat (70771) 200000))⟩,
    ⟨139, true, ((mkRat (129383) 1000000))⟩,
    ⟨136, true, ((mkRat (154841) 1000000))⟩,
    ⟨368, true, ((mkRat (5651) 31250))⟩,
    ⟨369, true, ((mkRat (94017) 1000000))⟩,
    ⟨134, true, ((mkRat (71853) 500000))⟩,
    ⟨124, true, ((mkRat (34119) 250000))⟩,
    ⟨15, true, ((mkRat (29877) 250000))⟩,
    ⟨25, true, ((mkRat (176191) 1000000))⟩,
    ⟨367, true, ((mkRat (63027) 500000))⟩,
    ⟨256, true, ((mkRat (33741) 250000))⟩,
    ⟨245, true, ((mkRat (72389) 500000))⟩,
    ⟨135, true, ((mkRat (227961) 1000000))⟩,
    ⟨249, true, ((mkRat (106299) 500000))⟩,
    ⟨157, true, ((mkRat (122691) 500000))⟩,
    ⟨158, true, ((mkRat (199209) 1000000))⟩,
    ⟨126, true, ((mkRat (220531) 1000000))⟩,
    ⟨246, true, ((mkRat (28467) 125000))⟩,
    ⟨56, true, ((mkRat (111531) 500000))⟩,
    ⟨29, true, ((mkRat (246789) 1000000))⟩,
    ⟨69, true, ((mkRat (218303) 1000000))⟩,
    ⟨67, true, ((mkRat (14337) 62500))⟩,
    ⟨189, true, ((mkRat (1287) 10000))⟩,
    ⟨389, true, ((mkRat (21119) 125000))⟩,
    ⟨12, true, ((mkRat (388699) 1000000))⟩,
    ⟨13, true, ((mkRat (759479) 1000000))⟩,
    ⟨18, true, ((mkRat (411717) 1000000))⟩,
    ⟨19, true, ((mkRat (1387) 4000))⟩,
    ⟨24, true, ((mkRat (413969) 1000000))⟩,
    ⟨28, true, ((mkRat (432789) 1000000))⟩,
    ⟨35, true, ((mkRat (204531) 500000))⟩,
    ⟨37, true, ((mkRat (224223) 500000))⟩,
    ⟨39, true, ((mkRat (10133) 25000))⟩,
    ⟨68, true, ((mkRat (418551) 1000000))⟩,
    ⟨168, true, ((mkRat (397149) 1000000))⟩,
    ⟨234, true, ((mkRat (502831) 1000000))⟩,
    ⟨235, true, ((mkRat (80241) 250000))⟩,
    ⟨237, true, ((mkRat (156027) 500000))⟩,
    ⟨238, true, ((mkRat (50177) 125000))⟩,
    ⟨239, true, ((mkRat (293197) 1000000))⟩,
    ⟨348, true, ((mkRat (391821) 1000000))⟩,
    ⟨159, true, ((mkRat (68789) 500000))⟩,
    ⟨379, true, ((mkRat (87061) 500000))⟩,
    ⟨345, true, ((mkRat (309041) 1000000))⟩,
    ⟨359, true, ((mkRat (198193) 1000000))⟩,
    ⟨457, true, ((mkRat (131911) 500000))⟩,
    ⟨458, true, ((mkRat (39479) 200000))⟩,
    ⟨459, true, ((mkRat (15443) 100000))⟩,
    ⟨357, true, ((mkRat (353799) 1000000))⟩,
    ⟨358, true, ((mkRat (57357) 125000))⟩,
    ⟨25, true, ((mkRat (90163) 500000))⟩,
    ⟨35, false, ((mkRat (584993) 1000000))⟩,
    ⟨345, false, ((mkRat (121243) 250000))⟩,
    ⟨578, true, ((mkRat (37809) 250000))⟩,
    ⟨16, false, ((mkRat (45181) 62500))⟩,
    ⟨68, false, ((mkRat (61707) 100000))⟩,
    ⟨136, true, ((mkRat (156979) 1000000))⟩,
    ⟨169, true, ((mkRat (82621) 500000))⟩,
    ⟨246, false, ((mkRat (50187) 125000))⟩,
    ⟨346, true, ((mkRat (184423) 1000000))⟩,
    ⟨367, true, ((mkRat (127537) 1000000))⟩,
    ⟨368, true, ((mkRat (45819) 250000))⟩,
    ⟨369, true, ((mkRat (11993) 125000))⟩,
    ⟨467, true, ((mkRat (36803) 100000))⟩,
    ⟨469, true, ((mkRat (70761) 500000))⟩,
    ⟨678, true, ((mkRat (131827) 1000000))⟩,
    ⟨269, true, ((mkRat (21243) 200000))⟩,
    ⟨189, true, ((mkRat (32853) 250000))⟩,
    ⟨359, false, ((mkRat (16049) 40000))⟩,
    ⟨489, true, ((mkRat (65237) 500000))⟩,
    ⟨16, true, ((mkRat (521169) 1000000))⟩,
    ⟨156, true, ((mkRat (149301) 1000000))⟩,
    ⟨456, true, ((mkRat (6259) 31250))⟩,
    ⟨689, true, ((mkRat (107881) 1000000))⟩,
    ⟨679, true, ((mkRat (68143) 500000))⟩,
    ⟨259, true, ((mkRat (213503) 1000000))⟩,
    ⟨569, true, ((mkRat (31203) 200000))⟩,
    ⟨149, true, ((mkRat (99549) 1000000))⟩,
    ⟨49, false, ((mkRat (323553) 500000))⟩,
    ⟨13, true, ((mkRat (192787) 250000))⟩,
    ⟨24, true, ((mkRat (52263) 125000))⟩,
    ⟨46, false, ((mkRat (709611) 1000000))⟩,
    ⟨37, true, ((mkRat (449929) 1000000))⟩,
    ⟨38, true, ((mkRat (694827) 1000000))⟩,
    ⟨39, true, ((mkRat (407247) 1000000))⟩,
    ⟨48, true, ((mkRat (76679) 200000))⟩,
    ⟨49, true, ((mkRat (34043) 100000))⟩,
    ⟨68, true, ((mkRat (26199) 62500))⟩,
    ⟨123, true, ((mkRat (47051) 100000))⟩,
    ⟨137, true, ((mkRat (79301) 200000))⟩,
    ⟨167, true, ((mkRat (12329) 31250))⟩,
    ⟨168, true, ((mkRat (80907) 200000))⟩,
    ⟨234, true, ((mkRat (505159) 1000000))⟩,
    ⟨258, true, ((mkRat (399503) 1000000))⟩,
    ⟨347, true, ((mkRat (180061) 500000))⟩,
    ⟨348, true, ((mkRat (196213) 500000))⟩,
    ⟨358, true, ((mkRat (92029) 200000))⟩,
    ⟨467, true, ((mkRat (46351) 125000))⟩,
    ⟨468, true, ((mkRat (379877) 1000000))⟩,
    ⟨568, true, ((mkRat (11153) 31250))⟩,
    ⟨139, true, ((mkRat (131951) 1000000))⟩,
    ⟨136, true, ((mkRat (79417) 500000))⟩,
    ⟨368, true, ((mkRat (183613) 1000000))⟩,
    ⟨369, true, ((mkRat (77) 800))⟩,
    ⟨134, true, ((mkRat (28857) 200000))⟩,
    ⟨124, true, ((mkRat (17493) 125000))⟩,
    ⟨15, true, ((mkRat (122157) 1000000))⟩,
    ⟨25, true, ((mkRat (36733) 200000))⟩,
    ⟨367, true, ((mkRat (12861) 100000))⟩,
    ⟨256, true, ((mkRat (16977) 125000))⟩,
    ⟨189, true, ((mkRat (132947) 1000000))⟩,
    ⟨245, true, ((mkRat (4591) 31250))⟩,
    ⟨135, true, ((mkRat (229381) 1000000))⟩,
    ⟨157, true, ((mkRat (62061) 250000))⟩,
    ⟨158, true, ((mkRat (203133) 1000000))⟩,
    ⟨126, true, ((mkRat (222813) 1000000))⟩,
    ⟨246, true, ((mkRat (228019) 1000000))⟩,
    ⟨268, true, ((mkRat (127683) 1000000))⟩,
    ⟨56, true, ((mkRat (225257) 1000000))⟩,
    ⟨29, true, ((mkRat (30919) 125000))⟩,
    ⟨69, true, ((mkRat (13747) 62500))⟩,
    ⟨67, true, ((mkRat (11643) 50000))⟩,
    ⟨389, true, ((mkRat (3413) 20000))⟩,
    ⟨12, true, ((mkRat (199411) 500000))⟩,
    ⟨13, true, ((mkRat (773003) 1000000))⟩,
    ⟨18, true, ((mkRat (41829) 100000))⟩,
    ⟨19, true, ((mkRat (70547) 200000))⟩,
    ⟨24, true, ((mkRat (423577) 1000000))⟩,
    ⟨28, true, ((mkRat (54169) 125000))⟩,
    ⟨35, true, ((mkRat (411257) 1000000))⟩,
    ⟨37, true, ((mkRat (45447) 100000))⟩,
    ⟨38, true, ((mkRat (695797) 1000000))⟩,
    ⟨39, true, ((mkRat (204601) 500000))⟩,
    ⟨68, true, ((mkRat (420833) 1000000))⟩,
    ⟨123, true, ((mkRat (474647) 1000000))⟩,
    ⟨168, true, ((mkRat (40607) 100000))⟩,
    ⟨234, true, ((mkRat (252721) 500000))⟩,
    ⟨235, true, ((mkRat (40227) 125000))⟩,
    ⟨237, true, ((mkRat (31461) 100000))⟩,
    ⟨238, true, ((mkRat (50537) 125000))⟩,
    ⟨239, true, ((mkRat (59093) 200000))⟩,
    ⟨348, true, ((mkRat (98531) 250000))⟩,
    ⟨129, true, ((mkRat (264847) 1000000))⟩,
    ⟨159, true, ((mkRat (17427) 125000))⟩,
    ⟨379, true, ((mkRat (43887) 250000))⟩,
    ⟨345, true, ((mkRat (155681) 500000))⟩,
    ⟨359, true, ((mkRat (201551) 1000000))⟩,
    ⟨457, true, ((mkRat (265689) 1000000))⟩,
    ⟨458, true, ((mkRat (201453) 1000000))⟩,
    ⟨459, true, ((mkRat (156391) 1000000))⟩,
    ⟨357, true, ((mkRat (5594) 15625))⟩,
    ⟨358, true, ((mkRat (28881) 62500))⟩,
    ⟨25, true, ((mkRat (741) 4000))⟩,
    ⟨35, false, ((mkRat (36417) 62500))⟩,
    ⟨345, false, ((mkRat (482777) 1000000))⟩,
    ⟨578, true, ((mkRat (75837) 500000))⟩,
    ⟨16, false, ((mkRat (721843) 1000000))⟩,
    ⟨68, false, ((mkRat (307919) 500000))⟩,
    ⟨136, true, ((mkRat (15999) 100000))⟩,
    ⟨169, true, ((mkRat (168381) 1000000))⟩,
    ⟨246, false, ((mkRat (199179) 500000))⟩,
    ⟨346, true, ((mkRat (23191) 125000))⟩,
    ⟨367, true, ((mkRat (1621) 12500))⟩,
    ⟨368, true, ((mkRat (18481) 100000))⟩,
    ⟨369, true, ((mkRat (97481) 1000000))⟩,
    ⟨469, true, ((mkRat (142609) 1000000))⟩,
    ⟨678, true, ((mkRat (33013) 250000))⟩,
    ⟨258, false, ((mkRat (125957) 200000))⟩,
    ⟨269, true, ((mkRat (106243) 1000000))⟩,
    ⟨189, true, ((mkRat (134597) 1000000))⟩,
    ⟨359, false, ((mkRat (399043) 1000000))⟩,
    ⟨679, true, ((mkRat (68511) 500000))⟩,
    ⟨489, true, ((mkRat (65381) 500000))⟩,
    ⟨16, true, ((mkRat (21199) 40000))⟩,
    ⟨46, true, ((mkRat (280159) 500000))⟩,
    ⟨156, true, ((mkRat (7507) 50000))⟩,
    ⟨456, true, ((mkRat (202407) 1000000))⟩,
    ⟨689, true, ((mkRat (54107) 500000))⟩,
    ⟨256, true, ((mkRat (135961) 1000000))⟩,
    ⟨468, false, ((mkRat (315557) 500000))⟩,
    ⟨149, true, ((mkRat (24983) 250000))⟩,
    ⟨259, true, ((mkRat (107919) 500000))⟩,
    ⟨49, false, ((mkRat (646153) 1000000))⟩,
    ⟨13, true, ((mkRat (156593) 200000))⟩,
    ⟨24, true, ((mkRat (212581) 500000))⟩,
    ⟨46, false, ((mkRat (354253) 500000))⟩,
    ⟨37, true, ((mkRat (22777) 50000))⟩,
    ⟨38, true, ((mkRat (698643) 1000000))⟩,
    ⟨39, true, ((mkRat (410433) 1000000))⟩,
    ⟨48, true, ((mkRat (387453) 1000000))⟩,
    ⟨49, true, ((mkRat (342391) 1000000))⟩,
    ⟨68, true, ((mkRat (210583) 500000))⟩,
    ⟨123, true, ((mkRat (475803) 1000000))⟩,
    ⟨137, true, ((mkRat (400499) 1000000))⟩,
    ⟨167, true, ((mkRat (398403) 1000000))⟩,
    ⟨168, true, ((mkRat (51399) 125000))⟩,
    ⟨234, true, ((mkRat (506547) 1000000))⟩,
    ⟨235, true, ((mkRat (321961) 1000000))⟩,
    ⟨258, true, ((mkRat (200919) 500000))⟩,
    ⟨347, true, ((mkRat (90387) 250000))⟩,
    ⟨348, true, ((mkRat (98603) 250000))⟩,
    ⟨358, true, ((mkRat (465201) 1000000))⟩,
    ⟨467, true, ((mkRat (372631) 1000000))⟩,
    ⟨468, true, ((mkRat (76317) 200000))⟩,
    ⟨256, true, ((mkRat (13637) 100000))⟩,
    ⟨139, true, ((mkRat (133769) 1000000))⟩,
    ⟨136, true, ((mkRat (8079) 50000))⟩,
    ⟨368, true, ((mkRat (1161) 6250))⟩,
    ⟨369, true, ((mkRat (48839) 500000))⟩,
    ⟨134, true, ((mkRat (145003) 1000000))⟩,
    ⟨124, true, ((mkRat (17713) 125000))⟩,
    ⟨15, true, ((mkRat (123409) 1000000))⟩,
    ⟨25, true, ((mkRat (187169) 1000000))⟩,
    ⟨367, true, ((mkRat (65153) 500000))⟩,
    ⟨189, true, ((mkRat (33899) 250000))⟩,
    ⟨245, true, ((mkRat (36989) 250000))⟩,
    ⟨135, true, ((mkRat (230259) 1000000))⟩,
    ⟨157, true, ((mkRat (10001) 40000))⟩,
    ⟨158, true, ((mkRat (205527) 1000000))⟩,
    ⟨126, true, ((mkRat (44941) 200000))⟩,
    ⟨246, true, ((mkRat (228189) 1000000))⟩,
    ⟨268, true, ((mkRat (6407) 50000))⟩,
    ⟨56, true, ((mkRat (226539) 1000000))⟩,
    ⟨29, true, ((mkRat (247621) 1000000))⟩,
    ⟨69, true, ((mkRat (138) 625))⟩,
    ⟨67, true, ((mkRat (117681) 500000))⟩,
    ⟨389, true, ((mkRat (171499) 1000000))⟩,
    ⟨12, true, ((mkRat (201789) 500000))⟩,
    ⟨13, true, ((mkRat (156911) 200000))⟩,
    ⟨18, true, ((mkRat (26371) 62500))⟩,
    ⟨19, true, ((mkRat (14233) 40000))⟩,
    ⟨24, true, ((mkRat (137) 320))⟩,
    ⟨28, true, ((mkRat (433621) 1000000))⟩,
    ⟨35, true, ((mkRat (412539) 1000000))⟩,
    ⟨37, true, ((mkRat (114667) 250000))⟩,
    ⟨38, true, ((mkRat (349963) 500000))⟩,
    ⟨39, true, ((mkRat (205739) 500000))⟩,
    ⟨68, true, ((mkRat (211007) 500000))⟩,
    ⟨123, true, ((mkRat (95857) 200000))⟩,
    ⟨137, true, ((mkRat (402317) 1000000))⟩,
    ⟨168, true, ((mkRat (412191) 1000000))⟩,
    ⟨234, true, ((mkRat (506717) 1000000))⟩,
    ⟨235, true, ((mkRat (32237) 100000))⟩,
    ⟨237, true, ((mkRat (158153) 500000))⟩,
    ⟨239, true, ((mkRat (296921) 1000000))⟩,
    ⟨348, true, ((mkRat (395261) 1000000))⟩,
    ⟨358, true, ((mkRat (9321) 20000))⟩,
    ⟨129, true, ((mkRat (53487) 200000))⟩,
    ⟨159, true, ((mkRat (140441) 1000000))⟩,
    ⟨379, true, ((mkRat (35299) 200000))⟩,
    ⟨345, true, ((mkRat (312771) 1000000))⟩,
    ⟨357, true, ((mkRat (36093) 100000))⟩,
    ⟨359, true, ((mkRat (203677) 1000000))⟩,
    ⟨457, true, ((mkRat (13337) 50000))⟩,
    ⟨458, true, ((mkRat (101791) 500000))⟩,
    ⟨459, true, ((mkRat (78829) 500000))⟩,
    ⟨25, true, ((mkRat (187701) 1000000))⟩,
    ⟨35, false, ((mkRat (581263) 1000000))⟩,
    ⟨345, false, ((mkRat (96299) 200000))⟩,
    ⟨578, true, ((mkRat (151939) 1000000))⟩,
    ⟨26, true, ((mkRat (23283) 250000))⟩,
    ⟨16, false, ((mkRat (1803) 2500))⟩,
    ⟨68, false, ((mkRat (123017) 200000))⟩,
    ⟨136, true, ((mkRat (81183) 500000))⟩,
    ⟨169, true, ((mkRat (42591) 250000))⟩,
    ⟨246, false, ((mkRat (198343) 500000))⟩,
    ⟨346, true, ((mkRat (46551) 250000))⟩,
    ⟨367, true, ((mkRat (32783) 250000))⟩,
    ⟨368, true, ((mkRat (186551) 1000000))⟩,
    ⟨369, true, ((mkRat (49211) 500000))⟩,
    ⟨469, true, ((mkRat (71623) 500000))⟩,
    ⟨678, true, ((mkRat (132189) 1000000))⟩,
    ⟨258, false, ((mkRat (314571) 500000))⟩,
    ⟨269, true, ((mkRat (106273) 1000000))⟩,
    ⟨189, true, ((mkRat (27311) 200000))⟩,
    ⟨359, false, ((mkRat (99453) 250000))⟩,
    ⟨679, true, ((mkRat (137593) 1000000))⟩,
    ⟨489, true, ((mkRat (26181) 200000))⟩,
    ⟨16, true, ((mkRat (535131) 1000000))⟩,
    ⟨46, true, ((mkRat (563083) 1000000))⟩,
    ⟨156, true, ((mkRat (150661) 1000000))⟩,
    ⟨456, true, ((mkRat (50881) 250000))⟩,
    ⟨689, true, ((mkRat (108381) 1000000))⟩,
    ⟨256, true, ((mkRat (136717) 1000000))⟩,
    ⟨468, false, ((mkRat (631027) 1000000))⟩,
    ⟨149, true, ((mkRat (100199) 1000000))⟩,
    ⟨259, true, ((mkRat (217003) 1000000))⟩,
    ⟨49, false, ((mkRat (645669) 1000000))⟩,
    ⟨13, true, ((mkRat (790497) 1000000))⟩,
    ⟨24, true, ((mkRat (428657) 1000000))⟩,
    ⟨46, false, ((mkRat (70783) 100000))⟩,
    ⟨37, true, ((mkRat (229747) 500000))⟩,
    ⟨38, true, ((mkRat (140313) 200000))⟩,
    ⟨39, true, ((mkRat (206111) 500000))⟩,
    ⟨48, true, ((mkRat (194791) 500000))⟩,
    ⟨49, true, ((mkRat (171829) 500000))⟩,
    ⟨68, true, ((mkRat (422181) 1000000))⟩,
    ⟨123, true, ((mkRat (480071) 1000000))⟩,
    ⟨137, true, ((mkRat (6301) 15625))⟩,
    ⟨167, true, ((mkRat (400957) 1000000))⟩,
    ⟨168, true, ((mkRat (4153) 10000))⟩,
    ⟨234, true, ((mkRat (507393) 1000000))⟩,
    ⟨235, true, ((mkRat (322717) 1000000))⟩,
    ⟨258, true, ((mkRat (403003) 1000000))⟩,
    ⟨347, true, ((mkRat (72499) 200000))⟩,
    ⟨348, true, ((mkRat (98851) 250000))⟩,
    ⟨358, true, ((mkRat (29261) 62500))⟩,
    ⟨467, true, ((mkRat (373839) 1000000))⟩,
    ⟨468, true, ((mkRat (95633) 250000))⟩,
    ⟨26, true, ((mkRat (93443) 1000000))⟩,
    ⟨256, true, ((mkRat (68491) 500000))⟩,
    ⟨139, true, ((mkRat (422) 3125))⟩,
    ⟨136, true, ((mkRat (163317) 1000000))⟩,
    ⟨368, true, ((mkRat (93577) 500000))⟩,
    ⟨369, true, ((mkRat (98541) 1000000))⟩,
    ⟨134, true, ((mkRat (145463) 1000000))⟩,
    ⟨124, true, ((mkRat (1427) 10000))⟩,
    ⟨15, true, ((mkRat (24831) 200000))⟩,
    ⟨25, true, ((mkRat (189099) 1000000))⟩,
    ⟨367, true, ((mkRat (131297) 1000000))⟩,
    ⟨189, true, ((mkRat (137139) 1000000))⟩,
    ⟨245, true, ((mkRat (148557) 1000000))⟩,
    ⟨135, true, ((mkRat (230961) 1000000))⟩,
    ⟨157, true, ((mkRat (251283) 1000000))⟩,
    ⟨158, true, ((mkRat (206999) 1000000))⟩,
    ⟨126, true, ((mkRat (226167) 1000000))⟩,
    ⟨246, true, ((mkRat (228509) 1000000))⟩,
    ⟨268, true, ((mkRat (128543) 1000000))⟩,
    ⟨56, true, ((mkRat (45469) 200000))⟩,
    ⟨29, true, ((mkRat (7743) 31250))⟩,
    ⟨69, true, ((mkRat (44249) 200000))⟩,
    ⟨67, true, ((mkRat (118371) 500000))⟩,
    ⟨389, true, ((mkRat (171971) 1000000))⟩,
    ⟨12, true, ((mkRat (203127) 500000))⟩,
    ⟨13, true, ((mkRat (98931) 125000))⟩,
    ⟨18, true, ((mkRat (212077) 500000))⟩,
    ⟨19, true, ((mkRat (89399) 250000))⟩,
    ⟨24, true, ((mkRat (6729) 15625))⟩,
    ⟨28, true, ((mkRat (27111) 62500))⟩,
    ⟨35, true, ((mkRat (82669) 200000))⟩,
    ⟨37, true, ((mkRat (461039) 1000000))⟩,
    ⟨38, true, ((mkRat (140467) 200000))⟩,
    ⟨39, true, ((mkRat (206393) 500000))⟩,
    ⟨68, true, ((mkRat (211313) 500000))⟩,
    ⟨123, true, ((mkRat (120621) 250000))⟩,
    ⟨137, true, ((mkRat (80907) 200000))⟩,
    ⟨168, true, ((mkRat (103971) 250000))⟩,
    ⟨234, true, ((mkRat (507713) 1000000))⟩,
    ⟨235, true, ((mkRat (161491) 500000))⟩,
    ⟨237, true, ((mkRat (317297) 1000000))⟩,
    ⟨239, true, ((mkRat (148907) 500000))⟩,
    ⟨348, true, ((mkRat (98969) 250000))⟩,
    ⟨358, true, ((mkRat (58581) 125000))⟩,
    ⟨129, true, ((mkRat (13461) 50000))⟩,
    ⟨159, true, ((mkRat (141147) 1000000))⟩,
    ⟨379, true, ((mkRat (22131) 125000))⟩,
    ⟨345, true, ((mkRat (156839) 500000))⟩,
    ⟨357, true, ((mkRat (181361) 500000))⟩,
    ⟨359, true, ((mkRat (205067) 1000000))⟩,
    ⟨457, true, ((mkRat (26749) 100000))⟩,
    ⟨458, true, ((mkRat (128) 625))⟩,
    ⟨459, true, ((mkRat (39617) 250000))⟩,
    ⟨25, true, ((mkRat (18911) 100000))⟩,
    ⟨35, false, ((mkRat (145089) 250000))⟩,
    ⟨345, false, ((mkRat (480689) 1000000))⟩,
    ⟨578, true, ((mkRat (15211) 100000))⟩,
    ⟨26, true, ((mkRat (93631) 1000000))⟩,
    ⟨16, false, ((mkRat (45049) 62500))⟩,
    ⟨68, false, ((mkRat (307299) 500000))⟩,
    ⟨136, true, ((mkRat (163837) 1000000))⟩,
    ⟨169, true, ((mkRat (85841) 500000))⟩,
    ⟨346, true, ((mkRat (2333) 12500))⟩,
    ⟨367, true, ((mkRat (33001) 250000))⟩,
    ⟨368, true, ((mkRat (37529) 200000))⟩,
    ⟨369, true, ((mkRat (1547) 15625))⟩,
    ⟨469, true, ((mkRat (71829) 500000))⟩,
    ⟨678, true, ((mkRat (66139) 500000))⟩,
    ⟨258, false, ((mkRat (628761) 1000000))⟩,
    ⟨269, true, ((mkRat (106353) 1000000))⟩,
    ⟨189, true, ((mkRat (2152) 15625))⟩,
    ⟨359, false, ((mkRat (397107) 1000000))⟩,
    ⟨679, true, ((mkRat (137973) 1000000))⟩,
    ⟨489, true, ((mkRat (65491) 500000))⟩,
    ⟨16, true, ((mkRat (538109) 1000000))⟩,
    ⟨46, true, ((mkRat (564623) 1000000))⟩,
    ⟨156, true, ((mkRat (30209) 200000))⟩,
    ⟨456, true, ((mkRat (102107) 500000))⟩,
    ⟨689, true, ((mkRat (108473) 1000000))⟩,
    ⟨256, true, ((mkRat (137267) 1000000))⟩,
    ⟨468, false, ((mkRat (630951) 1000000))⟩,
    ⟨149, true, ((mkRat (100351) 1000000))⟩,
    ⟨259, true, ((mkRat (27213) 125000))⟩,
    ⟨49, false, ((mkRat (645381) 1000000))⟩,
    ⟨13, true, ((mkRat (397473) 500000))⟩,
    ⟨24, true, ((mkRat (430667) 1000000))⟩,
    ⟨46, false, ((mkRat (353697) 500000))⟩,
    ⟨37, true, ((mkRat (230873) 500000))⟩,
    ⟨38, true, ((mkRat (703271) 1000000))⟩,
    ⟨39, true, ((mkRat (413253) 1000000))⟩,
    ⟨48, true, ((mkRat (977) 2500))⟩,
    ⟨49, true, ((mkRat (86117) 250000))⟩,
    ⟨68, true, ((mkRat (211359) 500000))⟩,
    ⟨123, true, ((mkRat (120751) 250000))⟩,
    ⟨137, true, ((mkRat (12659) 31250))⟩,
    ⟨167, true, ((mkRat (80531) 200000))⟩,
    ⟨168, true, ((mkRat (417883) 1000000))⟩,
    ⟨234, true, ((mkRat (508149) 1000000))⟩,
    ⟨235, true, ((mkRat (323267) 1000000))⟩,
    ⟨258, true, ((mkRat (50463) 125000))⟩,
    ⟨347, true, ((mkRat (45381) 125000))⟩,
    ⟨348, true, ((mkRat (395953) 1000000))⟩,
    ⟨358, true, ((mkRat (235019) 500000))⟩,
    ⟨467, true, ((mkRat (374631) 1000000))⟩,
    ⟨468, true, ((mkRat (383113) 1000000))⟩,
    ⟨26, true, ((mkRat (93777) 1000000))⟩,
    ⟨256, true, ((mkRat (34361) 250000))⟩,
    ⟨139, true, ((mkRat (135803) 1000000))⟩,
    ⟨136, true, ((mkRat (164397) 1000000))⟩,
    ⟨367, true, ((mkRat (66059) 500000))⟩,
    ⟨368, true, ((mkRat (94009) 500000))⟩,
    ⟨369, true, ((mkRat (99083) 1000000))⟩,
    ⟨134, true, ((mkRat (2277) 15625))⟩,
    ⟨124, true, ((mkRat (2867) 20000))⟩,
    ⟨15, true, ((mkRat (24931) 200000))⟩,
    ⟨25, true, ((mkRat (190287) 1000000))⟩,
    ⟨189, true, ((mkRat (69047) 500000))⟩,
    ⟨245, true, ((mkRat (29789) 200000))⟩,
    ⟨135, true, ((mkRat (231447) 1000000))⟩,
    ⟨157, true, ((mkRat (252091) 1000000))⟩,
    ⟨158, true, ((mkRat (207907) 1000000))⟩,
    ⟨126, true, ((mkRat (227093) 1000000))⟩,
    ⟨246, true, ((mkRat (57183) 250000))⟩,
    ⟨268, true, ((mkRat (128787) 1000000))⟩,
    ⟨56, true, ((mkRat (227839) 1000000))⟩,
    ⟨29, true, ((mkRat (123951) 500000))⟩,
    ⟨69, true, ((mkRat (27687) 125000))⟩,
    ⟨67, true, ((mkRat (29713) 125000))⟩,
    ⟨389, true, ((mkRat (34451) 200000))⟩,
    ⟨12, true, ((mkRat (203971) 500000))⟩,
    ⟨13, true, ((mkRat (397753) 500000))⟩,
    ⟨18, true, ((mkRat (212781) 500000))⟩,
    ⟨19, true, ((mkRat (179401) 500000))⟩,
    ⟨24, true, ((mkRat (54029) 125000))⟩,
    ⟨28, true, ((mkRat (216951) 500000))⟩,
    ⟨35, true, ((mkRat (413839) 1000000))⟩,
    ⟨37, true, ((mkRat (231411) 500000))⟩,
    ⟨38, true, ((mkRat (87967) 125000))⟩,
    ⟨39, true, ((mkRat (413579) 1000000))⟩,
    ⟨68, true, ((mkRat (422969) 1000000))⟩,
    ⟨123, true, ((mkRat (48449) 100000))⟩,
    ⟨137, true, ((mkRat (405851) 1000000))⟩,
    ⟨168, true, ((mkRat (418249) 1000000))⟩,
    ⟨234, true, ((mkRat (127093) 250000))⟩,
    ⟨235, true, ((mkRat (80861) 250000))⟩,
    ⟨237, true, ((mkRat (159059) 500000))⟩,
    ⟨239, true, ((mkRat (74609) 250000))⟩,
    ⟨348, true, ((mkRat (396237) 1000000))⟩,
    ⟨358, true, ((mkRat (235161) 500000))⟩,
    ⟨129, true, ((mkRat (13517) 50000))⟩,
    ⟨159, true, ((mkRat (35401) 250000))⟩,
    ⟨379, true, ((mkRat (88753) 500000))⟩,
    ⟨345, true, ((mkRat (62851) 200000))⟩,
    ⟨357, true, ((mkRat (18199) 50000))⟩,
    ⟨359, true, ((mkRat (205931) 1000000))⟩,
    ⟨457, true, ((mkRat (33499) 125000))⟩,
    ⟨458, true, ((mkRat (205579) 1000000))⟩,
    ⟨459, true, ((mkRat (39749) 250000))⟩,
    ⟨35, false, ((mkRat (579779) 1000000))⟩,
    ⟨345, false, ((mkRat (96039) 200000))⟩,
    ⟨578, true, ((mkRat (152219) 1000000))⟩,
    ⟨26, true, ((mkRat (3757) 40000))⟩,
    ⟨16, false, ((mkRat (720519) 1000000))⟩,
    ⟨68, false, ((mkRat (38393) 62500))⟩,
    ⟨136, true, ((mkRat (164729) 1000000))⟩,
    ⟨169, true, ((mkRat (172503) 1000000))⟩,
    ⟨346, true, ((mkRat (93459) 500000))⟩,
    ⟨367, true, ((mkRat (132623) 1000000))⟩,
    ⟨368, true, ((mkRat (7533) 40000))⟩,
    ⟨369, true, ((mkRat (99373) 1000000))⟩,
    ⟨469, true, ((mkRat (143923) 1000000))⟩,
    ⟨678, true, ((mkRat (66167) 500000))⟩,
    ⟨258, false, ((mkRat (314261) 500000))⟩,
    ⟨269, true, ((mkRat (26601) 250000))⟩,
    ⟨189, true, ((mkRat (138467) 1000000))⟩,
    ⟨679, true, ((mkRat (69111) 500000))⟩,
    ⟨489, true, ((mkRat (131027) 1000000))⟩,
    ⟨16, true, ((mkRat (53993) 100000))⟩,
    ⟨46, true, ((mkRat (565581) 1000000))⟩,
    ⟨156, true, ((mkRat (151299) 1000000))⟩,
    ⟨456, true, ((mkRat (204661) 1000000))⟩,
    ⟨689, true, ((mkRat (108529) 1000000))⟩,
    ⟨256, true, ((mkRat (137621) 1000000))⟩,
    ⟨468, false, ((mkRat (126181) 200000))⟩,
    ⟨149, true, ((mkRat (2009) 20000))⟩,
    ⟨259, true, ((mkRat (218161) 1000000))⟩,
    ⟨49, false, ((mkRat (1613) 2500))⟩,
    ⟨13, true, ((mkRat (797659) 1000000))⟩,
    ⟨46, false, ((mkRat (176779) 250000))⟩,
    ⟨37, true, ((mkRat (463327) 1000000))⟩,
    ⟨38, true, ((mkRat (352147) 500000))⟩,
    ⟨39, true, ((mkRat (413869) 1000000))⟩,
    ⟨48, true, ((mkRat (391579) 1000000))⟩,
    ⟨49, true, ((mkRat (86249) 250000))⟩,
    ⟨68, true, ((mkRat (16921) 40000))⟩,
    ⟨123, true, ((mkRat (242411) 500000))⟩,
    ⟨137, true, ((mkRat (406309) 1000000))⟩,
    ⟨167, true, ((mkRat (16149) 40000))⟩,
    ⟨168, true, ((mkRat (419499) 1000000))⟩,
    ⟨234, true, ((mkRat (10173) 20000))⟩,
    ⟨235, true, ((mkRat (323621) 1000000))⟩,
    ⟨258, true, ((mkRat (404161) 1000000))⟩,
    ⟨347, true, ((mkRat (181753) 500000))⟩,
    ⟨348, true, ((mkRat (198141) 500000))⟩,
    ⟨358, true, ((mkRat (235593) 500000))⟩,
    ⟨467, true, ((mkRat (75029) 200000))⟩,
    ⟨468, true, ((mkRat (383479) 1000000))⟩,
    ⟨26, true, ((mkRat (18803) 200000))⟩,
    ⟨256, true, ((mkRat (27547) 200000))⟩,
    ⟨139, true, ((mkRat (136261) 1000000))⟩,
    ⟨136, true, ((mkRat (82537) 500000))⟩,
    ⟨367, true, ((mkRat (4147) 31250))⟩,
    ⟨368, true, ((mkRat (188553) 1000000))⟩,
    ⟨369, true, ((mkRat (99419) 1000000))⟩,
    ⟨134, true, ((mkRat (1459) 10000))⟩,
    ⟨124, true, ((mkRat (28753) 200000))⟩,
    ⟨15, true, ((mkRat (124973) 1000000))⟩,
    ⟨25, true, ((mkRat (191039) 1000000))⟩,
    ⟨189, true, ((mkRat (27739) 200000))⟩,
    ⟨245, true, ((mkRat (149191) 1000000))⟩,
    ⟨135, true, ((mkRat (231751) 1000000))⟩,
    ⟨157, true, ((mkRat (63157) 250000))⟩,
    ⟨158, true, ((mkRat (8339) 40000))⟩,
    ⟨126, true, ((mkRat (22769) 100000))⟩,
    ⟨246, true, ((mkRat (228899) 1000000))⟩,
    ⟨268, true, ((mkRat (64469) 500000))⟩,
    ⟨56, true, ((mkRat (28519) 125000))⟩,
    ⟨29, true, ((mkRat (61997) 250000))⟩,
    ⟨69, true, ((mkRat (13853) 62500))⟩,
    ⟨67, true, ((mkRat (23841) 100000))⟩,
    ⟨389, true, ((mkRat (172433) 1000000))⟩,
    ⟨12, true, ((mkRat (102253) 250000))⟩,
    ⟨13, true, ((mkRat (199501) 250000))⟩,
    ⟨18, true, ((mkRat (26653) 62500))⟩,
    ⟨24, true, ((mkRat (43323) 100000))⟩,
    ⟨28, true, ((mkRat (108497) 250000))⟩,
    ⟨35, true, ((mkRat (51769) 125000))⟩,
    ⟨37, true, ((mkRat (232057) 500000))⟩,
    ⟨38, true, ((mkRat (352289) 500000))⟩,
    ⟨39, true, ((mkRat (414067) 1000000))⟩,
    ⟨68, true, ((mkRat (423177) 1000000))⟩,
    ⟨123, true, ((mkRat (121441) 250000))⟩,
    ⟨137, true, ((mkRat (406767) 1000000))⟩,
    ⟨168, true, ((mkRat (419727) 1000000))⟩,
    ⟨234, true, ((mkRat (508817) 1000000))⟩,
    ⟨235, true, ((mkRat (64747) 200000))⟩,
    ⟨237, true, ((mkRat (19919) 62500))⟩,
    ⟨239, true, ((mkRat (298823) 1000000))⟩,
    ⟨348, true, ((mkRat (19823) 50000))⟩,
    ⟨358, true, ((mkRat (117841) 250000))⟩,
    ⟨129, true, ((mkRat (271051) 1000000))⟩,
    ⟨379, true, ((mkRat (177833) 1000000))⟩,
    ⟨345, true, ((mkRat (31463) 100000))⟩,
    ⟨357, true, ((mkRat (182431) 500000))⟩,
    ⟨359, true, ((mkRat (206459) 1000000))⟩,
    ⟨458, true, ((mkRat (644) 3125))⟩,
    ⟨459, true, ((mkRat (159341) 1000000))⟩,
    ⟨35, false, ((mkRat (144851) 250000))⟩,
    ⟨345, false, ((mkRat (239941) 500000))⟩,
    ⟨578, true, ((mkRat (152289) 1000000))⟩,
    ⟨26, true, ((mkRat (94109) 1000000))⟩,
    ⟨16, false, ((mkRat (360173) 500000))⟩,
    ⟨68, false, ((mkRat (307043) 500000))⟩,
    ⟨136, true, ((mkRat (33057) 200000))⟩,
    ⟨346, true, ((mkRat (187099) 1000000))⟩,
    ⟨367, true, ((mkRat (66529) 500000))⟩,
    ⟨368, true, ((mkRat (151) 800))⟩,
    ⟨369, true, ((mkRat (249) 2500))⟩,
    ⟨469, true, ((mkRat (4503) 31250))⟩,
    ⟨678, true, ((mkRat (132371) 1000000))⟩,
    ⟨258, false, ((mkRat (628369) 1000000))⟩,
    ⟨269, true, ((mkRat (53219) 500000))⟩,
    ⟨189, true, ((mkRat (34733) 250000))⟩,
    ⟨679, true, ((mkRat (6919) 50000))⟩,
    ⟨489, true, ((mkRat (26211) 200000))⟩,
    ⟨16, true, ((mkRat (541071) 1000000))⟩,
    ⟨46, true, ((mkRat (141547) 250000))⟩,
    ⟨156, true, ((mkRat (18933) 125000))⟩,
    ⟨689, true, ((mkRat (27141) 250000))⟩,
    ⟨468, false, ((mkRat (157719) 250000))⟩,
    ⟨149, true, ((mkRat (100513) 1000000))⟩,
    ⟨259, true, ((mkRat (54613) 250000))⟩,
    ⟨49, false, ((mkRat (645087) 1000000))⟩,
    ⟨13, true, ((mkRat (199839) 250000))⟩,
    ⟨346, false, ((mkRat (163923) 500000))⟩,
    ⟨46, false, ((mkRat (141387) 200000))⟩,
    ⟨37, true, ((mkRat (116117) 250000))⟩,
    ⟨38, true, ((mkRat (704927) 1000000))⟩,
    ⟨39, true, ((mkRat (51781) 125000))⟩,
    ⟨48, true, ((mkRat (4901) 12500))⟩,
    ⟨49, true, ((mkRat (345341) 1000000))⟩,
    ⟨68, true, ((mkRat (105803) 250000))⟩,
    ⟨234, true, ((mkRat (254499) 500000))⟩,
    ⟨239, true, ((mkRat (149519) 500000))⟩,
    ⟨258, true, ((mkRat (101113) 250000))⟩,
    ⟨347, true, ((mkRat (363833) 1000000))⟩,
    ⟨358, true, ((mkRat (117973) 250000))⟩,
    ⟨467, true, ((mkRat (93869) 250000))⟩,
    ⟨468, true, ((mkRat (76743) 200000))⟩,
    ⟨26, true, ((mkRat (47083) 500000))⟩,
    ⟨139, true, ((mkRat (136549) 1000000))⟩,
    ⟨136, true, ((mkRat (82751) 500000))⟩,
    ⟨367, true, ((mkRat (26623) 200000))⟩,
    ⟨368, true, ((mkRat (18889) 100000))⟩,
    ⟨369, true, ((mkRat (99629) 1000000))⟩,
    ⟨134, true, ((mkRat (146009) 1000000))⟩,
    ⟨124, true, ((mkRat (28807) 200000))⟩,
    ⟨15, true, ((mkRat (62587) 500000))⟩,
    ⟨245, true, ((mkRat (2987) 20000))⟩,
    ⟨249, true, ((mkRat (27653) 125000))⟩,
    ⟨246, true, ((mkRat (229009) 1000000))⟩,
    ⟨268, true, ((mkRat (16129) 125000))⟩,
    ⟨56, true, ((mkRat (228351) 1000000))⟩,
    ⟨29, true, ((mkRat (15503) 62500))⟩,
    ⟨25, true, ((mkRat (191641) 1000000))⟩,
    ⟨67, true, ((mkRat (47777) 200000))⟩,
    ⟨389, true, ((mkRat (172547) 1000000))⟩,
    ⟨13, true, ((mkRat (799573) 1000000))⟩,
    ⟨24, true, ((mkRat (433991) 1000000))⟩,
    ⟨28, true, ((mkRat (6782) 15625))⟩,
    ⟨35, true, ((mkRat (414351) 1000000))⟩,
    ⟨37, true, ((mkRat (93) 200))⟩,
    ⟨38, true, ((mkRat (352551) 500000))⟩,
    ⟨137, true, ((mkRat (203691) 500000))⟩,
    ⟨234, true, ((mkRat (127277) 250000))⟩,
    ⟨237, true, ((mkRat (63823) 200000))⟩,
    ⟨238, true, ((mkRat (205461) 500000))⟩,
    ⟨239, true, ((mkRat (299067) 1000000))⟩,
    ⟨248, true, ((mkRat (445279) 1000000))⟩,
    ⟨348, true, ((mkRat (198301) 500000))⟩,
    ⟨358, true, ((mkRat (236003) 500000))⟩,
    ⟨379, true, ((mkRat (89031) 500000))⟩,
    ⟨345, true, ((mkRat (31487) 100000))⟩,
    ⟨357, true, ((mkRat (9137) 25000))⟩,
    ⟨459, true, ((mkRat (31913) 200000))⟩,
    ⟨249, false, ((mkRat (100537) 200000))⟩,
    ⟨35, false, ((mkRat (144791) 250000))⟩,
    ⟨578, true, ((mkRat (30467) 200000))⟩,
    ⟨367, true, ((mkRat (26671) 200000))⟩,
    ⟨368, true, ((mkRat (37803) 200000))⟩,
    ⟨469, true, ((mkRat (9013) 62500))⟩,
    ⟨678, true, ((mkRat (66197) 500000))⟩,
    ⟨489, true, ((mkRat (131073) 1000000))⟩,
    ⟨689, true, ((mkRat (54293) 500000))⟩,
    ⟨468, false, ((mkRat (315429) 500000))⟩,
    ⟨49, false, ((mkRat (322507) 500000))⟩]
theorem bittt_node_rmpppmmmmpppmmmpStage1Records_eq : bittt_node_rmpppmmmmpppmmmpStage1Records = bittt_node_rmpppmmmmpppmmmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmpppmmmpStage1Area0_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area1_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area2_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area3_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area4_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area5_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area6_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area7_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area8_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area9_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area10_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area11_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area12_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area13_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area14_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area15_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area16_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area17_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area18_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area19_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area20_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area21_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area22_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area23_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area24_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area25_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area26_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area27_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area28_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area29_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area30_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area31_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area32_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area33_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area34_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area35_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area36_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area37_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area38_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area39_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area40_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area41_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area42_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (504,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area43_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (516,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area44_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (528,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area45_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (540,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area46_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (552,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area47_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (564,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area48_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (576,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area49_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (588,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area50_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (600,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area51_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (612,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area52_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (624,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area53_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (636,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area54_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (648,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area55_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (660,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area56_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (672,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area57_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (684,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area58_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (696,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area59_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (708,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area60_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (720,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area61_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (732,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area62_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (744,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area63_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (756,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area64_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (768,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area65_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (780,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area66_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (792,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area67_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (804,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area68_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (816,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area69_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (828,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area70_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (840,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area71_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (852,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area72_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (864,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area73_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (876,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area74_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (888,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area75_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (900,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area76_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records (912,11) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Area_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.area.check .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmpppmmmpStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12), (564, 12), (576, 12), (588, 12), (600, 12), (612, 12), (624, 12), (636, 12), (648, 12), (660, 12), (672, 12), (684, 12), (696, 12), (708, 12), (720, 12), (732, 12), (744, 12), (756, 12), (768, 12), (780, 12), (792, 12), (804, 12), (816, 12), (828, 12), (840, 12), (852, 12), (864, 12), (876, 12), (888, 12), (900, 12), (912, 11)] bittt_node_rmpppmmmmpppmmmpStage1Records_eq (by decide +kernel) bittt_node_rmpppmmmmpppmmmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmpStage1Area0_checked, bittt_node_rmpppmmmmpppmmmpStage1Area1_checked, bittt_node_rmpppmmmmpppmmmpStage1Area2_checked, bittt_node_rmpppmmmmpppmmmpStage1Area3_checked, bittt_node_rmpppmmmmpppmmmpStage1Area4_checked, bittt_node_rmpppmmmmpppmmmpStage1Area5_checked, bittt_node_rmpppmmmmpppmmmpStage1Area6_checked, bittt_node_rmpppmmmmpppmmmpStage1Area7_checked, bittt_node_rmpppmmmmpppmmmpStage1Area8_checked, bittt_node_rmpppmmmmpppmmmpStage1Area9_checked, bittt_node_rmpppmmmmpppmmmpStage1Area10_checked, bittt_node_rmpppmmmmpppmmmpStage1Area11_checked, bittt_node_rmpppmmmmpppmmmpStage1Area12_checked, bittt_node_rmpppmmmmpppmmmpStage1Area13_checked, bittt_node_rmpppmmmmpppmmmpStage1Area14_checked, bittt_node_rmpppmmmmpppmmmpStage1Area15_checked, bittt_node_rmpppmmmmpppmmmpStage1Area16_checked, bittt_node_rmpppmmmmpppmmmpStage1Area17_checked, bittt_node_rmpppmmmmpppmmmpStage1Area18_checked, bittt_node_rmpppmmmmpppmmmpStage1Area19_checked, bittt_node_rmpppmmmmpppmmmpStage1Area20_checked, bittt_node_rmpppmmmmpppmmmpStage1Area21_checked, bittt_node_rmpppmmmmpppmmmpStage1Area22_checked, bittt_node_rmpppmmmmpppmmmpStage1Area23_checked, bittt_node_rmpppmmmmpppmmmpStage1Area24_checked, bittt_node_rmpppmmmmpppmmmpStage1Area25_checked, bittt_node_rmpppmmmmpppmmmpStage1Area26_checked, bittt_node_rmpppmmmmpppmmmpStage1Area27_checked, bittt_node_rmpppmmmmpppmmmpStage1Area28_checked, bittt_node_rmpppmmmmpppmmmpStage1Area29_checked, bittt_node_rmpppmmmmpppmmmpStage1Area30_checked, bittt_node_rmpppmmmmpppmmmpStage1Area31_checked, bittt_node_rmpppmmmmpppmmmpStage1Area32_checked, bittt_node_rmpppmmmmpppmmmpStage1Area33_checked, bittt_node_rmpppmmmmpppmmmpStage1Area34_checked, bittt_node_rmpppmmmmpppmmmpStage1Area35_checked, bittt_node_rmpppmmmmpppmmmpStage1Area36_checked, bittt_node_rmpppmmmmpppmmmpStage1Area37_checked, bittt_node_rmpppmmmmpppmmmpStage1Area38_checked, bittt_node_rmpppmmmmpppmmmpStage1Area39_checked, bittt_node_rmpppmmmmpppmmmpStage1Area40_checked, bittt_node_rmpppmmmmpppmmmpStage1Area41_checked, bittt_node_rmpppmmmmpppmmmpStage1Area42_checked, bittt_node_rmpppmmmmpppmmmpStage1Area43_checked, bittt_node_rmpppmmmmpppmmmpStage1Area44_checked, bittt_node_rmpppmmmmpppmmmpStage1Area45_checked, bittt_node_rmpppmmmmpppmmmpStage1Area46_checked, bittt_node_rmpppmmmmpppmmmpStage1Area47_checked, bittt_node_rmpppmmmmpppmmmpStage1Area48_checked, bittt_node_rmpppmmmmpppmmmpStage1Area49_checked, bittt_node_rmpppmmmmpppmmmpStage1Area50_checked, bittt_node_rmpppmmmmpppmmmpStage1Area51_checked, bittt_node_rmpppmmmmpppmmmpStage1Area52_checked, bittt_node_rmpppmmmmpppmmmpStage1Area53_checked, bittt_node_rmpppmmmmpppmmmpStage1Area54_checked, bittt_node_rmpppmmmmpppmmmpStage1Area55_checked, bittt_node_rmpppmmmmpppmmmpStage1Area56_checked, bittt_node_rmpppmmmmpppmmmpStage1Area57_checked, bittt_node_rmpppmmmmpppmmmpStage1Area58_checked, bittt_node_rmpppmmmmpppmmmpStage1Area59_checked, bittt_node_rmpppmmmmpppmmmpStage1Area60_checked, bittt_node_rmpppmmmmpppmmmpStage1Area61_checked, bittt_node_rmpppmmmmpppmmmpStage1Area62_checked, bittt_node_rmpppmmmmpppmmmpStage1Area63_checked, bittt_node_rmpppmmmmpppmmmpStage1Area64_checked, bittt_node_rmpppmmmmpppmmmpStage1Area65_checked, bittt_node_rmpppmmmmpppmmmpStage1Area66_checked, bittt_node_rmpppmmmmpppmmmpStage1Area67_checked, bittt_node_rmpppmmmmpppmmmpStage1Area68_checked, bittt_node_rmpppmmmmpppmmmpStage1Area69_checked, bittt_node_rmpppmmmmpppmmmpStage1Area70_checked, bittt_node_rmpppmmmmpppmmmpStage1Area71_checked, bittt_node_rmpppmmmmpppmmmpStage1Area72_checked, bittt_node_rmpppmmmmpppmmmpStage1Area73_checked, bittt_node_rmpppmmmmpppmmmpStage1Area74_checked, bittt_node_rmpppmmmmpppmmmpStage1Area75_checked, bittt_node_rmpppmmmmpppmmmpStage1Area76_checked]

theorem bittt_node_rmpppmmmmpppmmmpStage1Factors0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Factors1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Factors2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Factors3_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpStage1.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Factors4_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpStage1.coordinate.factors (32,6)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Factors_checked : bittt_node_rmpppmmmmpppmmmpStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmpStage1Factors0_checked, bittt_node_rmpppmmmmpppmmmpStage1Factors1_checked, bittt_node_rmpppmmmmpppmmmpStage1Factors2_checked, bittt_node_rmpppmmmmpppmmmpStage1Factors3_checked, bittt_node_rmpppmmmmpppmmmpStage1Factors4_checked]

def bittt_node_rmpppmmmmpppmmmpStage1CutData1 : List Cut := (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmpppmmmpStage1CutBox1 : Box := [((mkRat (799573) 1000000), (mkRat (493629) 500000)), ((mkRat (6782) 15625), (mkRat (332967) 500000)), ((mkRat (139653) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (46273) 125000)), ((mkRat (12833) 100000), (mkRat (315633) 1000000)), ((mkRat (379899) 1000000), (mkRat (131477) 200000)), ((mkRat (579951) 1000000), (mkRat (180219) 200000)), ((mkRat (86827) 500000), (mkRat (105893) 250000)), ((mkRat (372879) 500000), 1), ((mkRat (569147) 1000000), (mkRat (440507) 500000)), ((mkRat (527821) 1000000), (mkRat (874599) 1000000)), ((mkRat (778813) 1000000), 1), ((mkRat (185137) 500000), (mkRat (191823) 250000)), ((mkRat (19503) 40000), (mkRat (419727) 500000))]
theorem bittt_node_rmpppmmmmpppmmmpStage1Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1CutData1 = some bittt_node_rmpppmmmmpppmmmpStage1CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage1CutData2 : List Cut := (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmpppmmmpStage1CutBox2 : Box := [((mkRat (799573) 1000000), (mkRat (493629) 500000)), ((mkRat (6782) 15625), (mkRat (617227) 1000000)), ((mkRat (139653) 1000000), (mkRat (91249) 226750)), ((mkRat (471) 5000), (mkRat (46273) 125000)), ((mkRat (12833) 100000), (mkRat (315633) 1000000)), ((mkRat (379899) 1000000), (mkRat (131477) 200000)), ((mkRat (579951) 1000000), (mkRat (180219) 200000)), ((mkRat (86827) 500000), (mkRat (105893) 250000)), ((mkRat (74693) 100000), 1), ((mkRat (641061) 1000000), (mkRat (440507) 500000)), ((mkRat (539479) 1000000), (mkRat (874599) 1000000)), ((mkRat (778813) 1000000), 1), ((mkRat (185137) 500000), (mkRat (191823) 250000)), ((mkRat (19503) 40000), (mkRat (419727) 500000))]
theorem bittt_node_rmpppmmmmpppmmmpStage1Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage1CutBox1 bittt_node_rmpppmmmmpppmmmpStage1CutData2 = some bittt_node_rmpppmmmmpppmmmpStage1CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage1CutData3 : List Cut := (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmpppmmmpStage1CutBox3 : Box := [((mkRat (799573) 1000000), (mkRat (977953) 1000000)), ((mkRat (6782) 15625), (mkRat (617227) 1000000)), ((mkRat (139653) 1000000), (mkRat (91249) 226750)), ((mkRat (471) 5000), (mkRat (46273) 125000)), ((mkRat (12833) 100000), (mkRat (282361) 1000000)), ((mkRat (379899) 1000000), (mkRat (131477) 200000)), ((mkRat (579951) 1000000), (mkRat (180219) 200000)), ((mkRat (86827) 500000), (mkRat (105893) 250000)), ((mkRat (74693) 100000), 1), ((mkRat (641061) 1000000), (mkRat (110103) 125000)), ((mkRat (555179) 1000000), (mkRat (218639) 250000)), ((mkRat (778813) 1000000), 1), ((mkRat (185137) 500000), (mkRat (191823) 250000)), ((mkRat (19503) 40000), (mkRat (419727) 500000))]
theorem bittt_node_rmpppmmmmpppmmmpStage1Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage1CutBox2 bittt_node_rmpppmmmmpppmmmpStage1CutData3 = some bittt_node_rmpppmmmmpppmmmpStage1CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage1CutData4 : List Cut := (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmpppmmmpStage1CutBox4 : Box := [((mkRat (799573) 1000000), (mkRat (977953) 1000000)), ((mkRat (6782) 15625), (mkRat (617227) 1000000)), ((mkRat (139653) 1000000), (mkRat (91249) 226750)), ((mkRat (471) 5000), (mkRat (46273) 125000)), ((mkRat (12833) 100000), (mkRat (282361) 1000000)), ((mkRat (379899) 1000000), (mkRat (12479) 20000)), ((mkRat (579951) 1000000), (mkRat (207039) 250000)), ((mkRat (200327) 1000000), (mkRat (105893) 250000)), ((mkRat (74693) 100000), 1), ((mkRat (641061) 1000000), (mkRat (110103) 125000)), ((mkRat (574039) 1000000), (mkRat (218639) 250000)), ((mkRat (778813) 1000000), 1), ((mkRat (185137) 500000), (mkRat (189939) 250000)), ((mkRat (19503) 40000), (mkRat (419727) 500000))]
theorem bittt_node_rmpppmmmmpppmmmpStage1Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage1CutBox3 bittt_node_rmpppmmmmpppmmmpStage1CutData4 = some bittt_node_rmpppmmmmpppmmmpStage1CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage1CutData5 : List Cut := (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmpppmmmpStage1CutBox5 : Box := [((mkRat (799573) 1000000), (mkRat (977953) 1000000)), ((mkRat (6782) 15625), (mkRat (617227) 1000000)), ((mkRat (139653) 1000000), (mkRat (91249) 226750)), ((mkRat (471) 5000), (mkRat (46273) 125000)), ((mkRat (12833) 100000), (mkRat (282361) 1000000)), ((mkRat (379899) 1000000), (mkRat (12479) 20000)), ((mkRat (579951) 1000000), (mkRat (207039) 250000)), ((mkRat (200327) 1000000), (mkRat (80499) 200000)), ((mkRat (74693) 100000), 1), ((mkRat (641061) 1000000), (mkRat (110103) 125000)), ((mkRat (574039) 1000000), (mkRat (218639) 250000)), ((mkRat (778813) 1000000), 1), ((mkRat (189567) 500000), (mkRat (187113) 250000)), ((mkRat (97877) 200000), (mkRat (166407) 200000))]
theorem bittt_node_rmpppmmmmpppmmmpStage1Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage1CutBox4 bittt_node_rmpppmmmmpppmmmpStage1CutData5 = some bittt_node_rmpppmmmmpppmmmpStage1CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage1CutData6 : List Cut := (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmpppmmmpStage1CutBox6 : Box := [((mkRat (799573) 1000000), (mkRat (977953) 1000000)), ((mkRat (6782) 15625), (mkRat (617227) 1000000)), ((mkRat (139653) 1000000), (mkRat (91249) 226750)), ((mkRat (471) 5000), (mkRat (46273) 125000)), ((mkRat (3343) 25000), (mkRat (282361) 1000000)), ((mkRat (27017) 62500), (mkRat (12479) 20000)), ((mkRat (61079) 100000), (mkRat (413877) 500000)), ((mkRat (200327) 1000000), (mkRat (80499) 200000)), ((mkRat (74693) 100000), 1), ((mkRat (641061) 1000000), (mkRat (110103) 125000)), ((mkRat (574039) 1000000), (mkRat (218639) 250000)), ((mkRat (778813) 1000000), 1), ((mkRat (391441) 1000000), (mkRat (187113) 250000)), ((mkRat (97877) 200000), (mkRat (166407) 200000))]
theorem bittt_node_rmpppmmmmpppmmmpStage1Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage1CutBox5 bittt_node_rmpppmmmmpppmmmpStage1CutData6 = some bittt_node_rmpppmmmmpppmmmpStage1CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage1CutData7 : List Cut := (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmpppmmmpStage1CutBox7 : Box := [((mkRat (799573) 1000000), (mkRat (977953) 1000000)), ((mkRat (6782) 15625), (mkRat (617227) 1000000)), ((mkRat (139653) 1000000), (mkRat (40163) 100000)), ((mkRat (471) 5000), (mkRat (370017) 1000000)), ((mkRat (3343) 25000), (mkRat (282361) 1000000)), ((mkRat (27017) 62500), (mkRat (12479) 20000)), ((mkRat (61079) 100000), (mkRat (413877) 500000)), ((mkRat (200327) 1000000), (mkRat (80499) 200000)), ((mkRat (74693) 100000), 1), ((mkRat (641061) 1000000), (mkRat (110103) 125000)), ((mkRat (574039) 1000000), (mkRat (874523) 1000000)), ((mkRat (778813) 1000000), 1), ((mkRat (391441) 1000000), (mkRat (364469) 500000)), ((mkRat (517827) 1000000), (mkRat (166407) 200000))]
theorem bittt_node_rmpppmmmmpppmmmpStage1Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage1CutBox6 bittt_node_rmpppmmmmpppmmmpStage1CutData7 = some bittt_node_rmpppmmmmpppmmmpStage1CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage1CutData8 : List Cut := (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmmpppmmmpStage1CutBox8 : Box := [((mkRat (799573) 1000000), (mkRat (977953) 1000000)), ((mkRat (6782) 15625), (mkRat (613631) 1000000)), ((mkRat (150673) 1000000), (mkRat (40163) 100000)), ((mkRat (11887) 125000), (mkRat (370017) 1000000)), ((mkRat (3343) 25000), (mkRat (282361) 1000000)), ((mkRat (27017) 62500), (mkRat (12479) 20000)), ((mkRat (61079) 100000), (mkRat (413877) 500000)), ((mkRat (200327) 1000000), (mkRat (80499) 200000)), ((mkRat (754387) 1000000), 1), ((mkRat (641061) 1000000), (mkRat (110103) 125000)), ((mkRat (574039) 1000000), (mkRat (874523) 1000000)), ((mkRat (395797) 500000), 1), ((mkRat (391441) 1000000), (mkRat (364469) 500000)), ((mkRat (517827) 1000000), (mkRat (166407) 200000))]
theorem bittt_node_rmpppmmmmpppmmmpStage1Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage1CutBox7 bittt_node_rmpppmmmmpppmmmpStage1CutData8 = some bittt_node_rmpppmmmmpppmmmpStage1CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage1CutData9 : List Cut := (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmmmpppmmmpStage1CutBox9 : Box := [((mkRat (799573) 1000000), (mkRat (968393) 1000000)), ((mkRat (6782) 15625), (mkRat (599173) 1000000)), ((mkRat (150673) 1000000), (mkRat (40163) 100000)), ((mkRat (11887) 125000), (mkRat (370017) 1000000)), ((mkRat (3343) 25000), (mkRat (282361) 1000000)), ((mkRat (27017) 62500), (mkRat (12479) 20000)), ((mkRat (61079) 100000), (mkRat (413877) 500000)), ((mkRat (200327) 1000000), (mkRat (80499) 200000)), ((mkRat (754387) 1000000), 1), ((mkRat (324569) 500000), (mkRat (110049) 125000)), ((mkRat (574039) 1000000), (mkRat (87263) 100000)), ((mkRat (395797) 500000), 1), ((mkRat (391441) 1000000), (mkRat (364469) 500000)), ((mkRat (517827) 1000000), (mkRat (166407) 200000))]
theorem bittt_node_rmpppmmmmpppmmmpStage1Cut9_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage1CutBox8 bittt_node_rmpppmmmmpppmmmpStage1CutData9 = some bittt_node_rmpppmmmmpppmmmpStage1CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage1CutData10 : List Cut := (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmpppmmmmpppmmmpStage1CutBox10 : Box := [((mkRat (799573) 1000000), (mkRat (968393) 1000000)), ((mkRat (6782) 15625), (mkRat (599173) 1000000)), ((mkRat (150673) 1000000), (mkRat (40163) 100000)), ((mkRat (62297) 500000), (mkRat (370017) 1000000)), ((mkRat (3343) 25000), (mkRat (235679) 1000000)), ((mkRat (27017) 62500), (mkRat (597059) 1000000)), ((mkRat (61079) 100000), (mkRat (409531) 500000)), ((mkRat (105689) 500000), (mkRat (80499) 200000)), ((mkRat (754387) 1000000), 1), ((mkRat (324569) 500000), (mkRat (110049) 125000)), ((mkRat (574039) 1000000), (mkRat (87263) 100000)), ((mkRat (395797) 500000), 1), ((mkRat (391441) 1000000), (mkRat (364469) 500000)), ((mkRat (517827) 1000000), (mkRat (166407) 200000))]
theorem bittt_node_rmpppmmmmpppmmmpStage1Cut10_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage1CutBox9 bittt_node_rmpppmmmmpppmmmpStage1CutData10 = some bittt_node_rmpppmmmmpppmmmpStage1CutBox10 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage1CutData11 : List Cut := (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmpppmmmmpppmmmpStage1CutBox11 : Box := [((mkRat (799573) 1000000), (mkRat (968393) 1000000)), ((mkRat (6782) 15625), (mkRat (599173) 1000000)), ((mkRat (150673) 1000000), (mkRat (40163) 100000)), ((mkRat (62297) 500000), (mkRat (370017) 1000000)), ((mkRat (3343) 25000), (mkRat (235679) 1000000)), ((mkRat (27017) 62500), (mkRat (597059) 1000000)), ((mkRat (61079) 100000), (mkRat (409531) 500000)), ((mkRat (105689) 500000), (mkRat (382079) 1000000)), ((mkRat (754387) 1000000), 1), ((mkRat (324569) 500000), (mkRat (110049) 125000)), ((mkRat (611157) 1000000), (mkRat (87263) 100000)), ((mkRat (395797) 500000), 1), ((mkRat (207347) 500000), (mkRat (364469) 500000)), ((mkRat (64987) 125000), (mkRat (412389) 500000))]
theorem bittt_node_rmpppmmmmpppmmmpStage1Cut11_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage1CutBox10 bittt_node_rmpppmmmmpppmmmpStage1CutData11 = some bittt_node_rmpppmmmmpppmmmpStage1CutBox11 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage1CutData12 : List Cut := (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.updates.drop 55).take 5
def bittt_node_rmpppmmmmpppmmmpStage1CutBox12 : Box := [((mkRat (799573) 1000000), (mkRat (968393) 1000000)), ((mkRat (6782) 15625), (mkRat (599173) 1000000)), ((mkRat (150673) 1000000), (mkRat (40163) 100000)), ((mkRat (62297) 500000), (mkRat (328377) 1000000)), ((mkRat (29427) 200000), (mkRat (235679) 1000000)), ((mkRat (217249) 500000), (mkRat (597059) 1000000)), ((mkRat (308297) 500000), (mkRat (3231) 4000)), ((mkRat (105689) 500000), (mkRat (382079) 1000000)), ((mkRat (754387) 1000000), 1), ((mkRat (324569) 500000), (mkRat (110049) 125000)), ((mkRat (611157) 1000000), (mkRat (87263) 100000)), ((mkRat (395797) 500000), 1), ((mkRat (207347) 500000), (mkRat (364469) 500000)), ((mkRat (64987) 125000), (mkRat (412389) 500000))]
theorem bittt_node_rmpppmmmmpppmmmpStage1Cut12_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage1CutBox11 bittt_node_rmpppmmmmpppmmmpStage1CutData12 = some bittt_node_rmpppmmmmpppmmmpStage1CutBox12 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage1CutData13 : List Cut := (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.updates.drop 60).take 5
def bittt_node_rmpppmmmmpppmmmpStage1CutBox13 : Box := [((mkRat (799573) 1000000), (mkRat (968393) 1000000)), ((mkRat (6782) 15625), (mkRat (599173) 1000000)), ((mkRat (150673) 1000000), (mkRat (76171) 200000)), ((mkRat (62297) 500000), (mkRat (328377) 1000000)), ((mkRat (29427) 200000), (mkRat (235679) 1000000)), ((mkRat (217249) 500000), (mkRat (597059) 1000000)), ((mkRat (308297) 500000), (mkRat (3231) 4000)), ((mkRat (105689) 500000), (mkRat (382079) 1000000)), ((mkRat (754387) 1000000), 1), ((mkRat (324569) 500000), (mkRat (437831) 500000)), ((mkRat (611157) 1000000), (mkRat (436277) 500000)), ((mkRat (395797) 500000), 1), ((mkRat (416771) 1000000), (mkRat (180131) 250000)), ((mkRat (64987) 125000), (mkRat (412389) 500000))]
theorem bittt_node_rmpppmmmmpppmmmpStage1Cut13_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage1CutBox12 bittt_node_rmpppmmmmpppmmmpStage1CutData13 = some bittt_node_rmpppmmmmpppmmmpStage1CutBox13 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage1CutData14 : List Cut := (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.updates.drop 65).take 5
def bittt_node_rmpppmmmmpppmmmpStage1CutBox14 : Box := [((mkRat (799573) 1000000), (mkRat (968393) 1000000)), ((mkRat (6782) 15625), (mkRat (292511) 500000)), ((mkRat (155213) 1000000), (mkRat (76171) 200000)), ((mkRat (62297) 500000), (mkRat (328377) 1000000)), ((mkRat (29427) 200000), (mkRat (235679) 1000000)), ((mkRat (217249) 500000), (mkRat (597059) 1000000)), ((mkRat (308297) 500000), (mkRat (3231) 4000)), ((mkRat (105689) 500000), (mkRat (382079) 1000000)), ((mkRat (387439) 500000), 1), ((mkRat (41083) 62500), (mkRat (437831) 500000)), ((mkRat (611157) 1000000), (mkRat (436277) 500000)), ((mkRat (799961) 1000000), 1), ((mkRat (416771) 1000000), (mkRat (180131) 250000)), ((mkRat (64987) 125000), (mkRat (412389) 500000))]
theorem bittt_node_rmpppmmmmpppmmmpStage1Cut14_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage1CutBox13 bittt_node_rmpppmmmmpppmmmpStage1CutData14 = some bittt_node_rmpppmmmmpppmmmpStage1CutBox14 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage1CutData15 : List Cut := (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.updates.drop 70).take 5
def bittt_node_rmpppmmmmpppmmmpStage1CutBox15 : Box := [((mkRat (799573) 1000000), (mkRat (47483) 50000)), ((mkRat (451757) 1000000), (mkRat (292511) 500000)), ((mkRat (155213) 1000000), (mkRat (76171) 200000)), ((mkRat (62297) 500000), (mkRat (328377) 1000000)), ((mkRat (29427) 200000), (mkRat (54857) 250000)), ((mkRat (217249) 500000), (mkRat (597059) 1000000)), ((mkRat (308297) 500000), (mkRat (3231) 4000)), ((mkRat (105689) 500000), (mkRat (382079) 1000000)), ((mkRat (387439) 500000), 1), ((mkRat (41083) 62500), (mkRat (875389) 1000000)), ((mkRat (611157) 1000000), (mkRat (435457) 500000)), ((mkRat (799961) 1000000), 1), ((mkRat (416771) 1000000), (mkRat (180131) 250000)), ((mkRat (64987) 125000), (mkRat (412389) 500000))]
theorem bittt_node_rmpppmmmmpppmmmpStage1Cut15_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage1CutBox14 bittt_node_rmpppmmmmpppmmmpStage1CutData15 = some bittt_node_rmpppmmmmpppmmmpStage1CutBox15 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage1CutData16 : List Cut := (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.updates.drop 75).take 5
def bittt_node_rmpppmmmmpppmmmpStage1CutBox16 : Box := [((mkRat (799573) 1000000), (mkRat (47483) 50000)), ((mkRat (451757) 1000000), (mkRat (292511) 500000)), ((mkRat (155213) 1000000), (mkRat (76171) 200000)), ((mkRat (5371) 40000), (mkRat (328377) 1000000)), ((mkRat (29427) 200000), (mkRat (54857) 250000)), ((mkRat (217249) 500000), (mkRat (551849) 1000000)), ((mkRat (308297) 500000), (mkRat (3231) 4000)), ((mkRat (216299) 1000000), (mkRat (382079) 1000000)), ((mkRat (156191) 200000), 1), ((mkRat (41083) 62500), (mkRat (875389) 1000000)), ((mkRat (311947) 500000), (mkRat (435457) 500000)), ((mkRat (799961) 1000000), 1), ((mkRat (416771) 1000000), (mkRat (180131) 250000)), ((mkRat (64987) 125000), (mkRat (412389) 500000))]
theorem bittt_node_rmpppmmmmpppmmmpStage1Cut16_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage1CutBox15 bittt_node_rmpppmmmmpppmmmpStage1CutData16 = some bittt_node_rmpppmmmmpppmmmpStage1CutBox16 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage1CutData17 : List Cut := (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.updates.drop 80).take 5
def bittt_node_rmpppmmmmpppmmmpStage1CutBox17 : Box := [((mkRat (799573) 1000000), (mkRat (47483) 50000)), ((mkRat (451757) 1000000), (mkRat (292511) 500000)), ((mkRat (155213) 1000000), (mkRat (76171) 200000)), ((mkRat (5371) 40000), (mkRat (328377) 1000000)), ((mkRat (29427) 200000), (mkRat (54857) 250000)), ((mkRat (109297) 250000), (mkRat (551849) 1000000)), ((mkRat (308297) 500000), (mkRat (3231) 4000)), ((mkRat (216299) 1000000), (mkRat (174341) 500000)), ((mkRat (156191) 200000), 1), ((mkRat (41083) 62500), (mkRat (875389) 1000000)), ((mkRat (311947) 500000), (mkRat (435457) 500000)), ((mkRat (799961) 1000000), 1), ((mkRat (26669) 62500), (mkRat (180131) 250000)), ((mkRat (267677) 500000), (mkRat (822067) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmpStage1Cut17_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage1CutBox16 bittt_node_rmpppmmmmpppmmmpStage1CutData17 = some bittt_node_rmpppmmmmpppmmmpStage1CutBox17 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage1CutData18 : List Cut := (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.updates.drop 85).take 5
def bittt_node_rmpppmmmmpppmmmpStage1CutBox18 : Box := [((mkRat (799573) 1000000), (mkRat (47483) 50000)), ((mkRat (451757) 1000000), (mkRat (292511) 500000)), ((mkRat (155213) 1000000), (mkRat (76171) 200000)), ((mkRat (5371) 40000), (mkRat (57837) 200000)), ((mkRat (151703) 1000000), (mkRat (54857) 250000)), ((mkRat (109297) 250000), (mkRat (551849) 1000000)), ((mkRat (79917) 125000), (mkRat (397339) 500000)), ((mkRat (216299) 1000000), (mkRat (174341) 500000)), ((mkRat (156191) 200000), 1), ((mkRat (41083) 62500), (mkRat (875389) 1000000)), ((mkRat (311947) 500000), (mkRat (435457) 500000)), ((mkRat (799961) 1000000), 1), ((mkRat (106751) 250000), (mkRat (180131) 250000)), ((mkRat (267677) 500000), (mkRat (822067) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmpStage1Cut18_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage1CutBox17 bittt_node_rmpppmmmmpppmmmpStage1CutData18 = some bittt_node_rmpppmmmmpppmmmpStage1CutBox18 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpStage1CutData19 : List Cut := (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.updates.drop 90).take 5
def bittt_node_rmpppmmmmpppmmmpStage1CutBox19 : Box := [((mkRat (799573) 1000000), (mkRat (47483) 50000)), ((mkRat (451757) 1000000), (mkRat (292511) 500000)), ((mkRat (155213) 1000000), (mkRat (373931) 1000000)), ((mkRat (5371) 40000), (mkRat (57837) 200000)), ((mkRat (151703) 1000000), (mkRat (54857) 250000)), ((mkRat (109297) 250000), (mkRat (551849) 1000000)), ((mkRat (79917) 125000), (mkRat (397339) 500000)), ((mkRat (216299) 1000000), (mkRat (174341) 500000)), ((mkRat (156191) 200000), 1), ((mkRat (41083) 62500), (mkRat (873743) 1000000)), ((mkRat (311947) 500000), (mkRat (174173) 200000)), ((mkRat (799961) 1000000), 1), ((mkRat (432953) 1000000), (mkRat (14301) 20000)), ((mkRat (267677) 500000), (mkRat (822067) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmpStage1Cut19_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage1CutBox18 bittt_node_rmpppmmmmpppmmmpStage1CutData19 = some bittt_node_rmpppmmmmpppmmmpStage1CutBox19 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpStage1Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1.coordinate.updates = some bittt_node_rmpppmmmmpppmmmpStage1.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmpppmmmpStage1CutData1 ++ (bittt_node_rmpppmmmmpppmmmpStage1CutData2 ++ (bittt_node_rmpppmmmmpppmmmpStage1CutData3 ++ (bittt_node_rmpppmmmmpppmmmpStage1CutData4 ++ (bittt_node_rmpppmmmmpppmmmpStage1CutData5 ++ (bittt_node_rmpppmmmmpppmmmpStage1CutData6 ++ (bittt_node_rmpppmmmmpppmmmpStage1CutData7 ++ (bittt_node_rmpppmmmmpppmmmpStage1CutData8 ++ (bittt_node_rmpppmmmmpppmmmpStage1CutData9 ++ (bittt_node_rmpppmmmmpppmmmpStage1CutData10 ++ (bittt_node_rmpppmmmmpppmmmpStage1CutData11 ++ (bittt_node_rmpppmmmmpppmmmpStage1CutData12 ++ (bittt_node_rmpppmmmmpppmmmpStage1CutData13 ++ (bittt_node_rmpppmmmmpppmmmpStage1CutData14 ++ (bittt_node_rmpppmmmmpppmmmpStage1CutData15 ++ (bittt_node_rmpppmmmmpppmmmpStage1CutData16 ++ (bittt_node_rmpppmmmmpppmmmpStage1CutData17 ++ (bittt_node_rmpppmmmmpppmmmpStage1CutData18 ++ (bittt_node_rmpppmmmmpppmmmpStage1CutData19))))))))))))))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmpppmmmpStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmpppmmmpStage1CutBox19 = bittt_node_rmpppmmmmpppmmmpStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage1Input updates = some bittt_node_rmpppmmmmpppmmmpStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmpStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmpStage1Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmpStage1Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmpStage1Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmpStage1Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmpStage1Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmpStage1Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmpStage1Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmpStage1Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmpStage1Cut9_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmpStage1Cut10_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmpStage1Cut11_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmpStage1Cut12_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmpStage1Cut13_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmpStage1Cut14_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmpStage1Cut15_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmpStage1Cut16_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmpStage1Cut17_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmpStage1Cut18_checked (bittt_node_rmpppmmmmpppmmmpStage1Cut19_checked))))))))))))))))))))

theorem bittt_node_rmpppmmmmpppmmmpStage1Coordinate_checked :
    bittt_node_rmpppmmmmpppmmmpStage1.coordinate.check .bittt bittt_node_rmpppmmmmpppmmmpStage1Input bittt_node_rmpppmmmmpppmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmpStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmpppmmmpStage1Factors_checked bittt_node_rmpppmmmmpppmmmpStage1Cuts_checked

theorem bittt_node_rmpppmmmmpppmmmpStage1_checked : bittt_node_rmpppmmmmpppmmmpStage1.check .bittt bittt_node_rmpppmmmmpppmmmpStage1Input (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmpppmmmpStage1Signs_checked bittt_node_rmpppmmmmpppmmmpStage1Area_checked (bittt_node_rmpppmmmmpppmmmpStage1Records_eq ▸ bittt_node_rmpppmmmmpppmmmpStage1Coordinate_checked)

def bittt_node_rmpppmmmmpppmmmpEndInput : Box := [((mkRat (799573) 1000000), (mkRat (47483) 50000)), ((mkRat (451757) 1000000), (mkRat (292511) 500000)), ((mkRat (155213) 1000000), (mkRat (373931) 1000000)), ((mkRat (5371) 40000), (mkRat (57837) 200000)), ((mkRat (151703) 1000000), (mkRat (54857) 250000)), ((mkRat (109297) 250000), (mkRat (551849) 1000000)), ((mkRat (79917) 125000), (mkRat (397339) 500000)), ((mkRat (216299) 1000000), (mkRat (174341) 500000)), ((mkRat (156191) 200000), 1), ((mkRat (41083) 62500), (mkRat (873743) 1000000)), ((mkRat (311947) 500000), (mkRat (174173) 200000)), ((mkRat (799961) 1000000), 1), ((mkRat (432953) 1000000), (mkRat (14301) 20000)), ((mkRat (267677) 500000), (mkRat (822067) 1000000))]

def bittt_node_rmpppmmmmpppmmmpEndFacts0 : List SFact := (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))

def bittt_node_rmpppmmmmpppmmmpEndSignData1 : List SignStep := (bittt_node_rmpppmmmmpppmmmpEnd.signs.drop 0).take 8
def bittt_node_rmpppmmmmpppmmmpEndFacts1 : List SFact := bittt_node_rmpppmmmmpppmmmpEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmpEndFacts0
theorem bittt_node_rmpppmmmmpppmmmpEndSigns1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmpEndInput bittt_node_rmpppmmmmpppmmmpEndFacts0 bittt_node_rmpppmmmmpppmmmpEndSignData1 = some bittt_node_rmpppmmmmpppmmmpEndFacts1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpEndSignData2 : List SignStep := (bittt_node_rmpppmmmmpppmmmpEnd.signs.drop 8).take 8
def bittt_node_rmpppmmmmpppmmmpEndFacts2 : List SFact := bittt_node_rmpppmmmmpppmmmpEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmpEndFacts1
theorem bittt_node_rmpppmmmmpppmmmpEndSigns2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmpEndInput bittt_node_rmpppmmmmpppmmmpEndFacts1 bittt_node_rmpppmmmmpppmmmpEndSignData2 = some bittt_node_rmpppmmmmpppmmmpEndFacts2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpEndSignData3 : List SignStep := (bittt_node_rmpppmmmmpppmmmpEnd.signs.drop 16).take 8
def bittt_node_rmpppmmmmpppmmmpEndFacts3 : List SFact := bittt_node_rmpppmmmmpppmmmpEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmpEndFacts2
theorem bittt_node_rmpppmmmmpppmmmpEndSigns3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmpEndInput bittt_node_rmpppmmmmpppmmmpEndFacts2 bittt_node_rmpppmmmmpppmmmpEndSignData3 = some bittt_node_rmpppmmmmpppmmmpEndFacts3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpEndSignData4 : List SignStep := (bittt_node_rmpppmmmmpppmmmpEnd.signs.drop 24).take 8
def bittt_node_rmpppmmmmpppmmmpEndFacts4 : List SFact := bittt_node_rmpppmmmmpppmmmpEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmpEndFacts3
theorem bittt_node_rmpppmmmmpppmmmpEndSigns4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmpEndInput bittt_node_rmpppmmmmpppmmmpEndFacts3 bittt_node_rmpppmmmmpppmmmpEndSignData4 = some bittt_node_rmpppmmmmpppmmmpEndFacts4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpEndSignData5 : List SignStep := (bittt_node_rmpppmmmmpppmmmpEnd.signs.drop 32).take 8
def bittt_node_rmpppmmmmpppmmmpEndFacts5 : List SFact := bittt_node_rmpppmmmmpppmmmpEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmpEndFacts4
theorem bittt_node_rmpppmmmmpppmmmpEndSigns5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmpEndInput bittt_node_rmpppmmmmpppmmmpEndFacts4 bittt_node_rmpppmmmmpppmmmpEndSignData5 = some bittt_node_rmpppmmmmpppmmmpEndFacts5 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmpEndSignData6 : List SignStep := (bittt_node_rmpppmmmmpppmmmpEnd.signs.drop 40).take 2
def bittt_node_rmpppmmmmpppmmmpEndFacts6 : List SFact := bittt_node_rmpppmmmmpppmmmpEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmpEndFacts5
theorem bittt_node_rmpppmmmmpppmmmpEndSigns6_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmpEndInput bittt_node_rmpppmmmmpppmmmpEndFacts5 bittt_node_rmpppmmmmpppmmmpEndSignData6 = some bittt_node_rmpppmmmmpppmmmpEndFacts6 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpEndSigns_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmpEndInput bittt_node_rmpppmmmmpppmmmpEndFacts0 bittt_node_rmpppmmmmpppmmmpEnd.signs = some bittt_node_rmpppmmmmpppmmmpEndFacts6 := by
  let chunks := bittt_node_rmpppmmmmpppmmmpEndSignData1 ++ (bittt_node_rmpppmmmmpppmmmpEndSignData2 ++ (bittt_node_rmpppmmmmpppmmmpEndSignData3 ++ (bittt_node_rmpppmmmmpppmmmpEndSignData4 ++ (bittt_node_rmpppmmmmpppmmmpEndSignData5 ++ (bittt_node_rmpppmmmmpppmmmpEndSignData6)))))
  have hSteps : chunks = bittt_node_rmpppmmmmpppmmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmpppmmmpEndInput bittt_node_rmpppmmmmpppmmmpEndFacts0 steps = some bittt_node_rmpppmmmmpppmmmpEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmpppmmmpEndSigns1_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmpEndSigns2_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmpEndSigns3_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmpEndSigns4_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmpEndSigns5_checked (bittt_node_rmpppmmmmpppmmmpEndSigns6_checked))))))

theorem bittt_node_rmpppmmmmpppmmmpEndSeeds0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmpEndInput bittt_node_rmpppmmmmpppmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpEndSeeds1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmpEndInput bittt_node_rmpppmmmmpppmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpEndSeeds2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmpEndInput bittt_node_rmpppmmmmpppmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpEndSeeds3_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmpEndInput bittt_node_rmpppmmmmpppmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpEndSeeds4_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmpEndInput bittt_node_rmpppmmmmpppmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpEndSeeds5_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmpEndInput bittt_node_rmpppmmmmpppmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpEndSeeds6_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmpEndInput bittt_node_rmpppmmmmpppmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpEndSeeds7_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmpEndInput bittt_node_rmpppmmmmpppmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpEndSeeds8_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmpEnd.area.seeds (64,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmpEndInput bittt_node_rmpppmmmmpppmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpEndSeeds_checked : bittt_node_rmpppmmmmpppmmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmpEndInput bittt_node_rmpppmmmmpppmmmpEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmpEndSeeds0_checked, bittt_node_rmpppmmmmpppmmmpEndSeeds1_checked, bittt_node_rmpppmmmmpppmmmpEndSeeds2_checked, bittt_node_rmpppmmmmpppmmmpEndSeeds3_checked, bittt_node_rmpppmmmmpppmmmpEndSeeds4_checked, bittt_node_rmpppmmmmpppmmmpEndSeeds5_checked, bittt_node_rmpppmmmmpppmmmpEndSeeds6_checked, bittt_node_rmpppmmmmpppmmmpEndSeeds7_checked, bittt_node_rmpppmmmmpppmmmpEndSeeds8_checked]

def bittt_node_rmpppmmmmpppmmmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (799573) 1000000))⟩,
    ⟨14, true, ((mkRat (4294506583) 40000000000))⟩,
    ⟨15, true, ((mkRat (121297622819) 1000000000000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨18, true, ((mkRat (249424398631) 500000000000))⟩,
    ⟨19, true, ((mkRat (346177529069) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (451757) 1000000))⟩,
    ⟨25, true, ((mkRat (49375684829) 250000000000))⟩,
    ⟨26, true, ((mkRat (97714587343) 1000000000000))⟩,
    ⟨27, true, ((mkRat (18559532831) 62500000000))⟩,
    ⟨29, true, ((mkRat (120924958489) 500000000000))⟩,
    ⟨34, true, ((mkRat (178372952753) 200000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (53850239583) 100000000000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (25374929159) 125000000000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (5282602801) 12500000000))⟩,
    ⟨124, true, ((mkRat (3756426097) 25000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (21648563113) 40000000000))⟩,
    ⟨128, true, ((mkRat (249512039489) 500000000000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (460895748281) 1000000000000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (279) 1000))⟩,
    ⟨239, true, ((mkRat (279) 1000))⟩,
    ⟨256, true, ((mkRat (51411522819) 500000000000))⟩,
    ⟨257, true, ((mkRat (37079721517) 125000000000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (39504922133) 125000000000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (13889299813) 25000000000))⟩,
    ⟨13, false, ((mkRat (47483) 50000))⟩,
    ⟨24, false, ((mkRat (292511) 500000))⟩,
    ⟨28, false, ((mkRat (292511) 500000))⟩,
    ⟨34, false, ((mkRat (39166350977) 40000000000))⟩,
    ⟨35, false, ((mkRat (528302722261) 1000000000000))⟩,
    ⟨37, false, ((mkRat (150505726317) 200000000000))⟩,
    ⟨45, false, ((mkRat (1607245813) 10000000000))⟩,
    ⟨47, false, ((mkRat (2279343207) 2500000000))⟩,
    ⟨48, false, ((mkRat (30538009469) 40000000000))⟩,
    ⟨49, false, ((mkRat (12863306833) 20000000000))⟩,
    ⟨137, false, ((mkRat (71853) 100000))⟩,
    ⟨138, false, ((mkRat (3807887857) 5000000000))⟩,
    ⟨234, false, ((mkRat (333479680871) 500000000000))⟩,
    ⟨235, false, ((mkRat (414746843581) 1000000000000))⟩,
    ⟨237, false, ((mkRat (684684279) 1600000000))⟩,
    ⟨238, false, ((mkRat (521525099819) 1000000000000))⟩,
    ⟨248, false, ((mkRat (73659) 100000))⟩,
    ⟨348, false, ((mkRat (62226165633) 100000000000))⟩,
    ⟨28, true, ((mkRat (427849) 1000000))⟩,
    ⟨29, false, ((mkRat (199511) 500000))⟩,
    ⟨35, true, ((mkRat (388999) 1000000))⟩,
    ⟨235, true, ((mkRat (288823) 1000000))⟩,
    ⟨135, true, ((mkRat (3533) 15625))⟩,
    ⟨256, true, ((mkRat (31809) 250000))⟩,
    ⟨136, true, ((mkRat (45139) 250000))⟩,
    ⟨37, true, ((mkRat (82397) 200000))⟩,
    ⟨39, true, ((mkRat (386049) 1000000))⟩,
    ⟨346, true, ((mkRat (212633) 1000000))⟩,
    ⟨358, true, ((mkRat (8371) 25000))⟩,
    ⟨368, true, ((mkRat (22639) 125000))⟩,
    ⟨367, true, ((mkRat (127851) 1000000))⟩,
    ⟨134, true, ((mkRat (73939) 500000))⟩,
    ⟨147, true, ((mkRat (48809) 500000))⟩,
    ⟨247, true, ((mkRat (14231) 31250))⟩,
    ⟨467, true, ((mkRat (76037) 250000))⟩,
    ⟨189, true, ((mkRat (15863) 100000))⟩,
    ⟨245, true, ((mkRat (31599) 200000))⟩,
    ⟨246, true, ((mkRat (102043) 500000))⟩,
    ⟨135, true, ((mkRat (65491) 250000))⟩,
    ⟨139, true, ((mkRat (127897) 1000000))⟩,
    ⟨138, true, ((mkRat (42199) 100000))⟩,
    ⟨156, true, ((mkRat (143453) 1000000))⟩,
    ⟨137, true, ((mkRat (57581) 200000))⟩,
    ⟨49, true, ((mkRat (146913) 500000))⟩,
    ⟨258, true, ((mkRat (307441) 1000000))⟩,
    ⟨259, true, ((mkRat (21211) 125000))⟩,
    ⟨126, true, ((mkRat (55491) 250000))⟩,
    ⟨246, true, ((mkRat (116107) 500000))⟩,
    ⟨268, true, ((mkRat (66161) 500000))⟩,
    ⟨56, true, ((mkRat (28727) 125000))⟩,
    ⟨67, true, ((mkRat (259907) 1000000))⟩,
    ⟨29, true, ((mkRat (6653) 25000))⟩,
    ⟨348, true, ((mkRat (207503) 500000))⟩,
    ⟨379, true, ((mkRat (152149) 1000000))⟩,
    ⟨139, true, ((mkRat (3251) 25000))⟩,
    ⟨459, true, ((mkRat (5241) 40000))⟩,
    ⟨569, true, ((mkRat (61843) 500000))⟩,
    ⟨28, true, ((mkRat (11303) 25000))⟩,
    ⟨35, true, ((mkRat (51977) 125000))⟩,
    ⟨37, true, ((mkRat (240379) 500000))⟩,
    ⟨49, true, ((mkRat (12681) 40000))⟩,
    ⟨123, true, ((mkRat (3097) 6250))⟩,
    ⟨234, true, ((mkRat (537847) 1000000))⟩,
    ⟨235, true, ((mkRat (78309) 250000))⟩,
    ⟨237, true, ((mkRat (313851) 1000000))⟩,
    ⟨238, true, ((mkRat (203217) 500000))⟩,
    ⟨258, true, ((mkRat (44461) 125000))⟩,
    ⟨347, true, ((mkRat (338149) 1000000))⟩,
    ⟨568, true, ((mkRat (154843) 500000))⟩,
    ⟨345, true, ((mkRat (357559) 1000000))⟩,
    ⟨457, true, ((mkRat (73213) 250000))⟩,
    ⟨459, true, ((mkRat (154797) 1000000))⟩,
    ⟨357, true, ((mkRat (36713) 100000))⟩,
    ⟨358, true, ((mkRat (486989) 1000000))⟩,
    ⟨149, true, ((mkRat (20877) 200000))⟩,
    ⟨379, true, ((mkRat (189749) 1000000))⟩,
    ⟨389, true, ((mkRat (87467) 500000))⟩,
    ⟨345, false, ((mkRat (470343) 1000000))⟩,
    ⟨46, false, ((mkRat (662719) 1000000))⟩,
    ⟨136, true, ((mkRat (46717) 250000))⟩,
    ⟨246, false, ((mkRat (64961) 200000))⟩,
    ⟨346, true, ((mkRat (109971) 500000))⟩,
    ⟨368, true, ((mkRat (41579) 200000))⟩,
    ⟨469, true, ((mkRat (71657) 500000))⟩,
    ⟨489, true, ((mkRat (134677) 1000000))⟩,
    ⟨256, true, ((mkRat (131089) 1000000))⟩,
    ⟨367, true, ((mkRat (76349) 500000))⟩,
    ⟨46, true, ((mkRat (600049) 1000000))⟩,
    ⟨68, true, ((mkRat (86193) 200000))⟩,
    ⟨126, true, ((mkRat (225309) 1000000))⟩,
    ⟨368, false, ((mkRat (34329) 125000))⟩,
    ⟨456, true, ((mkRat (230673) 1000000))⟩,
    ⟨689, true, ((mkRat (55403) 500000))⟩,
    ⟨26, true, ((mkRat (104219) 1000000))⟩,
    ⟨256, true, ((mkRat (71451) 500000))⟩,
    ⟨468, false, ((mkRat (72029) 125000))⟩,
    ⟨569, true, ((mkRat (20511) 125000))⟩,
    ⟨49, false, ((mkRat (593101) 1000000))⟩,
    ⟨34, true, ((mkRat (912991) 1000000))⟩,
    ⟨346, false, ((mkRat (28611) 100000))⟩,
    ⟨56, false, ((mkRat (169523) 500000))⟩,
    ⟨123, true, ((mkRat (505177) 1000000))⟩,
    ⟨234, true, ((mkRat (136289) 250000))⟩,
    ⟨235, true, ((mkRat (164451) 500000))⟩,
    ⟨347, true, ((mkRat (375749) 1000000))⟩,
    ⟨568, true, ((mkRat (183947) 500000))⟩,
    ⟨346, true, ((mkRat (223661) 1000000))⟩,
    ⟨134, true, ((mkRat (2219) 12500))⟩,
    ⟨467, true, ((mkRat (388791) 1000000))⟩,
    ⟨124, true, ((mkRat (2616) 15625))⟩,
    ⟨15, true, ((mkRat (2094) 15625))⟩,
    ⟨346, true, ((mkRat (113933) 500000))⟩,
    ⟨56, true, ((mkRat (270521) 1000000))⟩,
    ⟨367, true, ((mkRat (44141) 250000))⟩,
    ⟨245, true, ((mkRat (10739) 62500))⟩,
    ⟨135, true, ((mkRat (285803) 1000000))⟩,
    ⟨237, true, ((mkRat (345869) 1000000))⟩,
    ⟨37, true, ((mkRat (580687) 1000000))⟩,
    ⟨246, true, ((mkRat (50127) 200000))⟩,
    ⟨29, true, ((mkRat (142749) 500000))⟩,
    ⟨348, true, ((mkRat (17809) 40000))⟩,
    ⟨25, true, ((mkRat (58231) 250000))⟩,
    ⟨379, true, ((mkRat (96339) 500000))⟩,
    ⟨479, true, ((mkRat (3983) 40000))⟩,
    ⟨12, true, ((mkRat (22997) 50000))⟩,
    ⟨24, true, ((mkRat (124437) 250000))⟩,
    ⟨34, true, ((mkRat (184183) 200000))⟩,
    ⟨35, true, ((mkRat (456521) 1000000))⟩,
    ⟨234, true, ((mkRat (571501) 1000000))⟩,
    ⟨237, true, ((mkRat (90641) 250000))⟩,
    ⟨347, true, ((mkRat (385253) 1000000))⟩,
    ⟨345, true, ((mkRat (396997) 1000000))⟩,
    ⟨25, true, ((mkRat (117113) 500000))⟩,
    ⟨357, true, ((mkRat (435711) 1000000))⟩,
    ⟨35, false, ((mkRat (244581) 500000))⟩,
    ⟨45, false, ((mkRat (125641) 1000000))⟩,
    ⟨46, false, ((mkRat (630729) 1000000))⟩,
    ⟨367, true, ((mkRat (96619) 500000))⟩,
    ⟨46, true, ((mkRat (158091) 250000))⟩]
theorem bittt_node_rmpppmmmmpppmmmpEndRecords_eq : bittt_node_rmpppmmmmpppmmmpEndRecords = bittt_node_rmpppmmmmpppmmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmpppmmmpEndArea0_checked :
    bittt_node_rmpppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpEndInput bittt_node_rmpppmmmmpppmmmpEndFacts6 bittt_node_rmpppmmmmpppmmmpEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpEndArea1_checked :
    bittt_node_rmpppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpEndInput bittt_node_rmpppmmmmpppmmmpEndFacts6 bittt_node_rmpppmmmmpppmmmpEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpEndArea2_checked :
    bittt_node_rmpppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpEndInput bittt_node_rmpppmmmmpppmmmpEndFacts6 bittt_node_rmpppmmmmpppmmmpEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpEndArea3_checked :
    bittt_node_rmpppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpEndInput bittt_node_rmpppmmmmpppmmmpEndFacts6 bittt_node_rmpppmmmmpppmmmpEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpEndArea4_checked :
    bittt_node_rmpppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpEndInput bittt_node_rmpppmmmmpppmmmpEndFacts6 bittt_node_rmpppmmmmpppmmmpEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpEndArea5_checked :
    bittt_node_rmpppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpEndInput bittt_node_rmpppmmmmpppmmmpEndFacts6 bittt_node_rmpppmmmmpppmmmpEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpEndArea6_checked :
    bittt_node_rmpppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpEndInput bittt_node_rmpppmmmmpppmmmpEndFacts6 bittt_node_rmpppmmmmpppmmmpEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpEndArea7_checked :
    bittt_node_rmpppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpEndInput bittt_node_rmpppmmmmpppmmmpEndFacts6 bittt_node_rmpppmmmmpppmmmpEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpEndArea8_checked :
    bittt_node_rmpppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpEndInput bittt_node_rmpppmmmmpppmmmpEndFacts6 bittt_node_rmpppmmmmpppmmmpEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpEndArea9_checked :
    bittt_node_rmpppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpEndInput bittt_node_rmpppmmmmpppmmmpEndFacts6 bittt_node_rmpppmmmmpppmmmpEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpEndArea10_checked :
    bittt_node_rmpppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmpEndInput bittt_node_rmpppmmmmpppmmmpEndFacts6 bittt_node_rmpppmmmmpppmmmpEndRecords (120,1) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmpEndArea_checked :
    bittt_node_rmpppmmmmpppmmmpEnd.area.check .bittt bittt_node_rmpppmmmmpppmmmpEndInput bittt_node_rmpppmmmmpppmmmpEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmpppmmmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 1)] bittt_node_rmpppmmmmpppmmmpEndRecords_eq (by decide +kernel) bittt_node_rmpppmmmmpppmmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmpEndArea0_checked, bittt_node_rmpppmmmmpppmmmpEndArea1_checked, bittt_node_rmpppmmmmpppmmmpEndArea2_checked, bittt_node_rmpppmmmmpppmmmpEndArea3_checked, bittt_node_rmpppmmmmpppmmmpEndArea4_checked, bittt_node_rmpppmmmmpppmmmpEndArea5_checked, bittt_node_rmpppmmmmpppmmmpEndArea6_checked, bittt_node_rmpppmmmmpppmmmpEndArea7_checked, bittt_node_rmpppmmmmpppmmmpEndArea8_checked, bittt_node_rmpppmmmmpppmmmpEndArea9_checked, bittt_node_rmpppmmmmpppmmmpEndArea10_checked]

theorem bittt_node_rmpppmmmmpppmmmpEnd_checked : bittt_node_rmpppmmmmpppmmmpEnd.check .bittt bittt_node_rmpppmmmmpppmmmpEndInput (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmpppmmmmpppmmmpEndSigns_checked bittt_node_rmpppmmmmpppmmmpEndArea_checked
  rw [← bittt_node_rmpppmmmmpppmmmpEndRecords_eq]
  decide +kernel

def bittt_node_rmpppmmmmpppmmmp : Branch :=
  .refine bittt_node_rmpppmmmmpppmmmpStage0 (.refine bittt_node_rmpppmmmmpppmmmpStage1 (.area bittt_node_rmpppmmmmpppmmmpEnd))

theorem bittt_node_rmpppmmmmpppmmmp_checked : bittt_node_rmpppmmmmpppmmmp.check .bittt [((mkRat (347) 500), 1), ((mkRat (60681) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (309981) 1000000), (mkRat (907) 1000)), ((mkRat (30457) 250000), (mkRat (625609) 1000000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (214001) 500000), (mkRat (441077) 500000)), ((mkRat (183451) 250000), 1), ((mkRat (86217) 250000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (850667) 1000000))] (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))) = true := by
  change bittt_node_rmpppmmmmpppmmmpStage0.check .bittt bittt_node_rmpppmmmmpppmmmpStage0Input (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))) && (bittt_node_rmpppmmmmpppmmmpStage1.check .bittt bittt_node_rmpppmmmmpppmmmpStage1Input (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))) && (bittt_node_rmpppmmmmpppmmmpEnd.check .bittt bittt_node_rmpppmmmmpppmmmpEndInput (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))) = true
  rw [bittt_node_rmpppmmmmpppmmmpStage0_checked, bittt_node_rmpppmmmmpppmmmpStage1_checked, bittt_node_rmpppmmmmpppmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
